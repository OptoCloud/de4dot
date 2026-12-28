using System.Collections.Generic;
using System.Linq;
using dnlib.DotNet;
using dnlib.DotNet.Emit;

namespace de4dot.blocks.cflow {
	/// <summary>Inline simple static forwarders without transplanting their generic context.</summary>
	public sealed class ForwarderInliner {
		readonly ModuleDef module;
		readonly Dictionary<MethodDef, Instruction> targets = new();
		readonly HashSet<UTF8String> names = new();
		readonly HashSet<MethodDef> rewritten = new();

		public ForwarderInliner(ModuleDef module) {
			this.module = module;
			foreach (var type in module.GetTypes()) {
				if (!type.IsBeforeFieldInit && type.FindStaticConstructor() != null)
					continue;
				foreach (var method in type.Methods) {
					if (FindTarget(method) is Instruction target) {
						targets.Add(method, target.Clone());
						names.Add(method.Name);
					}
				}
			}
		}

		static Instruction? FindTarget(MethodDef method) {
			if (!method.IsStatic || !method.HasBody || method.HasGenericParameters ||
				method.IsSynchronized || method.IsNoInlining || method.IsSpecialName || method.IsRuntimeSpecialName ||
				method.IsConstructor || method.IsStaticConstructor || method.IsVirtual ||
				method.HasDeclSecurities || method.HasOverrides || method.SemanticsAttributes != 0 ||
				method.HasCustomAttributes || method.ExportInfo != null || method.IsUnmanagedExport ||
				method.MethodSig == null || method.MethodSig.IsVarArg || method.MethodSig.ContainsGenericParameter ||
				method.Body.HasExceptionHandlers)
				return null;

			// Earlier passes leave a nop where they emptied a block.
			var body = method.Body.Instructions.Where(i => i.OpCode != OpCodes.Nop).ToList();
			int count = method.Parameters.Count;
			if (body.Count != count + 2 || body[count + 1].OpCode != OpCodes.Ret)
				return null;
			for (int i = 0; i < count; i++) {
				if (!body[i].IsLdarg() || body[i].GetParameterIndex() != i)
					return null;
			}

			var call = body[count];
			bool construct = call.OpCode == OpCodes.Newobj;
			if (!construct && call.OpCode != OpCodes.Call && call.OpCode != OpCodes.Callvirt)
				return null;
			if (call.Operand is not IMethod target || target == method || target is MethodSpec ||
				target.DeclaringType == null || target.DeclaringType.ContainsGenericParameter ||
				target.MethodSig == null || target.MethodSig.ContainsGenericParameter || target.MethodSig.IsVarArg ||
				DependsOnCallerFrame(target))
				return null;
			var sig = target.MethodSig;
			if (construct && (target.Name != ".ctor" || !sig.ImplicitThis || sig.RetType.ElementType != ElementType.Void))
				return null;
			if (call.OpCode == OpCodes.Callvirt && !sig.ImplicitThis)
				return null;
			var comparer = new SigComparer();
			var result = construct ? target.DeclaringType.ToTypeSig() : sig.RetType;
			if (!comparer.Equals(method.MethodSig.RetType, result))
				return null;
			var args = DotNetUtils.GetArgs(target);
			int offset = construct ? 1 : 0;
			if (args.Count != count + offset)
				return null;
			for (int i = 0; i < count; i++) {
				if (!comparer.Equals(method.Parameters[i].Type, args[i + offset]))
					return null;
			}
			return call;
		}

		/// <summary>
		/// Framework methods whose result depends on which method calls them, or on the frames above it.
		/// APIs that only look at the calling assembly (Assembly.GetExecutingAssembly, Type.GetType) are
		/// not listed: a wrapper and its callers are always in the same module.
		/// </summary>
		static bool DependsOnCallerFrame(IMethod target) {
			var name = target.Name.String;
			var type = target.DeclaringType;
			switch (type.FullName) {
			case "System.Environment":
				return name == "get_StackTrace";
			case "System.Diagnostics.StackTrace":
			case "System.Diagnostics.StackFrame":
				return name == ".ctor";
			}
			var ns = type.Namespace ?? string.Empty;
			if (ns == "System.Reflection")
				return name is "GetCallingAssembly" or "GetCurrentMethod";
			// Code access security: asserts and denies live on the calling frame, demands walk the stack.
			if (ns == "System.Security" || ns.StartsWith("System.Security.", System.StringComparison.Ordinal))
				return name is "Assert" or "Demand" or "Deny" or "PermitOnly" or
					"RevertAssert" or "RevertDeny" or "RevertPermitOnly" or "RevertAll";
			return false;
		}

		/// <summary>
		/// AccessChecker only checks that the member is visible. Protected instance access also requires
		/// the receiver to be the accessing type or a subclass of it. Here the receiver is statically the
		/// target's declaring type, so a subclass never qualifies through inheritance alone.
		/// </summary>
		static bool CanAccessReceiver(TypeDef user, Instruction target) {
			var method = target.Operand as MethodDef ?? (target.Operand as MemberRef)?.ResolveMethod();
			if (method == null)
				return false;
			if (method.IsStatic || !(method.IsFamily || method.IsFamilyAndAssembly || method.IsFamilyOrAssembly))
				return true;
			if (method.IsFamilyOrAssembly && method.Module == user.Module)
				return true;
			// The declaring type and types nested in it have full access to its members.
			for (var type = user; type != null; type = type.DeclaringType) {
				if (type == method.DeclaringType)
					return true;
			}
			return false;
		}

		MethodDef? ResolveWrapper(IMethod reference) {
			if (reference is MethodDef direct)
				return direct;
			var owner = DotNetUtils.GetType(module, reference.DeclaringType.ScopeType);
			if (owner == null || owner.Module != module)
				return null;

			// A call through a constructed generic owner can reference a privatescope
			// method by name. dnlib excludes these from ordinary signature lookup.
			var comparer = new SigComparer(SigComparerOptions.PrivateScopeMethodIsComparable);
			MethodDef? match = null;
			foreach (var candidate in owner.Methods) {
				if (candidate.Name != reference.Name || !comparer.Equals(candidate.MethodSig, reference.MethodSig))
					continue;
				if (match != null)
					return null;
				match = candidate;
			}
			return match;
		}

		public void Rewrite(MethodDef caller) {
			if (targets.Count == 0 || !caller.HasBody)
				return;
			var access = new AccessChecker(caller.DeclaringType);
			var chain = new HashSet<MethodDef>();
			var body = caller.Body.Instructions;
			for (int i = 0; i < body.Count; i++) {
				var call = body[i];
				if (call.OpCode != OpCodes.Call || call.Operand is not IMethod reference ||
					reference is MethodSpec || !names.Contains(reference.Name) || reference.DeclaringType == null ||
					(i > 0 && body[i - 1].OpCode.OpCodeType == OpCodeType.Prefix))
					continue;
				// Follow the original targets, independent of the order callers are visited.
				// Check each substitution from the final caller's access context.
				chain.Clear();
				Instruction? target = null;
				while (ResolveWrapper(reference) is MethodDef wrapper && targets.TryGetValue(wrapper, out var next)) {
					if (wrapper == caller || !chain.Add(wrapper)) {
						target = null;
						break;
					}
					if (caller.DeclaringType != wrapper.DeclaringType &&
						(access.CanAccess(next.Operand) != true || !CanAccessReceiver(caller.DeclaringType, next))) {
						chain.Remove(wrapper);
						break;
					}
					target = next;
					if (next.OpCode != OpCodes.Call || next.Operand is not IMethod callee || !names.Contains(callee.Name))
						break;
					reference = callee;
				}
				if (target == null)
					continue;
				// Keep the instruction object so branches and handler boundaries remain valid.
				call.OpCode = target.OpCode;
				call.Operand = target.Operand;
				rewritten.UnionWith(chain);
			}
		}

		public void RemoveUnused() {
			bool friends = module.Assembly?.CustomAttributes.IsDefined("System.Runtime.CompilerServices.InternalsVisibleToAttribute") == true;
			rewritten.RemoveWhere(m => !(m.IsPrivate || m.IsPrivateScope || (m.IsAssembly && !friends)));
			foreach (var method in DotNetUtils.UnreferencedInlineCandidates(module, rewritten))
				method.DeclaringType?.Remove(method);
		}
	}
}
