using de4dot.blocks.cflow;
using dnlib.DotNet;
using dnlib.DotNet.Emit;

namespace de4dot.blocks.tests {
	[TestClass]
	public sealed class ForwarderInlinerTests {
		static (ModuleDef module, MethodDef wrapper, MethodDef caller) Example() {
			var module = IL.Module();
			new AssemblyDefUser("ForwardingTest" + Guid.NewGuid().ToString("N"), new Version(1, 0)).Modules.Add(module);
			var type = IL.AddType(module);
			type.Attributes = TypeAttributes.Public;
			var sig = MethodSig.CreateStatic(module.CorLibTypes.Int32, module.CorLibTypes.Int32);
			var math = module.CorLibTypes.GetTypeRef("System", "Math");
			var abs = new MemberRefUser(module, "Abs", sig, math);
			var wrapper = new MethodDefUser("Forward", sig, MethodAttributes.Private | MethodAttributes.Static);
			var caller = new MethodDefUser("Run", sig, MethodAttributes.Public | MethodAttributes.Static);
			type.Methods.Add(wrapper);
			type.Methods.Add(caller);
			wrapper.Body = new CilBody();
			caller.Body = new CilBody();
			IL.SetBody(wrapper, IL.Ldarg(wrapper, 0), OpCodes.Call.ToInstruction(abs), IL.Op(OpCodes.Ret));
			IL.SetBody(caller, IL.Op(OpCodes.Ldarg_0), OpCodes.Call.ToInstruction(wrapper), IL.Op(OpCodes.Ret));
			return (module, wrapper, caller);
		}

		static int Execute(ModuleDef module, int input) {
			using var bytes = new MemoryStream();
			module.Write(bytes);
			var assembly = System.Reflection.Assembly.Load(bytes.ToArray());
			var type = assembly.GetType("C") ?? assembly.GetType("C`1")!.MakeGenericType(typeof(int));
			return (int)type.GetMethod("Run")!.Invoke(null, new object[] { input })!;
		}

		[TestMethod]
		public void RewrittenAssemblyExecutesAndKeepsBranchTarget() {
			var (module, wrapper, caller) = Example();
			var call = caller.Body.Instructions[1];
			caller.Body.Instructions.Insert(1, OpCodes.Br.ToInstruction(call));
			Assert.AreEqual(37, Execute(module, -37));
			var pass = new ForwarderInliner(module);
			pass.Rewrite(caller);
			pass.RemoveUnused();
			Assert.AreSame(call, caller.Body.Instructions[1].Operand);
			Assert.AreEqual("Abs", ((IMethod)call.Operand).Name.String);
			Assert.IsNull(wrapper.DeclaringType);
			Assert.AreEqual(37, Execute(module, -37));
		}

		[TestMethod]
		[DataRow(false)]
		[DataRow(true)]
		public void GenericOwnerWithIndependentTargetCanBeRewritten(bool privateScope) {
			var (module, wrapper, caller) = Example();
			if (privateScope) wrapper.Attributes = MethodAttributes.Static | MethodAttributes.PrivateScope;
			var owner = wrapper.DeclaringType;
			owner.Name = "C`1";
			owner.GenericParameters.Add(new GenericParamUser(0, GenericParamAttributes.NonVariant, "T"));
			var instance = new TypeSpecUser(new GenericInstSig(new ClassSig(owner), new GenericVar(0, owner)));
			caller.Body.Instructions[1].Operand = new MemberRefUser(module, wrapper.Name, wrapper.MethodSig, instance);
			Assert.AreEqual(9, Execute(module, -9));
			using var bytes = new MemoryStream();
			module.Write(bytes);
			using var input = ModuleDefMD.Load(bytes.ToArray());
			var saved = input.Types.Single(t => t.Name == "C`1");
			var pass = new ForwarderInliner(input);
			pass.Rewrite(saved.Methods.Single(m => m.Name == "Run"));
			pass.RemoveUnused();
			Assert.AreEqual("Run", saved.Methods.Single().Name.String);
			Assert.AreEqual(9, Execute(input, -9));
		}

		[TestMethod]
		public void NopsInTheForwarderAreIgnored() {
			var (module, wrapper, caller) = Example();
			wrapper.Body.Instructions.Insert(0, IL.Op(OpCodes.Nop));
			wrapper.Body.Instructions.Insert(3, IL.Op(OpCodes.Nop));
			var pass = new ForwarderInliner(module);
			pass.Rewrite(caller);
			pass.RemoveUnused();
			Assert.AreEqual("Abs", ((IMethod)caller.Body.Instructions[1].Operand).Name.String);
			Assert.IsNull(wrapper.DeclaringType);
			Assert.AreEqual(8, Execute(module, -8));
		}

		[TestMethod]
		public void AmbiguousPrivateScopeReferenceIsNotRewritten() {
			var (module, wrapper, caller) = Example();
			wrapper.Attributes = MethodAttributes.Static | MethodAttributes.PrivateScope;
			var owner = wrapper.DeclaringType;
			owner.Methods.Add(new MethodDefUser(wrapper.Name, wrapper.MethodSig, wrapper.Attributes));
			var reference = new MemberRefUser(module, wrapper.Name, wrapper.MethodSig, owner);
			caller.Body.Instructions[1].Operand = reference;
			var pass = new ForwarderInliner(module);
			pass.Rewrite(caller);
			pass.RemoveUnused();
			Assert.AreSame(reference, caller.Body.Instructions[1].Operand);
			Assert.AreSame(owner, wrapper.DeclaringType);
		}

		[TestMethod]
		public void DelegateTargetRemainsWhenDirectCallIsInlined() {
			var (module, wrapper, caller) = Example();
			var body = caller.Body.Instructions;
			body.Insert(0, OpCodes.Ldftn.ToInstruction(wrapper));
			body.Insert(1, IL.Op(OpCodes.Pop));
			var pass = new ForwarderInliner(module);
			pass.Rewrite(caller);
			pass.RemoveUnused();
			Assert.AreSame(wrapper, body[0].Operand);
			Assert.AreEqual("Abs", ((IMethod)body[3].Operand).Name.String);
			Assert.IsNotNull(wrapper.DeclaringType);
			Assert.AreEqual(17, Execute(module, -17));
		}

		[TestMethod]
		[DataRow(true)]
		[DataRow(false)]
		public void ForwarderChainReachesFinalCallInEitherOrder(bool callerFirst) {
			var (module, wrapper, caller) = Example();
			var next = new MethodDefUser("Next", wrapper.MethodSig, MethodAttributes.Static | MethodAttributes.Private);
			wrapper.DeclaringType.Methods.Add(next);
			next.Body = wrapper.Body;
			wrapper.Body = new CilBody();
			IL.SetBody(wrapper, IL.Op(OpCodes.Ldarg_0), OpCodes.Call.ToInstruction(next), IL.Op(OpCodes.Ret));
			var pass = new ForwarderInliner(module);
			pass.Rewrite(callerFirst ? caller : wrapper);
			pass.Rewrite(callerFirst ? wrapper : caller);
			pass.RemoveUnused();
			Assert.AreEqual("Abs", ((IMethod)caller.Body.Instructions[1].Operand).Name.String);
			Assert.IsNull(wrapper.DeclaringType);
			Assert.IsNull(next.DeclaringType);
			Assert.AreEqual(5, Execute(module, -5));
		}

		[TestMethod]
		public void ForwarderCycleKeepsOriginalEdges() {
			var (module, wrapper, caller) = Example();
			var other = new MethodDefUser("Other", wrapper.MethodSig, MethodAttributes.Static | MethodAttributes.Private) { Body = new CilBody() };
			wrapper.DeclaringType.Methods.Add(other);
			IL.SetBody(other, IL.Op(OpCodes.Ldarg_0), OpCodes.Call.ToInstruction(wrapper), IL.Op(OpCodes.Ret));
			wrapper.Body.Instructions[1].Operand = other;
			var pass = new ForwarderInliner(module);
			pass.Rewrite(caller);
			pass.Rewrite(wrapper);
			pass.Rewrite(other);
			pass.RemoveUnused();
			Assert.AreSame(wrapper, caller.Body.Instructions[1].Operand);
			Assert.AreSame(other, wrapper.Body.Instructions[1].Operand);
			Assert.AreSame(wrapper, other.Body.Instructions[1].Operand);
		}

		[TestMethod]
		public void TargetUsingDeclaringTypeParameterIsNotCopied() {
			var (module, wrapper, caller) = Example();
			var owner = wrapper.DeclaringType;
			owner.Name = "C`1";
			owner.GenericParameters.Add(new GenericParamUser(0, GenericParamAttributes.NonVariant, "T"));
			var instance = new TypeSpecUser(new GenericInstSig(new ClassSig(owner), new GenericVar(0, owner)));
			wrapper.Body.Instructions[1].Operand = new MemberRefUser(module, "Other", wrapper.MethodSig, instance);
			var pass = new ForwarderInliner(module);
			pass.Rewrite(caller);
			Assert.AreSame(wrapper, caller.Body.Instructions[1].Operand);
		}

		[TestMethod]
		public void ConstructorAndVirtualCallKeepTheirStackBehavior() {
			var module = IL.Module();
			new AssemblyDefUser("CtorTest" + Guid.NewGuid().ToString("N"), new Version(1, 0)).Modules.Add(module);
			var type = IL.AddType(module);
			type.Attributes = TypeAttributes.Public;
			var text = module.CorLibTypes.GetTypeRef("System.Text", "StringBuilder");
			var textSig = new ClassSig(text);
			var i4 = module.CorLibTypes.Int32;
			var ctor = new MemberRefUser(module, ".ctor", MethodSig.CreateInstance(module.CorLibTypes.Void, i4), text);
			var get = new MemberRefUser(module, "get_Capacity", MethodSig.CreateInstance(i4), text);
			MethodDef Forward(string name, TypeSig input, TypeSig output, OpCode opcode, IMethod target) {
				var method = new MethodDefUser(name, MethodSig.CreateStatic(output, input),
					MethodAttributes.Private | MethodAttributes.Static) { Body = new CilBody() };
				type.Methods.Add(method);
				IL.SetBody(method, IL.Op(OpCodes.Ldarg_0), opcode.ToInstruction(target), IL.Op(OpCodes.Ret));
				return method;
			}
			var create = Forward("Create", i4, textSig, OpCodes.Newobj, ctor);
			var capacity = Forward("Capacity", textSig, i4, OpCodes.Callvirt, get);
			var caller = new MethodDefUser("Run", MethodSig.CreateStatic(i4, i4),
				MethodAttributes.Public | MethodAttributes.Static) { Body = new CilBody() };
			type.Methods.Add(caller);
			IL.SetBody(caller, IL.Op(OpCodes.Ldarg_0), OpCodes.Call.ToInstruction(create),
				OpCodes.Call.ToInstruction(capacity), IL.Op(OpCodes.Ret));
			Assert.AreEqual(91, Execute(module, 91));
			var pass = new ForwarderInliner(module);
			pass.Rewrite(caller);
			pass.RemoveUnused();
			Assert.AreSame(OpCodes.Newobj, caller.Body.Instructions[1].OpCode);
			Assert.AreSame(OpCodes.Callvirt, caller.Body.Instructions[2].OpCode);
			Assert.AreEqual(91, Execute(module, 91));
		}

		[TestMethod]
		public void SameNameInAnotherAssemblyDoesNotMatch() {
			var (module, wrapper, caller) = Example();
			var other = new TypeRefUser(module, "", "C", new AssemblyRefUser(new AssemblyNameInfo("Other")));
			var external = new MemberRefUser(module, wrapper.Name, wrapper.MethodSig, other);
			caller.Body.Instructions[1].Operand = external;
			var pass = new ForwarderInliner(module);
			pass.Rewrite(caller);
			pass.RemoveUnused();
			Assert.AreSame(external, caller.Body.Instructions[1].Operand);
			Assert.IsNotNull(wrapper.DeclaringType);
		}

		[TestMethod]
		public void ThrowAfterCallCannotBeReplacedWithReturn() {
			var (module, wrapper, caller) = Example();
			var exception = module.CorLibTypes.GetTypeRef("System", "Exception");
			var ctor = new MemberRefUser(module, ".ctor", MethodSig.CreateInstance(module.CorLibTypes.Void), exception);
			wrapper.MethodSig = MethodSig.CreateStatic(new ClassSig(exception));
			wrapper.Parameters.UpdateParameterTypes();
			IL.SetBody(wrapper, OpCodes.Newobj.ToInstruction(ctor), IL.Op(OpCodes.Throw));
			IL.SetBody(caller, OpCodes.Call.ToInstruction(wrapper), IL.Op(OpCodes.Pop), IL.Ldc(0), IL.Op(OpCodes.Ret));
			new ForwarderInliner(module).Rewrite(caller);
			Assert.AreSame(wrapper, caller.Body.Instructions[0].Operand);
		}

		[TestMethod]
		public void NoRewriteKeepsTheDefinition() {
			var (module, wrapper, caller) = Example();
			IL.SetBody(caller, IL.Ldc(0), IL.Op(OpCodes.Ret));
			new ForwarderInliner(module).RemoveUnused();
			Assert.IsNotNull(wrapper.DeclaringType);
		}

		[TestMethod]
		public void PublicEntryRemainsCallableAfterInternalUsesAreRewritten() {
			var (module, wrapper, caller) = Example();
			wrapper.Access = MethodAttributes.Public;
			var pass = new ForwarderInliner(module);
			pass.Rewrite(caller);
			pass.RemoveUnused();
			Assert.IsNotNull(wrapper.DeclaringType);
			Assert.AreEqual(12, Execute(module, -12));
		}

		[TestMethod]
		public void ExplicitTypeInitializerIsPreserved() {
			var (module, wrapper, caller) = Example();
			var initializer = IL.StaticMethod(module, name: ".cctor", declaringType: wrapper.DeclaringType);
			initializer.Attributes = MethodAttributes.Static | MethodAttributes.Private | MethodAttributes.SpecialName |
				MethodAttributes.RTSpecialName;
			IL.SetBody(initializer, IL.Op(OpCodes.Ret));
			var pass = new ForwarderInliner(module);
			pass.Rewrite(caller);
			pass.RemoveUnused();
			Assert.AreSame(wrapper, caller.Body.Instructions[1].Operand);
			Assert.IsNotNull(wrapper.DeclaringType);
		}
	}
}
