using de4dot.blocks.cflow;
using dnlib.DotNet;
using dnlib.DotNet.Emit;

namespace de4dot.blocks.tests {
	/// <summary>Cases where replacing a call to a forwarder with its target would change behaviour.</summary>
	[TestClass]
	public sealed class ForwarderSafetyTests {
		static MethodDef Forward(TypeDef owner, IMethod target, OpCode opcode) {
			var result = opcode == OpCodes.Newobj ? target.DeclaringType.ToTypeSig() : target.MethodSig.RetType;
			var args = DotNetUtils.GetArgs(target).Skip(opcode == OpCodes.Newobj ? 1 : 0).ToArray();
			var wrapper = new MethodDefUser("Forward", MethodSig.CreateStatic(result, args),
				MethodAttributes.Assembly | MethodAttributes.Static) { Body = new CilBody() };
			owner.Methods.Add(wrapper);
			wrapper.Parameters.UpdateParameterTypes();
			var body = args.Select((_, i) => IL.Ldarg(wrapper, i)).ToList();
			body.Add(opcode.ToInstruction(target));
			body.Add(IL.Op(OpCodes.Ret));
			IL.SetBody(wrapper, body.ToArray());
			return wrapper;
		}

		/// <summary>Whether a call to <paramref name="wrapper"/> from <paramref name="user"/> is replaced.</summary>
		static bool IsInlined(MethodDef wrapper, TypeDef user) {
			// Rewrite looks at one instruction at a time, so the arguments need not be loaded.
			var caller = IL.StaticMethod(wrapper.Module, name: "Run", declaringType: user);
			var call = OpCodes.Call.ToInstruction(wrapper);
			IL.SetBody(caller, call, IL.Op(OpCodes.Ret));
			var expected = wrapper.Body.Instructions[wrapper.Body.Instructions.Count - 2];
			new ForwarderInliner(wrapper.Module).Rewrite(caller);
			if (call.Operand == wrapper) {
				Assert.AreSame(OpCodes.Call, call.OpCode);
				return false;
			}
			Assert.AreSame(expected.Operand, call.Operand);
			Assert.AreSame(expected.OpCode, call.OpCode);
			return true;
		}

		static bool IsFrameworkCallInlined(string ns, string typeName, string name, bool instance, OpCode opcode) {
			var module = IL.Module();
			var type = IL.AddType(module);
			var sig = instance ? MethodSig.CreateInstance(module.CorLibTypes.Void) :
				MethodSig.CreateStatic(module.CorLibTypes.Object);
			var target = new MemberRefUser(module, name, sig, module.CorLibTypes.GetTypeRef(ns, typeName));
			return IsInlined(Forward(type, target, opcode), type);
		}

		[TestMethod]
		[DataRow(false, true)]
		[DataRow(true, false)]
		public void NoInliningWrapperIsKept(bool noInlining, bool inlined) {
			var module = IL.Module();
			var type = IL.AddType(module);
			var wrapper = Forward(type, IL.StaticMethod(module, 1, declaringType: type), OpCodes.Call);
			wrapper.IsNoInlining = noInlining;
			Assert.AreEqual(inlined, IsInlined(wrapper, type));
		}

		[TestMethod]
		[DataRow("System.Reflection", "Assembly", "GetCallingAssembly")]
		[DataRow("System.Reflection", "MethodBase", "GetCurrentMethod")]
		[DataRow("System.Reflection", "MethodInfo", "GetCurrentMethod")]
		[DataRow("System", "Environment", "get_StackTrace")]
		[DataRow("System.Security", "CodeAccessPermission", "RevertAssert")]
		public void CallerSensitiveStaticTargetIsKept(string ns, string type, string name) =>
			Assert.IsFalse(IsFrameworkCallInlined(ns, type, name, false, OpCodes.Call));

		[TestMethod]
		[DataRow("System.Diagnostics", "StackTrace")]
		[DataRow("System.Diagnostics", "StackFrame")]
		public void StackCaptureIsKept(string ns, string type) =>
			Assert.IsFalse(IsFrameworkCallInlined(ns, type, ".ctor", true, OpCodes.Newobj));

		[TestMethod]
		[DataRow("System.Security", "CodeAccessPermission", "Assert")]
		[DataRow("System.Security", "PermissionSet", "Demand")]
		[DataRow("System.Security.Permissions", "FileIOPermission", "Deny")]
		[DataRow("System.Security", "IStackWalk", "PermitOnly")]
		public void SecurityStackWalkIsKept(string ns, string type, string name) =>
			Assert.IsFalse(IsFrameworkCallInlined(ns, type, name, true, OpCodes.Callvirt));

		[TestMethod]
		[DataRow("System.Reflection", "Assembly", "GetExecutingAssembly", false)]
		[DataRow("System", "Environment", "get_MachineName", false)]
		[DataRow("System.Diagnostics", "StackTrace", "ToString", true)]
		public void CallerIndependentTargetIsInlined(string ns, string type, string name, bool instance) =>
			Assert.IsTrue(IsFrameworkCallInlined(ns, type, name, instance, instance ? OpCodes.Callvirt : OpCodes.Call));

		/// <summary>Forwarder in Base to a Base member, called from the named type.</summary>
		static bool IsMemberCallInlined(MethodAttributes access, string user, bool isStatic = false, bool construct = false) {
			var module = IL.Module();
			new AssemblyDefUser("ReceiverTest", new Version(1, 0)).Modules.Add(module);
			var types = new Dictionary<string, TypeDef>();
			var owner = types["Base"] = IL.AddType(module, "Base");
			var derived = types["Derived"] = IL.AddType(module, "Derived");
			derived.BaseType = owner;
			var nested = types["Nested"] = new TypeDefUser("", "Nested", module.CorLibTypes.Object.TypeDefOrRef);
			nested.Attributes = TypeAttributes.NestedPrivate;
			owner.NestedTypes.Add(nested);
			types["Other"] = IL.AddType(module, "Other");

			var target = new MethodDefUser(construct ? ".ctor" : "Target",
				isStatic ? MethodSig.CreateStatic(module.CorLibTypes.Void) : MethodSig.CreateInstance(module.CorLibTypes.Void),
				access | (isStatic ? MethodAttributes.Static : 0) |
				(construct ? MethodAttributes.SpecialName | MethodAttributes.RTSpecialName : 0)) { Body = new CilBody() };
			owner.Methods.Add(target);
			IL.SetBody(target, IL.Op(OpCodes.Ret));
			return IsInlined(Forward(owner, target, construct ? OpCodes.Newobj : OpCodes.Call), types[user]);
		}

		[TestMethod]
		[DataRow(MethodAttributes.Family, "Derived", false)]
		[DataRow(MethodAttributes.FamANDAssem, "Derived", false)]
		[DataRow(MethodAttributes.Family, "Other", false)]
		[DataRow(MethodAttributes.Family, "Base", true)]
		[DataRow(MethodAttributes.Family, "Nested", true)]
		[DataRow(MethodAttributes.FamORAssem, "Derived", true)]
		[DataRow(MethodAttributes.Assembly, "Derived", true)]
		[DataRow(MethodAttributes.Public, "Other", true)]
		public void ProtectedInstanceTargetNeedsAnAccessibleReceiver(MethodAttributes access, string user, bool inlined) =>
			Assert.AreEqual(inlined, IsMemberCallInlined(access, user));

		[TestMethod]
		public void ProtectedConstructorIsNotMovedToSubclass() {
			Assert.IsFalse(IsMemberCallInlined(MethodAttributes.Family, "Derived", construct: true));
			Assert.IsTrue(IsMemberCallInlined(MethodAttributes.Public, "Derived", construct: true));
		}

		[TestMethod]
		public void ProtectedStaticTargetHasNoReceiver() =>
			Assert.IsTrue(IsMemberCallInlined(MethodAttributes.Family, "Derived", isStatic: true));
	}
}
