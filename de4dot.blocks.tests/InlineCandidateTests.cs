using dnlib.DotNet;
using dnlib.DotNet.Emit;

namespace de4dot.blocks.tests {
	[TestClass]
	public sealed class InlineCandidateTests {
		[TestMethod]
		public void InheritedReferenceKeepsDeclarationAndTerminatesOnMalformedBaseCycle() {
			var module = IL.Module();
			var parent = IL.AddType(module, "Parent");
			var child = IL.AddType(module, "Child");
			child.BaseType = parent;
			var target = IL.StaticMethod(module, name: "Run", declaringType: parent);
			var reference = new MemberRefUser(module, target.Name, target.MethodSig, child);
			var caller = IL.StaticMethod(module, name: "Caller");
			IL.SetBody(caller, OpCodes.Call.ToInstruction(reference), IL.Op(OpCodes.Ret));
			Assert.AreEqual(0, DotNetUtils.UnreferencedInlineCandidates(module, new[] { target }).Count);
			parent.BaseType = child;
			reference.Name = "Missing";
			Assert.IsFalse(DotNetUtils.PossibleMethodTargets(module, reference).Any());
		}

		[TestMethod]
		public void ConstructedOwnerKeepsBothPossibleOverloads() {
			var module = IL.Module();
			var outer = IL.AddType(module);
			var owner = new TypeDefUser("", "Cell`1", module.CorLibTypes.Object.TypeDefOrRef);
			outer.NestedTypes.Add(owner);
			owner.GenericParameters.Add(new GenericParamUser(0, GenericParamAttributes.NonVariant, "T"));
			var generic = IL.StaticMethod(module, int32Params: 1, name: "Run", declaringType: owner);
			generic.MethodSig.Params[0] = new GenericVar(0, owner);
			var other = IL.StaticMethod(module, int32Params: 1, name: "Run", declaringType: owner);
			var closed = new TypeSpecUser(new GenericInstSig(new ClassSig(owner), module.CorLibTypes.Int32));
			var reference = new MemberRefUser(module, other.Name, other.MethodSig, closed);
			CollectionAssert.AreEquivalent(new[] { generic, other },
				DotNetUtils.PossibleMethodTargets(module, reference).ToArray());
		}

		[TestMethod]
		public void LiteralLookupPreservesNamedCandidateOnly() {
			var module = IL.Module();
			var caller = IL.StaticMethod(module);
			var target = IL.StaticMethod(module, name: "FindMe");
			var dead = IL.StaticMethod(module, name: "Unused");
			IL.SetBody(caller, OpCodes.Ldstr.ToInstruction("FindMe"), IL.Op(OpCodes.Pop), IL.Op(OpCodes.Ret));
			Assert.AreSame(dead, DotNetUtils.UnreferencedInlineCandidates(module, new[] { target, dead }).Single());
		}

		[TestMethod]
		public void GenericOwnerSurvivesMetadataRoundTrip() {
			var module = IL.Module();
			var owner = IL.AddType(module, "Cell`1");
			owner.GenericParameters.Add(new GenericParamUser(0, GenericParamAttributes.NonVariant, "T"));
			var live = IL.StaticMethod(module, name: "Forward", declaringType: owner);
			var dead = IL.StaticMethod(module, name: "Dead", declaringType: owner);
			IL.SetBody(live, IL.Op(OpCodes.Ret));
			IL.SetBody(dead, IL.Op(OpCodes.Ret));
			var closed = new TypeSpecUser(new GenericInstSig(new ClassSig(owner), module.CorLibTypes.Int32));
			var reference = new MemberRefUser(module, live.Name, live.MethodSig, closed);
			var caller = IL.StaticMethod(module, name: "Caller");
			IL.SetBody(caller, OpCodes.Call.ToInstruction(reference), IL.Op(OpCodes.Ret));

			using var stream = new MemoryStream();
			module.Write(stream);
			using var saved = ModuleDefMD.Load(stream.ToArray());
			var methods = saved.Types.Single(t => t.Name == "Cell`1").Methods;
			var unused = DotNetUtils.UnreferencedInlineCandidates(saved, methods);
			Assert.AreEqual("Dead", unused.Single().Name.String);
		}

		[TestMethod]
		public void UnresolvedConstructedSignatureKeepsOnlyMatchingOwnerAndName() {
			var module = IL.Module();
			var owner = IL.AddType(module, "Box`1");
			owner.GenericParameters.Add(new GenericParamUser(0, GenericParamAttributes.NonVariant, "T"));
			var helper = IL.StaticMethod(module, int32Params: 1, name: "Forward", declaringType: owner);
			helper.MethodSig.Params[0] = new GenericVar(0, owner);
			var unrelated = IL.StaticMethod(module, name: "Forward", declaringType: IL.AddType(module, "Other"));
			var caller = IL.StaticMethod(module, name: "Caller");
			var closed = new TypeSpecUser(new GenericInstSig(new ClassSig(owner), module.CorLibTypes.Int32));
			var signature = MethodSig.CreateStatic(module.CorLibTypes.Void, module.CorLibTypes.Int32);
			var reference = new MemberRefUser(module, helper.Name, signature, closed);
			IL.SetBody(caller, IL.Ldc(1), OpCodes.Call.ToInstruction(reference), IL.Op(OpCodes.Ret));
			var unused = DotNetUtils.UnreferencedInlineCandidates(module, new[] { helper, unrelated });
			Assert.AreSame(unrelated, unused.Single());
		}

		[TestMethod]
		public void DelegateAndEntryPointSurviveButDetachedMethodIsIgnored() {
			var module = IL.Module();
			var owner = IL.AddType(module);
			var main = IL.StaticMethod(module, name: "Main", declaringType: owner);
			var target = IL.StaticMethod(module, name: "Target", declaringType: owner);
			var detached = IL.StaticMethod(module, name: "Detached", declaringType: owner);
			module.ManagedEntryPoint = main;
			owner.Methods.Remove(detached);
			IL.SetBody(main, OpCodes.Ldftn.ToInstruction(target), IL.Op(OpCodes.Pop), IL.Op(OpCodes.Ret));
			IL.SetBody(target, IL.Op(OpCodes.Ret));
			var unused = DotNetUtils.UnreferencedInlineCandidates(module, new[] { main, target, detached });
			Assert.AreEqual(0, unused.Count);
		}
	}
}
