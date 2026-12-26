using dnlib.DotNet;
using dnlib.DotNet.Emit;

namespace de4dot.blocks.tests {
	[TestClass]
	public sealed class ParameterNameTests {
		[TestMethod]
		public void DuplicateNamesDoNotDisplaceLaterParametersOrReturnMetadata() {
			var module = IL.Module();
			var method = IL.StaticMethod(module, int32Params: 6);
			IL.SetBody(method, IL.Op(OpCodes.Ret));
			method.ParamDefs.Add(new ParamDefUser("item", 0));
			var names = new[] { "item", "item", "item2", "item", "Item" };
			for (int i = 0; i < names.Length; i++)
				method.ParamDefs.Add(new ParamDefUser(names[i], (ushort)(i + 1)));
			DotNetUtils.MakeParameterNamesUnique(method);
			DotNetUtils.MakeParameterNamesUnique(method);
			using var stream = new MemoryStream();
			module.Write(stream);
			using var saved = ModuleDefMD.Load(stream.ToArray());
			var read = saved.Types.Single(t => t.Name == "C").Methods.Single();
			Assert.AreEqual(6, read.ParamDefs.Count);
			Assert.AreEqual("item", read.Parameters.ReturnParameter.Name);
			CollectionAssert.AreEqual(new[] { "item", "item3", "item2", "item4", "Item", "" },
				read.Parameters.Select(p => p.Name).ToArray());
		}

		[TestMethod]
		public void IndexerKeepsImplicitValueParameter() {
			var method = IL.StaticMethod(IL.Module(), int32Params: 2);
			method.SemanticsAttributes = MethodSemanticsAttributes.Setter;
			method.ParamDefs.Add(new ParamDefUser("value", 1));
			method.ParamDefs.Add(new ParamDefUser("value", 2));
			DotNetUtils.MakeParameterNamesUnique(method);
			Assert.AreEqual("value2", method.Parameters[0].Name);
			Assert.AreEqual("value", method.Parameters[1].Name);
		}
	}
}
