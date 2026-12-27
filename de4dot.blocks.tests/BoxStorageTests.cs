using de4dot.blocks.cflow;
using dnlib.DotNet;
using dnlib.DotNet.Emit;

namespace de4dot.blocks.tests {
	[TestClass]
	public sealed class BoxStorageTests {
		[TestMethod]
		[DataRow(ElementType.I1, 255, false)]
		[DataRow(ElementType.U1, 258, false)]
		[DataRow(ElementType.I2, 65535, false)]
		[DataRow(ElementType.U2, -1, false)]
		[DataRow(ElementType.Char, 65537, false)]
		[DataRow(ElementType.Boolean, 256, false)]
		[DataRow(ElementType.I4, -42, true)]
		[DataRow(ElementType.U1, 254, true)]
		[DataRow(ElementType.I1, -1, true)]
		public void BoxRoundTripMatchesRuntime(ElementType storage, int input, bool mustStayKnown) {
			Check(storage, input, mustStayKnown, false);
			Check(storage, input, mustStayKnown, true);
		}

		static void Check(ElementType storage, int input, bool mustStayKnown, bool throughLocal) {
			using var module = IL.Module();
			new AssemblyDefUser("Box" + Guid.NewGuid().ToString("N"), new Version(1, 0)).Modules.Add(module);
			var type = IL.AddType(module);
			type.Attributes = TypeAttributes.Public;
			var types = module.CorLibTypes;
			var target = (storage switch {
				ElementType.I1 => types.SByte,
				ElementType.U1 => types.Byte,
				ElementType.I2 => types.Int16,
				ElementType.U2 => types.UInt16,
				ElementType.Char => types.Char,
				ElementType.Boolean => types.Boolean,
				_ => types.Int32,
			}).TypeDefOrRef;
			var method = new MethodDefUser("Run", MethodSig.CreateStatic(types.Int32),
				MethodAttributes.Public | MethodAttributes.Static) { Body = new CilBody() };
			type.Methods.Add(method);
			method.Body.Variables.Add(new Local(types.Object));
			var body = new List<Instruction> { IL.Ldc(input), OpCodes.Box.ToInstruction(target) };
			if (throughLocal) {
				body.Add(IL.Op(OpCodes.Stloc_0));
				body.Add(IL.Op(OpCodes.Ldloc_0));
			}
			body.Add(OpCodes.Unbox_Any.ToInstruction(target));
			body.Add(IL.Op(OpCodes.Ret));
			IL.SetBody(method, body.ToArray());
			int expected = Execute(module);
			var emulator = new InstructionEmulator(method);
			foreach (var instruction in method.Body.Instructions.Take(method.Body.Instructions.Count - 1))
				emulator.Emulate(instruction);
			var result = emulator.Pop() as Int32Value;
			if (result != null && result.AllBitsValid())
				Assert.AreEqual(expected, result.Value);
			else
				Assert.IsFalse(mustStayKnown, "A representable constant should stay known");

			// A comparison makes a wrong prediction observable after constant folding.
			body.RemoveAt(body.Count - 1);
			body.Add(IL.Ldc(input));
			body.Add(IL.Op(OpCodes.Ceq));
			body.Add(IL.Op(OpCodes.Ret));
			IL.SetBody(method, body.ToArray());
			AssertCleanupPreservesResult(module, method);
		}

		[TestMethod]
		[DataRow(16777217d, false, false)]
		[DataRow(16777216d, true, false)]
		[DataRow(16777216d, true, true)]
		[DataRow(1.5d, false, false)]
		public void BoxedFloatComparisonMatchesRuntime(double input, bool addOne, bool widen) {
			CheckFloat(input, addOne, widen, false);
			CheckFloat(input, addOne, widen, true);
		}

		static void CheckFloat(double input, bool addOne, bool widen, bool throughLocal) {
			using var module = IL.Module();
			new AssemblyDefUser("SingleBox" + Guid.NewGuid().ToString("N"), new Version(1, 0)).Modules.Add(module);
			var type = IL.AddType(module);
			type.Attributes = TypeAttributes.Public;
			var target = (widen ? module.CorLibTypes.Double : module.CorLibTypes.Single).TypeDefOrRef;
			var method = new MethodDefUser("Run", MethodSig.CreateStatic(module.CorLibTypes.Int32),
				MethodAttributes.Public | MethodAttributes.Static) { Body = new CilBody() };
			type.Methods.Add(method);
			method.Body.Variables.Add(new Local(module.CorLibTypes.Object));
			var body = new List<Instruction> {
				widen ? OpCodes.Ldc_R4.ToInstruction((float)input) : OpCodes.Ldc_R8.ToInstruction(input),
				OpCodes.Box.ToInstruction(target),
			};
			if (throughLocal) {
				body.Add(IL.Op(OpCodes.Stloc_0));
				body.Add(IL.Op(OpCodes.Ldloc_0));
			}
			body.Add(OpCodes.Unbox_Any.ToInstruction(target));
			if (addOne) {
				body.Add(OpCodes.Ldc_R4.ToInstruction(1f));
				body.Add(IL.Op(OpCodes.Add));
			}
			body.Add(OpCodes.Ldc_R8.ToInstruction(input));
			body.Add(IL.Op(OpCodes.Ceq));
			body.Add(IL.Op(OpCodes.Ret));
			IL.SetBody(method, body.ToArray());
			AssertCleanupPreservesResult(module, method);
		}

		static void AssertCleanupPreservesResult(ModuleDef module, MethodDef method) {
			int before = Execute(module);
			var blocks = new Blocks(method);
			var cleaner = new BlocksCflowDeobfuscator();
			cleaner.Initialize(blocks);
			cleaner.Deobfuscate();
			blocks.GetCode(out var code, out var handlers);
			DotNetUtils.RestoreBody(method, code, handlers);
			Assert.AreEqual(before, Execute(module));
		}

		static int Execute(ModuleDef module) {
			using var bytes = new MemoryStream();
			module.Write(bytes);
			var assembly = System.Reflection.Assembly.Load(bytes.ToArray());
			return (int)assembly.GetType("C")!.GetMethod("Run")!.Invoke(null, null)!;
		}
	}
}
