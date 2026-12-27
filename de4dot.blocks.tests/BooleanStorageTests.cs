using de4dot.blocks.cflow;
using dnlib.DotNet;
using dnlib.DotNet.Emit;

namespace de4dot.blocks.tests {
	[TestClass]
	public sealed class BooleanStorageTests {
		[TestMethod]
		public void UnknownBooleanParameterCanCarryAnyByte() {
			var module = IL.Module();
			var method = new MethodDefUser("Run", MethodSig.CreateStatic(module.CorLibTypes.Void, module.CorLibTypes.Boolean),
				MethodAttributes.Public | MethodAttributes.Static) { Body = new CilBody() };
			IL.AddType(module).Methods.Add(method);
			method.Parameters.UpdateParameterTypes();
			var emulator = new InstructionEmulator(method);
			Assert.AreEqual(0xFFFFFF00U, ((Int32Value)emulator.GetArg(0)).ValidMask);
			emulator.SetArg(method.Parameters[0], new Int32Value(258));
			Assert.IsTrue(((Int32Value)emulator.GetArg(0)).HasValue(2));
		}

		static int Run(bool clean, bool constant, int input) {
			var module = IL.Module();
			new AssemblyDefUser("Bool" + Guid.NewGuid().ToString("N"), new Version(1, 0)).Modules.Add(module);
			var type = IL.AddType(module);
			type.Attributes = TypeAttributes.Public;
			var method = new MethodDefUser("Run", MethodSig.CreateStatic(module.CorLibTypes.Int32, module.CorLibTypes.Int32),
				MethodAttributes.Public | MethodAttributes.Static) { Body = new CilBody() };
			type.Methods.Add(method);
			method.Body.Variables.Add(new Local(module.CorLibTypes.Boolean));
			IL.SetBody(method, constant ? IL.Ldc(input) : IL.Op(OpCodes.Ldarg_0),
				IL.Op(OpCodes.Stloc_0), IL.Op(OpCodes.Ldloc_0), IL.Op(OpCodes.Ret));
			if (clean) {
				var blocks = new Blocks(method);
				var cleaner = new BlocksCflowDeobfuscator();
				cleaner.Initialize(blocks);
				cleaner.Deobfuscate();
				blocks.GetCode(out var code, out var handlers);
				DotNetUtils.RestoreBody(method, code, handlers);
			}
			using var bytes = new MemoryStream();
			module.Write(bytes);
			var assembly = System.Reflection.Assembly.Load(bytes.ToArray());
			return (int)assembly.GetType("C")!.GetMethod("Run")!.Invoke(null, new object[] { input })!;
		}

		[TestMethod]
		[DataRow(true, 2)]
		[DataRow(true, 256)]
		[DataRow(false, 256)]
		[DataRow(false, -1)]
		[DataRow(true, 1)]
		public void ReloadPreservesStoredByte(bool constant, int input) =>
			Assert.AreEqual(Run(false, constant, input), Run(true, constant, input));
	}
}
