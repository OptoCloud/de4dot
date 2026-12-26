using de4dot.blocks.cflow;
using dnlib.DotNet;
using dnlib.DotNet.Emit;

namespace de4dot.blocks.tests {
	/// <summary>
	///     <c>char</c> parameters and locals are 16-bit unsigned on the evaluation stack, so the
	///     emulator has to treat them exactly as it treats <c>uint16</c>.
	/// </summary>
	[TestClass]
	public sealed class InstructionEmulatorCharTests {
		static MethodDef CharMethod() {
			var module = IL.Module();
			var charType = module.CorLibTypes.Char;
			var method = new MethodDefUser("M",
				MethodSig.CreateStatic(module.CorLibTypes.Void, charType),
				MethodAttributes.Public | MethodAttributes.Static);
			method.Body = new CilBody { InitLocals = true };
			method.Body.Variables.Add(new Local(charType));
			IL.AddType(module).Methods.Add(method);
			method.Parameters.UpdateParameterTypes();
			return method;
		}

		static InstructionEmulator Emulator(MethodDef method, bool fromFirstInstruction = false) {
			var emulator = new InstructionEmulator();
			emulator.Initialize(method, fromFirstInstruction);
			return emulator;
		}

		static void AssertUnknownChar(Value value) {
			var int32 = value as Int32Value;
			Assert.IsNotNull(int32, $"expected an Int32Value, got {value}");
			Assert.AreEqual(0xFFFF0000U, int32.ValidMask);
			Assert.AreEqual(0, int32.Value);
		}

		static void AssertKnown(int expected, Value value) {
			var int32 = value as Int32Value;
			Assert.IsNotNull(int32, $"expected an Int32Value, got {value}");
			Assert.IsTrue(int32.AllBitsValid(), $"expected the known constant {expected}, got {value}");
			Assert.AreEqual(expected, int32.Value);
		}

		[TestMethod]
		public void UnknownParameterAndLocalHaveZeroUpperBits() {
			var method = CharMethod();
			var emulator = Emulator(method);

			AssertUnknownChar(emulator.GetArg(method.Parameters[0]));
			AssertUnknownChar(emulator.GetLocal(method.Body.Variables[0]));
		}

		[TestMethod]
		public void ZeroInitializedLocalIsKnownZero() {
			var method = CharMethod();
			var emulator = Emulator(method, true);

			AssertKnown(0, emulator.GetLocal(method.Body.Variables[0]));
		}

		[TestMethod]
		[DataRow(65, 65)]
		[DataRow(0xFFFF, 0xFFFF)]
		[DataRow(0x8000, 0x8000)]
		[DataRow(0x10000, 0)]
		[DataRow(0x12345, 0x2345)]
		[DataRow(-1, 0xFFFF)]
		public void StoresTruncateToSixteenUnsignedBits(int stored, int expected) {
			var method = CharMethod();
			var local = method.Body.Variables[0];
			var parameter = method.Parameters[0];
			var emulator = Emulator(method);

			emulator.Emulate(Instruction.CreateLdcI4(stored));
			emulator.Emulate(OpCodes.Stloc.ToInstruction(local));
			emulator.Emulate(Instruction.CreateLdcI4(stored));
			emulator.Emulate(OpCodes.Starg.ToInstruction(parameter));

			AssertKnown(expected, emulator.GetLocal(local));
			AssertKnown(expected, emulator.GetArg(parameter));
		}

		[TestMethod]
		public void StoringAnUntrackedValueKeepsZeroUpperBits() {
			var method = CharMethod();
			var local = method.Body.Variables[0];
			var parameter = method.Parameters[0];
			var emulator = Emulator(method);

			emulator.SetLocal(local, new UnknownValue());
			emulator.SetArg(parameter, new UnknownValue());

			AssertUnknownChar(emulator.GetLocal(local));
			AssertUnknownChar(emulator.GetArg(parameter));
		}

		[TestMethod]
		public void MakingUnknownDiscardsTheKnownValue() {
			var method = CharMethod();
			var local = method.Body.Variables[0];
			var parameter = method.Parameters[0];
			var emulator = Emulator(method);
			emulator.SetLocal(local, new Int32Value(65));
			emulator.SetArg(parameter, new Int32Value(65));

			emulator.MakeLocalUnknown(local);
			emulator.MakeArgUnknown(parameter);

			AssertUnknownChar(emulator.GetLocal(local));
			AssertUnknownChar(emulator.GetArg(parameter));
		}
	}
}
