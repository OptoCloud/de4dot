using de4dot.blocks.cflow;
using dnlib.DotNet;
using dnlib.DotNet.Emit;

namespace de4dot.blocks.tests {
	[TestClass]
	public sealed class FloatingPrecisionTests {
		static double Execute(ModuleDef module) {
			using var bytes = new MemoryStream();
			module.Write(bytes);
			var assembly = System.Reflection.Assembly.Load(bytes.ToArray());
			return (double)assembly.GetType("C")!.GetMethod("Run")!.Invoke(null, null)!;
		}

		static void Check(params Instruction[] instructions) {
			using var module = IL.Module();
			new AssemblyDefUser("Precision" + Guid.NewGuid().ToString("N"), new Version(1, 0)).Modules.Add(module);
			var type = IL.AddType(module);
			type.Attributes = TypeAttributes.Public;
			var method = new MethodDefUser("Run", MethodSig.CreateStatic(module.CorLibTypes.Double),
				MethodAttributes.Public | MethodAttributes.Static) { Body = new CilBody() };
			type.Methods.Add(method);
			IL.SetBody(method, instructions.Concat(new[] { IL.Op(OpCodes.Conv_R8), IL.Op(OpCodes.Ret) }).ToArray());
			double expected = Execute(module);
			var blocks = new Blocks(method);
			var cleaner = new BlocksCflowDeobfuscator();
			cleaner.Initialize(blocks);
			cleaner.Deobfuscate();
			blocks.GetCode(out var code, out var handlers);
			DotNetUtils.RestoreBody(method, code, handlers);
			Assert.AreEqual(BitConverter.DoubleToInt64Bits(expected), BitConverter.DoubleToInt64Bits(Execute(module)));
		}

		[TestMethod]
		public void Int32ConversionRoundsAtSingleBoundary() =>
			Check(Instruction.CreateLdcI4(16777217), IL.Op(OpCodes.Conv_R4));

		[TestMethod]
		public void UnsignedLongConversionKeepsDoublePrecision() =>
			Check(OpCodes.Ldc_I8.ToInstruction(16777217L), IL.Op(OpCodes.Conv_R_Un));

		[TestMethod]
		public void SingleArithmeticRequiresAgreementAcrossRuntimePrecisions() {
			var one = new Real8Value(1).ToSingle();
			var boundary = new Real8Value(16777216).ToSingle();
			Assert.IsFalse(Real8Value.Add(boundary, one).IsValid);
			Assert.IsFalse(Real8Value.Sub(boundary, new Real8Value(-1).ToSingle()).IsValid);
			Assert.IsFalse(Real8Value.Mul(new Real8Value(float.MaxValue).ToSingle(), boundary).IsValid);
			Assert.IsFalse(Real8Value.Div(one, new Real8Value(3).ToSingle()).IsValid);
			Assert.AreEqual(2d, Real8Value.Add(one, one).Value);
			Assert.AreEqual(16777217d, Real8Value.Add(new Real8Value(16777216), one).Value);
		}

		[TestMethod]
		public void SingleAdditionRoundsBeforeWidening() =>
			Check(OpCodes.Ldc_R4.ToInstruction(16777216f), OpCodes.Ldc_R4.ToInstruction(1f), IL.Op(OpCodes.Add));

		[TestMethod]
		public void WideningBeforeAdditionPreservesLowBit() =>
			Check(OpCodes.Ldc_R4.ToInstruction(16777216f), IL.Op(OpCodes.Conv_R8),
				OpCodes.Ldc_R8.ToInstruction(1d), IL.Op(OpCodes.Add));

		[TestMethod]
		public void SingleOverflowIsVisibleToNextOperation() =>
			Check(OpCodes.Ldc_R4.ToInstruction(1e30f), OpCodes.Ldc_R4.ToInstruction(1e30f), IL.Op(OpCodes.Mul),
				OpCodes.Ldc_R4.ToInstruction(1e30f), IL.Op(OpCodes.Div));

		[TestMethod]
		public void DoubleNaNPayloadSurvivesFolding() =>
			Check(OpCodes.Ldc_R8.ToInstruction(BitConverter.Int64BitsToDouble(0x7ff8000000000001L)), IL.Op(OpCodes.Neg));

		[TestMethod]
		public void LargeUnsignedConversionRespectsTargetRounding() =>
			Check(OpCodes.Ldc_I8.ToInstruction(0x1000001000000001L), IL.Op(OpCodes.Conv_R_Un), IL.Op(OpCodes.Conv_R4));

		[TestMethod]
		public void UnspecifiedIntegerConversionsRemainUnknown() {
			Assert.IsFalse(Int32Value.Conv_I1(new Real8Value(128)).AllBitsValid());
			Assert.IsFalse(Int32Value.Conv_U1(new Real8Value(-1)).AllBitsValid());
			Assert.IsFalse(Int32Value.Conv_I2(new Real8Value(-32769)).AllBitsValid());
			Assert.IsFalse(Int32Value.Conv_U2(new Real8Value(65536)).AllBitsValid());
			Assert.IsFalse(Int32Value.Conv_I4(new Real8Value(1e10)).AllBitsValid());
			Assert.IsFalse(Int32Value.Conv_U4(new Real8Value(double.NaN)).AllBitsValid());
			Assert.IsFalse(Int64Value.Conv_I8(new Real8Value(9223372036854775808d)).AllBitsValid());
			Assert.IsFalse(Int64Value.Conv_U8(new Real8Value(double.PositiveInfinity)).AllBitsValid());
			Assert.IsTrue(Int64Value.Conv_I8(new Real8Value(long.MinValue)).AllBitsValid());
			Assert.IsTrue(Int32Value.Conv_I1(new Real8Value(-128.9)).AllBitsValid());
			Assert.IsTrue(Int32Value.Conv_U1(new Real8Value(-0.9)).AllBitsValid());
		}

		[TestMethod]
		public void NegationPreservesSignedZero() =>
			Check(OpCodes.Ldc_R4.ToInstruction(0f), IL.Op(OpCodes.Neg));
	}
}
