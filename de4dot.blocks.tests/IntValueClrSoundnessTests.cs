using System.Reflection.Emit;
using de4dot.blocks.cflow;

namespace de4dot.blocks.tests {
	/// <summary>
	/// Differential check of <see cref="Int32Value"/> and <see cref="Int64Value"/> against the CLR.
	/// A partially known value stands for every integer that agrees with its known bits, so each bit an
	/// operation reports as known must match what the real opcode computes for all of those integers.
	/// The expected values come from executing the opcode, never from the value classes.
	/// </summary>
	[TestClass]
	public sealed class IntValueClrSoundnessTests {
		const int RandomPairs = 1500;

		/// <summary>An operation with its operand widths; <c>B == 0</c> marks a unary operation.</summary>
		sealed class Operation {
			public string Name = "";
			public int A, B;
			public Func<Value, Value, Value> Emulate = null!;
			public Func<long, long, long> Execute = null!;
		}

		static Func<long, long, long> Compile(OpCode opcode, int a, int b, int result) {
			var method = new DynamicMethod("op", typeof(long), [typeof(long), typeof(long)]);
			var il = method.GetILGenerator();
			il.Emit(OpCodes.Ldarg_0);
			if (a == 32)
				il.Emit(OpCodes.Conv_I4);
			if (b != 0) {
				il.Emit(OpCodes.Ldarg_1);
				if (b == 32)
					il.Emit(OpCodes.Conv_I4);
			}
			il.Emit(opcode);
			if (result == 32)
				il.Emit(OpCodes.Conv_I8);
			il.Emit(OpCodes.Ret);
			return (Func<long, long, long>)method.CreateDelegate(typeof(Func<long, long, long>));
		}

		static Operation Op32(OpCode opcode, Func<Int32Value, Int32Value, Int32Value> emulate) => new() {
			Name = opcode.Name + " i4", A = 32, B = 32,
			Emulate = (a, b) => emulate((Int32Value)a, (Int32Value)b), Execute = Compile(opcode, 32, 32, 32),
		};

		static Operation Op64(OpCode opcode, Func<Int64Value, Int64Value, Value> emulate, int result = 64) => new() {
			Name = opcode.Name + " i8", A = 64, B = 64,
			Emulate = (a, b) => emulate((Int64Value)a, (Int64Value)b), Execute = Compile(opcode, 64, 64, result),
		};

		static Operation Shift64(OpCode opcode, Func<Int64Value, Int32Value, Int64Value> emulate) => new() {
			Name = opcode.Name + " i8", A = 64, B = 32,
			Emulate = (a, b) => emulate((Int64Value)a, (Int32Value)b), Execute = Compile(opcode, 64, 32, 64),
		};

		static Operation Un32(OpCode opcode, Func<Int32Value, Value> emulate, int result = 32) => new() {
			Name = opcode.Name + " i4", A = 32,
			Emulate = (a, _) => emulate((Int32Value)a), Execute = Compile(opcode, 32, 0, result),
		};

		static Operation Un64(OpCode opcode, Func<Int64Value, Value> emulate, int result = 64) => new() {
			Name = opcode.Name + " i8", A = 64,
			Emulate = (a, _) => emulate((Int64Value)a), Execute = Compile(opcode, 64, 0, result),
		};

		static IEnumerable<Operation> Arithmetic() => [
			Op32(OpCodes.Add, Int32Value.Add), Op64(OpCodes.Add, Int64Value.Add),
			Op32(OpCodes.Sub, Int32Value.Sub), Op64(OpCodes.Sub, Int64Value.Sub),
			Op32(OpCodes.Mul, Int32Value.Mul), Op64(OpCodes.Mul, Int64Value.Mul),
			Op32(OpCodes.Div, Int32Value.Div), Op64(OpCodes.Div, Int64Value.Div),
			Op32(OpCodes.Div_Un, Int32Value.Div_Un), Op64(OpCodes.Div_Un, Int64Value.Div_Un),
			Op32(OpCodes.Rem, Int32Value.Rem), Op64(OpCodes.Rem, Int64Value.Rem),
			Op32(OpCodes.Rem_Un, Int32Value.Rem_Un), Op64(OpCodes.Rem_Un, Int64Value.Rem_Un),
			Op32(OpCodes.Add_Ovf, Int32Value.Add_Ovf), Op64(OpCodes.Add_Ovf, Int64Value.Add_Ovf),
			Op32(OpCodes.Add_Ovf_Un, Int32Value.Add_Ovf_Un), Op64(OpCodes.Add_Ovf_Un, Int64Value.Add_Ovf_Un),
			Op32(OpCodes.Sub_Ovf, Int32Value.Sub_Ovf), Op64(OpCodes.Sub_Ovf, Int64Value.Sub_Ovf),
			Op32(OpCodes.Sub_Ovf_Un, Int32Value.Sub_Ovf_Un), Op64(OpCodes.Sub_Ovf_Un, Int64Value.Sub_Ovf_Un),
			Op32(OpCodes.Mul_Ovf, Int32Value.Mul_Ovf), Op64(OpCodes.Mul_Ovf, Int64Value.Mul_Ovf),
			Op32(OpCodes.Mul_Ovf_Un, Int32Value.Mul_Ovf_Un), Op64(OpCodes.Mul_Ovf_Un, Int64Value.Mul_Ovf_Un),
			Un32(OpCodes.Neg, Int32Value.Neg), Un64(OpCodes.Neg, Int64Value.Neg),
		];

		static IEnumerable<Operation> BitwiseAndShifts() => [
			Op32(OpCodes.And, Int32Value.And), Op64(OpCodes.And, Int64Value.And),
			Op32(OpCodes.Or, Int32Value.Or), Op64(OpCodes.Or, Int64Value.Or),
			Op32(OpCodes.Xor, Int32Value.Xor), Op64(OpCodes.Xor, Int64Value.Xor),
			Un32(OpCodes.Not, Int32Value.Not), Un64(OpCodes.Not, Int64Value.Not),
			Op32(OpCodes.Shl, Int32Value.Shl), Shift64(OpCodes.Shl, Int64Value.Shl),
			Op32(OpCodes.Shr, Int32Value.Shr), Shift64(OpCodes.Shr, Int64Value.Shr),
			Op32(OpCodes.Shr_Un, Int32Value.Shr_Un), Shift64(OpCodes.Shr_Un, Int64Value.Shr_Un),
		];

		static IEnumerable<Operation> Comparisons() => [
			Op32(OpCodes.Ceq, Int32Value.Ceq), Op64(OpCodes.Ceq, Int64Value.Ceq, 32),
			Op32(OpCodes.Cgt, Int32Value.Cgt), Op64(OpCodes.Cgt, Int64Value.Cgt, 32),
			Op32(OpCodes.Cgt_Un, Int32Value.Cgt_Un), Op64(OpCodes.Cgt_Un, Int64Value.Cgt_Un, 32),
			Op32(OpCodes.Clt, Int32Value.Clt), Op64(OpCodes.Clt, Int64Value.Clt, 32),
			Op32(OpCodes.Clt_Un, Int32Value.Clt_Un), Op64(OpCodes.Clt_Un, Int64Value.Clt_Un, 32),
		];

		static IEnumerable<Operation> Conversions() => [
			Un32(OpCodes.Conv_I1, Int32Value.Conv_I1), Un64(OpCodes.Conv_I1, Int32Value.Conv_I1, 32),
			Un32(OpCodes.Conv_U1, Int32Value.Conv_U1), Un64(OpCodes.Conv_U1, Int32Value.Conv_U1, 32),
			Un32(OpCodes.Conv_I2, Int32Value.Conv_I2), Un64(OpCodes.Conv_I2, Int32Value.Conv_I2, 32),
			Un32(OpCodes.Conv_U2, Int32Value.Conv_U2), Un64(OpCodes.Conv_U2, Int32Value.Conv_U2, 32),
			Un32(OpCodes.Conv_I4, Int32Value.Conv_I4), Un64(OpCodes.Conv_I4, Int32Value.Conv_I4, 32),
			Un32(OpCodes.Conv_U4, Int32Value.Conv_U4), Un64(OpCodes.Conv_U4, Int32Value.Conv_U4, 32),
			Un32(OpCodes.Conv_I8, Int64Value.Conv_I8, 64), Un64(OpCodes.Conv_I8, Int64Value.Conv_I8),
			Un32(OpCodes.Conv_U8, Int64Value.Conv_U8, 64), Un64(OpCodes.Conv_U8, Int64Value.Conv_U8),
			Un32(OpCodes.Conv_Ovf_I1, Int32Value.Conv_Ovf_I1), Un64(OpCodes.Conv_Ovf_I1, Int64Value.Conv_Ovf_I1, 32),
			Un32(OpCodes.Conv_Ovf_I1_Un, Int32Value.Conv_Ovf_I1_Un), Un64(OpCodes.Conv_Ovf_I1_Un, Int64Value.Conv_Ovf_I1_Un, 32),
			Un32(OpCodes.Conv_Ovf_U1, Int32Value.Conv_Ovf_U1), Un64(OpCodes.Conv_Ovf_U1, Int64Value.Conv_Ovf_U1, 32),
			Un32(OpCodes.Conv_Ovf_U1_Un, Int32Value.Conv_Ovf_U1_Un), Un64(OpCodes.Conv_Ovf_U1_Un, Int64Value.Conv_Ovf_U1_Un, 32),
			Un32(OpCodes.Conv_Ovf_I2, Int32Value.Conv_Ovf_I2), Un64(OpCodes.Conv_Ovf_I2, Int64Value.Conv_Ovf_I2, 32),
			Un32(OpCodes.Conv_Ovf_I2_Un, Int32Value.Conv_Ovf_I2_Un), Un64(OpCodes.Conv_Ovf_I2_Un, Int64Value.Conv_Ovf_I2_Un, 32),
			Un32(OpCodes.Conv_Ovf_U2, Int32Value.Conv_Ovf_U2), Un64(OpCodes.Conv_Ovf_U2, Int64Value.Conv_Ovf_U2, 32),
			Un32(OpCodes.Conv_Ovf_U2_Un, Int32Value.Conv_Ovf_U2_Un), Un64(OpCodes.Conv_Ovf_U2_Un, Int64Value.Conv_Ovf_U2_Un, 32),
			Un32(OpCodes.Conv_Ovf_I4, Int32Value.Conv_Ovf_I4), Un64(OpCodes.Conv_Ovf_I4, Int64Value.Conv_Ovf_I4, 32),
			Un32(OpCodes.Conv_Ovf_I4_Un, Int32Value.Conv_Ovf_I4_Un), Un64(OpCodes.Conv_Ovf_I4_Un, Int64Value.Conv_Ovf_I4_Un, 32),
			Un32(OpCodes.Conv_Ovf_U4, Int32Value.Conv_Ovf_U4), Un64(OpCodes.Conv_Ovf_U4, Int64Value.Conv_Ovf_U4, 32),
			Un32(OpCodes.Conv_Ovf_U4_Un, Int32Value.Conv_Ovf_U4_Un), Un64(OpCodes.Conv_Ovf_U4_Un, Int64Value.Conv_Ovf_U4_Un, 32),
			Un32(OpCodes.Conv_Ovf_I8, Int32Value.Conv_Ovf_I8, 64), Un64(OpCodes.Conv_Ovf_I8, Int64Value.Conv_Ovf_I8),
			Un32(OpCodes.Conv_Ovf_I8_Un, Int32Value.Conv_Ovf_I8_Un, 64), Un64(OpCodes.Conv_Ovf_I8_Un, Int64Value.Conv_Ovf_I8_Un),
			Un32(OpCodes.Conv_Ovf_U8, Int32Value.Conv_Ovf_U8, 64), Un64(OpCodes.Conv_Ovf_U8, Int64Value.Conv_Ovf_U8),
			Un32(OpCodes.Conv_Ovf_U8_Un, Int32Value.Conv_Ovf_U8_Un, 64), Un64(OpCodes.Conv_Ovf_U8_Un, Int64Value.Conv_Ovf_U8_Un),
		];

		[TestMethod]
		public void ArithmeticKnownBitsMatchTheClr() => CheckAll(Arithmetic());

		[TestMethod]
		public void BitwiseAndShiftKnownBitsMatchTheClr() => CheckAll(BitwiseAndShifts());

		[TestMethod]
		public void ComparisonKnownBitsMatchTheClr() => CheckAll(Comparisons());

		[TestMethod]
		public void IntegerConversionKnownBitsMatchTheClr() => CheckAll(Conversions());

		static readonly long[] edgeValues = [
			0, 1, 2, 3, 7, 8, 31, 32, 63, 64, -1, -2, -8,
			sbyte.MaxValue, sbyte.MinValue, byte.MaxValue, 256, short.MaxValue, short.MinValue, ushort.MaxValue, 65536,
			int.MaxValue, int.MinValue, uint.MaxValue, 1L << 31, 1L << 32, long.MaxValue, long.MinValue,
		];

		// Bits set here are known.
		static readonly ulong[] edgeMasks = [
			ulong.MaxValue, 0, 1, ~1UL, 0x7F, 0x80, 0xFF, ~0x7FUL, ~0xFFUL, 0x7FFF, ~0x7FFFUL, ~0xFFFFUL,
			0x7FFF_FFFF, 0x8000_0000, ~0x8000_0000UL, uint.MaxValue, ~(ulong)uint.MaxValue,
			long.MaxValue, 1UL << 63, 0x5555_5555_5555_5555,
		];

		static long NextLong(Random random) {
			var bytes = new byte[8];
			random.NextBytes(bytes);
			return BitConverter.ToInt64(bytes, 0);
		}

		static long NextValue(Random random) =>
			random.Next(3) == 0 ? NextLong(random) : edgeValues[random.Next(edgeValues.Length)];

		static ulong NextMask(Random random) => random.Next(4) switch {
			0 => (ulong)NextLong(random),
			1 => ~(1UL << random.Next(64) | 1UL << random.Next(32)),
			_ => edgeMasks[random.Next(edgeMasks.Length)],
		};

		static Value Create(int width, long value, ulong mask) => width == 32
			? new Int32Value((int)value, (uint)mask)
			: new Int64Value(value, mask);

		/// <summary>Integers the partial value may stand for: both extremes, single-bit choices, random fills.</summary>
		static long[] Concretize(Random random, long value, ulong mask) {
			long known = value & (long)mask, unknown = (long)~mask;
			if (unknown == 0)
				return [value];
			return [
				known, known | unknown, value,
				known | (unknown & 1), known | (unknown & int.MinValue), known | (unknown & long.MinValue),
				known | (unknown & NextLong(random)), known | (unknown & NextLong(random)),
			];
		}

		static void CheckAll(IEnumerable<Operation> operations) {
			var failures = new List<string>();
			foreach (var operation in operations) {
				var random = new Random(0x5EED);
				string? failure = null;
				foreach (long value in edgeValues)
					foreach (ulong mask in edgeMasks) {
						failure ??= Check(operation, random, value, mask, NextValue(random), NextMask(random), false);
						// Every edge operand is also paired with fully known edges: identities and shift counts.
						if (operation.B != 0)
							foreach (long known in edgeValues) {
								failure ??= Check(operation, random, value, mask, known, ulong.MaxValue, false);
								failure ??= Check(operation, random, known, ulong.MaxValue, value, mask, false);
							}
						if (operation.A == operation.B)
							failure ??= Check(operation, random, value, mask, value, mask, true);
					}
				for (int i = 0; i < RandomPairs; i++)
					failure ??= Check(operation, random, NextValue(random), NextMask(random), NextValue(random), NextMask(random), false);
				if (failure != null)
					failures.Add(failure);
			}
			Assert.AreEqual(0, failures.Count, string.Join(Environment.NewLine, failures));
		}

		/// <param name="same">Pass one instance twice, as <c>dup</c> does, so both operands are equal.</param>
		static string? Check(Operation operation, Random random, long av, ulong am, long bv, ulong bm, bool same) {
			var a = Create(operation.A, av, am);
			var b = operation.B == 0 || same ? a : Create(operation.B, bv, bm);
			var result = operation.Emulate(a, b);
			var (known, mask) = result is Int32Value int32
				? (int32.Value, (ulong)(long)(int)int32.ValidMask)
				: (((Int64Value)result).Value, ((Int64Value)result).ValidMask);
			bool fullyKnown = mask == ulong.MaxValue;

			foreach (long x in Concretize(random, av, am))
				foreach (long y in same || operation.B == 0 ? [x] : Concretize(random, bv, bm)) {
					long actual;
					try {
						actual = operation.Execute(x, y);
					}
					catch (ArithmeticException) {
						// A throwing instruction has no value, so it must not fold to a constant.
						if (fullyKnown)
							return $"{operation.Name}: {a} , {b} (same: {same}) folds to {result} but throws for 0x{x:X}, 0x{y:X}";
						continue;
					}
					if (((actual ^ known) & (long)mask) != 0)
						return $"{operation.Name}: {a} , {b} (same: {same}) gives {result} but the CLR gives 0x{actual:X} for 0x{x:X}, 0x{y:X}";
				}
			return null;
		}
	}
}
