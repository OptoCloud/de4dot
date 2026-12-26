using de4dot.blocks.cflow;

namespace de4dot.blocks.tests {
	/// <summary>
	/// Partial bit knowledge of <see cref="Int64Value.Rem_Un"/>. For a known power-of-two divisor the
	/// remainder is <c>a &amp; (b - 1)</c>, so the bits above the divisor's bit are known zero and the
	/// bits below it are exactly as known as the dividend's.
	/// </summary>
	[TestClass]
	public sealed class Int64ValueRemUnTests {
		const ulong Pattern = 0xA5C3_96F0_1234_DB6DUL;

		static Int64Value Partial(ulong value, ulong validMask) => new Int64Value((long)value, validMask);
		static Int64Value Known(ulong value) => new Int64Value((long)value);

		[TestMethod]
		[DataRow(1UL)]
		[DataRow(2UL)]
		[DataRow(8UL)]
		[DataRow(0x8000_0000UL)]
		[DataRow(0x1_0000_0000UL)]
		[DataRow(0x4000_0000_0000_0000UL)]
		[DataRow(0x8000_0000_0000_0000UL)]
		public void PowerOfTwoDivisorKeepsLowBitKnowledge(ulong divisor) {
			ulong low = divisor - 1;
			ulong[] dividendMasks = { 0UL, 0x0000_0000_FFFF_FFFFUL, 0xFFFF_FFFF_0000_0000UL, 0x5555_5555_5555_5555UL, ulong.MaxValue };
			foreach (ulong validMask in dividendMasks) {
				var result = Int64Value.Rem_Un(Partial(Pattern, validMask), Known(divisor));

				ulong expectedMask = validMask | ~low;
				Assert.AreEqual(expectedMask, result.ValidMask, $"mask for dividend mask 0x{validMask:X16}");
				Assert.AreEqual(Pattern % divisor & expectedMask, (ulong)result.Value & expectedMask,
					$"known bits for dividend mask 0x{validMask:X16}");
			}
		}

		[TestMethod]
		public void KnownZeroDividendBitsStayKnown() {
			// Bit 0 is known zero, bit 1 known one, bit 2 unknown.
			var result = Int64Value.Rem_Un(Partial(0b010, 0b011), Known(8));

			Assert.AreEqual(~0b100UL, result.ValidMask);
			Assert.AreEqual(0b010UL, (ulong)result.Value & result.ValidMask);
		}

		[TestMethod]
		[DataRow(3UL)]
		[DataRow(6UL)]
		[DataRow(0x8000_0000_0000_0001UL)]
		[DataRow(0xC000_0000_0000_0000UL)]
		[DataRow(ulong.MaxValue)]
		public void NonPowerOfTwoDivisorIsUnknown(ulong divisor) {
			var result = Int64Value.Rem_Un(Partial(Pattern, 0xFFFFUL), Known(divisor));

			Assert.AreEqual(0UL, result.ValidMask);
		}

		[TestMethod]
		public void ZeroDivisorIsUnknown() {
			Assert.AreEqual(0UL, Int64Value.Rem_Un(Partial(Pattern, 0xFFFFUL), Known(0)).ValidMask);
			Assert.AreEqual(0UL, Int64Value.Rem_Un(Known(Pattern), Known(0)).ValidMask);
		}

		[TestMethod]
		public void PartiallyKnownDivisorIsUnknown() {
			// The known bits look like 8, but an unknown bit means the divisor need not be 8.
			var result = Int64Value.Rem_Un(Partial(Pattern, 0xFFFFUL), Partial(8, ~(1UL << 40)));

			Assert.AreEqual(0UL, result.ValidMask);
		}

		[TestMethod]
		public void KnownOperandsUseUnsignedRemainder() {
			var result = Int64Value.Rem_Un(Known(ulong.MaxValue), Known(0x8000_0000_0000_0000UL));

			Assert.IsTrue(result.AllBitsValid());
			Assert.AreEqual(long.MaxValue, result.Value);
		}
	}
}
