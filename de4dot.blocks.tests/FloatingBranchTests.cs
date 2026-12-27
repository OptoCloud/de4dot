using System.Reflection.Emit;
using de4dot.blocks.cflow;

namespace de4dot.blocks.tests {
	[TestClass]
	public sealed class FloatingBranchTests {
		[TestMethod]
		public void UnorderedComparisonsMatchRuntimeBranches() {
			Check(OpCodes.Bgt_Un, Real8Value.CompareGt_Un);
			Check(OpCodes.Bge_Un, Real8Value.CompareGe_Un);
			Check(OpCodes.Blt_Un, Real8Value.CompareLt_Un);
			Check(OpCodes.Ble_Un, Real8Value.CompareLe_Un);
		}

		static void Check(OpCode branch, Func<Real8Value, Real8Value, Bool3> compare) {
			var method = new DynamicMethod("Compare", typeof(bool), new[] { typeof(double), typeof(double) });
			var il = method.GetILGenerator();
			var taken = il.DefineLabel();
			il.Emit(OpCodes.Ldarg_0);
			il.Emit(OpCodes.Ldarg_1);
			il.Emit(branch, taken);
			il.Emit(OpCodes.Ldc_I4_0);
			il.Emit(OpCodes.Ret);
			il.MarkLabel(taken);
			il.Emit(OpCodes.Ldc_I4_1);
			il.Emit(OpCodes.Ret);
			var run = (Func<double, double, bool>)method.CreateDelegate(typeof(Func<double, double, bool>));
			double[] values = { double.NaN, double.NegativeInfinity, -1, -0.0, 0.0, double.Epsilon, 1, double.PositiveInfinity };
			foreach (double a in values) {
				Assert.AreEqual(Bool3.Unknown, compare(new Real8Value(a), Real8Value.CreateUnknown()));
				Assert.AreEqual(Bool3.Unknown, compare(Real8Value.CreateUnknown(), new Real8Value(a)));
				foreach (double b in values)
					Assert.AreEqual(run(a, b) ? Bool3.True : Bool3.False,
						compare(new Real8Value(a), new Real8Value(b)), $"{branch}({a}, {b})");
			}
		}
	}
}
