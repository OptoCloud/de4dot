using de4dot.blocks.cflow;
using dnlib.DotNet.Emit;

namespace de4dot.blocks.tests {
	[TestClass]
	public sealed class ClosedBranchTests {
		static Instruction Spin() {
			var spin = OpCodes.Br.ToInstruction((Instruction)null!);
			spin.Operand = spin;
			return spin;
		}

		[TestMethod]
		public void ReturningSiblingDoesNotHideClosedBranch() {
			var method = IL.StaticMethod(IL.Module(), int32Params: 1);
			var ret = IL.Op(OpCodes.Ret);
			IL.SetBody(method, IL.Ldarg(method, 0), OpCodes.Brtrue.ToInstruction(ret), Spin(), ret);
			var blocks = new Blocks(method);
			Assert.AreEqual(StateMachineTracerResult.ExitReachable, StateMachineTracer.Trace(blocks, method).Verdict);
			Assert.IsTrue(StateMachineTracer.HasClosedBranch(blocks));
		}

		[TestMethod]
		public void SwitchWithOneTrappedArmAndSharedTargets() {
			var method = IL.StaticMethod(IL.Module(), int32Params: 1);
			var first = IL.Op(OpCodes.Nop);
			var second = IL.Op(OpCodes.Nop);
			IL.SetBody(method, IL.Ldarg(method, 0), OpCodes.Switch.ToInstruction(new[] { first, second, first }),
				IL.Op(OpCodes.Ret), first, OpCodes.Br.ToInstruction(second), second, OpCodes.Br.ToInstruction(first));
			Assert.IsTrue(StateMachineTracer.HasClosedBranch(new Blocks(method)));
		}

		[TestMethod]
		public void LoopWithExitAndUnreachableSpinAreNotClosedBranches() {
			var method = IL.StaticMethod(IL.Module(), int32Params: 1);
			var start = IL.Ldarg(method, 0);
			IL.SetBody(method, start, OpCodes.Brtrue.ToInstruction(start), IL.Op(OpCodes.Ret), Spin());
			Assert.IsFalse(StateMachineTracer.HasClosedBranch(new Blocks(method)));
		}

		[TestMethod]
		public void WholeMethodSpinRemainsASeparateVerdict() {
			var method = IL.StaticMethod(IL.Module());
			IL.SetBody(method, Spin(), IL.Op(OpCodes.Ret));
			var blocks = new Blocks(method);
			Assert.IsFalse(StateMachineTracer.HasClosedBranch(blocks));
			Assert.AreEqual(StateMachineTracerResult.Loops, StateMachineTracer.Trace(blocks, method).Verdict);
		}
	}
}
