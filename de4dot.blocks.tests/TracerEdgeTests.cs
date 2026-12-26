using dnlib.DotNet;
using dnlib.DotNet.Emit;
using de4dot.blocks;
using de4dot.blocks.cflow;

namespace de4dot.blocks.tests {
	/// <summary>
	///     Ordinary CIL where <see cref="StateMachineTracer"/> must not report
	///     <see cref="StateMachineTracerResult.Loops"/>: the returning arm is the one executed.
	/// </summary>
	[TestClass]
	public sealed class TracerEdgeTests {
		static StateMachineTracerResult Trace(MethodDef method) =>
			StateMachineTracer.Trace(new Blocks(method), method).Verdict;

		[TestMethod]
		public void ACounterLoopCannotStarveAShortExit() {
			var method = IL.StaticMethod(IL.Module(), int32Params: 1, int32Locals: 1);
			var counter = method.Body.Variables[0];
			var next = IL.Ldloc(counter);
			var ret = OpCodes.Ret.ToInstruction();
			IL.SetBody(method,
				IL.Ldc(0), IL.Stloc(counter),
				IL.Ldarg(method, 0), OpCodes.Brtrue.ToInstruction(ret),
				next, IL.Ldc(1), OpCodes.Add.ToInstruction(), IL.Stloc(counter),
				OpCodes.Br.ToInstruction(next),
				ret);
			Assert.AreEqual(StateMachineTracerResult.ExitReachable, Trace(method));
		}

		[TestMethod]
		public void AStateWrittenByAFinallyOnLeaveSelectsTheReturningArm() {
			var module = IL.Module();
			var method = IL.StaticMethod(module, int32Locals: 1);
			var x = method.Body.Variables[0];

			var spin = OpCodes.Br.ToInstruction((Instruction)null!);
			spin.Operand = spin;
			var ret = OpCodes.Ret.ToInstruction();
			var after = IL.Ldloc(x);
			var tryStart = OpCodes.Nop.ToInstruction();
			var handlerStart = IL.Ldc(1);

			IL.SetBody(method,
				IL.Ldc(0), IL.Stloc(x),
				tryStart, OpCodes.Leave.ToInstruction(after),
				handlerStart, IL.Stloc(x), OpCodes.Endfinally.ToInstruction(),
				after, OpCodes.Switch.ToInstruction(new[] { spin, ret }),
				spin,
				ret);
			method.Body.ExceptionHandlers.Add(new ExceptionHandler(ExceptionHandlerType.Finally) {
				TryStart = tryStart, TryEnd = handlerStart,
				HandlerStart = handlerStart, HandlerEnd = after,
			});

			Assert.AreEqual(StateMachineTracerResult.ExitReachable, Trace(method));
		}

		[TestMethod]
		public void TheUnknownHighHalfOfAnInt64CanSelectTheReturningArm() {
			var module = IL.Module();
			var method = new MethodDefUser("M",
				MethodSig.CreateStatic(module.CorLibTypes.Void, module.CorLibTypes.Int64),
				MethodAttributes.Public | MethodAttributes.Static);
			method.Body = new CilBody();
			IL.AddType(module).Methods.Add(method);
			method.Parameters.UpdateParameterTypes();

			var spin = OpCodes.Br.ToInstruction((Instruction)null!);
			spin.Operand = spin;
			var ret = OpCodes.Ret.ToInstruction();
			var convert = OpCodes.Conv_U8.ToInstruction();

			IL.SetBody(method,
				IL.Ldarg(method, 0), OpCodes.Br.ToInstruction(convert),
				convert,
				OpCodes.Ldc_I4_S.ToInstruction((sbyte)32),
				OpCodes.Shr_Un.ToInstruction(),
				OpCodes.Conv_I4.ToInstruction(),
				OpCodes.Switch.ToInstruction(new[] { spin, ret }),
				spin,
				ret);

			Assert.AreEqual(StateMachineTracerResult.ExitReachable, Trace(method));
		}
	}
}
