using dnlib.DotNet;
using dnlib.DotNet.Emit;
using de4dot.blocks;
using de4dot.blocks.cflow;

namespace de4dot.blocks.tests {
	/// <summary>
	///     Ordinary CIL where <see cref="StateMachineTracer"/> has enough information to prove
	///     <see cref="StateMachineTracerResult.Loops"/> and must not throw it away, paired with the
	///     neighbouring shapes where the same information is absent and it must not claim the proof.
	/// </summary>
	[TestClass]
	public sealed class TracerPrecisionTests {
		static StateMachineTracerResult Trace(MethodDef method) =>
			StateMachineTracer.Trace(new Blocks(method), method).Verdict;

		static Instruction Spin() {
			var spin = OpCodes.Br.ToInstruction((Instruction)null!);
			spin.Operand = spin;
			return spin;
		}

		static MethodDefUser Method(ModuleDef module, TypeSig parameter, params TypeSig[] locals) {
			var method = new MethodDefUser("M",
				MethodSig.CreateStatic(module.CorLibTypes.Void, parameter),
				MethodAttributes.Public | MethodAttributes.Static);
			method.Body = new CilBody { InitLocals = true };
			foreach (var local in locals)
				method.Body.Variables.Add(new Local(local));
			IL.AddType(module).Methods.Add(method);
			method.Parameters.UpdateParameterTypes();
			return method;
		}

		/// <summary>
		///     <c>state = 0; try { leave } finally { BODY } switch (state) { spin, ret }</c>.
		///     Local 0 is the state; <paramref name="finallyBody"/> gets the method to build from.
		/// </summary>
		static MethodDef LeaveAcrossFinally(int locals, Func<MethodDef, Instruction[]> finallyBody) {
			var module = IL.Module();
			var method = IL.StaticMethod(module, int32Locals: locals);
			var state = method.Body.Variables[0];

			var spin = Spin();
			var ret = OpCodes.Ret.ToInstruction();
			var after = IL.Ldloc(state);
			var tryStart = OpCodes.Nop.ToInstruction();
			var handler = new List<Instruction>(finallyBody(method));
			handler.Add(OpCodes.Endfinally.ToInstruction());

			var body = new List<Instruction> { IL.Ldc(0), IL.Stloc(state) };
			body.Add(tryStart);
			body.Add(OpCodes.Leave.ToInstruction(after));
			body.AddRange(handler);
			body.Add(after);
			body.Add(OpCodes.Switch.ToInstruction(new[] { spin, ret }));
			body.Add(spin);
			body.Add(ret);
			IL.SetBody(method, body.ToArray());
			method.Body.ExceptionHandlers.Add(new ExceptionHandler(ExceptionHandlerType.Finally) {
				TryStart = tryStart, TryEnd = handler[0],
				HandlerStart = handler[0], HandlerEnd = after,
			});
			return method;
		}

		static IMethod Callee(MethodDef caller, TypeSig? parameter = null) {
			var module = caller.Module;
			var sig = parameter is null
				? MethodSig.CreateStatic(module.CorLibTypes.Void)
				: MethodSig.CreateStatic(module.CorLibTypes.Void, parameter);
			var callee = new MethodDefUser("Callee", sig, MethodAttributes.Public | MethodAttributes.Static);
			callee.Body = new CilBody();
			callee.Body.Instructions.Add(OpCodes.Ret.ToInstruction());
			caller.DeclaringType.Methods.Add(callee);
			return callee;
		}

		// ---- leave across a finally -------------------------------------------------------

		[TestMethod]
		public void AnEmptyFinallyKeepsTheState() {
			var method = LeaveAcrossFinally(1, m => new Instruction[0]);
			Assert.AreEqual(StateMachineTracerResult.Loops, Trace(method));
		}

		[TestMethod]
		public void AFinallyWritingAnUnrelatedLocalKeepsTheState() {
			var method = LeaveAcrossFinally(2, m => new[] { IL.Ldc(1), IL.Stloc(m.Body.Variables[1]) });
			Assert.AreEqual(StateMachineTracerResult.Loops, Trace(method));
		}

		[TestMethod]
		public void AFinallyWritingTheStateThroughAStlocMacroLosesIt() {
			// stloc.0 carries no operand; the local has to be resolved from the opcode.
			var method = LeaveAcrossFinally(2, m => new[] { IL.Ldc(1), OpCodes.Stloc_0.ToInstruction() });
			Assert.AreEqual(StateMachineTracerResult.ExitReachable, Trace(method));
		}

		[TestMethod]
		public void AFinallyWritingAnUnrelatedLocalThroughAStlocMacroKeepsTheState() {
			var method = LeaveAcrossFinally(2, m => new[] { IL.Ldc(1), OpCodes.Stloc_1.ToInstruction() });
			Assert.AreEqual(StateMachineTracerResult.Loops, Trace(method));
		}

		[TestMethod]
		public void AFinallyCallingOutKeepsAStateWhoseAddressIsNeverTaken() {
			var method = LeaveAcrossFinally(1, m => new[] { OpCodes.Call.ToInstruction(Callee(m)) });
			Assert.AreEqual(StateMachineTracerResult.Loops, Trace(method));
		}

		[TestMethod]
		public void AFinallyStoringThroughTheStatesAddressLosesIt() {
			var method = LeaveAcrossFinally(1, m => new[] {
				OpCodes.Ldloca.ToInstruction(m.Body.Variables[0]), IL.Ldc(1), OpCodes.Stind_I4.ToInstruction(),
			});
			Assert.AreEqual(StateMachineTracerResult.ExitReachable, Trace(method));
		}

		[TestMethod]
		public void AFinallyPassingTheStatesAddressToACallLosesIt() {
			var method = LeaveAcrossFinally(1, m => new[] {
				OpCodes.Ldloca.ToInstruction(m.Body.Variables[0]),
				OpCodes.Call.ToInstruction(Callee(m, new ByRefSig(m.Module.CorLibTypes.Int32))),
			});
			Assert.AreEqual(StateMachineTracerResult.ExitReachable, Trace(method));
		}

		[TestMethod]
		public void AFinallyStoringThroughAPointerTakenBeforeTheTryLosesTheState() {
			// The address escapes into a pointer local before the region; the handler itself
			// never mentions the state local at all.
			var module = IL.Module();
			var method = Method(module, module.CorLibTypes.Int32,
				module.CorLibTypes.Int32, new ByRefSig(module.CorLibTypes.Int32));
			var state = method.Body.Variables[0];
			var pointer = method.Body.Variables[1];

			var spin = Spin();
			var ret = OpCodes.Ret.ToInstruction();
			var after = IL.Ldloc(state);
			var tryStart = OpCodes.Nop.ToInstruction();
			var handlerStart = IL.Ldloc(pointer);
			IL.SetBody(method,
				IL.Ldc(0), IL.Stloc(state),
				OpCodes.Ldloca.ToInstruction(state), IL.Stloc(pointer),
				tryStart, OpCodes.Leave.ToInstruction(after),
				handlerStart, IL.Ldc(1), OpCodes.Stind_I4.ToInstruction(), OpCodes.Endfinally.ToInstruction(),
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
		public void AFinallyCallingOutLosesAStateWhoseAddressEscapedEarlier() {
			// ldloca state; call Callee(ref int) in front of the region; the handler only calls out.
			var module = IL.Module();
			var method = IL.StaticMethod(module, int32Locals: 1);
			var state = method.Body.Variables[0];
			var byRef = Callee(method, new ByRefSig(module.CorLibTypes.Int32));
			var plain = new MethodDefUser("Plain", MethodSig.CreateStatic(module.CorLibTypes.Void),
				MethodAttributes.Public | MethodAttributes.Static) { Body = new CilBody() };
			plain.Body.Instructions.Add(OpCodes.Ret.ToInstruction());
			method.DeclaringType.Methods.Add(plain);

			var spin = Spin();
			var ret = OpCodes.Ret.ToInstruction();
			var after = IL.Ldloc(state);
			var tryStart = IL.Ldc(0);
			var handlerStart = OpCodes.Call.ToInstruction(plain);
			IL.SetBody(method,
				OpCodes.Ldloca.ToInstruction(state), OpCodes.Call.ToInstruction(byRef),
				tryStart, IL.Stloc(state), OpCodes.Leave.ToInstruction(after),
				handlerStart, OpCodes.Endfinally.ToInstruction(),
				after, OpCodes.Switch.ToInstruction(new[] { spin, ret }),
				spin,
				ret);
			method.Body.ExceptionHandlers.Add(new ExceptionHandler(ExceptionHandlerType.Finally) {
				TryStart = tryStart, TryEnd = handlerStart,
				HandlerStart = handlerStart, HandlerEnd = after,
			});
			Assert.AreEqual(StateMachineTracerResult.ExitReachable, Trace(method));
		}

		/// <summary>
		///     <c>state = 0; try { try { leave } finally { INNER } } finally { OUTER } switch</c>:
		///     one leave crossing both regions.
		/// </summary>
		static MethodDef LeaveAcrossTwoFinallys(Func<MethodDef, Instruction[]> inner,
				Func<MethodDef, Instruction[]> outer) {
			var module = IL.Module();
			var method = IL.StaticMethod(module, int32Locals: 2);
			var state = method.Body.Variables[0];

			var spin = Spin();
			var ret = OpCodes.Ret.ToInstruction();
			var after = IL.Ldloc(state);
			var tryStart = OpCodes.Nop.ToInstruction();
			var innerHandler = new List<Instruction>(inner(method)) { OpCodes.Endfinally.ToInstruction() };
			var outerHandler = new List<Instruction>(outer(method)) { OpCodes.Endfinally.ToInstruction() };

			var body = new List<Instruction> { IL.Ldc(0), IL.Stloc(state), tryStart, OpCodes.Leave.ToInstruction(after) };
			body.AddRange(innerHandler);
			body.AddRange(outerHandler);
			body.AddRange(new[] { after, OpCodes.Switch.ToInstruction(new[] { spin, ret }), spin, ret });
			IL.SetBody(method, body.ToArray());
			method.Body.ExceptionHandlers.Add(new ExceptionHandler(ExceptionHandlerType.Finally) {
				TryStart = tryStart, TryEnd = innerHandler[0],
				HandlerStart = innerHandler[0], HandlerEnd = outerHandler[0],
			});
			method.Body.ExceptionHandlers.Add(new ExceptionHandler(ExceptionHandlerType.Finally) {
				TryStart = tryStart, TryEnd = outerHandler[0],
				HandlerStart = outerHandler[0], HandlerEnd = after,
			});
			return method;
		}

		[TestMethod]
		public void TwoCrossedFinallysThatLeaveTheStateAloneKeepIt() {
			var method = LeaveAcrossTwoFinallys(
				m => new[] { IL.Ldc(1), IL.Stloc(m.Body.Variables[1]) },
				m => new[] { IL.Ldc(2), IL.Stloc(m.Body.Variables[1]) });
			Assert.AreEqual(StateMachineTracerResult.Loops, Trace(method));
		}

		[TestMethod]
		public void AnOuterCrossedFinallyWritingTheStateLosesIt() {
			var method = LeaveAcrossTwoFinallys(
				m => new Instruction[] { OpCodes.Nop.ToInstruction() },
				m => new[] { IL.Ldc(1), IL.Stloc(m.Body.Variables[0]) });
			Assert.AreEqual(StateMachineTracerResult.ExitReachable, Trace(method));
		}

		[TestMethod]
		public void AnInnerCrossedFinallyWritingTheStateLosesIt() {
			var method = LeaveAcrossTwoFinallys(
				m => new[] { IL.Ldc(1), IL.Stloc(m.Body.Variables[0]) },
				m => new Instruction[] { OpCodes.Nop.ToInstruction() });
			Assert.AreEqual(StateMachineTracerResult.ExitReachable, Trace(method));
		}

		[TestMethod]
		public void AWriteInARegionNestedInsideTheFinallyLosesTheState() {
			// finally { try { leave } catch { state = 1; leave } } -- the write sits in a catch
			// handler nested in the finally, not in the finally's own blocks.
			var module = IL.Module();
			var method = IL.StaticMethod(module, int32Locals: 1);
			var state = method.Body.Variables[0];

			var spin = Spin();
			var ret = OpCodes.Ret.ToInstruction();
			var after = IL.Ldloc(state);
			var tryStart = OpCodes.Nop.ToInstruction();
			var endFinally = OpCodes.Endfinally.ToInstruction();
			var nestedTry = OpCodes.Nop.ToInstruction();
			var nestedCatch = OpCodes.Pop.ToInstruction();
			IL.SetBody(method,
				IL.Ldc(0), IL.Stloc(state),
				tryStart, OpCodes.Leave.ToInstruction(after),
				nestedTry, OpCodes.Leave.ToInstruction(endFinally),
				nestedCatch, IL.Ldc(1), IL.Stloc(state), OpCodes.Leave.ToInstruction(endFinally),
				endFinally,
				after, OpCodes.Switch.ToInstruction(new[] { spin, ret }),
				spin,
				ret);
			method.Body.ExceptionHandlers.Add(new ExceptionHandler(ExceptionHandlerType.Catch) {
				TryStart = nestedTry, TryEnd = nestedCatch,
				HandlerStart = nestedCatch, HandlerEnd = endFinally,
				CatchType = module.CorLibTypes.Object.TypeDefOrRef,
			});
			method.Body.ExceptionHandlers.Add(new ExceptionHandler(ExceptionHandlerType.Finally) {
				TryStart = tryStart, TryEnd = nestedTry,
				HandlerStart = nestedTry, HandlerEnd = after,
			});
			Assert.AreEqual(StateMachineTracerResult.ExitReachable, Trace(method));
		}

		// ---- an unknown int32 carried over a branch ---------------------------------------

		[TestMethod]
		public void AnUnknownInt32CarriedOverABranchStillFolds() {
			var module = IL.Module();
			var method = IL.StaticMethod(module, int32Params: 1);
			var spin = Spin();
			var ret = OpCodes.Ret.ToInstruction();
			var join = IL.Ldc(0);
			IL.SetBody(method,
				IL.Ldarg(method, 0), OpCodes.Br.ToInstruction(join),
				join, OpCodes.And.ToInstruction(),
				OpCodes.Switch.ToInstruction(new[] { spin, ret }),
				spin,
				ret);
			Assert.AreEqual(StateMachineTracerResult.Loops, Trace(method));
		}

		[TestMethod]
		public void AnUnknownInt32CarriedOverABranchIsZeroExtendedByConvU8() {
			var module = IL.Module();
			var method = IL.StaticMethod(module, int32Params: 1);
			var spin = Spin();
			var ret = OpCodes.Ret.ToInstruction();
			var convert = OpCodes.Conv_U8.ToInstruction();
			IL.SetBody(method,
				IL.Ldarg(method, 0), OpCodes.Br.ToInstruction(convert),
				convert,
				OpCodes.Ldc_I4_S.ToInstruction((sbyte)32), OpCodes.Shr_Un.ToInstruction(),
				OpCodes.Conv_I4.ToInstruction(),
				OpCodes.Switch.ToInstruction(new[] { spin, ret }),
				spin,
				ret);
			Assert.AreEqual(StateMachineTracerResult.Loops, Trace(method));
		}

		[TestMethod]
		public void AnUnknownInt32CarriedOverABranchStillSelectsEveryArmWhenUsedDirectly() {
			var module = IL.Module();
			var method = IL.StaticMethod(module, int32Params: 1);
			var spin = Spin();
			var ret = OpCodes.Ret.ToInstruction();
			var dispatch = OpCodes.Switch.ToInstruction(new[] { spin, ret });
			IL.SetBody(method,
				IL.Ldarg(method, 0), OpCodes.Br.ToInstruction(dispatch),
				dispatch,
				spin,
				ret);
			Assert.AreEqual(StateMachineTracerResult.ExitReachable, Trace(method));
		}

		[TestMethod]
		public void AnUnknownInt64CarriedOverABranchKeepsItsHighHalf() {
			var module = IL.Module();
			var method = Method(module, module.CorLibTypes.Int64);
			var spin = Spin();
			var ret = OpCodes.Ret.ToInstruction();
			var convert = OpCodes.Conv_U8.ToInstruction();
			IL.SetBody(method,
				IL.Ldarg(method, 0), OpCodes.Br.ToInstruction(convert),
				convert,
				OpCodes.Ldc_I4_S.ToInstruction((sbyte)32), OpCodes.Shr_Un.ToInstruction(),
				OpCodes.Conv_I4.ToInstruction(),
				OpCodes.Switch.ToInstruction(new[] { spin, ret }),
				spin,
				ret);
			Assert.AreEqual(StateMachineTracerResult.ExitReachable, Trace(method));
		}

		[TestMethod]
		public void AnUnknownNativeIntCarriedOverABranchIsNotTreatedAsInt32() {
			var module = IL.Module();
			var method = Method(module, module.CorLibTypes.IntPtr);
			var spin = Spin();
			var ret = OpCodes.Ret.ToInstruction();
			var convert = OpCodes.Conv_U8.ToInstruction();
			IL.SetBody(method,
				IL.Ldarg(method, 0), OpCodes.Br.ToInstruction(convert),
				convert,
				OpCodes.Ldc_I4_S.ToInstruction((sbyte)32), OpCodes.Shr_Un.ToInstruction(),
				OpCodes.Conv_I4.ToInstruction(),
				OpCodes.Switch.ToInstruction(new[] { spin, ret }),
				spin,
				ret);
			Assert.AreEqual(StateMachineTracerResult.ExitReachable, Trace(method));
		}

		[TestMethod]
		public void UnknownInt32AndUntypedUnknownAreDistinctConfigurationsOfOneBlock() {
			// The join is reached with an int64 on one edge and an int32 on the other. If the two
			// unknowns compared (or hashed) equal, whichever arrived first would stand in for the
			// other: int32-first would hide the int64 path, whose high half reaches `ret`.
			foreach (bool int32First in new[] { true, false }) {
				var module = IL.Module();
				var method = new MethodDefUser("M",
					MethodSig.CreateStatic(module.CorLibTypes.Void, module.CorLibTypes.Int32, module.CorLibTypes.Int64),
					MethodAttributes.Public | MethodAttributes.Static) { Body = new CilBody() };
				IL.AddType(module).Methods.Add(method);
				method.Parameters.UpdateParameterTypes();

				var spin = Spin();
				var ret = OpCodes.Ret.ToInstruction();
				var convert = OpCodes.Conv_U8.ToInstruction();
				var other = IL.Ldarg(method, int32First ? 1 : 0);
				IL.SetBody(method,
					IL.Ldarg(method, 0), OpCodes.Brtrue.ToInstruction(other),
					IL.Ldarg(method, int32First ? 0 : 1), OpCodes.Br.ToInstruction(convert),
					other, OpCodes.Br.ToInstruction(convert),
					convert,
					OpCodes.Ldc_I4_S.ToInstruction((sbyte)32), OpCodes.Shr_Un.ToInstruction(),
					OpCodes.Conv_I4.ToInstruction(),
					OpCodes.Switch.ToInstruction(new[] { spin, ret }),
					spin,
					ret);
				Assert.AreEqual(StateMachineTracerResult.ExitReachable, Trace(method), $"int32First={int32First}");
			}
		}
	}
}
