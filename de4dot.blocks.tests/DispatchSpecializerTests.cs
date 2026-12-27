using de4dot.blocks.cflow;
using dnlib.DotNet;
using dnlib.DotNet.Emit;

namespace de4dot.blocks.tests {
	[TestClass]
	public sealed class DispatchSpecializerTests {
		// Only synthetic fixtures created below are executed.
		static Func<int, int> Compile(MethodDef method) {
			var graph = StateMachineTracer.SpecializeFallback(method);
			Assert.IsNotNull(graph);
			return RunGraph(method, graph);
		}

		static Func<int, int> RunGraph(MethodDef method, Blocks graph, int expectedSwitches = 0) {
			graph.GetCode(out var code, out var handlers);
			Assert.AreEqual(expectedSwitches, code.Count(i => i.OpCode == OpCodes.Switch));
			Assert.AreEqual(method.Body.ExceptionHandlers.Count, handlers.Count);
			DotNetUtils.RestoreBody(method, code, handlers);
			new AssemblyDefUser(Guid.NewGuid().ToString("N")).Modules.Add(method.Module);
			using var stream = new MemoryStream();
			method.Module.Write(stream);
			var assembly = System.Reflection.Assembly.Load(stream.ToArray());
			return (Func<int, int>)Delegate.CreateDelegate(typeof(Func<int, int>),
				assembly.GetType("C")!.GetMethod("M")!);
		}

		static MethodDef Fixture() {
			var module = IL.Module();
			var method = IL.StaticMethod(module, int32Params: 1, int32Locals: 1);
			method.MethodSig.RetType = module.CorLibTypes.Int32;
			return method;
		}

		[TestMethod]
		[DataRow(0)]
		[DataRow(1)]
		public void RetryScanResetsIndexAndKeepsAllIterations(int start) {
			var method = Fixture();
			var index = method.Body.Variables[0];
			var target = new Local(method.Module.CorLibTypes.Int32);
			var visits = new Local(method.Module.CorLibTypes.Int32);
			method.Body.Variables.Add(target);
			method.Body.Variables.Add(visits);
			var reset = IL.Ldc(start);
			var body = IL.Ldloc(visits);
			var retry = IL.Ldloc(target);
			var test = IL.Ldloc(index);
			IL.SetBody(method, IL.Ldarg(method, 0), IL.Stloc(target), IL.Ldc(0), IL.Stloc(visits),
				reset, IL.Stloc(index), OpCodes.Br.ToInstruction(test),
				body, IL.Ldc(1), IL.Op(OpCodes.Add), IL.Stloc(visits),
				IL.Ldloc(index), IL.Ldloc(target), OpCodes.Beq.ToInstruction(retry),
				IL.Ldloc(index), IL.Ldc(1), IL.Op(OpCodes.Add), IL.Stloc(index), OpCodes.Br.ToInstruction(test),
				retry, IL.Ldc(1), IL.Op(OpCodes.Sub), IL.Stloc(target), OpCodes.Br.ToInstruction(reset),
				test, IL.Ldc(3), OpCodes.Blt.ToInstruction(body), IL.Ldloc(visits), IL.Op(OpCodes.Ret));
			var graph = new Blocks(method);
			graph.RepartitionBlocks();
			graph.RepartitionBlocks();
			var header = graph.MethodBlocks.GetAllBlocks().Single(b => b.FirstInstr.Instruction == test);
			Assert.AreEqual(start == 0 ? 3 : 2, header.Sources.Count);
			var run = RunGraph(method, graph);
			Assert.AreEqual(3 - start, run(-1));
			Assert.AreEqual(3 - start, run(3));
			Assert.AreEqual(start == 0 ? 9 : 5, run(2));
		}

		[TestMethod]
		[DataRow(false)]
		[DataRow(true)]
		public void ChainedComparisonPreservesBothResults(bool replaceFirst) {
			var method = Fixture();
			var local = method.Body.Variables[0];
			var zero = IL.Ldc(0);
			var check = IL.Op(OpCodes.Dup);
			var missing = IL.Ldc(0);
			var join = IL.Stloc(local);
			var no = IL.Ldc(-1);
			var code = new List<Instruction> {
				IL.Ldarg(method, 0), OpCodes.Brfalse.ToInstruction(zero),
				IL.Ldarg(method, 0), IL.Ldc(2), IL.Op(OpCodes.Ceq), OpCodes.Br.ToInstruction(check),
				zero, check, OpCodes.Brfalse.ToInstruction(missing)
			};
			if (replaceFirst)
				code.AddRange(new[] { IL.Op(OpCodes.Pop), IL.Ldc(0) });
			code.AddRange(new[] { IL.Ldc(4), IL.Ldarg(method, 0), IL.Op(OpCodes.Div),
				OpCodes.Br.ToInstruction(join), missing, join, OpCodes.Brfalse.ToInstruction(no),
				IL.Ldloc(local), IL.Op(OpCodes.Ret), no, IL.Op(OpCodes.Ret) });
			IL.SetBody(method, code.ToArray());
			var graph = new Blocks(method);
			var cleaner = new BlocksCflowDeobfuscator();
			cleaner.Initialize(graph);
			cleaner.Deobfuscate();
			graph.RepartitionBlocks();
			Assert.AreEqual(replaceFirst ? 0 : 1, graph.Locals.Count(l => l.Type.ElementType == ElementType.Boolean));
			var run = RunGraph(method, graph);
			Assert.AreEqual(-1, run(0));
			Assert.AreEqual(-1, run(1));
			Assert.AreEqual(replaceFirst ? -1 : 2, run(2));
		}

		[TestMethod]
		[DataRow(null, 0)]
		[DataRow("", 1)]
		[DataRow("value", 0)]
		[DataRow("throw", 0)]
		public void OptionalBooleanCallRemainsShortCircuited(string? value, int expected) {
			var method = Fixture();
			var module = method.Module;
			var type = method.DeclaringType;
			var field = new FieldDefUser("Second", new FieldSig(module.CorLibTypes.String),
				FieldAttributes.Static | FieldAttributes.Public);
			type.Fields.Add(field);
			var first = IL.StaticMethod(module, int32Params: 1, name: "First", declaringType: type);
			first.MethodSig.RetType = module.CorLibTypes.Boolean;
			IL.SetBody(first, IL.Ldarg(first, 0), IL.Ldc(0), IL.Op(OpCodes.Cgt), IL.Op(OpCodes.Ret));
			var second = IL.StaticMethod(module, name: "Check", declaringType: type);
			second.MethodSig = MethodSig.CreateStatic(module.CorLibTypes.Boolean, module.CorLibTypes.String);
			var test = OpCodes.Call.ToInstruction(module.Import(typeof(string).GetMethod("IsNullOrEmpty")!));
			if (value == "throw")
				IL.SetBody(second, IL.Op(OpCodes.Ldnull), IL.Op(OpCodes.Throw));
			else
				IL.SetBody(second, IL.Op(OpCodes.Ldarg_0), test, IL.Op(OpCodes.Ret));
			var call = OpCodes.Call.ToInstruction(second);
			var yes = IL.Ldc(1);
			var no = IL.Ldc(0);
			var branch = OpCodes.Brfalse.ToInstruction(no);
			IL.SetBody(method, value == null ? IL.Op(OpCodes.Ldnull) : OpCodes.Ldstr.ToInstruction(value),
				OpCodes.Stsfld.ToInstruction(field), IL.Ldarg(method, 0), OpCodes.Call.ToInstruction(first),
				OpCodes.Brtrue.ToInstruction(yes), OpCodes.Ldsfld.ToInstruction(field), IL.Op(OpCodes.Dup),
				OpCodes.Brtrue.ToInstruction(call), IL.Op(OpCodes.Pop), IL.Ldc(0), OpCodes.Br.ToInstruction(branch),
				call, branch, yes, IL.Op(OpCodes.Ret), no, IL.Op(OpCodes.Ret));
			var graph = new Blocks(method);
			if (value == "throw" || value == "") {
				foreach (var block in graph.MethodBlocks.GetAllBlocks().Where(b => b.IsConditionalBranch()))
					block.FlipConditionalBranch();
			}
			graph.RepartitionBlocks();
			graph.RepartitionBlocks();
			Assert.AreEqual(1, graph.Locals.Count(l => l.Type.ElementType == ElementType.Boolean));
			var run = RunGraph(method, graph);
			Assert.AreEqual(1, run(1));
			if (value == "throw")
				Assert.ThrowsExactly<NullReferenceException>(() => run(0));
			else
				Assert.AreEqual(expected, run(0));
		}

		[TestMethod]
		[DataRow(false)]
		[DataRow(true)]
		public void SplitOnlyIsolatedFallbackWithMatchingStores(bool sharedStore) {
			var method = Fixture();
			var local = method.Body.Variables[0];
			var fallback = IL.Ldc(30);
			var join = IL.Ldloc(local);
			var range = IL.Ldarg(method, 0);
			var code = new List<Instruction> {
				IL.Ldarg(method, 0), OpCodes.Brfalse.ToInstruction(fallback),
				IL.Ldarg(method, 0), IL.Ldc(1), OpCodes.Bne_Un.ToInstruction(range),
				IL.Ldc(10), IL.Stloc(local), OpCodes.Br.ToInstruction(join),
				range, IL.Ldc(2), OpCodes.Blt.ToInstruction(fallback),
				IL.Ldarg(method, 0), IL.Ldc(4), OpCodes.Bgt.ToInstruction(fallback),
				IL.Ldc(20), IL.Stloc(local)
			};
			if (!sharedStore) code.AddRange(new[] { IL.Ldc(1), IL.Ldarg(method, 0), IL.Op(OpCodes.Div), IL.Op(OpCodes.Pop) });
			code.AddRange(new[] { OpCodes.Br.ToInstruction(join), fallback, IL.Stloc(local), join, IL.Op(OpCodes.Ret) });
			IL.SetBody(method, code.ToArray());
			var graph = new Blocks(method);
			var cleaner = new BlocksCflowDeobfuscator();
			cleaner.Initialize(graph);
			cleaner.Deobfuscate();
			graph.RepartitionBlocks();
			Assert.AreEqual(sharedStore ? 2 : 1, graph.MethodBlocks.GetAllBlocks().Count(b =>
				b.FirstInstr.IsLdcI4() && b.FirstInstr.GetLdcI4Value() == 30));
			var run = RunGraph(method, graph);
			foreach (int input in new[] { -1, 0, 1, 2, 4, 5 })
				Assert.AreEqual(input == 1 ? 10 : input >= 2 && input <= 4 ? 20 : 30, run(input));
		}

		[TestMethod]
		[DataRow(false)]
		[DataRow(true)]
		public void BranchLayoutPreservesUnorderedComparison(bool unordered) {
			var method = Fixture();
			var yes = IL.Ldc(1);
			var done = IL.Op(OpCodes.Ret);
			IL.SetBody(method, IL.Ldarg(method, 0), IL.Op(OpCodes.Conv_R8),
				OpCodes.Ldc_R8.ToInstruction(double.NaN),
				(unordered ? OpCodes.Blt_Un : OpCodes.Blt).ToInstruction(yes),
				IL.Ldc(0), OpCodes.Br.ToInstruction(done), yes, done);
			var graph = new Blocks(method);
			var order = graph.MethodBlocks.BaseBlocks!;
			(order[1], order[2]) = (order[2], order[1]);
			var run = RunGraph(method, graph);
			Assert.AreEqual(unordered ? 1 : 0, run(1));
		}

		[TestMethod]
		[DataRow(false)]
		[DataRow(true)]
		public void RepartitionVisitsSiblingArmsBeforeTheirJoin(bool useSwitch) {
			var method = Fixture();
			var right = IL.Ldc(20);
			var join = IL.Ldc(1);
			var branch = useSwitch ? OpCodes.Switch.ToInstruction(new[] { right, right }) :
				OpCodes.Brtrue.ToInstruction(right);
			IL.SetBody(method, IL.Ldarg(method, 0), branch,
				IL.Ldc(10), OpCodes.Br.ToInstruction(join), right, join, IL.Op(OpCodes.Add), IL.Op(OpCodes.Ret));
			var graph = new Blocks(method);
			graph.RepartitionBlocks();
			var order = graph.MethodBlocks.GetAllBlocks();
			foreach (var block in order)
				foreach (var target in block.GetTargets())
					Assert.IsTrue(order.IndexOf(block) < order.IndexOf(target), "Backward edge in acyclic method");
			var run = RunGraph(method, graph, useSwitch ? 1 : 0);
			Assert.AreEqual(useSwitch ? 21 : 11, run(0));
			Assert.AreEqual(21, run(1));
			Assert.AreEqual(useSwitch ? 11 : 21, run(2));
		}

		[TestMethod]
		[DataRow(false)]
		[DataRow(true)]
		public void CoalescingRetainsSharedNullTest(bool invert) {
			var method = Fixture();
			var missing = IL.Op(OpCodes.Ldnull);
			var check = IL.Op(OpCodes.Dup);
			var length = OpCodes.Callvirt.ToInstruction(method.Module.Import(typeof(string).GetProperty("Length")!.GetMethod!));
			IL.SetBody(method, IL.Ldarg(method, 0), OpCodes.Brfalse.ToInstruction(missing),
				OpCodes.Ldstr.ToInstruction("value"), OpCodes.Br.ToInstruction(check),
				missing, check, OpCodes.Brtrue.ToInstruction(length), IL.Op(OpCodes.Pop),
				OpCodes.Ldstr.ToInstruction("fallback"), length, IL.Op(OpCodes.Ret));
			var graph = new Blocks(method);
			if (invert)
				graph.MethodBlocks.GetAllBlocks().Single(b => b.FirstInstr.Instruction == check).FlipConditionalBranch();
			var cleaner = new BlocksCflowDeobfuscator();
			cleaner.Initialize(graph);
			cleaner.Deobfuscate();
			graph.RepartitionBlocks();
			Assert.IsTrue(graph.MethodBlocks.GetAllBlocks().Any(b =>
				b.Sources.Count == 2 && b.FirstInstr.OpCode.Code == Code.Dup && b.IsConditionalBranch()));
			var run = RunGraph(method, graph);
			Assert.AreEqual(8, run(0));
			Assert.AreEqual(5, run(1));
		}

		[TestMethod]
		[DataRow(false)]
		[DataRow(true)]
		public void DiscardedNullBypassesOnlyTheSharedPop(bool useValue) {
			var method = Fixture();
			var missing = IL.Op(OpCodes.Ldnull);
			var discard = useValue ? IL.Op(OpCodes.Ldnull) : IL.Op(OpCodes.Pop);
			var done = IL.Op(OpCodes.Ret);
			IL.SetBody(method, IL.Ldc(42), IL.Ldarg(method, 0), OpCodes.Brtrue.ToInstruction(missing),
				OpCodes.Ldstr.ToInstruction("value"), OpCodes.Br.ToInstruction(discard),
				missing, discard, useValue ? IL.Op(OpCodes.Ceq) : IL.Ldarg(method, 0), OpCodes.Brtrue.ToInstruction(done),
				IL.Ldc(1), IL.Op(OpCodes.Add), done);
			var graph = new Blocks(method);
			var cleaner = new BlocksCflowDeobfuscator();
			cleaner.Initialize(graph);
			cleaner.Deobfuscate();
			graph.GetCode(out var code, out var handlers);
			Assert.AreEqual(useValue ? 2 : 0, code.Count(i => i.OpCode.Code == Code.Ldnull));
			Assert.IsTrue(dnlib.DotNet.Writer.MaxStackCalculator.GetMaxStack(code, handlers, out _));
			var run = RunGraph(method, graph);
			Assert.AreEqual(43, run(0));
			Assert.AreEqual(42, run(1));
		}

		[TestMethod]
		public void TwoDispatchersKeepThePendingIndexBelowALiteralGuard() {
			var method = Fixture();
			var local = method.Body.Variables[0];
			var choose = IL.Ldarg(method, 0);
			var update = IL.Ldc(40);
			var increment = IL.Ldloc(local);
			var exit = IL.Ldloc(local);
			var first = OpCodes.Switch.ToInstruction(new[] { choose, update, increment, exit });
			var second = IL.Ldc(4);
			IL.SetBody(method, IL.Ldc(0), first, IL.Ldc(-1), IL.Op(OpCodes.Ret),
				choose, OpCodes.Brfalse.ToInstruction(exit), IL.Ldc(5), OpCodes.Br.ToInstruction(second),
				update, IL.Stloc(local), IL.Ldc(2), IL.Ldc(0), OpCodes.Brfalse_S.ToInstruction(first),
				IL.Op(OpCodes.Pop), IL.Ldc(1), OpCodes.Br.ToInstruction(first),
				increment, IL.Ldc(2), IL.Op(OpCodes.Add), IL.Stloc(local),
				IL.Ldc(7), IL.Ldc(9), OpCodes.Brtrue.ToInstruction(second),
				IL.Op(OpCodes.Pop), IL.Ldc(1), OpCodes.Br.ToInstruction(first),
				second, IL.Op(OpCodes.Rem_Un), OpCodes.Switch.ToInstruction(new[] { choose, update, increment, exit }),
				IL.Ldc(-2), IL.Op(OpCodes.Ret), exit, IL.Op(OpCodes.Ret));
			var graph = new Blocks(method);
			Assert.IsTrue(StateMachineTracer.TrySpecializeAndClean(graph));
			graph.GetCode(out var code, out var handlers);
			Assert.IsFalse(code.Any(i => i.OpCode.Code is Code.Switch or Code.Rem_Un));
			Assert.IsFalse(StateMachineTracer.HasClosedBranch(graph));
			Assert.IsTrue(dnlib.DotNet.Writer.MaxStackCalculator.GetMaxStack(code, handlers, out _));
			var run = RunGraph(method, graph);
			Assert.AreEqual(0, run(0));
			Assert.AreEqual(42, run(1));
		}

		[TestMethod]
		public void ConstantGuardDoesNotTurnASetterIntoAClosedCycle() {
			var method = Fixture();
			var state = method.Body.Variables[0];
			var gate = IL.Ldarg(method, 0);
			var set = IL.Ldc(41);
			var callback = IL.Ldloc(state);
			var done = IL.Ldloc(state);
			var dispatch = OpCodes.Switch.ToInstruction(new[] { gate, set, callback, done });
			IL.SetBody(method, IL.Ldc(0), dispatch, IL.Ldc(-1), IL.Op(OpCodes.Ret),
				gate, OpCodes.Brfalse.ToInstruction(done), IL.Ldc(1), OpCodes.Br.ToInstruction(dispatch),
				set, IL.Stloc(state), IL.Ldc(2), OpCodes.Br.ToInstruction(dispatch),
				callback, IL.Ldc(1), IL.Op(OpCodes.Add), IL.Stloc(state),
				IL.Ldc(3), IL.Ldc(1), OpCodes.Brtrue.ToInstruction(dispatch),
				IL.Op(OpCodes.Pop), IL.Ldc(1), OpCodes.Br.ToInstruction(dispatch),
				done, IL.Op(OpCodes.Ret));
			var run = Compile(method);
			Assert.AreEqual(0, run(0));
			Assert.AreEqual(42, run(1));
		}

		[TestMethod]
		public void SharedConditionIsNotClonedForEquivalentSwitchContinuations() {
			var method = Fixture();
			var state = method.Body.Variables[0];
			var other = IL.Ldc(2);
			var common = IL.Ldarg(method, 0);
			var yes = IL.Ldloc(state);
			var first = IL.Ldc(10);
			var second = IL.Ldc(20);
			var dispatchA = IL.Ldc(2);
			var dispatchB = IL.Ldc(2);
			IL.SetBody(method, IL.Ldarg(method, 0), OpCodes.Brtrue.ToInstruction(other),
				IL.Ldc(0), IL.Stloc(state), OpCodes.Br.ToInstruction(common),
				other, IL.Stloc(state), common, OpCodes.Brtrue.ToInstruction(yes),
				IL.Ldloc(state), OpCodes.Br.ToInstruction(dispatchA),
				yes, OpCodes.Br.ToInstruction(dispatchB),
				dispatchA, IL.Op(OpCodes.Rem_Un), OpCodes.Switch.ToInstruction(new[] { first }),
				IL.Ldc(-1), IL.Op(OpCodes.Ret), first, IL.Op(OpCodes.Ret),
				dispatchB, IL.Op(OpCodes.Rem_Un), OpCodes.Switch.ToInstruction(new[] { second }),
				IL.Ldc(-2), IL.Op(OpCodes.Ret), second, IL.Op(OpCodes.Ret));
			var graph = new Blocks(method);
			Assert.IsTrue(StateMachineTracer.TrySpecializeDispatch(graph));
			Assert.AreEqual(2, graph.MethodBlocks.GetAllBlocks().Count(b => b.LastInstr.IsConditionalBranch()));
			var run = Compile(method);
			Assert.AreEqual(10, run(0));
			Assert.AreEqual(20, run(1));
			Assert.IsFalse(method.Body.Instructions.Any(i => i.OpCode.Code == Code.Rem_Un));
		}

		[TestMethod]
		public void DiscardedFloatingPointArithmeticDoesNotRequireAnIntegerDivisor() {
			var method = Fixture();
			var width = new Local(method.Module.CorLibTypes.Single);
			method.Body.Variables.Add(width);
			IL.SetBody(method,
				OpCodes.Ldc_R4.ToInstruction(2f), OpCodes.Ldc_R4.ToInstruction(2f),
				IL.Op(OpCodes.Div), IL.Op(OpCodes.Pop),
				OpCodes.Ldc_R4.ToInstruction(3f), IL.Stloc(width),
				IL.Ldloc(width), OpCodes.Ldc_R4.ToInstruction(2f), IL.Op(OpCodes.Div), IL.Op(OpCodes.Pop),
				OpCodes.Ldc_R8.ToInstruction(1d), OpCodes.Ldc_R8.ToInstruction(0d),
				IL.Op(OpCodes.Rem), IL.Op(OpCodes.Pop),
				IL.Ldloc(width), IL.Op(OpCodes.Conv_I4), IL.Op(OpCodes.Ret));
			var graph = new Blocks(method);
			var cleanup = new BlocksCflowDeobfuscator();
			cleanup.Initialize(graph);
			cleanup.Deobfuscate();
			graph.GetCode(out var code, out _);
			Assert.IsFalse(code.Any(i => i.OpCode.Code is Code.Div or Code.Rem));
			Assert.IsTrue(code.Any(i => i.OpCode.Code == Code.Ret));
		}

		[TestMethod]
		public void DiscardedSignedDivisionStillChecksOverflow() {
			var method = Fixture();
			var result = IL.Ldc(8);
			IL.SetBody(method, IL.Ldarg(method, 0), IL.Ldc(-1), IL.Op(OpCodes.Div), IL.Op(OpCodes.Pop),
				IL.Ldc(0), OpCodes.Switch.ToInstruction(new[] { result }),
				IL.Ldc(-1), IL.Op(OpCodes.Ret), result, IL.Op(OpCodes.Ret));
			var run = Compile(method);
			Assert.AreEqual(8, run(2));
			Assert.ThrowsExactly<OverflowException>(() => run(int.MinValue));
		}

		[TestMethod]
		public void LiveResultKeepsEveryInputToItsStateCalculation() {
			var method = Fixture();
			var locals = method.Body.Variables;
			locals.Add(new Local(method.Module.CorLibTypes.Int32));
			var result = IL.Ldloc(locals[1]);
			IL.SetBody(method, IL.Ldc(17), IL.Stloc(locals[0]), IL.Ldloc(locals[0]),
				IL.Ldc(2), IL.Op(OpCodes.Mul), IL.Op(OpCodes.Dup), IL.Stloc(locals[1]),
				IL.Ldc(2), IL.Op(OpCodes.Rem_Un), OpCodes.Switch.ToInstruction(new[] { result }),
				IL.Ldc(-1), IL.Op(OpCodes.Ret), result, IL.Op(OpCodes.Ret));
			Assert.AreEqual(34, Compile(method)(0));
		}

		[TestMethod]
		public void DiscardedStateChainDisappearsButReturnedArgumentSurvives() {
			var method = Fixture();
			var local = method.Body.Variables[0];
			var next = IL.Ldloc(local);
			var result = IL.Ldarg(method, 0);
			IL.SetBody(method, IL.Ldc(6), IL.Op(OpCodes.Dup), IL.Stloc(local),
				IL.Ldc(3), IL.Op(OpCodes.Rem_Un), OpCodes.Switch.ToInstruction(new[] { next }),
				IL.Ldc(-1), IL.Op(OpCodes.Ret),
				next, IL.Ldc(3), IL.Op(OpCodes.Mul), IL.Op(OpCodes.Dup), IL.Stloc(local),
				IL.Ldc(2), IL.Op(OpCodes.Rem_Un), OpCodes.Switch.ToInstruction(new[] { result }),
				IL.Ldc(-2), IL.Op(OpCodes.Ret), result, IL.Op(OpCodes.Ret));
			Assert.AreEqual(37, Compile(method)(37));
			Assert.IsFalse(method.Body.Instructions.Any(i => i.OpCode.Code is Code.Rem_Un or Code.Mul));
		}

		[TestMethod]
		public void StoreReadThroughAddressSurvivesDiscardedRemainder() {
			var method = Fixture();
			var local = method.Body.Variables[0];
			var read = OpCodes.Ldloca.ToInstruction(local);
			IL.SetBody(method, IL.Ldc(26), IL.Op(OpCodes.Dup), IL.Stloc(local), IL.Ldc(2),
				IL.Op(OpCodes.Rem_Un), OpCodes.Switch.ToInstruction(new[] { read }),
				IL.Ldc(-1), IL.Op(OpCodes.Ret), read, IL.Op(OpCodes.Ldind_I4), IL.Op(OpCodes.Ret));
			Assert.AreEqual(26, Compile(method)(0));
		}

		[TestMethod]
		public void RuntimeDivisorCanStillThrowAfterSpecialization() {
			var method = Fixture();
			var result = IL.Ldc(11);
			IL.SetBody(method, IL.Ldc(7), IL.Ldarg(method, 0), IL.Op(OpCodes.Rem_Un), IL.Op(OpCodes.Pop),
				IL.Ldc(0), OpCodes.Switch.ToInstruction(new[] { result }),
				IL.Ldc(-1), IL.Op(OpCodes.Ret), result, IL.Op(OpCodes.Ret));
			var run = Compile(method);
			Assert.AreEqual(11, run(2));
			Assert.ThrowsExactly<DivideByZeroException>(() => run(0));
		}

		[TestMethod]
		public void OneSwitchHasDifferentDestinationsOnBothSidesOfARuntimeBranch() {
			var method = Fixture();
			var first = IL.Ldc(10);
			var second = IL.Ldc(20);
			var other = IL.Ldc(1);
			var dispatch = OpCodes.Switch.ToInstruction(new[] { first, second });
			IL.SetBody(method, IL.Ldarg(method, 0), OpCodes.Brtrue.ToInstruction(other),
				IL.Ldc(0), OpCodes.Br.ToInstruction(dispatch), other, dispatch,
				IL.Ldc(-1), IL.Op(OpCodes.Ret), first, IL.Op(OpCodes.Ret), second, IL.Op(OpCodes.Ret));
			var run = Compile(method);
			Assert.AreEqual(10, run(0));
			Assert.AreEqual(20, run(1));
		}

		[TestMethod]
		public void RevisitingDispatchWithNewStatePreservesTheFinally() {
			var method = Fixture();
			var local = method.Body.Variables[0];
			var start = IL.Ldc(0);
			var next = IL.Ldc(1);
			var after = IL.Ldloc(local);
			var leave = OpCodes.Leave.ToInstruction(after);
			var handler = IL.Ldc(42);
			var dispatch = OpCodes.Switch.ToInstruction(new[] { next, leave });
			IL.SetBody(method, start, dispatch, IL.Op(OpCodes.Ldnull), IL.Op(OpCodes.Throw),
				next, OpCodes.Br.ToInstruction(dispatch), leave, handler, IL.Stloc(local),
				IL.Op(OpCodes.Endfinally), after, IL.Op(OpCodes.Ret));
			method.Body.ExceptionHandlers.Add(new ExceptionHandler(ExceptionHandlerType.Finally) {
				TryStart = start, TryEnd = handler, HandlerStart = handler, HandlerEnd = after,
			});
			Assert.AreEqual(42, Compile(method)(0));
		}

		[TestMethod]
		[DataRow(0, false)]
		[DataRow(1, false)]
		[DataRow(-2, false)]
		[DataRow(int.MaxValue, false)]
		[DataRow(1, true)]
		public void RuntimeDefaultUsesTheFullStateThatEnteredTheCase(int offset, bool overflowChecked) {
			var method = Fixture();
			var local = method.Body.Variables[0];
			var negative = IL.Ldc(22);
			var dispatch = IL.Ldc(17);
			var read = IL.Ldloc(local);
			var choose = IL.Ldarg(method, 0);
			var other = IL.Ldc(-1);
			var first = IL.Ldc(0);
			var second = IL.Ldc(1);
			var third = IL.Ldc(2);
			IL.SetBody(method, IL.Ldarg(method, 0), IL.Ldc(0), OpCodes.Blt.ToInstruction(negative),
				IL.Ldc(17), OpCodes.Br.ToInstruction(dispatch), negative,
				dispatch, IL.Op(OpCodes.Xor), IL.Op(OpCodes.Dup), IL.Stloc(local), IL.Ldc(6), IL.Op(OpCodes.Rem_Un),
				OpCodes.Switch.ToInstruction(new[] { read, choose, other, first, second, third }),
				OpCodes.Br.ToInstruction(other),
				read, IL.Ldc(16), IL.Op(OpCodes.Xor), OpCodes.Br.ToInstruction(dispatch),
				choose, OpCodes.Switch.ToInstruction(new[] { first, second, third }),
				IL.Ldloc(local), IL.Ldc(18), IL.Op(OpCodes.Xor), OpCodes.Br.ToInstruction(dispatch),
				other, IL.Op(OpCodes.Ret), first, IL.Op(OpCodes.Ret), second, IL.Op(OpCodes.Ret),
				third, IL.Op(OpCodes.Ret));
			if (offset != 0) {
				// Compilers normalize a range of labels before the runtime switch.
				var code = method.Body.Instructions;
				int pos = code.IndexOf(choose) + 1;
				code.Insert(pos, IL.Ldc(offset));
				code.Insert(pos + 1, IL.Op(overflowChecked ? OpCodes.Sub_Ovf : OpCodes.Sub));
				method.Body.UpdateInstructionOffsets();
			}
			var graph = new Blocks(method);
			Assert.IsTrue(StateMachineTracer.TrySpecializeAndClean(graph));
			var run = RunGraph(method, graph, 2);
			foreach (int x in new[] { int.MinValue, -3, -2, -1, 0, 1, 2, 3, 4, int.MaxValue }) {
				if (overflowChecked && (long)x - offset < int.MinValue) {
					Assert.ThrowsExactly<OverflowException>(() => run(x));
					continue;
				}
				int index = unchecked(x - offset);
				Assert.AreEqual((uint)index < 3 ? index : x < 0 ? 1 : -1, run(x), $"input {x}");
			}
		}

		[TestMethod]
		public void ComputedSelectorKeepsTheCallAndTheValueUnderItsIndex() {
			var method = Fixture();
			var selector = IL.StaticMethod(method.Module, int32Params: 1, name: "Select", declaringType: method.DeclaringType);
			selector.MethodSig.RetType = method.Module.CorLibTypes.Int32;
			IL.SetBody(selector, IL.Ldc(1), IL.Ldarg(selector, 0), IL.Op(OpCodes.Div), IL.Op(OpCodes.Ret));
			var start = IL.Ldc(40);
			var zero = IL.Ldc(1);
			var one = IL.Ldc(2);
			IL.SetBody(method, IL.Ldc(0), OpCodes.Switch.ToInstruction(new[] { start }),
				IL.Ldc(-1), IL.Op(OpCodes.Ret), start, IL.Ldarg(method, 0), OpCodes.Call.ToInstruction(selector),
				OpCodes.Switch.ToInstruction(new[] { zero, one }), IL.Op(OpCodes.Ret),
				zero, IL.Op(OpCodes.Add), IL.Op(OpCodes.Ret), one, IL.Op(OpCodes.Add), IL.Op(OpCodes.Ret));
			var graph = new Blocks(method);
			Assert.IsTrue(StateMachineTracer.TrySpecializeAndClean(graph));
			var run = RunGraph(method, graph, 1);
			Assert.AreEqual(40, run(-1));
			Assert.AreEqual(41, run(2));
			Assert.AreEqual(42, run(1));
			Assert.ThrowsExactly<DivideByZeroException>(() => run(0));
		}

		[TestMethod]
		[DataRow(false, false)]
		[DataRow(true, false)]
		[DataRow(false, true)]
		public void SharedSwitchArmsRespectDefaultAndSelectorExceptions(bool distinctDefault, bool suppress) {
			var method = Fixture();
			var done = IL.Op(OpCodes.Ret);
			var fallback = distinctDefault ? IL.Op(OpCodes.Pop) : done;
			var code = new List<Instruction> {
				IL.Ldc(42), IL.Ldc(4), IL.Ldarg(method, 0), IL.Op(OpCodes.Div),
				OpCodes.Switch.ToInstruction(new[] { done, done, done }), fallback
			};
			if (distinctDefault) code.AddRange(new[] { IL.Ldc(-1), IL.Op(OpCodes.Ret), done });
			IL.SetBody(method, code.ToArray());
			var graph = new Blocks(method);
			var cleaner = new BlocksCflowDeobfuscator { SuppressDispatchResolution = suppress };
			cleaner.Initialize(graph);
			cleaner.Deobfuscate();
			var run = RunGraph(method, graph, distinctDefault || suppress ? 1 : 0);
			Assert.AreEqual(42, run(5));
			Assert.AreEqual(42, run(4));
			Assert.AreEqual(42, run(2));
			Assert.AreEqual(distinctDefault ? -1 : 42, run(1));
			Assert.AreEqual(distinctDefault ? -1 : 42, run(-1));
			Assert.ThrowsExactly<DivideByZeroException>(() => run(0));
		}

		[TestMethod]
		[DataRow(false)]
		[DataRow(true)]
		public void RedundantBranchConsumesOperandsButRetainsExceptions(bool comparePair) {
			var method = Fixture();
			var done = IL.Op(OpCodes.Ret);
			var code = new List<Instruction> {
				IL.Ldc(42), IL.Ldc(1), IL.Ldarg(method, 0), IL.Op(OpCodes.Div)
			};
			if (comparePair) code.Add(IL.Ldc(0));
			code.Add((comparePair ? OpCodes.Blt : OpCodes.Brtrue).ToInstruction(done));
			code.Add(done);
			IL.SetBody(method, code.ToArray());
			var graph = new Blocks(method);
			var cleaner = new BlocksCflowDeobfuscator();
			cleaner.Initialize(graph);
			cleaner.Deobfuscate();
			Assert.IsFalse(graph.MethodBlocks.GetAllBlocks().Any(b => b.LastInstr.IsConditionalBranch()));
			var run = RunGraph(method, graph);
			Assert.AreEqual(42, run(1));
			Assert.AreEqual(42, run(-1));
			Assert.ThrowsExactly<DivideByZeroException>(() => run(0));
		}

		[TestMethod]
		public void EquivalentRuntimeTablesShareOneSwitchAcrossDeadStates() {
			var method = Fixture();
			var local = method.Body.Variables[0];
			var other = IL.Ldc(1);
			var dispatch = IL.Ldloc(local);
			var select = IL.Ldarg(method, 0);
			var first = IL.Ldc(10);
			var second = IL.Ldc(20);
			IL.SetBody(method, IL.Ldarg(method, 0), OpCodes.Brtrue.ToInstruction(other),
				IL.Ldc(0), IL.Stloc(local), OpCodes.Br.ToInstruction(dispatch),
				other, IL.Stloc(local), dispatch, OpCodes.Switch.ToInstruction(new[] { select, select }),
				IL.Ldc(-2), IL.Op(OpCodes.Ret),
				select, OpCodes.Switch.ToInstruction(new[] { first, second, first }),
				IL.Ldc(-1), IL.Op(OpCodes.Ret), first, IL.Op(OpCodes.Ret), second, IL.Op(OpCodes.Ret));
			var graph = new Blocks(method);
			Assert.IsTrue(StateMachineTracer.TrySpecializeDispatch(graph));
			var run = RunGraph(method, graph, 1);
			Assert.AreEqual(10, run(0));
			Assert.AreEqual(20, run(1));
			Assert.AreEqual(10, run(2));
			Assert.AreEqual(-1, run(3));
		}

		[TestMethod]
		public void RuntimeTablesWithEqualDefaultsKeepDistinctNumberedArms() {
			var method = Fixture();
			var local = method.Body.Variables[0];
			var second = IL.Ldc(1);
			var select = IL.Ldarg(method, 0);
			var dispatch = IL.Ldloc(local);
			var firstResult = IL.Ldc(10);
			var secondResult = IL.Ldc(20);
			IL.SetBody(method, IL.Ldarg(method, 0), OpCodes.Brtrue.ToInstruction(second),
				IL.Ldc(0), IL.Stloc(local), OpCodes.Br.ToInstruction(select),
				second, IL.Stloc(local), select, OpCodes.Switch.ToInstruction(new[] { dispatch, dispatch }),
				IL.Ldc(-1), IL.Op(OpCodes.Ret), dispatch,
				OpCodes.Switch.ToInstruction(new[] { firstResult, secondResult }),
				IL.Ldc(-2), IL.Op(OpCodes.Ret), firstResult, IL.Op(OpCodes.Ret), secondResult, IL.Op(OpCodes.Ret));
			var graph = new Blocks(method);
			Assert.IsTrue(StateMachineTracer.TrySpecializeDispatch(graph));
			var run = RunGraph(method, graph, 2);
			Assert.AreEqual(10, run(0));
			Assert.AreEqual(20, run(1));
			Assert.AreEqual(-1, run(2));
		}

		[TestMethod]
		public void RuntimeArmCycleRejectsTheEntirePlan() {
			var method = Fixture();
			var choose = IL.Ldarg(method, 0);
			IL.SetBody(method, IL.Ldc(0), OpCodes.Switch.ToInstruction(new[] { choose }),
				IL.Ldc(9), IL.Op(OpCodes.Ret), choose, OpCodes.Switch.ToInstruction(new[] { choose }),
				IL.Ldc(8), IL.Op(OpCodes.Ret));
			var graph = new Blocks(method);
			var original = graph.MethodBlocks.GetAllBlocks();
			Assert.IsFalse(StateMachineTracer.TrySpecializeDispatch(graph));
			CollectionAssert.AreEqual(original, graph.MethodBlocks.GetAllBlocks());
		}

		[TestMethod]
		public void UnknownSwitchOnOneArmCancelsAllEdits() {
			var method = Fixture();
			var first = IL.Ldc(11);
			var unknown = IL.Ldarg(method, 0);
			var dispatch = OpCodes.Switch.ToInstruction(new[] { first });
			IL.SetBody(method, IL.Ldarg(method, 0), OpCodes.Brfalse.ToInstruction(unknown),
				IL.Ldc(0), OpCodes.Br.ToInstruction(dispatch), unknown, dispatch,
				IL.Ldc(33), IL.Op(OpCodes.Ret), first, IL.Op(OpCodes.Ret));
			var graph = new Blocks(method);
			var original = graph.MethodBlocks.GetAllBlocks();
			Assert.IsFalse(StateMachineTracer.TrySpecializeDispatch(graph));
			CollectionAssert.AreEqual(original, graph.MethodBlocks.GetAllBlocks());
			Assert.IsTrue(original.Any(b => b.LastInstr.OpCode == OpCodes.Switch));
		}

		[TestMethod]
		public void ClosedSwitchCycleIsLeftIntact() {
			var method = Fixture();
			var start = IL.Ldc(0);
			IL.SetBody(method, start, OpCodes.Switch.ToInstruction(new[] { start }), IL.Ldc(4), IL.Op(OpCodes.Ret));
			Assert.IsNull(StateMachineTracer.SpecializeFallback(method));
		}

		[TestMethod]
		public void OutOfRangeIndexKeepsDefaultAndStackBelowIndex() {
			var method = Fixture();
			var other = IL.Op(OpCodes.Pop);
			IL.SetBody(method, IL.Ldarg(method, 0), IL.Ldc(-1), OpCodes.Switch.ToInstruction(new[] { other }),
				IL.Op(OpCodes.Ret), other, IL.Ldc(0), IL.Op(OpCodes.Ret));
			Assert.AreEqual(22, Compile(method)(22));
		}
	}
}
