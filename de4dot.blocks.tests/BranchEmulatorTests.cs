using de4dot.blocks.cflow;
using dnlib.DotNet;
using dnlib.DotNet.Emit;
using RuntimeEmit = System.Reflection.Emit;

namespace de4dot.blocks.tests {
	/// <summary>
	///     Checks <see cref="BranchEmulator"/> against branches executed by the runtime.
	/// </summary>
	[TestClass]
	public sealed class BranchEmulatorTests {
		sealed class Recorder : IBranchHandler {
			public int StackArgs;
			public bool Taken;
			public void HandleNormal(int stackArgs, bool isTaken) {
				StackArgs = stackArgs;
				Taken = isTaken;
			}
			public bool HandleSwitch(Int32Value switchIndex) => false;
		}

		static readonly (OpCode Emulated, RuntimeEmit.OpCode Runtime)[] Comparisons = {
			(OpCodes.Beq, RuntimeEmit.OpCodes.Beq), (OpCodes.Bne_Un, RuntimeEmit.OpCodes.Bne_Un),
			(OpCodes.Bge, RuntimeEmit.OpCodes.Bge), (OpCodes.Bge_Un, RuntimeEmit.OpCodes.Bge_Un),
			(OpCodes.Bgt, RuntimeEmit.OpCodes.Bgt), (OpCodes.Bgt_Un, RuntimeEmit.OpCodes.Bgt_Un),
			(OpCodes.Ble, RuntimeEmit.OpCodes.Ble), (OpCodes.Ble_Un, RuntimeEmit.OpCodes.Ble_Un),
			(OpCodes.Blt, RuntimeEmit.OpCodes.Blt), (OpCodes.Blt_Un, RuntimeEmit.OpCodes.Blt_Un),
			(OpCodes.Beq_S, RuntimeEmit.OpCodes.Beq), (OpCodes.Bne_Un_S, RuntimeEmit.OpCodes.Bne_Un),
			(OpCodes.Bge_S, RuntimeEmit.OpCodes.Bge), (OpCodes.Bge_Un_S, RuntimeEmit.OpCodes.Bge_Un),
			(OpCodes.Bgt_S, RuntimeEmit.OpCodes.Bgt), (OpCodes.Bgt_Un_S, RuntimeEmit.OpCodes.Bgt_Un),
			(OpCodes.Ble_S, RuntimeEmit.OpCodes.Ble), (OpCodes.Ble_Un_S, RuntimeEmit.OpCodes.Ble_Un),
			(OpCodes.Blt_S, RuntimeEmit.OpCodes.Blt), (OpCodes.Blt_Un_S, RuntimeEmit.OpCodes.Blt_Un),
		};

		static readonly (OpCode Emulated, RuntimeEmit.OpCode Runtime)[] Truths = {
			(OpCodes.Brtrue, RuntimeEmit.OpCodes.Brtrue), (OpCodes.Brfalse, RuntimeEmit.OpCodes.Brfalse),
			(OpCodes.Brtrue_S, RuntimeEmit.OpCodes.Brtrue), (OpCodes.Brfalse_S, RuntimeEmit.OpCodes.Brfalse),
		};

		static readonly int[] Ints = { int.MinValue, int.MinValue + 1, -1, 0, 1, 2, int.MaxValue - 1, int.MaxValue };
		static readonly long[] Longs = {
			long.MinValue, long.MinValue + 1, int.MinValue, -1, 0, 1, uint.MaxValue, 1L << 32, long.MaxValue - 1, long.MaxValue
		};
		static readonly double[] Doubles = {
			double.NaN, double.NegativeInfinity, -1, -0.0, 0.0, double.Epsilon, 1, double.PositiveInfinity
		};

		/// <summary>The decision, or null when the emulator declines to make one.</summary>
		static bool? Emulate(OpCode branch, params Value[] operands) {
			var method = IL.StaticMethod(IL.Module());
			var emulator = new InstructionEmulator(method);
			foreach (var operand in operands)
				emulator.Push(operand);
			var recorder = new Recorder();
			if (!new BranchEmulator(emulator, recorder).Emulate(new Instruction(branch)))
				return null;
			Assert.AreEqual(operands.Length, recorder.StackArgs);
			return recorder.Taken;
		}

		static Delegate Compile(RuntimeEmit.OpCode branch, Type delegateType, params Type[] parameters) {
			var method = new RuntimeEmit.DynamicMethod("Branch", typeof(bool), parameters);
			var il = method.GetILGenerator();
			var taken = il.DefineLabel();
			for (int i = 0; i < parameters.Length; i++)
				il.Emit(RuntimeEmit.OpCodes.Ldarg, (short)i);
			il.Emit(branch, taken);
			il.Emit(RuntimeEmit.OpCodes.Ldc_I4_0);
			il.Emit(RuntimeEmit.OpCodes.Ret);
			il.MarkLabel(taken);
			il.Emit(RuntimeEmit.OpCodes.Ldc_I4_1);
			il.Emit(RuntimeEmit.OpCodes.Ret);
			return method.CreateDelegate(delegateType);
		}

		static void CheckKnown<T>(T[] values, Func<T, Value> create) {
			foreach (var (emulated, runtime) in Comparisons) {
				var run = (Func<T, T, bool>)Compile(runtime, typeof(Func<T, T, bool>), typeof(T), typeof(T));
				foreach (var a in values)
					foreach (var b in values)
						Assert.AreEqual(run(a, b), Emulate(emulated, create(a), create(b)), $"{emulated}({a}, {b})");
			}
		}

		static void CheckKnownTruth<T>(T[] values, Func<T, Value> create) {
			foreach (var (emulated, runtime) in Truths) {
				var run = (Func<T, bool>)Compile(runtime, typeof(Func<T, bool>), typeof(T));
				foreach (var a in values)
					Assert.AreEqual(run(a), Emulate(emulated, create(a)), $"{emulated}({a})");
			}
		}

		[TestMethod]
		public void KnownOperandsMatchTheRuntime() {
			CheckKnown(Ints, a => new Int32Value(a));
			CheckKnown(Longs, a => new Int64Value(a));
			CheckKnown(Doubles, a => new Real8Value(a));
			CheckKnownTruth(Ints, a => new Int32Value(a));
			CheckKnownTruth(Longs, a => new Int64Value(a));
		}

		// A decision made from partly known operands must hold for every value they can stand for.
		static void CheckPartial<T>((Value Value, T[] Possible)[] operands) {
			foreach (var (emulated, runtime) in Comparisons) {
				var run = (Func<T, T, bool>)Compile(runtime, typeof(Func<T, T, bool>), typeof(T), typeof(T));
				foreach (var a in operands)
					foreach (var b in operands) {
						if (ReferenceEquals(a.Value, b.Value) || Emulate(emulated, a.Value, b.Value) is not bool taken)
							continue;
						foreach (var x in a.Possible)
							foreach (var y in b.Possible)
								Assert.AreEqual(run(x, y), taken, $"{emulated}({a.Value} as {x}, {b.Value} as {y})");
					}
			}
			foreach (var (emulated, runtime) in Truths) {
				var run = (Func<T, bool>)Compile(runtime, typeof(Func<T, bool>), typeof(T));
				foreach (var a in operands) {
					if (Emulate(emulated, a.Value) is not bool taken)
						continue;
					foreach (var x in a.Possible)
						Assert.AreEqual(run(x), taken, $"{emulated}({a.Value} as {x})");
				}
			}
		}

		[TestMethod]
		public void PartlyKnownOperandsNeverContradictTheRuntime() {
			uint[] masks32 = { 0, 1, 0x80000000, 0x80000001 };
			CheckPartial((
				from value in Ints
				from unknown in masks32
				select ((Value)new Int32Value(value, ~unknown),
					masks32.Select(bits => (int)(((uint)value & ~unknown) | (bits & unknown))).Distinct().ToArray())).ToArray());

			ulong[] masks64 = { 0, 1, 1UL << 63, 1UL << 63 | 1 };
			CheckPartial((
				from value in Longs
				from unknown in masks64
				select ((Value)new Int64Value(value, ~unknown),
					masks64.Select(bits => (long)(((ulong)value & ~unknown) | (bits & unknown))).Distinct().ToArray())).ToArray());
		}

		/// <summary>The returned value, or the type of the exception thrown instead.</summary>
		static object Execute(ModuleDef module) {
			using var bytes = new MemoryStream();
			module.Write(bytes);
			var assembly = System.Reflection.Assembly.Load(bytes.ToArray());
			try {
				return assembly.GetType("C")!.GetMethod("Run")!.Invoke(null, null)!;
			}
			catch (System.Reflection.TargetInvocationException ex) {
				return ex.InnerException!.GetType();
			}
		}

		/// <summary>
		///     Runs <c>return address ? 1 : 0</c> before and after cleanup, where the address is that
		///     of a struct's first field reached through a null pointer: <c>&amp;((S*)0)->First</c>.
		///     .NET Framework computes 0 and newer runtimes may throw. Cleanup must change neither.
		/// </summary>
		[TestMethod]
		[DataRow(true)]
		[DataRow(false)]
		public void FirstFieldAddressThroughANullPointerIsNull(bool branchIfTrue) {
			using var module = IL.Module();
			new AssemblyDefUser("Branch" + Guid.NewGuid().ToString("N"), new Version(1, 0)).Modules.Add(module);
			var structure = new TypeDefUser("", "S", module.CorLibTypes.GetTypeRef("System", "ValueType")) {
				Attributes = TypeAttributes.Public | TypeAttributes.SequentialLayout | TypeAttributes.Sealed,
			};
			var field = new FieldDefUser("First", new FieldSig(module.CorLibTypes.Int32), FieldAttributes.Public);
			structure.Fields.Add(field);
			module.Types.Add(structure);

			var type = IL.AddType(module);
			type.Attributes = TypeAttributes.Public;
			var method = new MethodDefUser("Run", MethodSig.CreateStatic(module.CorLibTypes.Int32),
				MethodAttributes.Public | MethodAttributes.Static) { Body = new CilBody() };
			type.Methods.Add(method);
			var target = IL.Ldc(branchIfTrue ? 1 : 0);
			IL.SetBody(method,
				IL.Ldc(0), IL.Op(OpCodes.Conv_U), OpCodes.Ldflda.ToInstruction(field),
				(branchIfTrue ? OpCodes.Brtrue : OpCodes.Brfalse).ToInstruction(target),
				IL.Ldc(branchIfTrue ? 0 : 1), IL.Op(OpCodes.Ret),
				target, IL.Op(OpCodes.Ret));

			var expected = Execute(module);
#if NETFRAMEWORK
			Assert.AreEqual(0, expected);
#endif
			var blocks = new Blocks(method);
			var cleaner = new BlocksCflowDeobfuscator();
			cleaner.Initialize(blocks);
			cleaner.Deobfuscate();
			blocks.GetCode(out var code, out var handlers);
			DotNetUtils.RestoreBody(method, code, handlers);
			Assert.AreEqual(expected, Execute(module));
		}

		[TestMethod]
		public void ReferencesProvenNonNullStillFold() {
			var method = IL.StaticMethod(IL.Module());
			var field = new FieldDefUser("F", new FieldSig(method.Module.CorLibTypes.Int32),
				FieldAttributes.Public | FieldAttributes.Static);
			method.DeclaringType.Fields.Add(field);
			foreach (var load in new[] {
				OpCodes.Ldsflda.ToInstruction(field), OpCodes.Ldftn.ToInstruction(method), OpCodes.Ldstr.ToInstruction(""),
			}) {
				var emulator = new InstructionEmulator(method);
				emulator.Emulate(load);
				var value = emulator.Pop();
				Assert.AreEqual(true, Emulate(OpCodes.Brtrue, value), load.ToString());
				Assert.AreEqual(false, Emulate(OpCodes.Brfalse, value), load.ToString());
			}
			Assert.AreEqual(false, Emulate(OpCodes.Brtrue, NullValue.Instance));
			Assert.AreEqual(true, Emulate(OpCodes.Brfalse, NullValue.Instance));
			Assert.AreEqual(true, Emulate(OpCodes.Beq, NullValue.Instance, NullValue.Instance));
			Assert.AreEqual(false, Emulate(OpCodes.Bne_Un, NullValue.Instance, NullValue.Instance));
		}
	}
}
