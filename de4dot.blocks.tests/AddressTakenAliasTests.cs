using de4dot.blocks.cflow;
using dnlib.DotNet;
using dnlib.DotNet.Emit;

namespace de4dot.blocks.tests {
	/// <summary>
	///     A local or argument whose address has been taken can change without a stloc/starg: through
	///     the pointer, wherever it was put. Each fixture assigns a constant after taking the
	///     address, writes a different value through the pointer, then reads the variable. Folding
	///     the read to the assigned constant changes the result.
	/// </summary>
	[TestClass]
	public sealed class AddressTakenAliasTests {
		sealed class Fixture {
			public ModuleDefUser Module = null!;
			public MethodDefUser Run = null!;
			public MethodDefUser Set = null!;
			public Local Real = null!, Int = null!, RealPtr = null!, IntPtr = null!;
			public Parameter RealArg => Run.Parameters[0];
			public Parameter Flag => Run.Parameters[1];
		}

		static Fixture Create() {
			var f = new Fixture { Module = IL.Module() };
			var corlib = f.Module.CorLibTypes;
			new AssemblyDefUser("Alias" + Guid.NewGuid().ToString("N"), new Version(1, 0)).Modules.Add(f.Module);
			var type = IL.AddType(f.Module);
			type.Attributes = TypeAttributes.Public;

			// static void Set(ref int target) => target = 5;
			f.Set = new MethodDefUser("Set", MethodSig.CreateStatic(corlib.Void, new ByRefSig(corlib.Int32)),
				MethodAttributes.Public | MethodAttributes.Static) { Body = new CilBody() };
			type.Methods.Add(f.Set);
			f.Set.Parameters.UpdateParameterTypes();
			IL.SetBody(f.Set, OpCodes.Ldarg.ToInstruction(f.Set.Parameters[0]), IL.Ldc(5),
				IL.Op(OpCodes.Stind_I4), IL.Op(OpCodes.Ret));

			f.Run = new MethodDefUser("Run", MethodSig.CreateStatic(corlib.Double, corlib.Double, corlib.Int32),
				MethodAttributes.Public | MethodAttributes.Static) { Body = new CilBody { InitLocals = true } };
			type.Methods.Add(f.Run);
			f.Run.Parameters.UpdateParameterTypes();
			f.Run.Body.Variables.Add(f.Real = new Local(corlib.Double));
			f.Run.Body.Variables.Add(f.Int = new Local(corlib.Int32));
			f.Run.Body.Variables.Add(f.RealPtr = new Local(new ByRefSig(corlib.Double)));
			f.Run.Body.Variables.Add(f.IntPtr = new Local(new ByRefSig(corlib.Int32)));
			return f;
		}

		static double Execute(Fixture f) {
			using var bytes = new MemoryStream();
			f.Module.Write(bytes);
			var assembly = System.Reflection.Assembly.Load(bytes.ToArray());
			return (double)assembly.GetType("C")!.GetMethod("Run")!.Invoke(null, new object[] { 0d, 1 })!;
		}

		static void Clean(Fixture f) {
			var blocks = new Blocks(f.Run);
			var cleaner = new BlocksCflowDeobfuscator();
			cleaner.Initialize(blocks);
			cleaner.Deobfuscate();
			blocks.GetCode(out var code, out var handlers);
			DotNetUtils.RestoreBody(f.Run, code, handlers);
		}

		/// <summary>Builds Run from <paramref name="body"/> (plus conv.r8; ret), cleans it and runs both.</summary>
		static Fixture Check(double expected, Func<Fixture, Instruction[]> body) {
			var f = Create();
			IL.SetBody(f.Run, body(f).Concat(new[] { IL.Op(OpCodes.Conv_R8), IL.Op(OpCodes.Ret) }).ToArray());
			Assert.AreEqual(expected, Execute(f), "before cleaning");
			Clean(f);
			Assert.AreEqual(expected, Execute(f), "after cleaning");
			return f;
		}

		static bool Has(Fixture f, Code code) => f.Run.Body.Instructions.Any(i => i.OpCode.Code == code);

		[TestMethod]
		public void StoreThroughPointerLocalReachesRealLocal() =>
			Check(6, f => new[] {
				OpCodes.Ldloca.ToInstruction(f.Real), IL.Stloc(f.RealPtr),
				OpCodes.Ldc_R8.ToInstruction(1d), IL.Stloc(f.Real),
				IL.Ldloc(f.RealPtr), OpCodes.Ldc_R8.ToInstruction(5d), IL.Op(OpCodes.Stind_R8),
				IL.Ldloc(f.Real), OpCodes.Ldc_R8.ToInstruction(1d), IL.Op(OpCodes.Add),
			});

		[TestMethod]
		public void StoreThroughPointerLocalReachesInt32Local() =>
			Check(6, f => new[] {
				OpCodes.Ldloca.ToInstruction(f.Int), IL.Stloc(f.IntPtr),
				IL.Ldc(1), IL.Stloc(f.Int),
				IL.Ldloc(f.IntPtr), IL.Ldc(5), IL.Op(OpCodes.Stind_I4),
				IL.Ldloc(f.Int), IL.Ldc(1), IL.Op(OpCodes.Add),
			});

		[TestMethod]
		public void StoreThroughPointerLocalReachesArgument() =>
			Check(6, f => new[] {
				OpCodes.Ldarga.ToInstruction(f.RealArg), IL.Stloc(f.RealPtr),
				OpCodes.Ldc_R8.ToInstruction(1d), OpCodes.Starg.ToInstruction(f.RealArg),
				IL.Ldloc(f.RealPtr), OpCodes.Ldc_R8.ToInstruction(5d), IL.Op(OpCodes.Stind_R8),
				OpCodes.Ldarg.ToInstruction(f.RealArg), OpCodes.Ldc_R8.ToInstruction(1d), IL.Op(OpCodes.Add),
			});

		[TestMethod]
		public void StoreThroughPointerLocalReachesInt32Argument() =>
			Check(6, f => new[] {
				OpCodes.Ldarga.ToInstruction(f.Flag), IL.Stloc(f.IntPtr),
				IL.Ldc(1), OpCodes.Starg.ToInstruction(f.Flag),
				IL.Ldloc(f.IntPtr), IL.Ldc(5), IL.Op(OpCodes.Stind_I4),
				OpCodes.Ldarg.ToInstruction(f.Flag), IL.Ldc(1), IL.Op(OpCodes.Add),
			});

		[TestMethod]
		public void CalleeWritingThroughStashedPointerIsSeen() =>
			Check(6, f => new[] {
				OpCodes.Ldloca.ToInstruction(f.Int), IL.Stloc(f.IntPtr),
				IL.Ldc(1), IL.Stloc(f.Int),
				IL.Ldloc(f.IntPtr), OpCodes.Call.ToInstruction(f.Set),
				IL.Ldloc(f.Int), IL.Ldc(1), IL.Op(OpCodes.Add),
			});

		[TestMethod]
		public void AddressTakenInEarlierBlockStillAliases() =>
			Check(6, f => {
				var store = IL.Ldc(1);
				return new[] {
					OpCodes.Ldloca.ToInstruction(f.Int), IL.Stloc(f.IntPtr),
					OpCodes.Ldarg.ToInstruction(f.RealArg), OpCodes.Ldc_R8.ToInstruction(0d),
					OpCodes.Beq.ToInstruction(store),
					IL.Ldc(9), IL.Stloc(f.Int),
					store, IL.Stloc(f.Int),
					IL.Ldloc(f.IntPtr), IL.Ldc(5), IL.Op(OpCodes.Stind_I4),
					IL.Ldloc(f.Int), IL.Ldc(1), IL.Op(OpCodes.Add),
				};
			});

		static bool SurvivesWrite(InstructionEmulator emu, Fixture f) {
			emu.SetLocal(f.Int, new Int32Value(1));
			emu.Emulate(IL.Ldloc(f.IntPtr));
			emu.Emulate(IL.Ldc(5));
			emu.Emulate(IL.Op(OpCodes.Stind_I4));
			return ((Int32Value)emu.GetLocal(f.Int)).AllBitsValid();
		}

		[TestMethod]
		public void ReinitializationSeesSameLengthBodyEdits() {
			var f = Create();
			IL.SetBody(f.Run, IL.Ldloc(f.IntPtr), IL.Stloc(f.IntPtr), OpCodes.Ldc_R8.ToInstruction(0d), IL.Op(OpCodes.Ret));
			var emu = new InstructionEmulator(f.Run);
			Assert.IsTrue(SurvivesWrite(emu, f));
			f.Run.Body.Instructions[0] = OpCodes.Ldloca.ToInstruction(f.Int);
			emu.Initialize(f.Run);
			Assert.IsFalse(SurvivesWrite(emu, f));
		}

		[TestMethod]
		public void GraphInitializationUsesTheLiveAddressLoads() {
			var f = Create();
			IL.SetBody(f.Run, OpCodes.Ldc_R8.ToInstruction(0d), IL.Op(OpCodes.Ret));
			var graph = new Blocks(f.Run);
			var entry = graph.MethodBlocks.GetAllBlocks()[0];
			entry.Insert(0, OpCodes.Ldloca.ToInstruction(f.Int));
			entry.Insert(1, IL.Stloc(f.IntPtr));
			var emu = new InstructionEmulator();
			emu.Initialize(graph, false);
			Assert.IsFalse(SurvivesWrite(emu, f));
			emu.Initialize(f.Run);
			Assert.IsTrue(SurvivesWrite(emu, f));
		}

		[TestMethod]
		public void EntryTraceOnlyInvalidatesAfterTheAddressEscapes() {
			var f = Create();
			IL.SetBody(f.Run, OpCodes.Ldloca.ToInstruction(f.Int), IL.Stloc(f.IntPtr), OpCodes.Ldc_R8.ToInstruction(0d), IL.Op(OpCodes.Ret));
			var emu = new InstructionEmulator();
			emu.Initialize(f.Run, true);
			Assert.IsTrue(SurvivesWrite(emu, f));
			emu.Emulate(f.Run.Body.Instructions[0]);
			emu.Emulate(f.Run.Body.Instructions[1]);
			Assert.IsFalse(SurvivesWrite(emu, f));
		}

		[TestMethod]
		public void AliasIntroducedOnlyInLiveGraphIsTracked() {
			var f = Create();
			var store = IL.Ldc(1);
			IL.SetBody(f.Run, IL.Op(OpCodes.Nop), OpCodes.Ldarg.ToInstruction(f.Flag),
				OpCodes.Brtrue.ToInstruction(store), IL.Ldc(9), IL.Stloc(f.Int),
				store, IL.Stloc(f.Int), IL.Ldloc(f.IntPtr), IL.Ldc(5), IL.Op(OpCodes.Stind_I4),
				IL.Ldloc(f.Int), IL.Ldc(1), IL.Op(OpCodes.Add), IL.Op(OpCodes.Conv_R8), IL.Op(OpCodes.Ret));
			var blocks = new Blocks(f.Run);
			var entry = blocks.MethodBlocks.GetAllBlocks()[0];
			entry.Insert(0, OpCodes.Ldloca.ToInstruction(f.Int));
			entry.Insert(1, IL.Stloc(f.IntPtr));
			Assert.IsFalse(Has(f, Code.Ldloca));
			var cleaner = new BlocksCflowDeobfuscator();
			cleaner.Initialize(blocks);
			cleaner.Deobfuscate();
			blocks.GetCode(out var code, out var handlers);
			DotNetUtils.RestoreBody(f.Run, code, handlers);
			Assert.AreEqual(6d, Execute(f));
		}

		[TestMethod]
		public void AddressTakenLocalStillFoldsWithoutInterveningWrite() {
			var f = Check(2, f => new[] {
				OpCodes.Ldloca.ToInstruction(f.Int), IL.Stloc(f.IntPtr),
				IL.Ldc(1), IL.Stloc(f.Int),
				IL.Ldloc(f.Int), IL.Ldc(1), IL.Op(OpCodes.Add),
			});
			Assert.IsFalse(Has(f, Code.Add), "the read should still fold: nothing wrote through the pointer");
		}

		[TestMethod]
		public void UnrelatedLocalStillFoldsAcrossPointerWrite() {
			var f = Check(2, f => new[] {
				OpCodes.Ldloca.ToInstruction(f.Real), IL.Stloc(f.RealPtr),
				IL.Ldc(1), IL.Stloc(f.Int),
				IL.Ldloc(f.RealPtr), OpCodes.Ldc_R8.ToInstruction(5d), IL.Op(OpCodes.Stind_R8),
				IL.Ldloc(f.Int), IL.Ldc(1), IL.Op(OpCodes.Add),
			});
			Assert.IsFalse(Has(f, Code.Add), "a local whose address is never taken cannot be aliased");
		}
	}
}
