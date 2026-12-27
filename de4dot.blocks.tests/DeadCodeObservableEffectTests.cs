using de4dot.blocks.cflow;
using dnlib.DotNet;
using dnlib.DotNet.Emit;

namespace de4dot.blocks.tests {
	/// <summary>
	///     A discarded expression is only dead if evaluating it cannot be observed. Each case
	///     here is run before and after cleanup and must end the same way: same return value,
	///     or the same exception type.
	/// </summary>
	[TestClass]
	public sealed class DeadCodeObservableEffectTests {
		sealed class Fixture {
			public ModuleDefUser Module = null!;
			public MethodDefUser Run = null!;
			public TypeDefUser Host = null!;
			public FieldDefUser HolderValue = null!;
			public FieldDefUser PlainStatic = null!;
			public FieldDefUser InitStatic = null!;
			public FieldDefUser LogHit = null!;
			public FieldDefUser HostStatic = null!;
			public Local Unused = null!;
			public Local Pair = null!;
			public FieldDefUser PairLeft = null!;

			public Parameter Obj => Run.Parameters[0];
			public Parameter Array => Run.Parameters[1];
			public Parameter Int => Run.Parameters[2];
			public Parameter Double => Run.Parameters[3];
			public Parameter Pointer => Run.Parameters[4];
			public Parameter Holder => Run.Parameters[5];
		}

		static readonly object?[] Benign = { "text", new int[2], 1, 1.5d, IntPtr.Zero, null };

		static object?[] Args(int index, object? value) {
			var args = (object?[])Benign.Clone();
			args[index] = value;
			return args;
		}

		static FieldDefUser AddStatic(ModuleDef module, TypeDef type, string name) {
			var field = new FieldDefUser(name, new FieldSig(module.CorLibTypes.Int32),
				FieldAttributes.Public | FieldAttributes.Static);
			type.Fields.Add(field);
			return field;
		}

		static void AddStaticConstructor(ModuleDef module, TypeDef type, params Instruction[] body) {
			var cctor = new MethodDefUser(".cctor", MethodSig.CreateStatic(module.CorLibTypes.Void),
				MethodAttributes.Private | MethodAttributes.Static | MethodAttributes.HideBySig |
				MethodAttributes.SpecialName | MethodAttributes.RTSpecialName) { Body = new CilBody() };
			type.Methods.Add(cctor);
			IL.SetBody(cctor, body);
		}

		static Fixture Create() {
			var f = new Fixture { Module = IL.Module() };
			var module = f.Module;
			new AssemblyDefUser("DeadCode" + Guid.NewGuid().ToString("N"), new Version(1, 0)).Modules.Add(module);

			var holder = IL.AddType(module, "Holder");
			holder.Attributes = TypeAttributes.Public;
			f.HolderValue = new FieldDefUser("Value", new FieldSig(module.CorLibTypes.Int32), FieldAttributes.Public);
			holder.Fields.Add(f.HolderValue);

			var pair = new TypeDefUser("", "Pair", module.CorLibTypes.GetTypeRef("System", "ValueType")) {
				Attributes = TypeAttributes.Public | TypeAttributes.SequentialLayout | TypeAttributes.Sealed,
			};
			module.Types.Add(pair);
			f.PairLeft = new FieldDefUser("Left", new FieldSig(module.CorLibTypes.Int32), FieldAttributes.Public);
			pair.Fields.Add(f.PairLeft);

			var log = IL.AddType(module, "Log");
			log.Attributes = TypeAttributes.Public;
			f.LogHit = AddStatic(module, log, "Hit");

			var plain = IL.AddType(module, "Plain");
			plain.Attributes = TypeAttributes.Public;
			f.PlainStatic = AddStatic(module, plain, "Value");

			// No beforefieldinit: the initializer runs exactly at the first static access.
			var init = IL.AddType(module, "Init");
			init.Attributes = TypeAttributes.Public;
			f.InitStatic = AddStatic(module, init, "Value");
			AddStaticConstructor(module, init,
				IL.Ldc(1), OpCodes.Stsfld.ToInstruction(f.LogHit), IL.Op(OpCodes.Ret));

			f.Host = IL.AddType(module);
			f.Host.Attributes = TypeAttributes.Public;
			f.HostStatic = AddStatic(module, f.Host, "Own");
			AddStaticConstructor(module, f.Host,
				IL.Ldc(7), OpCodes.Stsfld.ToInstruction(f.HostStatic), IL.Op(OpCodes.Ret));

			var sig = MethodSig.CreateStatic(module.CorLibTypes.Int32,
				module.CorLibTypes.Object, new SZArraySig(module.CorLibTypes.Int32), module.CorLibTypes.Int32,
				module.CorLibTypes.Double, module.CorLibTypes.IntPtr, new ClassSig(holder));
			f.Run = new MethodDefUser("Run", sig, MethodAttributes.Public | MethodAttributes.Static) {
				Body = new CilBody { InitLocals = true },
			};
			f.Host.Methods.Add(f.Run);
			f.Run.Parameters.UpdateParameterTypes();
			f.Unused = f.Run.Body.Variables.Add(new Local(module.CorLibTypes.Int32));
			f.Pair = f.Run.Body.Variables.Add(new Local(new ValueTypeSig(pair)));
			return f;
		}

		static string Execute(ModuleDef module, object?[] args) {
			using var bytes = new MemoryStream();
			module.Write(bytes);
			var run = System.Reflection.Assembly.Load(bytes.ToArray()).GetType("C")!.GetMethod("Run")!;
			try {
				return "ret:" + run.Invoke(null, (object?[])args.Clone());
			}
			catch (System.Reflection.TargetInvocationException ex) {
				return ex.InnerException!.GetType().Name;
			}
		}

		static void Clean(MethodDef method) {
			var blocks = new Blocks(method);
			var cleaner = new BlocksCflowDeobfuscator();
			cleaner.Initialize(blocks);
			cleaner.Deobfuscate();
			blocks.GetCode(out var code, out var handlers);
			DotNetUtils.RestoreBody(method, code, handlers);
		}

		// Appends "ldc.i4.1; ret" unless the body already returns.
		static Fixture Build(Func<Fixture, Instruction[]> body) {
			var f = Create();
			var instructions = body(f).ToList();
			if (instructions.Count == 0 || instructions[instructions.Count - 1].OpCode.Code != Code.Ret) {
				instructions.Add(IL.Ldc(1));
				instructions.Add(IL.Op(OpCodes.Ret));
			}
			IL.SetBody(f.Run, instructions.ToArray());
			return f;
		}

		// A null expectation accepts whichever exception the runtime raises.
		static void Preserved(string? expected, object?[] args, Func<Fixture, Instruction[]> body) {
			var f = Build(body);
			using (f.Module) {
				string before = Execute(f.Module, args);
				if (expected == null)
					Assert.IsFalse(before.StartsWith("ret:"), "fixture does not show the effect");
				else
					Assert.AreEqual(expected, before, "fixture does not show the effect");
				expected = before;
				Clean(f.Run);
				Assert.AreEqual(expected, Execute(f.Module, args), "cleanup changed what the method does");
			}
		}

		// The pass must keep doing its job on expressions that cannot be observed.
		static void Removed(Func<Fixture, Instruction[]> body) {
			var f = Build(body);
			using (f.Module) {
				string expected = Execute(f.Module, Benign);
				Clean(f.Run);
				Assert.AreEqual(expected, Execute(f.Module, Benign));
				var left = string.Join("; ", f.Run.Body.Instructions.Select(i => i.OpCode.Name));
				Assert.AreEqual(2, f.Run.Body.Instructions.Count, left);
			}
		}

		static Instruction Arg(Parameter p) => OpCodes.Ldarg.ToInstruction(p);
		static readonly Instruction[] None = Array.Empty<Instruction>();

		[TestMethod]
		public void ArrayLengthOfNullStillThrows() =>
			Preserved("NullReferenceException", Args(1, null), f => new[] {
				Arg(f.Array), IL.Op(OpCodes.Ldlen), IL.Op(OpCodes.Pop) });

		[TestMethod]
		public void ElementLoadOutOfRangeStillThrows() =>
			Preserved("IndexOutOfRangeException", Args(2, 5), f => new[] {
				Arg(f.Array), Arg(f.Int), IL.Op(OpCodes.Ldelem_I4), IL.Op(OpCodes.Pop) });

		[TestMethod]
		public void ElementAddressOutOfRangeStillThrows() =>
			Preserved("IndexOutOfRangeException", Args(2, 5), f => new[] {
				Arg(f.Array), Arg(f.Int), OpCodes.Ldelema.ToInstruction(f.Module.CorLibTypes.Int32.TypeDefOrRef),
				IL.Op(OpCodes.Pop) });

		[TestMethod]
		public void FailingCastStillThrows() =>
			Preserved("InvalidCastException", Args(0, 5), f => new[] {
				Arg(f.Obj), OpCodes.Castclass.ToInstruction(f.Module.CorLibTypes.String.TypeDefOrRef),
				IL.Op(OpCodes.Pop) });

		[TestMethod]
		public void FailingUnboxStillThrows() =>
			Preserved("InvalidCastException", Benign, f => new[] {
				Arg(f.Obj), OpCodes.Unbox_Any.ToInstruction(f.Module.CorLibTypes.Int32.TypeDefOrRef),
				IL.Op(OpCodes.Pop) });

		[TestMethod]
		public void CheckedAdditionStillOverflows() =>
			Preserved("OverflowException", Args(2, int.MaxValue), f => new[] {
				Arg(f.Int), IL.Ldc(1), IL.Op(OpCodes.Add_Ovf), IL.Op(OpCodes.Pop) });

		[TestMethod]
		public void CheckedSubtractionStillOverflows() =>
			Preserved("OverflowException", Args(2, int.MinValue), f => new[] {
				Arg(f.Int), IL.Ldc(1), IL.Op(OpCodes.Sub_Ovf), IL.Op(OpCodes.Pop) });

		[TestMethod]
		public void CheckedMultiplicationStillOverflows() =>
			Preserved("OverflowException", Args(2, int.MaxValue), f => new[] {
				Arg(f.Int), IL.Ldc(2), IL.Op(OpCodes.Mul_Ovf), IL.Op(OpCodes.Pop) });

		[TestMethod]
		public void CheckedConversionStillOverflows() =>
			Preserved("OverflowException", Args(2, 256), f => new[] {
				Arg(f.Int), IL.Op(OpCodes.Conv_Ovf_U1), IL.Op(OpCodes.Pop) });

		[TestMethod]
		public void FiniteCheckStillThrows() =>
			Preserved(null, Args(3, double.NaN), f => new[] {
				Arg(f.Double), IL.Op(OpCodes.Ckfinite), IL.Op(OpCodes.Pop) });

		[TestMethod]
		public void FieldLoadThroughNullStillThrows() =>
			Preserved("NullReferenceException", Benign, f => new[] {
				Arg(f.Holder), OpCodes.Ldfld.ToInstruction(f.HolderValue), IL.Op(OpCodes.Pop) });

		[TestMethod]
		public void FieldAddressThroughNullStillThrows() =>
			Preserved("NullReferenceException", Benign, f => new[] {
				Arg(f.Holder), OpCodes.Ldflda.ToInstruction(f.HolderValue), IL.Op(OpCodes.Pop) });

		[TestMethod]
		public void IndirectLoadThroughNullStillThrows() =>
			Preserved("NullReferenceException", Benign, f => new[] {
				Arg(f.Pointer), IL.Op(OpCodes.Ldind_I4), IL.Op(OpCodes.Pop) });

		[TestMethod]
		public void VirtualFunctionLookupOnNullStillThrows() =>
			Preserved("NullReferenceException", Args(0, null), f => new[] {
				Arg(f.Obj),
				OpCodes.Ldvirtftn.ToInstruction(new MemberRefUser(f.Module, "ToString",
					MethodSig.CreateInstance(f.Module.CorLibTypes.String), f.Module.CorLibTypes.Object.TypeDefOrRef)),
				IL.Op(OpCodes.Pop) });

		[TestMethod]
		public void NegativeArrayLengthStillThrows() =>
			Preserved("OverflowException", Args(2, -1), f => new[] {
				Arg(f.Int), IL.Newarr(f.Module), IL.Op(OpCodes.Pop) });

		[TestMethod]
		public void StaticFieldLoadStillRunsTheTypeInitializer() =>
			Preserved("ret:1", Benign, f => new[] {
				OpCodes.Ldsfld.ToInstruction(f.InitStatic), IL.Op(OpCodes.Pop),
				OpCodes.Ldsfld.ToInstruction(f.LogHit), IL.Op(OpCodes.Ret) });

		[TestMethod]
		public void StaticFieldAddressStillRunsTheTypeInitializer() =>
			Preserved("ret:1", Benign, f => new[] {
				OpCodes.Ldsflda.ToInstruction(f.InitStatic), IL.Op(OpCodes.Pop),
				OpCodes.Ldsfld.ToInstruction(f.LogHit), IL.Op(OpCodes.Ret) });

		[TestMethod]
		public void StoreToUnreadLocalKeepsThrowingOperand() =>
			Preserved("NullReferenceException", Args(1, null), f => new[] {
				Arg(f.Array), IL.Op(OpCodes.Ldlen), IL.Op(OpCodes.Conv_I4), IL.Stloc(f.Unused) });

		[TestMethod]
		public void StoreToUnreadLocalKeepsTypeInitializer() =>
			Preserved("ret:1", Benign, f => new[] {
				OpCodes.Ldsfld.ToInstruction(f.InitStatic), IL.Stloc(f.Unused),
				OpCodes.Ldsfld.ToInstruction(f.LogHit), IL.Op(OpCodes.Ret) });

		[TestMethod]
		public void VolatileReadRemainsExecutable() =>
			Preserved("ret:1", Benign, f => new[] {
				IL.Op(OpCodes.Volatile), OpCodes.Ldsfld.ToInstruction(f.PlainStatic), IL.Op(OpCodes.Pop) });

		[TestMethod]
		public void PureArithmeticIsRemoved() =>
			Removed(f => new[] { Arg(f.Int), IL.Ldc(3), IL.Op(OpCodes.Add), IL.Op(OpCodes.Pop) });

		[TestMethod]
		public void StoreOfPureValueToUnreadLocalIsRemoved() =>
			Removed(f => new[] { Arg(f.Int), IL.Ldc(3), IL.Op(OpCodes.Xor), IL.Stloc(f.Unused) });

		[TestMethod]
		public void ConstantSizedArrayIsRemoved() =>
			Removed(f => new[] { IL.Ldc(4), IL.Newarr(f.Module), IL.Op(OpCodes.Pop) });

		[TestMethod]
		public void StaticFieldOfTypeWithoutInitializerIsRemoved() =>
			Removed(f => new[] { OpCodes.Ldsfld.ToInstruction(f.PlainStatic), IL.Op(OpCodes.Pop) });

		[TestMethod]
		public void DiscardedVolatileReadStillHasAcquireSemantics() {
			var f = Build(f => new[] {
				IL.Op(OpCodes.Volatile), OpCodes.Ldsfld.ToInstruction(f.PlainStatic), IL.Op(OpCodes.Pop) });
			using (f.Module) {
				Clean(f.Run);
				var code = f.Run.Body.Instructions;
				Assert.AreEqual(Code.Volatile, code[0].OpCode.Code);
				Assert.AreEqual(Code.Ldsfld, code[1].OpCode.Code);
			}
		}

		[TestMethod]
		public void PinnedLocalRetainsBothPinAndRelease() {
			var f = Build(f => {
				var pin = f.Run.Body.Variables.Add(new Local(new PinnedSig(f.Array.Type)));
				return new[] {
					Arg(f.Array), IL.Stloc(pin), IL.Op(OpCodes.Ldnull), IL.Stloc(pin),
				};
			});
			using (f.Module) {
				Clean(f.Run);
				Assert.AreEqual(2, f.Run.Body.Instructions.Count(i => i.IsStloc()));
			}
		}

		[TestMethod]
		public void OwnStaticFieldIsRemoved() =>
			Removed(f => new[] { OpCodes.Ldsfld.ToInstruction(f.HostStatic), IL.Op(OpCodes.Pop) });

		[TestMethod]
		public void FieldOfLocalStructIsRemoved() =>
			Removed(f => new[] {
				OpCodes.Ldloca.ToInstruction(f.Pair), OpCodes.Ldfld.ToInstruction(f.PairLeft), IL.Op(OpCodes.Pop) });

		[TestMethod]
		public void IndirectLoadOfArgumentAddressIsRemoved() =>
			Removed(f => new[] {
				OpCodes.Ldarga.ToInstruction(f.Int), IL.Op(OpCodes.Ldind_I4), IL.Op(OpCodes.Pop) });

		[TestMethod]
		public void NullTestOnCastIsRemoved() =>
			Removed(f => new[] {
				Arg(f.Obj), OpCodes.Isinst.ToInstruction(f.Module.CorLibTypes.String.TypeDefOrRef),
				IL.Op(OpCodes.Pop) });
	}
}
