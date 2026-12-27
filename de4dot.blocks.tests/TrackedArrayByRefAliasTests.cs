/*
    Copyright (C) 2011-2015 de4dot@gmail.com

    This file is part of de4dot.

    de4dot is free software: you can redistribute it and/or modify
    it under the terms of the GNU General Public License as published by
    the Free Software Foundation, either version 3 of the License, or
    (at your option) any later version.

    de4dot is distributed in the hope that it will be useful,
    but WITHOUT ANY WARRANTY; without even the implied warranty of
    MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
    GNU General Public License for more details.

    You should have received a copy of the GNU General Public License
    along with de4dot.  If not, see <http://www.gnu.org/licenses/>.
*/

using de4dot.blocks.cflow;
using dnlib.DotNet;
using dnlib.DotNet.Emit;

namespace de4dot.blocks.tests {
	/// <summary>
	///     A tracked array whose reference sits in a local or argument that has its address taken.
	///
	///     The managed pointer to that variable is a second way to reach the array: a callee handed
	///     <c>ref int[]</c> can store into it, and <c>ldind.ref</c> reads the reference back as a
	///     value the emulator no longer recognises as the tracked array. Neither route emulates a
	///     <c>stelem</c> on the tracked value, so another copy of the reference -- on the stack or in
	///     a second local -- would keep reporting the old elements as constants.
	///
	///     Each fixture is run for real first. The emulator may be less precise than the execution,
	///     but a constant it reports has to be the value the method actually returns.
	/// </summary>
	[TestClass]
	public sealed class TrackedArrayByRefAliasTests {
		sealed class Fixture {
			public ModuleDefUser Module = null!;
			public MethodDefUser Run = null!;
			public MethodDefUser Fill = null!;
			public Local Array = null!, Copy = null!, Pointer = null!, Other = null!;
			public Parameter ArrayArg => Run.Parameters[0];
		}

		static Fixture Create() {
			var f = new Fixture { Module = IL.Module() };
			var corlib = f.Module.CorLibTypes;
			new AssemblyDefUser("ByRefArray" + Guid.NewGuid().ToString("N"), new Version(1, 0)).Modules.Add(f.Module);
			var type = IL.AddType(f.Module);
			type.Attributes = TypeAttributes.Public;
			var int32Array = new SZArraySig(corlib.Int32);

			// static void Fill(ref int[] target) => target[0] = 5;
			f.Fill = new MethodDefUser("Fill", MethodSig.CreateStatic(corlib.Void, new ByRefSig(int32Array)),
				MethodAttributes.Public | MethodAttributes.Static) { Body = new CilBody() };
			type.Methods.Add(f.Fill);
			f.Fill.Parameters.UpdateParameterTypes();
			IL.SetBody(f.Fill, OpCodes.Ldarg.ToInstruction(f.Fill.Parameters[0]), IL.Op(OpCodes.Ldind_Ref),
				IL.Ldc(0), IL.Ldc(5), IL.Op(OpCodes.Stelem_I4), IL.Op(OpCodes.Ret));

			f.Run = new MethodDefUser("Run", MethodSig.CreateStatic(corlib.Int32, int32Array),
				MethodAttributes.Public | MethodAttributes.Static) { Body = new CilBody { InitLocals = true } };
			type.Methods.Add(f.Run);
			f.Run.Parameters.UpdateParameterTypes();
			f.Run.Body.Variables.Add(f.Array = new Local(int32Array));
			f.Run.Body.Variables.Add(f.Copy = new Local(int32Array));
			f.Run.Body.Variables.Add(f.Pointer = new Local(new ByRefSig(int32Array)));
			f.Run.Body.Variables.Add(f.Other = new Local(corlib.Int32));
			return f;
		}

		static int Execute(Fixture f) {
			using var bytes = new MemoryStream();
			f.Module.Write(bytes);
			var assembly = System.Reflection.Assembly.Load(bytes.ToArray());
			return (int)assembly.GetType("C")!.GetMethod("Run")!.Invoke(null, new object?[] { null })!;
		}

		static Value Emulate(Fixture f, bool fromFirstInstruction) {
			var emulator = new InstructionEmulator();
			emulator.Initialize(f.Run, fromFirstInstruction);
			var instrs = f.Run.Body.Instructions;
			for (int i = 0; i < instrs.Count - 1; i++)
				emulator.Emulate(instrs[i]);
			return emulator.Pop();
		}

		static bool IsKnown(Value value, out int result) {
			result = 0;
			if (value is Int32Value int32 && int32.AllBitsValid()) {
				result = int32.Value;
				return true;
			}
			return false;
		}

		/// <summary>
		///     Builds Run from <paramref name="body"/> plus <c>ret</c>, runs it, and emulates it both
		///     as a trace from the first instruction and as a partial trace.
		/// </summary>
		static void Check(int expected, bool mustStayKnown, Func<Fixture, Instruction[]> body) {
			var f = Create();
			IL.SetBody(f.Run, body(f).Concat(new[] { IL.Op(OpCodes.Ret) }).ToArray());
			Assert.AreEqual(expected, Execute(f), "the fixture itself");

			foreach (bool fromFirstInstruction in new[] { true, false }) {
				var value = Emulate(f, fromFirstInstruction);
				string mode = fromFirstInstruction ? "trace from the first instruction" : "partial trace";
				if (IsKnown(value, out int claimed))
					Assert.AreEqual(expected, claimed,
						$"{mode}: the emulator reports the constant {claimed}, but the method returns {expected}");
				else
					Assert.IsFalse(mustStayKnown, $"{mode}: expected the known constant {expected}, got {value}");
			}
		}

		[TestMethod]
		[DataRow(true)]
		[DataRow(false)]
		public void ReferenceConversionKeepsAnAlias(bool typeTest) =>
			Check(5, false, f => new[] {
				IL.Ldc(1), IL.Newarr(f.Module), IL.Op(OpCodes.Dup),
				(typeTest ? OpCodes.Isinst : OpCodes.Unbox_Any).ToInstruction(new TypeSpecUser(new SZArraySig(f.Module.CorLibTypes.Int32))),
				IL.Ldc(0), IL.Ldc(5), IL.Op(OpCodes.Stelem_I4),
				IL.Ldc(0), IL.Op(OpCodes.Ldelem_I4),
			});

		[TestMethod]
		public void ArrayStoredInAnotherArrayCanBeMutated() =>
			Check(5, false, f => new[] {
				IL.Ldc(1), IL.Newarr(f.Module), IL.Stloc(f.Array),
				IL.Ldc(1), OpCodes.Newarr.ToInstruction(new TypeSpecUser(new SZArraySig(f.Module.CorLibTypes.Int32))),
				IL.Op(OpCodes.Dup), IL.Ldc(0), IL.Ldloc(f.Array), IL.Op(OpCodes.Stelem_Ref),
				IL.Ldc(0), IL.Op(OpCodes.Ldelem_Ref), IL.Ldc(0), IL.Ldc(5), IL.Op(OpCodes.Stelem_I4),
				IL.Ldloc(f.Array), IL.Ldc(0), IL.Op(OpCodes.Ldelem_I4),
			});

		[TestMethod]
		public void UnboxedPointerCanChangeBoxContents() =>
			Check(5, false, f => new[] {
				IL.Ldc(0), OpCodes.Box.ToInstruction(f.Module.CorLibTypes.Int32.TypeDefOrRef), IL.Op(OpCodes.Dup),
				OpCodes.Unbox.ToInstruction(f.Module.CorLibTypes.Int32.TypeDefOrRef), IL.Ldc(5), IL.Op(OpCodes.Stind_I4),
				OpCodes.Unbox_Any.ToInstruction(f.Module.CorLibTypes.Int32.TypeDefOrRef),
			});

		// int[] a = new int[1]; int[] b = a; Fill(ref a); return b[0];
		[TestMethod]
		public void CalleeWritesThroughRefToTheLocalHoldingTheArray() =>
			Check(5, false, f => new[] {
				IL.Ldc(1), IL.Newarr(f.Module), IL.Stloc(f.Array),
				IL.Ldloc(f.Array), IL.Stloc(f.Copy),
				OpCodes.Ldloca.ToInstruction(f.Array), OpCodes.Call.ToInstruction(f.Fill),
				IL.Ldloc(f.Copy), IL.Ldc(0), IL.Op(OpCodes.Ldelem_I4),
			});

		[TestMethod]
		public void ReferenceReadBackThroughThePointerIsTheSameArray() =>
			Check(5, false, f => new[] {
				IL.Ldc(1), IL.Newarr(f.Module), IL.Op(OpCodes.Dup), IL.Stloc(f.Array),
				OpCodes.Ldloca.ToInstruction(f.Array), IL.Op(OpCodes.Ldind_Ref),
				IL.Ldc(0), IL.Ldc(5), IL.Op(OpCodes.Stelem_I4),
				IL.Ldc(0), IL.Op(OpCodes.Ldelem_I4),
			});

		[TestMethod]
		public void ArrayStoredAfterTheAddressWasTaken() =>
			Check(5, false, f => new[] {
				OpCodes.Ldloca.ToInstruction(f.Array), IL.Stloc(f.Pointer),
				IL.Ldc(1), IL.Newarr(f.Module), IL.Op(OpCodes.Dup), IL.Stloc(f.Array),
				IL.Ldloc(f.Pointer), IL.Op(OpCodes.Ldind_Ref),
				IL.Ldc(0), IL.Ldc(5), IL.Op(OpCodes.Stelem_I4),
				IL.Ldc(0), IL.Op(OpCodes.Ldelem_I4),
			});

		[TestMethod]
		public void CalleeWritesThroughRefToTheArgumentHoldingTheArray() =>
			Check(5, false, f => new[] {
				IL.Ldc(1), IL.Newarr(f.Module), IL.Op(OpCodes.Dup), OpCodes.Starg.ToInstruction(f.ArrayArg),
				OpCodes.Ldarga.ToInstruction(f.ArrayArg), OpCodes.Call.ToInstruction(f.Fill),
				IL.Ldc(0), IL.Op(OpCodes.Ldelem_I4),
			});

		[TestMethod]
		public void ArrayStoredIntoAnArgumentAfterItsAddressWasTaken() =>
			Check(5, false, f => new[] {
				OpCodes.Ldarga.ToInstruction(f.ArrayArg), IL.Stloc(f.Pointer),
				IL.Ldc(1), IL.Newarr(f.Module), IL.Op(OpCodes.Dup), OpCodes.Starg.ToInstruction(f.ArrayArg),
				IL.Ldloc(f.Pointer), OpCodes.Call.ToInstruction(f.Fill),
				IL.Ldc(0), IL.Op(OpCodes.Ldelem_I4),
			});

		// Taking the address of an unrelated local says nothing about the array: it stays tracked.
		[TestMethod]
		public void AddressOfAnotherLocalDoesNotForfeitTheArray() =>
			Check(7, true, f => new[] {
				IL.Ldc(1), IL.Newarr(f.Module), IL.Stloc(f.Array),
				IL.Ldloc(f.Array), IL.Ldc(0), IL.Ldc(7), IL.Op(OpCodes.Stelem_I4),
				OpCodes.Ldloca.ToInstruction(f.Other), IL.Ldc(3), IL.Op(OpCodes.Stind_I4),
				IL.Ldloc(f.Array), IL.Ldc(0), IL.Op(OpCodes.Ldelem_I4),
			});
	}
}
