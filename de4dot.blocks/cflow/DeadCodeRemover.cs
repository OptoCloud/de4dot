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

using System.Collections.Generic;
using dnlib.DotNet;
using dnlib.DotNet.Emit;

namespace de4dot.blocks.cflow {
	// Removes dead code that is the result of one of our optimizations, or created by the
	// obfuscator.
	class DeadCodeRemover : BlockDeobfuscator {
		List<int> allDeadInstructions = new List<int>();
		InstructionExpressionFinder instructionExpressionFinder = new InstructionExpressionFinder();

		// A null-conditional path can push null just to discard it at the
		// next join. Other incoming paths still need to pop their own value.
		static bool RemoveDiscardedNull(Block block) {
			if (!block.IsFallThrough() || block.LastInstr.OpCode.Code != Code.Ldnull)
				return false;
			var join = block.FallThrough!;
			if (join == block || join.Parent == null || join.Parent != block.Parent || join.FirstInstr.OpCode.Code != Code.Pop)
				return false;

			Block next;
			if (join.Instructions.Count == 1) {
				if (join.FallThrough == null || join.FallThrough.Parent != join.Parent)
					return false;
				next = join.FallThrough;
			}
			else {
				// Keep one copy of the continuation, including its outgoing edges.
				next = new Block { FallThrough = join.FallThrough, Targets = join.Targets };
				next.Instructions.AddRange(join.Instructions.GetRange(1, join.Instructions.Count - 1));
				join.Parent.Add(next);
				next.UpdateSources();
				join.ReplaceLastInstrsWithBranch(join.Instructions.Count - 1, next);
			}
			block.ReplaceLastInstrsWithBranch(1, next);
			return true;
		}

		protected override bool Deobfuscate(Block block) {
			if (RemoveDiscardedNull(block))
				return true;

			allDeadInstructions.Clear();

			bool modified = false;
			var instructions = block.Instructions;
			for (int i = 0; i < instructions.Count; i++) {
				var instr = instructions[i];
				switch (instr.OpCode.Code) {
				case Code.Nop:
					// The NOP is recreated if the block is empty so don't remove it if it's
					// the only instruction.
					if (instructions.Count > 1)
						allDeadInstructions.Add(i);
					break;

				case Code.Dup:
					if (i + 1 >= instructions.Count)
						break;
					if (instructions[i + 1].OpCode.Code != Code.Pop)
						break;
					allDeadInstructions.Add(i);
					allDeadInstructions.Add(i + 1);
					i++;
					break;

				case Code.Leave:
				case Code.Leave_S:
				case Code.Endfinally:
				case Code.Pop:
					instructionExpressionFinder.Initialize(block, false);
					if (!instructionExpressionFinder.Find(i))
						continue;
					if (!OkInstructions(block, instructionExpressionFinder.DeadInstructions))
						continue;
					allDeadInstructions.AddRange(instructionExpressionFinder.DeadInstructions);
					break;

				default:
					break;
				}
			}

			if (allDeadInstructions.Count > 0) {
				block.Remove(allDeadInstructions);
				modified = true;
			}

			return modified;
		}

		bool OkInstructions(Block block, IEnumerable<int> indexes) {
			foreach (var index in indexes) {
				var instr = block.Instructions[index];
				switch (instr.OpCode.Code) {
				case Code.Div:
				case Code.Div_Un:
				case Code.Rem:
				case Code.Rem_Un:
					// Floating-point division and remainder do not throw on zero.
					// Integer operations still need a nonzero divisor, and signed
					// min / -1 can overflow even when the result is discarded.
					if (index == 0) return false;
					var operand = block.Instructions[index - 1];
					if (instr.OpCode.Code is Code.Div or Code.Rem &&
						operand.OpCode.Code is Code.Ldc_R4 or Code.Ldc_R8)
						break;
					if (!operand.IsLdcI4()) return false;
					int divisor = operand.GetLdcI4Value();
					if (divisor == 0 || (divisor == -1 && instr.OpCode.Code is Code.Div or Code.Rem))
						return false;
					break;
				case Code.Ldfld:
				case Code.Ldflda:
				case Code.Ldind_I:
				case Code.Ldind_I1:
				case Code.Ldind_I2:
				case Code.Ldind_I4:
				case Code.Ldind_I8:
				case Code.Ldind_R4:
				case Code.Ldind_R8:
				case Code.Ldind_Ref:
				case Code.Ldind_U1:
				case Code.Ldind_U2:
				case Code.Ldind_U4:
				case Code.Ldobj:
					// A null or invalid address faults even when the value is discarded.
					if (index == 0 || !IsValidAddress(block.Instructions[index - 1]))
						return false;
					break;
				case Code.Ldsfld:
				case Code.Ldsflda:
					if (!IsInitialized(instr.Operand as IField))
						return false;
					break;
				case Code.Newarr:
					// A negative length throws.
					if (index == 0 || !block.Instructions[index - 1].IsLdcI4() ||
						block.Instructions[index - 1].GetLdcI4Value() < 0)
						return false;
					break;
				case Code.Add:
				case Code.And:
				case Code.Arglist:
				case Code.Beq:
				case Code.Beq_S:
				case Code.Bge:
				case Code.Bge_S:
				case Code.Bge_Un:
				case Code.Bge_Un_S:
				case Code.Bgt:
				case Code.Bgt_S:
				case Code.Bgt_Un:
				case Code.Bgt_Un_S:
				case Code.Ble:
				case Code.Ble_S:
				case Code.Ble_Un:
				case Code.Ble_Un_S:
				case Code.Blt:
				case Code.Blt_S:
				case Code.Blt_Un:
				case Code.Blt_Un_S:
				case Code.Bne_Un:
				case Code.Bne_Un_S:
				case Code.Box:
				case Code.Br:
				case Code.Br_S:
				case Code.Break:
				case Code.Brfalse:
				case Code.Brfalse_S:
				case Code.Brtrue:
				case Code.Brtrue_S:
				case Code.Ceq:
				case Code.Cgt:
				case Code.Cgt_Un:
				case Code.Clt:
				case Code.Clt_Un:
				case Code.Constrained:
				case Code.Conv_I:
				case Code.Conv_I1:
				case Code.Conv_I2:
				case Code.Conv_I4:
				case Code.Conv_I8:
				case Code.Conv_R4:
				case Code.Conv_R8:
				case Code.Conv_R_Un:
				case Code.Conv_U:
				case Code.Conv_U1:
				case Code.Conv_U2:
				case Code.Conv_U4:
				case Code.Conv_U8:
				case Code.Dup:
				case Code.Endfilter:
				case Code.Endfinally:
				case Code.Isinst:
				case Code.Jmp:
				case Code.Ldarg:
				case Code.Ldarg_0:
				case Code.Ldarg_1:
				case Code.Ldarg_2:
				case Code.Ldarg_3:
				case Code.Ldarg_S:
				case Code.Ldarga:
				case Code.Ldarga_S:
				case Code.Ldc_I4:
				case Code.Ldc_I4_0:
				case Code.Ldc_I4_1:
				case Code.Ldc_I4_2:
				case Code.Ldc_I4_3:
				case Code.Ldc_I4_4:
				case Code.Ldc_I4_5:
				case Code.Ldc_I4_6:
				case Code.Ldc_I4_7:
				case Code.Ldc_I4_8:
				case Code.Ldc_I4_M1:
				case Code.Ldc_I4_S:
				case Code.Ldc_I8:
				case Code.Ldc_R4:
				case Code.Ldc_R8:
				case Code.Ldftn:
				case Code.Ldloc:
				case Code.Ldloc_0:
				case Code.Ldloc_1:
				case Code.Ldloc_2:
				case Code.Ldloc_3:
				case Code.Ldloc_S:
				case Code.Ldloca:
				case Code.Ldloca_S:
				case Code.Ldnull:
				case Code.Ldstr:
				case Code.Ldtoken:
				case Code.Leave:
				case Code.Leave_S:
				case Code.Localloc:
				case Code.Mkrefany:
				case Code.Mul:
				case Code.Neg:
				case Code.Nop:
				case Code.Not:
				case Code.Or:
				case Code.Pop:
				case Code.Readonly:
				case Code.Refanytype:
				case Code.Ret:
				case Code.Rethrow:
				case Code.Shl:
				case Code.Shr:
				case Code.Shr_Un:
				case Code.Sizeof:
				case Code.Sub:
				case Code.Switch:
				case Code.Tailcall:
				case Code.Throw:
				case Code.Unaligned:
				case Code.Xor:
					break;

				// Not listed, so kept: checked arithmetic and conversions, casts and unboxing,
				// ckfinite, array element and length loads, ldvirtftn and refanyval all throw
				// on some operand.
				case Code.Volatile: // A discarded volatile read still has acquire semantics.
				case Code.Call:
				case Code.Calli:
				case Code.Callvirt:
				case Code.Cpblk:
				case Code.Cpobj:
				case Code.Initblk:
				case Code.Initobj:
				case Code.Newobj:
				case Code.Starg:
				case Code.Starg_S:
				case Code.Stelem:
				case Code.Stelem_I:
				case Code.Stelem_I1:
				case Code.Stelem_I2:
				case Code.Stelem_I4:
				case Code.Stelem_I8:
				case Code.Stelem_R4:
				case Code.Stelem_R8:
				case Code.Stelem_Ref:
				case Code.Stfld:
				case Code.Stind_I:
				case Code.Stind_I1:
				case Code.Stind_I2:
				case Code.Stind_I4:
				case Code.Stind_I8:
				case Code.Stind_R4:
				case Code.Stind_R8:
				case Code.Stind_Ref:
				case Code.Stloc:
				case Code.Stloc_0:
				case Code.Stloc_1:
				case Code.Stloc_2:
				case Code.Stloc_3:
				case Code.Stloc_S:
				case Code.Stobj:
				case Code.Stsfld:
				default:
					return false;
				}
			}

			return true;
		}

		// The address of a local, an argument or a static field is never null.
		static bool IsValidAddress(Instr instr) =>
			instr.OpCode.Code is Code.Ldloca or Code.Ldloca_S or Code.Ldarga or Code.Ldarga_S or Code.Ldsflda;

		// A static field access can be the first one to its type, which runs the type
		// initializer. It is only dead if there is none to run, or it has already started
		// because this method is a static member of that same precisely initialized type.
		bool IsInitialized(IField? field) {
			var type = field?.DeclaringType as TypeDef ?? field?.ResolveFieldDef()?.DeclaringType;
			if (type == null)
				return false;
			if (type.FindStaticConstructor() == null)
				return true;
			if (type.HasGenericParameters || field!.DeclaringType != type)
				return false;
			var method = blocks?.Method;
			return method != null && method.DeclaringType == type && method.IsStatic &&
				(method.IsStaticConstructor || !type.IsBeforeFieldInit);
		}

		class InstructionExpressionFinder {
			List<int> deadInstructions = new List<int>();
			Block block = null!;
			bool methodHasReturnValue;

			public List<int> DeadInstructions => deadInstructions;

			public void Initialize(Block block, bool methodHasReturnValue) {
				deadInstructions.Clear();
				this.block = block;
				this.methodHasReturnValue = methodHasReturnValue;
			}

			public bool Find(int index) => Find(ref index, true);

			bool Find(ref int index, bool addIt) {
				if (index < 0)
					return false;

				var startInstr = block.Instructions[index];
				CalculateStackUsage(startInstr.Instruction, false, out int startInstrPushes, out int startInstrPops);

				// Don't add it if it clears the stack (eg. leave)
				if (addIt && startInstrPops >= 0)
					AddIndex(index);

				if (startInstrPops == 0)
					return true;

				while (index > 0) {
					var instr = block.Instructions[index - 1];
					if (startInstrPops == 0 && instr.OpCode.OpCodeType != OpCodeType.Prefix)
						break;

					CalculateStackUsage(instr.Instruction, methodHasReturnValue, out int pushes, out int pops);
					if (pops < 0)
						break;	// eg. leave
					index--;

					if (pops > 0) {	// if instr uses any args
						bool otherExpr = pops > 0 && pushes == 0;
						if (!Find(ref index, addIt && !otherExpr))
							break;
					}
					else if (pushes != 0 || pops != 0 || instr.OpCode.OpCodeType == OpCodeType.Prefix) {
						// A prefix left behind would apply to whatever instruction follows.
						if (addIt)
							AddIndex(index);
					}
					if (pushes > 0 && startInstrPops >= 0) {
						if (pushes > startInstrPops)
							return false;
						startInstrPops -= pushes;
					}
				}

				return startInstrPops <= 0;
			}

			void AddIndex(int index) => deadInstructions.Add(index);
		}

		static void CalculateStackUsage(Instruction instr, bool methodHasReturnValue, out int pushes, out int pops) =>
			instr.CalculateStackUsage(false, out pushes, out pops);
	}
}
