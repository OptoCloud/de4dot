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

using System;
using System.Collections.Generic;
using System.Diagnostics;
using dnlib.DotNet;
using dnlib.DotNet.Emit;

namespace de4dot.blocks {
	public class Blocks {
		MethodDef method;
		IList<Local> locals = null!;
		MethodBlocks methodBlocks = null!;

		public MethodBlocks MethodBlocks => methodBlocks;
		public IList<Local> Locals => locals;
		public MethodDef Method => method;

		public Blocks(MethodDef method) {
			this.method = method;
			UpdateBlocks();
		}

		public void UpdateBlocks() {
			var body = method.Body;
			locals = body.Variables;
			methodBlocks = new InstructionListParser(body.Instructions, body.ExceptionHandlers).Parse();
		}

		IEnumerable<ScopeBlock> GetAllScopeBlocks(ScopeBlock scopeBlock) {
			var list = new List<ScopeBlock>();
			list.Add(scopeBlock);
			list.AddRange(scopeBlock.GetAllScopeBlocks());
			return list;
		}

		public int RemoveDeadBlocks() => new DeadBlocksRemover(methodBlocks).Remove();

		public void GetCode(out IList<Instruction> allInstructions, out IList<ExceptionHandler> allExceptionHandlers) =>
			new CodeGenerator(methodBlocks).GetCode(out allInstructions, out allExceptionHandlers);

		struct LocalVariableInfo {
			public Block block;
			public int index;
			public LocalVariableInfo(Block block, int index) {
				this.block = block;
				this.index = index;
			}
		}

		public int OptimizeLocals() {
			if (locals.Count == 0)
				return 0;

			var usedLocals = new Dictionary<Local, List<LocalVariableInfo>>();
			foreach (var block in methodBlocks.GetAllBlocks()) {
				for (int i = 0; i < block.Instructions.Count; i++) {
					var instr = block.Instructions[i];
					Local? local;
					switch (instr.OpCode.Code) {
					case Code.Ldloc:
					case Code.Ldloc_S:
					case Code.Ldloc_0:
					case Code.Ldloc_1:
					case Code.Ldloc_2:
					case Code.Ldloc_3:
					case Code.Stloc:
					case Code.Stloc_S:
					case Code.Stloc_0:
					case Code.Stloc_1:
					case Code.Stloc_2:
					case Code.Stloc_3:
						local = Instr.GetLocalVar(locals, instr);
						break;

					case Code.Ldloca_S:
					case Code.Ldloca:
						local = (Local)instr.Operand;
						break;

					default:
						local = null;
						break;
					}
					if (local == null)
						continue;

					if (!usedLocals.TryGetValue(local, out var list))
						usedLocals[local] = list = new List<LocalVariableInfo>();
					list.Add(new LocalVariableInfo(block, i));
					if (usedLocals.Count == locals.Count)
						return 0;
				}
			}

			int newIndex = -1;
			var newLocals = new List<Local>(usedLocals.Count);
			var newLocalsDict = new Dictionary<Local, bool>(usedLocals.Count);
			foreach (var local in usedLocals.Keys) {
				newIndex++;
				newLocals.Add(local);
				newLocalsDict[local] = true;
				foreach (var info in usedLocals[local])
					info.block.Instructions[info.index] = new Instr(OptimizeLocalInstr(info.block.Instructions[info.index], local, (uint)newIndex));
			}

			// We can't remove all locals. Locals that reference another assembly will
			// cause the CLR to load that assembly before the method is executed if it
			// hasn't been loaded yet. This is a side effect the program may depend on.
			// At least one program has this dependency and will crash if we remove the
			// unused local. This took a while to figure out...
			var keptAssemblies = new Dictionary<string, bool>(StringComparer.Ordinal);
			foreach (var local in locals) {
				if (newLocalsDict.ContainsKey(local))
					continue;
				var defAsm = local.Type.DefinitionAssembly;
				if (defAsm == null)
					continue;	// eg. fnptr
				if (defAsm == method.DeclaringType.Module.Assembly)
					continue;	// this assembly is always loaded
				if (defAsm.IsCorLib())
					continue;	// mscorlib is always loaded
				var asmName = defAsm.FullName;
				if (keptAssemblies.ContainsKey(asmName))
					continue;
				keptAssemblies[asmName] = true;
				newLocals.Add(local);
			}

			int numRemoved = locals.Count - newLocals.Count;
			locals.Clear();
			foreach (var local in newLocals)
				locals.Add(local);
			return numRemoved;
		}

		static Instruction OptimizeLocalInstr(Instr instr, Local local, uint newIndex) {
			switch (instr.OpCode.Code) {
			case Code.Ldloc:
			case Code.Ldloc_S:
			case Code.Ldloc_0:
			case Code.Ldloc_1:
			case Code.Ldloc_2:
			case Code.Ldloc_3:
				if (newIndex == 0)
					return OpCodes.Ldloc_0.ToInstruction();
				if (newIndex == 1)
					return OpCodes.Ldloc_1.ToInstruction();
				if (newIndex == 2)
					return OpCodes.Ldloc_2.ToInstruction();
				if (newIndex == 3)
					return OpCodes.Ldloc_3.ToInstruction();
				if (newIndex <= 0xFF)
					return OpCodes.Ldloc_S.ToInstruction(local);
				return OpCodes.Ldloc.ToInstruction(local);

			case Code.Stloc:
			case Code.Stloc_S:
			case Code.Stloc_0:
			case Code.Stloc_1:
			case Code.Stloc_2:
			case Code.Stloc_3:
				if (newIndex == 0)
					return OpCodes.Stloc_0.ToInstruction();
				if (newIndex == 1)
					return OpCodes.Stloc_1.ToInstruction();
				if (newIndex == 2)
					return OpCodes.Stloc_2.ToInstruction();
				if (newIndex == 3)
					return OpCodes.Stloc_3.ToInstruction();
				if (newIndex <= 0xFF)
					return OpCodes.Stloc_S.ToInstruction(local);
				return OpCodes.Stloc.ToInstruction(local);

			case Code.Ldloca_S:
			case Code.Ldloca:
				if (newIndex <= 0xFF)
					return OpCodes.Ldloca_S.ToInstruction(local);
				return OpCodes.Ldloca.ToInstruction(local);

			default:
				throw new ApplicationException("Invalid ld/st local instruction");
			}
		}

		public void RepartitionBlocks() {
			MergeNopBlocks();
			SplitSharedFallbacks();
			StructureOptionalBooleanCalls();
			InlineLoopResets();
			foreach (var scopeBlock in GetAllScopeBlocks(methodBlocks)) {
				try {
					scopeBlock.RepartitionBlocks();
				}
				catch (NullReferenceException) {
					//TODO: Send this message to the log
					Console.WriteLine("Null ref exception! Invalid metadata token in code? Method: {0:X8}: {1}", method.MDToken.Raw, method.FullName);
					return;
				}
			}
		}

		// When one arm advances the scan and the other restarts it, keep
		// the reset on the retry edge so both arms lead to the same test.
		void InlineLoopResets() {
			foreach (var reset in methodBlocks.GetAllBlocks()) {
				var code = reset.Instructions;
				if (!reset.IsFallThrough() || reset.Sources.Count != 2 || code.Count is not (2 or 4) ||
					(code.Count == 4 && ((!code[0].IsLdloc() && !code[0].IsLdarg()) || !code[1].IsStloc())) ||
					!reset.LastInstr.IsStloc() ||
					!code[code.Count - 2].IsLdcI4() || code[code.Count - 2].GetLdcI4Value() != 0)
					continue;
				var test = reset.FallThrough!;
				if (test.Parent != reset.Parent || test.Sources.Count != 2 || !test.IsConditionalBranch() ||
					!test.FirstInstr.IsLdloc())
					continue;
				var index = Instr.GetLocalVar(locals, reset.LastInstr);
				if (index == null || Instr.GetLocalVar(locals, test.FirstInstr) != index)
					continue;
				var step = test.Sources[0] == reset ? test.Sources[1] : test.Sources[0];
				if (step.Sources.Count != 1 || !step.IsFallThrough() || step.Parent != reset.Parent ||
					step.Instructions.Count != 4 || !step.FirstInstr.IsLdloc() || Instr.GetLocalVar(locals, step.FirstInstr) != index ||
					!step.Instructions[1].IsLdcI4() || step.Instructions[1].GetLdcI4Value() != 1 ||
					step.Instructions[2].OpCode.Code != Code.Add || !step.LastInstr.IsStloc() ||
					Instr.GetLocalVar(locals, step.LastInstr) != index)
					continue;
				var fork = step.Sources[0];
				if (!fork.IsConditionalBranch() || fork.Targets?.Count != 1 || fork.Parent != reset.Parent)
					continue;
				var retry = fork.FallThrough == step ? fork.Targets[0] : fork.FallThrough;
				if (retry != null && retry.Parent == reset.Parent && retry.IsOnlySource(fork) && retry.CanAppend(reset))
					retry.Append(reset);
			}
		}

		// Keep the receiver read conditional and single-use in A() || (field?.B() ?? false).
		// A shared flag lets the decompiler nest the guarded body without a jump over it.
		void StructureOptionalBooleanCalls() {
			static bool ReturnsBool(Instr instr) =>
				instr.OpCode.Code is Code.Call or Code.Callvirt &&
				instr.Operand is IMethod called && called.MethodSig?.RetType.ElementType == ElementType.Boolean;

			foreach (var guard in methodBlocks.GetAllBlocks()) {
				if (guard.Instructions.Count != 3 || guard.FirstInstr.OpCode.Code != Code.Ldsfld ||
					guard.Instructions[1].OpCode.Code != Code.Dup || guard.Sources.Count != 1 ||
					guard.Targets?.Count != 1 || guard.FallThrough == null ||
					(!guard.LastInstr.IsBrtrue() && !guard.LastInstr.IsBrfalse()))
					continue;
				var first = guard.Sources[0];
				if (first.Instructions.Count < 2 || !ReturnsBool(first.Instructions[first.Instructions.Count - 2]) ||
					first.Targets?.Count != 1 || first.FallThrough == null ||
					!(first.LastInstr.IsBrtrue() && first.FallThrough == guard ||
					  first.LastInstr.IsBrfalse() && first.Targets[0] == guard))
					continue;
				var success = first.LastInstr.IsBrtrue() ? first.Targets[0] : first.FallThrough;
				var missing = guard.LastInstr.IsBrtrue() ? guard.FallThrough : guard.Targets[0];
				var present = guard.LastInstr.IsBrtrue() ? guard.Targets[0] : guard.FallThrough;
				if (missing.Instructions.Count != 2 || !missing.FirstInstr.IsPop() ||
					!missing.LastInstr.IsLdcI4() || missing.LastInstr.GetLdcI4Value() != 0 ||
					!present.IsFallThrough() || !ReturnsBool(present.LastInstr) || !missing.IsFallThrough())
					continue;
				var test = missing.FallThrough!;
				if (test != present.FallThrough || test.Sources.Count != 2 || test.Instructions.Count != 1 ||
					test.Targets?.Count != 1 || !(test.LastInstr.IsBrfalse() && test.FallThrough == success ||
					test.LastInstr.IsBrtrue() && test.Targets[0] == success) ||
					first.Parent != guard.Parent || missing.Parent != guard.Parent || present.Parent != guard.Parent ||
					test.Parent != guard.Parent || test.Parent?.BaseBlocks?[0] == test || locals.Count >= ushort.MaxValue)
					continue;

				var flag = new Local(method.Module.CorLibTypes.Boolean);
				locals.Add(flag);
				first.Insert(first.Instructions.Count - 1, OpCodes.Stloc.ToInstruction(flag));
				first.Insert(first.Instructions.Count - 1, OpCodes.Ldloc.ToInstruction(flag));
				if (first.LastInstr.IsBrtrue())
					first.SetNewTarget(0, test);
				else
					first.SetNewFallThrough(test);
				missing.Add(new Instr(OpCodes.Stloc.ToInstruction(flag)));
				present.Add(new Instr(OpCodes.Stloc.ToInstruction(flag)));
				test.Insert(0, OpCodes.Ldloc.ToInstruction(flag));
			}
		}

		// An early arm and a later short-circuit test can share one assignment.
		// Give the isolated arm its own copy so both decisions can nest normally.
		void SplitSharedFallbacks() {
			int budget = 64;
			foreach (var arm in methodBlocks.GetAllBlocks()) {
				if (arm.Sources.Count != 3 || !arm.IsFallThrough() || arm.Parent == null ||
					arm.Instructions.Count > 16 || arm.Instructions.Count > budget || !arm.LastInstr.IsStloc())
					continue;
				var join = arm.FallThrough!;
				var local = Instr.GetLocalVar(Locals, arm.LastInstr);
				if (join.Parent != arm.Parent || join.Sources.Count < 3 || local == null ||
					!join.Sources.TrueForAll(b => b.Parent == arm.Parent && b.LastInstr.IsStloc() &&
						Instr.GetLocalVar(Locals, b.LastInstr) == local) ||
					!arm.Sources.TrueForAll(b => b.Parent == arm.Parent && b.IsConditionalBranch() && b.Targets?.Count == 1))
					continue;

				Block? isolated = null;
				foreach (var source in arm.Sources) {
					if (arm.Sources.Exists(other => other != source &&
						(other.FallThrough == source || other.Targets![0] == source ||
						 source.FallThrough == other || source.Targets![0] == other)))
						continue;
					if (isolated != null) {
						isolated = null;
						break;
					}
					isolated = source;
				}
				if (isolated == null || isolated.FallThrough == isolated.Targets![0])
					continue;
				var copy = new Block();
				arm.Parent.Add(copy);
				foreach (var instr in arm.Instructions)
					copy.Add(new Instr(instr.Instruction.Clone()));
				copy.SetNewFallThrough(join);
				if (isolated.FallThrough == arm)
					isolated.SetNewFallThrough(copy);
				else
					isolated.SetNewTarget(0, copy);
				budget -= arm.Instructions.Count;
			}
		}

		void MergeNopBlocks() {
			var allBlocks = methodBlocks.GetAllBlocks();

			var nopBlocks = new Dictionary<Block, bool>();
			foreach (var nopBlock in allBlocks) {
				if (nopBlock.IsNopBlock())
					nopBlocks[nopBlock] = true;
			}

			if (nopBlocks.Count == 0)
				return;

			for (int i = 0; i < 10; i++) {
				bool modified = false;

				foreach (var block in allBlocks) {
					Block? nopBlockTarget;

					nopBlockTarget = GetNopBlockTarget(nopBlocks, block, block.FallThrough);
					if (nopBlockTarget != null) {
						block.SetNewFallThrough(nopBlockTarget);
						modified = true;
					}

					if (block.Targets != null) {
						for (int targetIndex = 0; targetIndex < block.Targets.Count; targetIndex++) {
							nopBlockTarget = GetNopBlockTarget(nopBlocks, block, block.Targets[targetIndex]);
							if (nopBlockTarget == null)
								continue;
							block.SetNewTarget(targetIndex, nopBlockTarget);
							modified = true;
						}
					}
				}

				if (!modified)
					break;
			}

			foreach (var nopBlock in nopBlocks.Keys) {
				Debug.Assert(nopBlock.Parent != null);
				nopBlock.Parent.RemoveDeadBlock(nopBlock);
			}
		}

		static Block? GetNopBlockTarget(Dictionary<Block, bool> nopBlocks, Block source, Block? nopBlock) {
			if (nopBlock == null || !nopBlocks.ContainsKey(nopBlock) || source == nopBlock.FallThrough)
				return null;
			Debug.Assert(nopBlock.Parent?.BaseBlocks != null);
			if (nopBlock.Parent.BaseBlocks[0] == nopBlock)
				return null;
			Debug.Assert(nopBlock.FallThrough != null);
			var target = nopBlock.FallThrough;
			if (nopBlock.Parent != target.Parent)
				return null;
			return target;
		}
	}
}
