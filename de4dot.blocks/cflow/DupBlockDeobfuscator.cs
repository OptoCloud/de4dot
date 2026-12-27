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
using dnlib.DotNet.Emit;

namespace de4dot.blocks.cflow {
	// If a block is just a dup followed by a bcc, try to append the block
	// to all its sources. Will fix some SA assemblies.
	class DupBlockCflowDeobfuscator : BlockDeobfuscator {
		protected override bool Deobfuscate(Block block) {
			if (block.Instructions.Count != 2)
				return false;
			if (block.Instructions[0].OpCode.Code != Code.Dup)
				return false;
			if (!block.LastInstr.IsConditionalBranch() && block.LastInstr.OpCode.Code != Code.Switch)
				return false;

			// Preserve the shared test in a ?? expression. Duplicating it into
			// the null path separates the fallback from the value it replaces.
			var falsePath = block.LastInstr.OpCode.Code switch {
				Code.Brtrue or Code.Brtrue_S => block.FallThrough,
				Code.Brfalse or Code.Brfalse_S when block.Targets?.Count == 1 => block.Targets[0],
				_ => null
			};
			if (falsePath?.FirstInstr.OpCode.Code == Code.Pop && block.Sources.Count > 1 &&
				block.Sources.Exists(source => source.LastInstr.OpCode.Code == Code.Ldnull))
				return false;

			// A short-circuit comparison feeds a second test while its first
			// result stays live below the second value. Give it a named slot.
			if (falsePath != null && TryStoreComparison(block, falsePath))
				return true;

			bool modified = false;
			foreach (var source in new List<Block>(block.Sources)) {
				if (source.GetOnlyTarget() != block)
					continue;
				if (!source.CanAppend(block))
					continue;

				source.Append(block);
				modified = true;
			}
			return modified;
		}

		bool TryStoreComparison(Block test, Block zero) {
			if (test.Sources.Count != 2 || !test.Sources.TrueForAll(s => s.IsFallThrough() &&
				(s.LastInstr.OpCode.Code == Code.Ceq || s.LastInstr.IsLdcI4() && s.LastInstr.GetLdcI4Value() == 0)) ||
				!test.Sources.Exists(s => s.LastInstr.OpCode.Code == Code.Ceq) ||
				!zero.IsFallThrough() || zero.Instructions.Count != 1 || !zero.FirstInstr.IsLdcI4() ||
				zero.FirstInstr.GetLdcI4Value() != 0 || !zero.IsOnlySource(test))
				return false;
			var other = test.LastInstr.IsBrtrue() ? test.Targets![0] : test.FallThrough;
			var join = zero.FallThrough!;
			if (other == null || !other.IsOnlySource(test) || !other.IsFallThrough() || other.FallThrough != join ||
				join.Sources.Count != 2 || !join.FirstInstr.IsStloc() || join.Instructions.Count != 2 ||
				(!join.LastInstr.IsBrtrue() && !join.LastInstr.IsBrfalse()) ||
				zero.Parent != test.Parent || other.Parent != test.Parent || join.Parent != test.Parent ||
				blocks!.Locals.Count >= ushort.MaxValue)
				return false;
			// The second expression must not read or replace the saved stack slot.
			int depth = 0;
			foreach (var instr in other.Instructions) {
				instr.Instruction.CalculateStackUsage(out int pushes, out int pops);
				if (pops < 0 || pops > depth)
					return false;
				depth += pushes - pops;
			}
			if (depth != 1 || blocks.Method.Module == null)
				return false;
			var flag = new Local(blocks.Method.Module.CorLibTypes.Boolean);
			blocks.Locals.Add(flag);
			test.Replace(0, 1, OpCodes.Stloc.ToInstruction(flag));
			test.Insert(1, OpCodes.Ldloc.ToInstruction(flag));
			join.Insert(1, OpCodes.Ldloc.ToInstruction(flag));
			return true;
		}
	}
}
