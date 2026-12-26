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
using dnlib.DotNet;
using dnlib.DotNet.Emit;

namespace de4dot.blocks.cflow {
	public static partial class StateMachineTracer {
		// After specialization, the state may still feed its own next value.
		// Collect complete, nonthrowing integer expressions, then retain every
		// expression whose output can reach a use outside that set.
		internal static bool RemoveDispatchResidue(Blocks graph) {
			var slices = new List<(Block block, int start, int length, HashSet<Local> writes)>();
			var dependencies = new Dictionary<Local, HashSet<Local>>();
			var live = new HashSet<Local>();
			var blocks = graph.MethodBlocks.GetAllBlocks();

			Local? Integer(Instr instr) {
				var local = Instr.GetLocalVar(graph.Locals, instr);
				return local?.Type.ElementType is ElementType.I4 or ElementType.U4 ? local : null;
			}

			foreach (var block in blocks) {
				var code = block.Instructions;
				for (int end = code.Count - 1; end >= 0; end--) {
					var sink = code[end];
					if (sink.OpCode.Code is Code.Ldloca or Code.Ldloca_S && sink.Operand is Local address)
						live.Add(address);
					if (sink.IsLdloc() && Integer(sink) is Local read)
						live.Add(read);
					if (sink.OpCode.Code != Code.Pop && !sink.IsStloc()) continue;
					var writes = new HashSet<Local>();
					var reads = new HashSet<Local>();
					if (sink.IsStloc()) {
						if (Integer(sink) is not Local dest) continue;
						writes.Add(dest);
					}

					int need = 1, start = end;
					while (need > 0 && start > 0) {
						var instr = code[--start];
						if (instr.IsLdcI4()) need--;
						else if (instr.IsLdloc() && Integer(instr) is Local src) {
							reads.Add(src);
							need--;
						}
						else if (instr.IsStloc() && start > 0 && code[start - 1].OpCode.Code == Code.Dup &&
							Integer(instr) is Local copy) {
							writes.Add(copy);
							start--;
						}
						else if (instr.OpCode.Code is Code.Xor or Code.Mul or Code.Add or Code.Sub or Code.And or Code.Or)
							need++;
						else if (instr.OpCode.Code == Code.Rem_Un && start > 0 &&
							code[start - 1].IsLdcI4() && code[start - 1].GetLdcI4Value() != 0)
							start--; // Nonzero literal divisor. Only the dividend is still needed.
						else if (instr.OpCode.Code is not (Code.Conv_U4 or Code.Conv_I4))
							break;
					}
					if (need != 0) continue;
					slices.Add((block, start, end - start + 1, writes));
					foreach (var dest in writes) {
						if (!dependencies.TryGetValue(dest, out var inputs))
							dependencies.Add(dest, inputs = new HashSet<Local>());
						inputs.UnionWith(reads);
					}
					end = start;
				}
			}

			var pending = new Stack<Local>(live);
			while (pending.Count > 0) {
				if (!dependencies.TryGetValue(pending.Pop(), out var inputs)) continue;
				foreach (var input in inputs)
					if (live.Add(input)) pending.Push(input);
			}
			bool changed = false;
			// Slices are already in descending instruction order within each block.
			foreach (var slice in slices) {
				if (slice.writes.Overlaps(live)) continue;
				slice.block.Remove(slice.start, slice.length);
				changed = true;
			}
			return changed;
		}
	}
}
