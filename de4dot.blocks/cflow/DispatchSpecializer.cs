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
		// Work on a detached graph. The caller keeps its existing fallback if
		// the generated body fails any of the checks after ordinary cleanup.
		public static Blocks? SpecializeFallback(MethodDef method) {
			var graph = new Blocks(method);
			// The normalized input can still have constant branch guards. Discard
			// only their impossible arms before exploring both sides of runtime tests.
			var branches = new BlockCflowDeobfuscator { SuppressDispatchResolution = true };
			branches.DeobfuscateBegin(graph);
			branches.Deobfuscate(graph.MethodBlocks.GetAllBlocks());
			if (!TrySpecializeAndClean(graph)) return null;
			graph.RepartitionBlocks();
			graph.GetCode(out var code, out var handlers);
			if (handlers.Count != method.Body.ExceptionHandlers.Count ||
				!dnlib.DotNet.Writer.MaxStackCalculator.GetMaxStack(code, handlers, out _) ||
				HasClosedBranch(graph) || Trace(graph, method).Verdict != StateMachineTracerResult.ExitReachable)
				return null;
			return graph;
		}

		// Run the ordinary block passes without the caller's custom resolvers.
		// The discarded state chains only become local after blocks merge.
		public static bool TrySpecializeAndClean(Blocks graph) {
			if (!TrySpecializeDispatch(graph)) return false;
			var cleanup = new BlocksCflowDeobfuscator();
			cleanup.Initialize(graph);
			cleanup.Deobfuscate();
			if (RemoveDispatchResidue(graph))
				cleanup.Deobfuscate();
			return true;
		}

		/// <summary>
		/// Build a separate acyclic graph for a rejected dispatch rewrite. Keep every
		/// computation and conditional, replacing only known switch instructions by
		/// a pop and the selected edge. Commit only after every path succeeds.
		/// </summary>
		public static bool TrySpecializeDispatch(Blocks blocks) {
			var method = blocks.Method;
			var root = blocks.MethodBlocks;
			var all = root.GetAllBlocks();
			if (all.Count == 0 || all.Count > 512 || root.BaseBlocks == null ||
				method.Body.Variables.Count > 256)
				return false;

			// A finally runs on both exceptional and ordinary exits. Analyze its
			// entry independently, without inheriting a particular leave's locals.
			var handlers = new List<Block>();
			foreach (var scope in root.GetAllScopeBlocks()) {
				if (scope is not TryHandlerBlock handler) continue;
				if (handler.HandlerType != ExceptionHandlerType.Finally) return false;
				var body = handler.HandlerBlock.GetAllBlocks();
				if (body.Count == 0) return false;
				handlers.Add(body[0]);
			}
			int originalSize = 0;
			var addressed = new HashSet<Local>();
			var args = new HashSet<Parameter>();
			foreach (var block in all) {
				if (block.Parent?.BaseBlocks == null)
					return false;
				originalSize += block.Instructions.Count;
				foreach (var instr in block.Instructions) {
					switch (instr.OpCode.Code) {
					case Code.Ldloca: case Code.Ldloca_S:
						if (instr.Operand is not Local local) return false;
						addressed.Add(local);
						break;
					case Code.Ldarga: case Code.Ldarga_S:
						if (instr.Operand is not Parameter arg) return false;
						args.Add(arg);
						break;
					}
				}
			}

			int locals = method.Body.Variables.Count;
			int remaining = Math.Min(8192, originalSize * 3);
			int switches = 0, remainingTargets = 4096;
			var visited = new Dictionary<Configuration, Block?>();
			var shared = new Dictionary<(Block, Block?, Block?, int), Block>();
			// Intern ordered prefixes so separately built tables compare by destination,
			// including repeated labels. Zero denotes an empty table, -1 a folded switch.
			var prefixes = new Dictionary<(int, Block), int>();
			var copies = new Dictionary<Block, List<Block>>();
			var joins = new List<Block>();

			Block? Visit(Configuration state, int depth) {
				// An in-progress entry means a cycle. Never unroll a runtime loop.
				if (visited.TryGetValue(state, out var existing))
					return existing;
				if (depth > 256 || visited.Count >= 1024)
					return null;
				visited.Add(state, null);
				var source = state.Block;
				var code = source.Instructions;
				bool dispatch = code.Count > 0 && code[code.Count - 1].OpCode.Code == Code.Switch;
				// A literal guard may carry the next switch index underneath
				// its condition. Pop only the guard and keep the pending index.
				bool guard = code.Count >= 2 && code[code.Count - 2].IsLdcI4() &&
					code[code.Count - 1].OpCode.Code is Code.Brtrue or Code.Brtrue_S or Code.Brfalse or Code.Brfalse_S;
				int count = dispatch || guard ? code.Count - 1 : code.Count;
				Block? fall = null, branch = null;
				List<Block>? runtimeTargets = null;
				int table = -1;
				if (count > 0 && code[count - 1].OpCode.Code is Code.Leave or Code.Leave_S) {
					var target = source.GetOnlyTarget();
					if (target == null || source.FallThrough != null) return null;
					// Do not propagate pre-finally state through leave.
					branch = Visit(new Configuration(target, new Slot[0], AllUnknown(locals)), depth + 1);
					if (branch == null) return null;
				}
				else if (!dispatch && source.FallThrough == null && !(source.Targets?.Count > 0)) {
					if (count == 0 || code[count - 1].OpCode.Code is not (Code.Ret or Code.Throw or Code.Endfinally))
						return null;
				}
				else {
					if (!TryEmulate(method, state, code, count, locals, addressed, args, out var stack, out var values))
						return null;
					var next = source.FallThrough;
					if (dispatch) {
						if (stack.Length == 0 || source.Targets == null) return null;
						var index = stack[stack.Length - 1];
						stack = Take(stack, stack.Length - 1);
						if (index.Known) {
							if ((uint)index.Value < (uint)source.Targets.Count)
								next = source.Targets[index.Value];
							switches++;
						}
						else {
							// A runtime selector can be reached with different dispatch
							// locals. Preserve its switch and specialize every arm, including
							// the default below, with the state from this particular visit.
							// Keep the entire selector computation, including checked
							// arithmetic and calls. An index supplied on an incoming
							// edge may belong to another dispatcher, so decline it.
							if (count == 0 || source.Targets.Count > remainingTargets) return null;
							code[count - 1].Instruction.CalculateStackUsage(out int pushes, out _);
							if (pushes != 1) return null;
							remainingTargets -= source.Targets.Count;
							runtimeTargets = new List<Block>(source.Targets.Count);
							table = 0;
							foreach (var target in source.Targets) {
								if (target.Parent != source.Parent) return null;
								var arm = Visit(new Configuration(target, stack, values), depth + 1);
								if (arm == null) return null;
								runtimeTargets.Add(arm);
								var prefix = (table, arm);
								if (!prefixes.TryGetValue(prefix, out table)) {
									table = prefixes.Count + 1;
									prefixes.Add(prefix, table);
								}
							}
							count++; // Retain the switch instruction, which consumes the index.
						}
					}
					else if (guard) {
						if (source.Targets?.Count != 1 || stack.Length == 0) return null;
						bool nonzero = code[count - 1].GetLdcI4Value() != 0;
						if (nonzero == (code[count].OpCode.Code is Code.Brtrue or Code.Brtrue_S))
							next = source.Targets[0];
						stack = Take(stack, stack.Length - 1);
					}
					else if (source.Targets != null) {
						if (source.Targets.Count != 1 || count == 0 || !code[count - 1].IsConditionalBranch())
							return null;
						branch = Visit(new Configuration(source.Targets[0], stack, values), depth + 1);
						if (branch == null) return null;
					}
					if (next == null) return null;
					if (source.Parent != next.Parent) {
						// Entry into a protected scope must keep one physical entry block.
						if (next.Parent is not TryBlock region || region.GetAllBlocks()[0] != next || stack.Length != 0)
							return null;
						values = AllUnknown(locals);
					}
					fall = Visit(new Configuration(next, stack, values), depth + 1);
					if (fall == null) return null;
				}

				// States that differ only in dead locals can share the same suffix.
				// Distinct runtime tables may have identical defaults but different arms.
				var key = (source, fall, branch, table);
				if (!shared.TryGetValue(key, out var copy)) {
					remaining -= code.Count;
					if (remaining < 0) return null;
					copy = new Block { FallThrough = fall, Parent = source.Parent };
					if (runtimeTargets != null) copy.Targets = runtimeTargets;
					else if (branch != null) copy.Targets = new List<Block> { branch };
					for (int i = 0; i < count; i++)
						copy.Add(new Instr(code[i].Instruction.Clone()));
					if ((dispatch && runtimeTargets == null) || guard) copy.Add(new Instr(OpCodes.Pop.ToInstruction()));
					copy.UpdateSources();
					shared.Add(key, copy);
					if (dispatch && runtimeTargets == null && state.Stack.Length != 0) joins.Add(copy);
					if (!copies.TryGetValue(source, out var list))
						copies.Add(source, list = new List<Block>());
					list.Add(copy);
				}
				return visited[state] = copy;
			}

			var entry = Visit(new Configuration(all[0], new Slot[0], AllUnknown(locals)), 0);
			if (entry == null) return false;
			foreach (var handler in handlers) {
				if (Visit(new Configuration(handler, new Slot[0], AllUnknown(locals)), 0) == null)
					return false;
			}
			if (switches == 0)
				return false;
			// Preserve region ordering and the entry of every protected scope.
			// Visits finish in postorder, so the initial visit must come first.
			foreach (var scope in root.GetAllScopeBlocks()) {
				if (scope is TryBlock region && (region.GetAllBlocks().Count == 0 || !copies.ContainsKey(region.GetAllBlocks()[0])))
					return false;
			}
			foreach (var source in all) {
				var siblings = source.Parent!.BaseBlocks!;
				int index = siblings.IndexOf(source);
				siblings.RemoveAt(index);
				if (copies.TryGetValue(source, out var list)) {
					list.Reverse();
					siblings.InsertRange(index, list);
				}
			}
			// Keep equivalent continuations shared while building the graph.
			// Splitting a switch earlier propagates duplicate paths backwards
			// through every conditional leading to the join. Only move the short
			// dispatcher itself next to its operands, after sharing is complete.
			foreach (var join in joins) {
				if (join.Sources.Count < 2 || join.Instructions.Count > 16) continue;
				foreach (var pred in new List<Block>(join.Sources)) {
					if (join.Sources.Count == 1 || remaining < join.Instructions.Count) break;
					if (pred.Parent != join.Parent || !pred.CanAppend(join)) continue;
					remaining -= join.Instructions.Count;
					pred.Append(join);
				}
			}
			return true;
		}
	}
}
