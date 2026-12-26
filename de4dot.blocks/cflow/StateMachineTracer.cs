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
	public enum StateMachineTracerResult {
		/// <summary>
		///     An exit is reachable somewhere in the over-approximated machine.
		///
		///     Deliberately NOT called Terminates, because it does not prove that. Exploration widens
		///     on every imprecision — an unknown switch operand takes every target — so reaching a
		///     `ret` down one of those targets says only that an exit exists in a machine that is a
		///     superset of the real one. Another explored target may loop forever. This is the absence
		///     of a non-termination proof, not the presence of a termination proof, and a count of
		///     these must not be read as "this many methods terminate".
		/// </summary>
		ExitReachable,

		/// <summary>
		///     The traced state sequence revisits a state without ever reaching an exit, i.e. the
		///     emitted method loops forever. Some switch dispatch was resolved to the wrong target.
		/// </summary>
		Loops,

		/// <summary>Exploration was incomplete and did not establish a reachable exit.</summary>
		Undecidable,
	}

	public class StateMachineTrace {
		public StateMachineTracerResult Verdict { get; set; }

		/// <summary>Switch operand values in the order the trace saw them.</summary>
		public List<int> States { get; } = new List<int>();

		/// <summary>Offset of the switch that could not be decided, or that closed the cycle.</summary>
		public uint SwitchOffset { get; set; }
	}

	/// <summary>
	///     Traces a method's switch-dispatch state machine and reports whether it terminates.
	///
	///     Why this exists as a separate check
	///     -----------------------------------
	///     A switch dispatch that was resolved to the WRONG target does not produce invalid IL, an
	///     empty body, an unbalanced stack, or a body without a ret. It produces a method that is
	///     perfectly verifiable and loops forever, with the `ret` still present as a switch target so
	///     it stays reachable in the control-flow graph even though no execution ever dispatches to
	///     it. Every other gate is therefore blind to it, and the damage is invisible in the output:
	///     the method just looks *shorter*, because every statement on the unreachable tail is gone.
	///
	///     Why it is an over-approximation, not a walk
	///     -------------------------------------------
	///     This used to follow a single concrete path and give up at the first condition it could not
	///     fold — which is any real `brfalse` on a field. Real machines interleave dispatch with
	///     ordinary conditionals, so that answered Undecidable for exactly the methods worth judging,
	///     and two whose exit case was unreachable sat in that bucket while every gate passed.
	///
	///     So it explores a bounded set of *configurations* (block + evaluation stack + tracked
	///     locals) instead, and every imprecision widens the set rather than ending the walk: an
	///     unknown branch condition takes both successors, an unknown switch operand takes every
	///     target, and an instruction that will not emulate contributes all successors with everything
	///     unknown. That direction is the whole point. The reachable set is a superset of what can
	///     really happen, so **if no exit appears anywhere in it, no execution can exit** — which makes
	///     a Loops verdict a proof rather than a guess. The cost is the reverse: imprecision can make a
	///     genuinely looping method look terminating, and missing a bad resolution is the failure this
	///     is allowed to have. Rejecting a good one is not.
	///
	///     A budget limit or failed emulation can prevent exploration from completing. In that
	///     case the absence of a reachable exit only warrants Undecidable.
	/// </summary>
	public static partial class StateMachineTracer {
		/// <summary>
		/// Does one branch reach a normal terminal while another enters a region with
		/// no path to any terminal? This is structural, not proof a branch is feasible.
		/// Ignore detached blocks. Treat terminal instructions, including throw, as
		/// exits. Exception transfers are outside this normal-flow comparison.
		/// </summary>
		public static bool HasClosedBranch(Blocks blocks) {
			var all = blocks.MethodBlocks.GetAllBlocks();
			if (all.Count < 2)
				return false;
			var reached = new HashSet<Block>();
			var pending = new Stack<Block>();
			var terminals = new Stack<Block>();
			pending.Push(all[0]);
			while (pending.Count > 0) {
				var block = pending.Pop();
				if (!reached.Add(block))
					continue;
				if (block.FallThrough == null && !(block.Targets?.Count > 0))
					terminals.Push(block);
				foreach (var target in block.GetTargets())
					pending.Push(target);
			}
			if (terminals.Count == 0)
				return false; // Whole-method nontermination belongs to Trace.
			// Remove every reachable block that can get to any terminal.
			while (terminals.Count > 0) {
				var block = terminals.Pop();
				if (!reached.Remove(block))
					continue;
				foreach (var predecessor in block.Sources)
					terminals.Push(predecessor);
			}
			return reached.Count != 0;
		}

		// Caps. Exhausting any of them yields Undecidable rather than a conclusion drawn from a partial
		// exploration, which would be a guess wearing a proof's clothes.
		const int MaxConfigurations = 4096;
		const int MaxStackDepth = 16;
		const int MaxTrackedLocals = 16;

		enum SlotKind : byte {
			/// <summary>Nothing is known, not even the width.</summary>
			Unknown,
			/// <summary>An int32 whose bits are not known.</summary>
			UnknownInt32,
			/// <summary>An int32 with every bit known.</summary>
			Known,
		}

		/// <summary>
		///     An abstract evaluation stack/local slot: a known int32, an int32 of unknown value, or
		///     something of unknown type.
		///
		///     The two unknowns are kept apart because they emulate differently. An unknown int32
		///     still folds (<c>x &amp; 0</c>, <c>x - x</c>, <c>conv.u8</c> zeroing the upper half),
		///     whereas an untyped unknown may be an int64 or a native int, where assuming 32 bits
		///     would fabricate a constant.
		/// </summary>
		readonly struct Slot : IEquatable<Slot> {
			public readonly int Value;
			public readonly SlotKind Kind;
			Slot(int value, SlotKind kind) { Value = value; Kind = kind; }
			public static readonly Slot Unknown = new Slot(0, SlotKind.Unknown);
			public static readonly Slot UnknownInt32 = new Slot(0, SlotKind.UnknownInt32);
			public static Slot Of(int value) => new Slot(value, SlotKind.Known);
			public bool Known => Kind == SlotKind.Known;
			public bool Equals(Slot other) => Kind == other.Kind && Value == other.Value;
			public override bool Equals(object? obj) => obj is Slot other && Equals(other);
			public override int GetHashCode() => Kind == SlotKind.Known ? Value : unchecked((int)0x9E3779B9 * ((int)Kind + 1));
			public override string ToString() =>
				Kind == SlotKind.Known ? Value.ToString() : Kind == SlotKind.UnknownInt32 ? "?i4" : "?";
		}

		/// <summary>
		///     A point in the exploration: which block, with what abstract stack and locals.
		///
		///     Compared by value, and by block identity rather than by the block's hash. An earlier
		///     version keyed the visited set on a string built from <c>Block.GetHashCode()</c>, which
		///     silently merged two genuinely different configurations whenever two blocks collided —
		///     dropping part of the reachable set. The set being complete is the entire basis for a
		///     <see cref="StateMachineTracerResult.Loops"/> verdict, so it must not depend on hash luck.
		/// </summary>
		sealed class Configuration : IEquatable<Configuration> {
			public readonly Block Block;
			public readonly Slot[] Stack;
			public readonly Slot[] Locals;

			public Configuration(Block block, Slot[] stack, Slot[] locals) {
				Block = block;
				Stack = stack;
				Locals = locals;
			}

			public bool Equals(Configuration? other) =>
				other != null && ReferenceEquals(Block, other.Block) &&
				SlotsEqual(Stack, other.Stack) && SlotsEqual(Locals, other.Locals);

			public override bool Equals(object? obj) => Equals(obj as Configuration);

			public override int GetHashCode() {
				int hash = System.Runtime.CompilerServices.RuntimeHelpers.GetHashCode(Block);
				foreach (var slot in Stack)
					hash = hash * 31 + slot.GetHashCode();
				foreach (var slot in Locals)
					hash = hash * 31 + slot.GetHashCode();
				return hash;
			}

			static bool SlotsEqual(Slot[] a, Slot[] b) {
				if (a.Length != b.Length)
					return false;
				for (int i = 0; i < a.Length; i++) {
					if (!a[i].Equals(b[i]))
						return false;
				}
				return true;
			}
		}

		/// <summary>
		///     Trace <paramref name="method"/>'s dispatch machine from the method entry.
		/// </summary>
		public static StateMachineTrace Trace(Blocks blocks, MethodDef method) {
			var result = new StateMachineTrace { Verdict = StateMachineTracerResult.Undecidable };
			var all = blocks.MethodBlocks.GetAllBlocks();
			if (all.Count == 0)
				return result;

			int localCount = method.Body?.Variables?.Count ?? 0;
			if (localCount > MaxTrackedLocals)
				localCount = MaxTrackedLocals;

			// An address may survive a direct assignment and cross block boundaries. Inspect
			// the live graph, since this can be a rewrite that isn't in method.Body yet.
			var addressed = new HashSet<Local>();
			var addressedArgs = new HashSet<Parameter>();
			foreach (var block in all) {
				foreach (var instr in block.Instructions) {
					if ((instr.OpCode.Code == Code.Ldloca || instr.OpCode.Code == Code.Ldloca_S) &&
						instr.Instruction.Operand is Local local)
						addressed.Add(local);
					if ((instr.OpCode.Code == Code.Ldarga || instr.OpCode.Code == Code.Ldarga_S) &&
						instr.Instruction.Operand is Parameter arg)
						addressedArgs.Add(arg);
				}
			}

			var variables = method.Body?.Variables;
			var finallyWrites = new Dictionary<TryHandlerBlock, bool[]?>();

			var seen = new HashSet<Configuration>();
			// A counter on a back edge can generate a fresh configuration on every visit.
			// Search by distance so that one such path cannot starve a nearby exit.
			var work = new Queue<Configuration>();
			// Set when a configuration was discarded rather than explored. The set is then incomplete,
			// so the absence of an exit in it proves nothing and Loops must not be reported.
			bool incomplete = false;
			void Schedule(Block? block, Slot[] stack, Slot[] locals) {
				if (block is null)
					return;
				if (stack.Length > MaxStackDepth) {
					incomplete = true;
					return;
				}
				var config = new Configuration(block, stack, locals);
				if (seen.Count >= MaxConfigurations) {
					if (!seen.Contains(config))
						incomplete = true;
					return;
				}
				if (seen.Add(config))
					work.Enqueue(config);
			}

			// Entering a protected region makes its handlers reachable. Normal control-flow edges
			// cannot transfer into a handler, so without scheduling them a
			// method whose only `ret`/`throw` sits in a catch or finally looks like it can never exit
			// -- and this would answer Loops, which the caller acts on by discarding a good rewrite.
			var handlerEntries = new List<Block>();
			void ScheduleProtectingHandlers(Block block) {
				handlerEntries.Clear();
				ScopeBlock.AddProtectingHandlerEntryBlocks(block, handlerEntries);
				foreach (var entry in handlerEntries) {
					// Entered with an empty abstract stack and no assumption about the locals: an
					// exception can be raised at any point in the protected region. Under-deep is the
					// safe direction here, because ValueStack.Pop on an empty stack yields an unknown
					// rather than throwing, so every read widens instead of inventing a value.
					Schedule(entry, new Slot[0], AllUnknown(localCount));
				}
			}

			var noLocals = new Slot[localCount];
			for (int i = 0; i < localCount; i++)
				noLocals[i] = Slot.Unknown;
			Schedule(all[0], new Slot[0], noLocals);

			while (work.Count > 0) {
				var config = work.Dequeue();
				var instrs = config.Block.Instructions;
				int end = instrs.Count;

				// An exit anywhere in the reachable set ends the search: it rules OUT the only
				// verdict that can be proven here. It does not establish that the method terminates.
				//
				// Blocks inside an exception handler are explored — their code can branch back into
				// the machine — but they cannot supply the exit. Handler entries are scheduled on the
				// assumption that an exception may be raised anywhere in the protected region, which
				// is the right assumption for reachability and the wrong one for concluding an exit
				// exists: a `rethrow` in a catch would otherwise clear every machine wrapped in a
				// try/catch, which is the shape this gate most needs to judge.
				bool insideHandler = IsInsideExceptionHandler(config.Block);
				bool exits = false;
				foreach (var instr in instrs) {
					switch (instr.OpCode.Code) {
					case Code.Ret:
					case Code.Jmp:
						exits = true;
						break;
					case Code.Throw:
					case Code.Rethrow:
						exits = !insideHandler;
						break;
					}
					if (exits)
						break;
				}
				if (exits) {
					result.Verdict = StateMachineTracerResult.ExitReachable;
					return result;
				}

				ScheduleProtectingHandlers(config.Block);

				bool endsInSwitch = end > 0 && instrs[end - 1].OpCode.Code == Code.Switch;
				// Only the switch terminator is stepped over, because the operand is read back off the
				// modelled stack below. A branch must be emulated like any other instruction so that
				// it pops its own condition -- leaving that behind shifts every successor's stack, and
				// a later switch then reads the wrong slot as its operand.
				int emulateTo = endsInSwitch ? end - 1 : end;

				Slot[] outStack, outLocals;
				bool emulated = TryEmulate(method, config, instrs, emulateTo, localCount, addressed, addressedArgs,
					out outStack, out outLocals);
				if (!emulated) {
					// Keep searching for exits, but a discarded stack (including a stack over
					// budget) cannot establish that every configuration has been explored.
					incomplete = true;
					ScheduleAllSuccessors(config.Block, Schedule, new Slot[0], AllUnknown(localCount));
					continue;
				}

				if (endsInSwitch) {
					result.SwitchOffset = instrs[end - 1].Instruction?.Offset ?? 0;
					var targets = config.Block.Targets;
					var operand = outStack.Length > 0 ? outStack[outStack.Length - 1] : Slot.Unknown;
					var rest = outStack.Length > 0 ? Take(outStack, outStack.Length - 1) : outStack;

					if (!operand.Known || targets is null) {
						// Unbounded operand: every target stays possible, so every target is taken.
						ScheduleAllSuccessors(config.Block, Schedule, rest, outLocals);
						continue;
					}
					int state = operand.Value;
					result.States.Add(state);
					if (state < 0 || state >= targets.Count)
						Schedule(config.Block.FallThrough, rest, outLocals);
					else
						Schedule(targets[state], rest, outLocals);
					continue;
				}

				if (end > 0 && instrs[end - 1].IsConditionalBranch()) {
					// The condition is not tracked here -- only int32 dataflow is -- so both sides are
					// live. Over-approximating a two-way branch is cheap and keeps the proof valid.
					ScheduleAllSuccessors(config.Block, Schedule, outStack, outLocals);
					continue;
				}

				var target = config.Block.GetOnlyTarget();
				if (end > 0 && instrs[end - 1].IsLeave()) {
					// A leave clears the evaluation stack. Any finally it crosses runs before the
					// target; the handler is explored separately, so the values it writes cannot be
					// recovered here -- but which locals it can write can, and only those widen.
					outStack = Array.Empty<Slot>();
					outLocals = LocalsAfterLeave(config.Block, target, outLocals, variables, addressed, finallyWrites);
				}
				Schedule(target, outStack, outLocals);
			}

			// No exit anywhere in the set -- but that only proves anything if the set is complete.
			if (incomplete)
				return result;
			result.Verdict = StateMachineTracerResult.Loops;
			return result;
		}

		/// <summary>
		///     Is this block inside a catch, filter or finally handler?
		///
		///     A <see cref="TryHandlerBlock"/>'s parent is the scope enclosing the try, not the
		///     <see cref="TryBlock"/> itself, so the walk looks for the handler scopes directly.
		/// </summary>
		static bool IsInsideExceptionHandler(Block block) {
			for (var parent = block.Parent; parent != null; parent = parent.Parent) {
				if (parent is HandlerBlock || parent is FilterHandlerBlock)
					return true;
			}
			return false;
		}

		/// <summary>
		///     The locals as the target of a <c>leave</c> sees them: every finally of every try
		///     region the leave exits has run in between, so each local one of them may write is
		///     unknown. The rest keep their pre-leave value.
		/// </summary>
		static Slot[] LocalsAfterLeave(Block source, Block? target, Slot[] locals, IList<Local>? variables,
				HashSet<Local> addressed, Dictionary<TryHandlerBlock, bool[]?> cache) {
			Slot[]? result = null;
			for (var scope = source.Parent; scope != null; scope = scope.Parent) {
				if (scope is not TryBlock region)
					continue;
				for (var enclosing = target?.Parent; enclosing != null; enclosing = enclosing.Parent) {
					if (enclosing == region)
						return result ?? locals; // All outer regions are shared too.
				}
				foreach (var handler in region.TryHandlerBlocks) {
					if (handler.HandlerType != ExceptionHandlerType.Finally)
						continue;
					if (!cache.TryGetValue(handler, out var written)) {
						written = FindLocalsWrittenBy(handler, locals.Length, variables, addressed);
						cache[handler] = written;
					}
					if (written is null)
						return AllUnknown(locals.Length);
					for (int i = 0; i < written.Length; i++) {
						if (!written[i] || locals[i].Kind == SlotKind.Unknown)
							continue;
						result ??= (Slot[])locals.Clone();
						result[i] = Slot.Unknown;
					}
				}
			}
			return result ?? locals;
		}

		/// <summary>
		///     Which tracked locals code anywhere inside <paramref name="handler"/> may write,
		///     including code in regions nested in it. Null means any of them.
		///
		///     A local changes only through <c>stloc</c> or through its address. A handler that
		///     takes an address is charged with writing that local; one that can store through a
		///     pointer or call out is charged with every local whose address is taken anywhere in
		///     the method, since the pointer may have been created before the handler ran.
		/// </summary>
		static bool[]? FindLocalsWrittenBy(TryHandlerBlock handler, int localCount, IList<Local>? variables,
				HashSet<Local> addressed) {
			if (variables is null)
				return null;
			var written = new bool[localCount];
			bool Mark(Local? local) {
				int index = local is null ? -1 : variables.IndexOf(local);
				if (index < 0)
					return false; // Not a local this method declares: nothing can be ruled out.
				if (index < localCount)
					written[index] = true;
				return true;
			}

			// The parser nests handler bodies, filters and inner regions in BaseBlocks.
			foreach (var block in handler.GetAllBlocks()) {
				foreach (var instr in block.Instructions) {
					var code = instr.OpCode.Code;
					if (instr.IsStloc()) {
						if (!Mark(instr.Instruction.GetLocal(variables)))
							return null;
					}
					else if (code == Code.Ldloca || code == Code.Ldloca_S) {
						if (!Mark(instr.Instruction.Operand as Local))
							return null;
					}
					else if (MayWriteThroughPointer(code)) {
						foreach (var local in addressed) {
							if (!Mark(local))
								return null;
						}
					}
				}
			}
			return written;
		}

		static Slot[] AllUnknown(int count) {
			var slots = new Slot[count];
			for (int i = 0; i < count; i++)
				slots[i] = Slot.Unknown;
			return slots;
		}

		static Slot[] Take(Slot[] source, int count) {
			var slots = new Slot[count];
			for (int i = 0; i < count; i++)
				slots[i] = source[i];
			return slots;
		}

		static void ScheduleAllSuccessors(Block block, Action<Block?, Slot[], Slot[]> schedule,
				Slot[] stack, Slot[] locals) {
			if (block.Targets is not null) {
				foreach (var target in block.Targets)
					schedule(target, stack, locals);
			}
			schedule(block.FallThrough, stack, locals);
		}

		static bool MayWriteThroughPointer(Code code) {
			switch (code) {
			case Code.Stind_I:
			case Code.Stind_I1:
			case Code.Stind_I2:
			case Code.Stind_I4:
			case Code.Stind_I8:
			case Code.Stind_R4:
			case Code.Stind_R8:
			case Code.Stind_Ref:
			case Code.Stobj:
			case Code.Stfld:
			case Code.Initobj:
			case Code.Cpobj:
			case Code.Initblk:
			case Code.Cpblk:
			case Code.Call:
			case Code.Calli:
			case Code.Callvirt:
			case Code.Newobj:
				return true;
			default:
				return false;
			}
		}

		/// <summary>
		///     Run one block from <paramref name="config"/>'s incoming state and read the outgoing
		///     stack and locals back out. False means the block could not be modelled at all.
		/// </summary>
		static bool TryEmulate(MethodDef method, Configuration config, IList<Instr> instrs, int emulateTo,
				int localCount, HashSet<Local> addressed, HashSet<Parameter> addressedArgs,
				out Slot[] outStack, out Slot[] outLocals) {
			outStack = new Slot[0];
			outLocals = AllUnknown(localCount);
			try {
				var emu = new InstructionEmulator();
				// NOT emulateFromFirstInstruction: that seeds every local from the zeroed cache when
				// InitLocals is set, and only indices below MaxTrackedLocals are overwritten from the
				// configuration below -- so every local past the ceiling would read back as a known 0
				// in every block. That is a fabricated constant in an analysis whose Loops verdict is
				// only a proof while every imprecision widens. Unknown is the sound seed.
				emu.Initialize(method, false);
				emu.ClearStack();
				// An untyped unknown has lost its width. Recreating one as int32 would force
				// conv.u8 to zero the upper half of a possibly 64-bit operand, so only a slot
				// that was an int32 when it was read back is recreated as one.
				foreach (var slot in config.Stack) {
					switch (slot.Kind) {
					case SlotKind.Known: emu.Push(new Int32Value(slot.Value)); break;
					case SlotKind.UnknownInt32: emu.Push(Int32Value.CreateUnknown()); break;
					default: emu.Push(new UnknownValue()); break;
					}
				}
				for (int i = 0; i < localCount; i++) {
					var local = method.Body.Variables[i];
					if (config.Locals[i].Known)
						emu.SetLocal(local, new Int32Value(config.Locals[i].Value));
					else
						emu.MakeLocalUnknown(local);
				}

				for (int i = 0; i < emulateTo; i++) {
					var instr = instrs[i].Instruction;
					emu.Emulate(instr);
					// Slots don't record pointer identity. Widen only possible destinations,
					// and do it before the next instruction can read a stale constant.
					if ((addressed.Count != 0 || addressedArgs.Count != 0) && MayWriteThroughPointer(instr.OpCode.Code)) {
						foreach (var local in addressed)
							emu.MakeLocalUnknown(local);
						foreach (var arg in addressedArgs)
							emu.MakeArgUnknown(arg);
					}
				}

				int depth = emu.StackSize();
				if (depth > MaxStackDepth)
					return false;
				var stack = new Slot[depth];
				// Pop reverses, so fill from the top down and hand back bottom-first.
				for (int i = depth - 1; i >= 0; i--)
					stack[i] = ToStackSlot(emu.Pop());
				outStack = stack;

				var locals = new Slot[localCount];
				for (int i = 0; i < localCount; i++)
					locals[i] = ToSlot(emu.GetLocal(method.Body.Variables[i]));
				outLocals = locals;
				return true;
			}
			catch {
				return false;
			}
		}

		/// <summary>
		///     A local's slot. An unknown local is re-seeded from its declared type on the next
		///     block, so it has no width to remember and every unknown is the same slot.
		/// </summary>
		static Slot ToSlot(Value value) =>
			value is Int32Value iv && iv.AllBitsValid() ? Slot.Of(iv.Value) : Slot.Unknown;

		/// <summary>
		///     A stack slot. Partially known bits are dropped: any <see cref="Int32Value"/> that is
		///     not a constant widens to a fully unknown int32. An <see cref="Int64Value"/>, a
		///     native int or anything else stays untyped.
		/// </summary>
		static Slot ToStackSlot(Value value) {
			if (value is not Int32Value iv)
				return Slot.Unknown;
			return iv.AllBitsValid() ? Slot.Of(iv.Value) : Slot.UnknownInt32;
		}
	}
}
