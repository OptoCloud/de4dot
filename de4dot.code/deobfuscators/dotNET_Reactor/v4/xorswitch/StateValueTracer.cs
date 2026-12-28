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
using System.Linq;
using de4dot.blocks;
using de4dot.blocks.cflow;
using dnlib.DotNet.Emit;

namespace de4dot.code.deobfuscators.dotNET_Reactor.v4.xorswitch;

/// <summary>
///     Finds every value the state variable can hold when a block is entered, by following the
///     method forward from its entry. Besides the state variable it tracks the evaluation stack and
///     the locals that are only assigned constants, which is how an outer dispatch gets its index.
///     Everything else is a runtime value. A branch on one follows every arm, so the result covers
///     all real paths and may include some impossible ones.
/// </summary>
sealed class StateValueTracer {
	const int MaxConfigurations = 4096;

	readonly Blocks _blocks;
	readonly List<Local> _tracked; // The state variable is first
	readonly InstructionEmulator _emu = new();
	readonly HashSet<(Block, string, string)> _seen = new();
	readonly Queue<(Block block, int?[] locals, int?[] stack)> _queue = new();
	readonly Dictionary<Block, HashSet<int?>> _entryStates = new();
	readonly bool _complete;

	public StateValueTracer(Blocks blocks, Local stateVar) {
		_blocks = blocks;
		_tracked = FindTrackedLocals(stateVar);
		_emu.Initialize(blocks, false);
		_complete = Run();
	}

	/// <summary>All states the block can be entered with, or null when they are not all known.</summary>
	public ICollection<int> GetEntryStates(Block block) {
		if (!_complete || !_entryStates.TryGetValue(block, out var states) || states.Contains(null))
			return null;
		return states.Select(state => state.Value).ToList();
	}

	List<Local> FindTrackedLocals(Local stateVar) {
		var assigned = new HashSet<Local>();
		var computed = new HashSet<Local> { stateVar };
		foreach (var block in _blocks.MethodBlocks.GetAllBlocks()) {
			var instrs = block.Instructions;
			for (int i = 0; i < instrs.Count; i++) {
				if (!instrs[i].IsStloc())
					continue;
				var local = Instr.GetLocalVar(_blocks.Locals, instrs[i]);
				assigned.Add(local);
				if (i == 0 || !instrs[i - 1].IsLdcI4())
					computed.Add(local);
			}
		}
		assigned.ExceptWith(computed);
		return assigned.Prepend(stateVar).ToList();
	}

	bool Run() {
		var scopes = _blocks.MethodBlocks.GetAllScopeBlocks();
		// Handlers can be entered from anywhere in the try block.
		var handlers = new List<ScopeBlock>();
		handlers.AddRange(scopes.Where(scope => scope is HandlerBlock or FilterHandlerBlock));
		foreach (var handler in handlers) {
			var body = handler.GetAllBlocks();
			if (body.Count > 0)
				Enqueue(body[0], new int?[_tracked.Count], new int?[] { null });
		}
		// A finally runs between a leave and its target.
		var writtenByHandlers = handlers.SelectMany(handler => handler.GetAllBlocks())
			.SelectMany(block => block.Instructions)
			.Where(instr => instr.IsStloc())
			.Select(instr => Instr.GetLocalVar(_blocks.Locals, instr))
			.ToHashSet();

		int? initial = _blocks.Method.Body.InitLocals ? 0 : null;
		Enqueue(_blocks.MethodBlocks.GetAllBlocks()[0], _tracked.Select(_ => initial).ToArray(), new int?[0]);
		while (_queue.Count > 0) {
			if (_seen.Count > MaxConfigurations)
				return false;
			var (block, locals, stack) = _queue.Dequeue();
			var last = block.LastInstr;
			var code = last.OpCode.Code;
			bool isSwitch = code == Code.Switch;
			bool isConditional = last.IsConditionalBranch();
			int end = block.Instructions.Count;
			if (isSwitch || isConditional || last.IsBr())
				end--;

			try {
				(locals, stack) = Emulate(block, end, locals, stack);
			}
			catch {
				return false;
			}

			if (code is Code.Leave or Code.Leave_S) {
				stack = new int?[0];
				for (int i = 0; i < locals.Length; i++) {
					if (writtenByHandlers.Contains(_tracked[i]))
						locals[i] = null;
				}
			}
			var targets = block.GetTargets();
			if (isSwitch) {
				var index = stack.Length > 0 ? stack[stack.Length - 1] : null;
				stack = Pop(stack, 1);
				if (index is not null)
					targets = new[] {
						(uint)index.Value < (uint)block.Targets.Count ? block.Targets[index.Value] : block.FallThrough
					};
			}
			else if (isConditional) {
				bool isTrue = code is Code.Brtrue or Code.Brtrue_S;
				bool isFalse = code is Code.Brfalse or Code.Brfalse_S;
				if ((isTrue || isFalse) && stack.Length > 0 && stack[stack.Length - 1] is int condition)
					targets = new[] { condition != 0 == isTrue ? block.Targets[0] : block.FallThrough };
				stack = Pop(stack, isTrue || isFalse ? 1 : 2);
			}
			foreach (var target in targets) {
				if (target is null)
					return false;
				Enqueue(target, locals, stack);
			}
		}
		return true;
	}

	(int?[] locals, int?[] stack) Emulate(Block block, int end, int?[] locals, int?[] stack) {
		foreach (var local in _blocks.Locals)
			_emu.MakeLocalUnknown(local);
		foreach (var arg in _blocks.Method.Parameters)
			_emu.MakeArgUnknown(arg);
		for (int i = 0; i < locals.Length; i++) {
			if (locals[i] is int value)
				_emu.SetLocal(_tracked[i], new Int32Value(value));
		}
		_emu.ClearStack();
		foreach (var item in stack)
			_emu.Push(item is null ? new UnknownValue() : new Int32Value(item.Value));

		_emu.Emulate(block.Instructions, 0, end);

		locals = _tracked.Select(local => ToConstant(_emu.GetLocal(local))).ToArray();
		stack = new int?[_emu.StackSize()];
		for (int i = stack.Length - 1; i >= 0; i--)
			stack[i] = ToConstant(_emu.Pop());
		return (locals, stack);
	}

	void Enqueue(Block block, int?[] locals, int?[] stack) {
		if (!_seen.Add((block, string.Join(",", locals), string.Join(",", stack))))
			return;
		if (!_entryStates.TryGetValue(block, out var states))
			_entryStates.Add(block, states = new HashSet<int?>());
		states.Add(locals[0]);
		_queue.Enqueue((block, locals, stack));
	}

	static int? ToConstant(Value value) =>
		value is Int32Value constant && constant.AllBitsValid() ? constant.Value : null;

	static int?[] Pop(int?[] stack, int count) => stack.Take(stack.Length - count).ToArray();
}
