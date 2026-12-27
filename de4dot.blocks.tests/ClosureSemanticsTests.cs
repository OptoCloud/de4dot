using System.Reflection;
using de4dot.blocks.cflow;
using dnlib.DotNet;
using dnlib.DotNet.Emit;

namespace de4dot.blocks.tests {
	/// <summary>
	///     Runs the control-flow cleaner over closures emitted by the C# compiler building this
	///     project, then executes them.
	///
	///     Captured variables live in a display class (or, for local functions that never become
	///     delegates, a struct passed by reference), so their values change in code the method being
	///     cleaned does not contain. Each fixture starts a capture at a constant and branches on it
	///     after such a change: treating the constant as still valid picks the wrong branch.
	///
	///     The compiler's own output gives the cleaner little to do, so opaque constant branches and
	///     single-state switches are first inserted between statements. Results are compared across
	///     the compiled, instrumented and cleaned versions.
	/// </summary>
	[TestClass]
	public sealed class ClosureSemanticsTests {
		sealed class Variants {
			public ModuleDefMD Original = null!;
			public ModuleDefMD Cleaned = null!;
			public Type Before = null!;
			public Type After = null!;
			public Dictionary<uint, int> Inserted = new();
		}

		static readonly Lazy<Variants> variants = new(Build);

		static Variants Build() {
			var path = Path.Combine(AppContext.BaseDirectory, typeof(ClosureFixtures).Assembly.GetName().Name + ".dll");
			var result = new Variants { Original = ModuleDefMD.Load(path), Cleaned = ModuleDefMD.Load(path) };
			var methods = FixtureMethods(result.Cleaned).ToList();
			foreach (var method in methods)
				result.Inserted.Add(method.MDToken.Raw, InsertOpaqueBranches(method));
			result.Before = Load(result.Cleaned);
			foreach (var method in methods) {
				var blocks = new Blocks(method);
				var cleaner = new BlocksCflowDeobfuscator();
				cleaner.Initialize(blocks);
				cleaner.Deobfuscate();
				blocks.RepartitionBlocks();
				blocks.GetCode(out var code, out var handlers);
				DotNetUtils.RestoreBody(method, code, handlers);
			}
			result.After = Load(result.Cleaned);
			return result;
		}

		static IEnumerable<MethodDef> FixtureMethods(ModuleDef module) {
			var root = module.Find(typeof(ClosureFixtures).FullName, true);
			return new[] { root }.Concat(root.NestedTypes).SelectMany(t => t.Methods).Where(m => m.HasBody);
		}

		// A new identity per load keeps each copy, and its static lambda caches, separate.
		static Type Load(ModuleDef module) {
			module.Assembly.Name = "Closures" + Guid.NewGuid().ToString("N");
			module.Assembly.PublicKey = null;
			module.IsStrongNameSigned = false;
			using var stream = new MemoryStream();
			module.Write(stream);
			return System.Reflection.Assembly.Load(stream.ToArray()).GetType(typeof(ClosureFixtures).FullName!, true)!;
		}

		/// <summary>
		///     Puts a constant branch or switch before every instruction that is reached by falling
		///     through with an empty stack. The arm never taken throws.
		/// </summary>
		static int InsertOpaqueBranches(MethodDef method) {
			var original = method.Body.Instructions.ToList();
			var output = new List<Instruction>();
			var state = new Local(method.Module.CorLibTypes.Int32);
			var targetDepths = new Dictionary<Instruction, int>();
			// Filters and catch handlers start with the exception object on the stack.
			foreach (var handler in method.Body.ExceptionHandlers) {
				if (handler.IsFilter)
					targetDepths[handler.FilterStart] = 1;
				if (handler.IsFilter || handler.IsCatch)
					targetDepths[handler.HandlerStart] = 1;
			}
			int depth = 0, count = 0;
			bool fallsThrough = true;
			foreach (var instr in original) {
				if (targetDepths.TryGetValue(instr, out int known))
					depth = known;
				if (fallsThrough && depth == 0) {
					var dead = IL.Op(OpCodes.Ldnull);
					if (count++ % 2 == 0)
						output.AddRange(new[] { IL.Ldc(1), OpCodes.Brtrue.ToInstruction(instr) });
					else
						output.AddRange(new[] { IL.Ldc(1), IL.Stloc(state), IL.Ldloc(state),
							OpCodes.Switch.ToInstruction(new[] { dead, instr }) });
					output.AddRange(new[] { dead, IL.Op(OpCodes.Throw) });
				}
				output.Add(instr);
				instr.UpdateStack(ref depth, method.MethodSig.RetType.ElementType != ElementType.Void);
				// UpdateStack reports a cleared stack (leave, throw) as a negative depth.
				depth = Math.Max(depth, 0);
				if (instr.Operand is Instruction target)
					targetDepths[target] = depth;
				var flow = instr.OpCode.FlowControl;
				fallsThrough = flow != FlowControl.Branch && flow != FlowControl.Return && flow != FlowControl.Throw;
				if (!fallsThrough)
					depth = 0;
			}
			method.Body.Variables.Add(state);
			IL.SetBody(method, output.ToArray());
			method.Body.SimplifyBranches();
			method.Body.OptimizeBranches();
			return count;
		}

		static string Run(Type type, string name, int input) {
			var method = type.GetMethod(name, BindingFlags.Static | BindingFlags.NonPublic | BindingFlags.Public);
			Assert.IsNotNull(method, name);
			return ((Func<int, string>)Delegate.CreateDelegate(typeof(Func<int, string>), method))(input);
		}

		[TestMethod]
		[DataRow(nameof(ClosureFixtures.SharedCapture), 0, "7,14,14")]
		[DataRow(nameof(ClosureFixtures.SharedCapture), 5, "12,24,24")]
		[DataRow(nameof(ClosureFixtures.SeparateCalls), 3, "3,6,3,9")]
		[DataRow(nameof(ClosureFixtures.LoopIterations), 0, "")]
		[DataRow(nameof(ClosureFixtures.LoopIterations), 3, "13,23,33,16,26,36")]
		[DataRow(nameof(ClosureFixtures.NestedScopes), 2, "0,1,3,6")]
		[DataRow(nameof(ClosureFixtures.LocalFunctionMutation), 0, "unchanged")]
		[DataRow(nameof(ClosureFixtures.LocalFunctionMutation), 4, "10,4")]
		[DataRow(nameof(ClosureFixtures.ByReferenceMutation), 0, "unchanged")]
		[DataRow(nameof(ClosureFixtures.ByReferenceMutation), 6, "6")]
		[DataRow(nameof(ClosureFixtures.TryFinally), 0, "caught,1,12,3")]
		[DataRow(nameof(ClosureFixtures.TryFinally), 1, "returned,1,12")]
		[DataRow(nameof(ClosureFixtures.TryFinally), 2, "completed,1,12,3")]
		[DataRow(nameof(ClosureFixtures.FinallyPerIteration), 3, "10,skip,12,3")]
		public void CleanedClosureBehavesAsCompiled(string name, int input, string expected) {
			var built = variants.Value;
			Assert.AreEqual(expected, Run(typeof(ClosureFixtures), name, input), "compiled");
			Assert.AreEqual(expected, Run(built.Before, name, input), "before cleaning");
			Assert.AreEqual(expected, Run(built.After, name, input), "after cleaning");
		}

		static bool IsCompilerGenerated(IType? type) => type?.FullName.Contains("/<>c") == true;

		// Allocation, capture access, delegate targets and calls, by name. Layout may change; these may not.
		static List<string> ClosureOperations(MethodDef method) =>
			method.Body.Instructions
				.Where(i => i.Operand is IField f && IsCompilerGenerated(f.DeclaringType) ||
					i.Operand is IMethod || i.OpCode == OpCodes.Initobj)
				.Select(i => i.OpCode.Name + " " + ((IFullName)i.Operand).FullName)
				.OrderBy(s => s, StringComparer.Ordinal).ToList();

		[TestMethod]
		public void CleaningRemovesInsertedFlowAndKeepsClosureOperations() {
			var built = variants.Value;
			var before = FixtureMethods(built.Original).ToList();
			var after = FixtureMethods(built.Cleaned).ToDictionary(m => m.MDToken.Raw);
			Assert.AreEqual(before.Count, after.Count);
			foreach (var expected in before) {
				var actual = after[expected.MDToken.Raw];
				var name = expected.FullName;
				Assert.IsGreaterThan(0, built.Inserted[expected.MDToken.Raw], name);
				Assert.IsFalse(actual.Body.Instructions.Any(i => i.OpCode == OpCodes.Switch), name);
				Assert.AreEqual(expected.Body.Instructions.Count(i => i.OpCode == OpCodes.Throw),
					actual.Body.Instructions.Count(i => i.OpCode == OpCodes.Throw), name);
				CollectionAssert.AreEqual(ClosureOperations(expected), ClosureOperations(actual), name);
				CollectionAssert.AreEqual(
					expected.Body.ExceptionHandlers.Select(h => h.HandlerType).ToList(),
					actual.Body.ExceptionHandlers.Select(h => h.HandlerType).ToList(), name);
			}
		}

		[TestMethod]
		public void FixturesContainTheIntendedClosureShapes() {
			var module = variants.Value.Original;
			var root = module.Find(typeof(ClosureFixtures).FullName, true);
			var displays = root.NestedTypes.Where(t => t.Name.Contains("DisplayClass")).ToList();
			Assert.IsTrue(displays.Any(t => t.IsValueType), "struct closure for a local function");
			Assert.IsTrue(displays.Any(t => !t.IsValueType), "class closure for a delegate");
			var handlers = FixtureMethods(module).SelectMany(m => m.Body.ExceptionHandlers).ToList();
			Assert.IsTrue(handlers.Any(h => h.IsFinally), "finally handler");
			Assert.IsTrue(handlers.Any(h => h.IsFilter), "exception filter");

			// The per-iteration capture is allocated between a backward branch and its target.
			var code = root.FindMethod(nameof(ClosureFixtures.LoopIterations)).Body.Instructions;
			Assert.IsTrue(code.Any(i => i.OpCode == OpCodes.Newobj && IsCompilerGenerated(((IMethod)i.Operand).DeclaringType) &&
				code.Any(b => b.Offset > i.Offset && b.Operand is Instruction t && t.Offset <= i.Offset)));
		}
	}

	/// <summary>Compiled into this assembly, then read back, cleaned and executed by the tests above.</summary>
	static class ClosureFixtures {
		// Two delegates and the method body use one capture.
		internal static string SharedCapture(int input) {
			int total = 0;
			Func<int, int> add = value => total += value;
			Func<int> read = () => total;
			add(input);
			add(7);
			if (total == 0)
				return "stale";
			int first = read();
			total *= 2;
			return first + "," + read() + "," + add(0);
		}

		static Func<int> Counter(int step) {
			int total = 0;
			return () => {
				if (total == 0)
					total = step;
				else
					total += step;
				return total;
			};
		}

		// State persists across invocations of one delegate, not across calls to its factory.
		internal static string SeparateCalls(int input) {
			var first = Counter(input);
			var second = Counter(input);
			return first() + "," + first() + "," + second() + "," + first();
		}

		// 'own' is new in every iteration; 'shared' is one variable for all of them.
		internal static string LoopIterations(int input) {
			var actions = new List<Func<int>>();
			int shared = 0;
			for (int i = 0; i < input; i++) {
				int own = (i + 1) * 10;
				shared++;
				actions.Add(() => {
					own += shared;
					return own;
				});
			}
			var results = new List<int>();
			for (int pass = 0; pass < 2; pass++) {
				foreach (var action in actions)
					results.Add(action());
			}
			return string.Join(",", results);
		}

		// Inner display classes link to outer ones; the capture-free lambda uses the static cache.
		internal static string NestedScopes(int input) {
			int sum = 0;
			var results = new List<int>();
			for (int i = 0; i < input; i++) {
				int outer = i;
				for (int j = 0; j < input; j++) {
					int inner = outer * input + j;
					Action add = () => sum += inner;
					add();
					results.Add(sum);
				}
			}
			return string.Join(",", results.Select(value => value.ToString()));
		}

		// No delegate is created, so the captures are fields of a struct passed by reference.
		internal static string LocalFunctionMutation(int input) {
			int total = 0;
			int calls = 0;
			Add(input);
			if (total == 0)
				return "unchanged";
			return total + "," + calls;

			void Add(int value) {
				if (value == 0)
					return;
				total += value;
				calls++;
				Add(value - 1);
			}
		}

		// An ordinary int local changed only through its address.
		internal static string ByReferenceMutation(int input) {
			int value = 0;
			Set(ref value, input);
			if (value == 0)
				return "unchanged";
			return value.ToString();

			static void Set(ref int target, int source) => target = source;
		}

		// Three ways out of the protected region. The filter runs before the finally, so it must see
		// stage 1, while the catch body runs after it.
		internal static string TryFinally(int input) {
			var trace = new List<int>();
			int stage = 0;
			Action advance = () => {
				stage++;
				trace.Add(stage);
			};
			string Leave(int mode) {
				try {
					advance();
					if (mode == 0)
						throw new InvalidOperationException();
					if (mode == 1)
						return "returned";
				}
				finally {
					stage += 10;
					advance();
					stage = 2;
				}
				advance();
				return "completed";
			}
			string result;
			try {
				result = Leave(input);
			}
			catch (InvalidOperationException) when (stage == 1) {
				advance();
				result = "caught";
			}
			return result + "," + string.Join(",", trace);
		}

		// The capture made inside each try is distinct, while the finally updates a shared one.
		internal static string FinallyPerIteration(int input) {
			int finished = 0;
			var actions = new List<Func<string>>();
			for (int i = 0; i < input; i++) {
				try {
					int own = i + 10;
					if (i == 1) {
						actions.Add(() => "skip");
						continue;
					}
					actions.Add(() => own.ToString());
				}
				finally {
					finished++;
				}
			}
			if (finished == 0)
				return "stale";
			actions.Add(() => finished.ToString());
			return string.Join(",", actions.Select(action => action()));
		}
	}
}
