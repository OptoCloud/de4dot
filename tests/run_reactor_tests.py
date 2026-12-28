#!/usr/bin/env python3
"""
Run the .NET Reactor IL fixtures: assemble -> de4dot -> check what a pass decided.

Covers five passes, because they share every expensive part -- locating ilasm, forcing the Reactor
deobfuscator, reading the decision back:

  * `RelationalDispatchResolver` -- which dispatch shapes it collapses and which it refuses.
  * `CflowConstantsInliner`      -- whether it folds module constants, which turns on a premise the
                                    corpus can never falsify (there, the premise always holds), so
                                    the refusal path exists only here.
  * `DotNetReactorCflowDeobfuscator` -- whether it folds a call-based opaque predicate, and more
                                    importantly which ones it refuses. A wrong fold deletes a live
                                    arm and still verifies, so nothing else in the tree catches it.
  * `FakeInstanceStubFixer`      -- whether callers of a mistyped forwarding stub reach its target.
  * `GenericConstantDecrypter`   -- whether it recognises a decrypter declared with either 32-bit
                                    parameter type, and gets the constants back out.

Why this exists alongside test.ps1
----------------------------------
`test.ps1` is Windows-only in practice -- it hardcodes NETFX tool paths and a `win-x64` de4dot -- and
it byte-compares disassembled IL against a checked-in `.cleaned.il`. Neither works here: there is no
pwsh, and a byte comparison against output from a different ildasm build fails for reasons that have
nothing to do with de4dot.

So these fixtures assert a **property** instead of an exact rendering: what
`RelationalDispatchResolver` decided, read from its own trace, plus whether the dispatch survived.
That is what the pass claims, it is stable across toolchain versions, and a fixture that fails says
something specific rather than "the output moved".

Requires ilasm, and ildasm for the assertions that read the output back; `--fetch-tools` restores
both from NuGet if they are missing, so the next person does not repeat the archaeology. Nothing here touches the corpus -- the acceptance check for a real change is
still the downstream scorecard.

    python3 tests/run_reactor_tests.py [--fetch-tools] [--keep]
"""

import argparse
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
FIXTURES = ROOT / "tests" / "samples" / "xorswitch"
RID = "win-x64" if sys.platform == "win32" else "linux-x64"
EXE = ".exe" if sys.platform == "win32" else ""

# Pinned so a fixture failure is never "the tool moved". Any version that assembles this IL is fine;
# the assertions do not depend on the assembler's output formatting.
ILASM_PKG = f"runtime.{RID}.Microsoft.NETCore.ILAsm"
ILDASM_PKG = f"runtime.{RID}.Microsoft.NETCore.ILDAsm"
ILASM_VER = "9.0.0"


class Expectation:
    """What a fixture must make a pass decide."""

    def __init__(self, name, outcome=None, resolved=None, switch_gone=None, calls=None,
                 source=None, log_contains=(), log_lacks=(), body_lacks=(), il_contains=(),
                 il_lacks=(), blobs=None, files_written=(), body_pattern=None, switch_returns=None):
        self.name = name
        self.outcome = outcome            # substring expected in the resolver's outcome line
        self.resolved = resolved          # True: it applied a plan; False: it must not have
        self.switch_gone = switch_gone    # True: no switch left in Target::Run
        self.calls = calls                # exact order of Marker calls left in Target::Run
        # Generated fixtures: a callable returning IL text, for shapes that need ~100 near-identical
        # members. Writing those out by hand would be 900 lines of noise nobody would read, and the
        # .il still lands in the workspace, so --keep leaves it just as inspectable.
        self.source = source
        self.log_contains = log_contains  # substrings de4dot's output must contain
        self.log_lacks = log_lacks        # substrings it must not
        self.switch_returns = switch_returns
        self.body_pattern = body_pattern
        self.body_lacks = body_lacks      # opcodes/text that must be gone from Target::Run
        self.il_contains = il_contains    # text that must survive anywhere in the output module
        self.il_lacks = il_lacks          # text that must not
        # Embedded managed resources. ilasm materialises `.mresource public 'x' { }` by opening a
        # file literally named x, so the blob has to sit next to the .il under its resource name.
        self.blobs = blobs                # callable -> {resource name: bytes}
        self.files_written = files_written  # files de4dot must produce beside its output


# ------------------------------------------------------------------ generated cflow-constants IL

# Above CflowConstantsInliner's >=100 threshold with room to spare, so the fixture is testing the
# premise check rather than sitting on the selection boundary.
CONST_COUNT = 120


def cflow_candidate_il():
    # Discovery visits Run before Init. With both guard fields still unknown,
    # committing that speculative rewrite can turn the second call into a loop.
    fields = "\n".join(f"  .field public static int32 pad{i}" for i in range(CONST_COUNT))
    candidate = f"""
.class public auto ansi abstract sealed Target extends [mscorlib]System.Object
{{
{fields}
  .method assembly hidebysig static void Run() cil managed
  {{
    .maxstack 3
    .locals init (uint32 V_0, int32 V_1)
    ldc.i4.1
    stloc.1
    ldloc.1
  DISPATCH:
    switch (SEED, CHECK_FLAG, AFTER_A, AFTER_B, DONE, CASE_A)
    br SEED
  AFTER_B:
    ldloc.0
    ldc.i4.4
    mul
    ldc.i4.4
    xor
    br MIX
  CHECK_FLAG:
    ldsfld bool Marker::enabled
    brfalse DONE
    ldc.i4.0
    ldsfld int32 Consts::f1
    brfalse DISPATCH
    pop
    ldc.i4.0
    br DISPATCH
  CASE_A:
    call void Marker::A()
    ldc.i4.0
    ldsfld int32 Consts::f0
    brtrue DISPATCH
    pop
    ldc.i4.2
    br DISPATCH
  DONE:
    ret
  CASE_B:
    call void Marker::B()
    ldc.i4.3
    ldsfld int32 Consts::f1
    brtrue DISPATCH
    pop
    ldc.i4.0
    br DISPATCH
  AFTER_A:
    ldloc.0
    ldc.i4.3
    mul
    ldc.i4.4
    xor
    br MIX
  SEED:
    ldc.i4.5
  MIX:
    ldc.i4.4
    xor
    dup
    stloc.0
    ldc.i4.4
    rem.un
    switch (DONE, CASE_A, SEED, CASE_B)
    ldc.i4.4
    br DISPATCH
  }}
}}
.class public auto ansi abstract sealed Marker extends [mscorlib]System.Object
{{
  .field public static bool enabled
  .method public static void A() cil managed {{ ret }}
  .method public static void B() cil managed {{ ret }}
}}
"""
    return cflow_constants_il([("Consts", "    call void Consts::Init()")], [],
                              candidate=candidate, first_value=0)


def cflow_constants_il(types, reads, helper_for=None, candidate=None, first_value=1000,
                       hidden=False, visibility="public", helper_body=None) -> str:
    """
    One or more sealed types of static int32 constants, each with the method that stores them, shaped
    exactly as CflowConstantsInliner selects: sealed, >=100 fields, a static assembly-visible
    initialiser whose body is `ldc.i4; stsfld` pairs.

    `types` is a list of (name, cctor_body). A cctor_body of None emits no .cctor at all, which is a
    different refusal from one that exists but calls elsewhere. Whether a type's .cctor reaches its
    initialiser is the whole variable here: it is what decides if folding that type's constants is
    justified, and with several types it also decides which one gets selected.

    `reads` are the fields Target::Run loads, as "Type::fN" -- the sites the fold would rewrite.
    `helper_for` adds a method calling that type's Init() from outside the .cctor chain, the case a
    check counting callers would accept and this one must not. `helper_body` replaces that call.

    `hidden` makes the initialiser store through reflection, so the module contains no stsfld to
    harvest. That stands in for a virtualized initialiser: the values exist only once it has run.
    """
    blocks = []
    for name, cctor_body in types:
        fields = "\n".join(f"  .field {visibility} static int32 f{i}" for i in range(CONST_COUNT))
        stores = "\n".join(f"    ldc.i4 {first_value + i}\n    stsfld int32 {name}::f{i}"
                            for i in range(CONST_COUNT))
        if hidden:
            stores = f"""\
    ldc.i4.0
    stloc.0
  NEXT:
    ldtoken {name}
    call class [mscorlib]System.Type [mscorlib]System.Type::GetTypeFromHandle(valuetype [mscorlib]System.RuntimeTypeHandle)
    ldc.i4.s 56
    callvirt instance class [mscorlib]System.Reflection.FieldInfo[] [mscorlib]System.Type::GetFields(valuetype [mscorlib]System.Reflection.BindingFlags)
    ldloc.0
    ldelem.ref
    ldnull
    ldloc.0
    ldc.i4 {first_value}
    add
    box [mscorlib]System.Int32
    callvirt instance void [mscorlib]System.Reflection.FieldInfo::SetValue(object, object)
    ldloc.0
    ldc.i4.1
    add
    dup
    stloc.0
    ldc.i4 {CONST_COUNT}
    blt NEXT"""
        cctor = "" if cctor_body is None else f"""\
  .method private hidebysig specialname rtspecialname static void .cctor() cil managed
  {{
    .maxstack 8
{cctor_body}
    ret
  }}
"""
        blocks.append(f""".class public sealed auto ansi beforefieldinit {name} extends [mscorlib]System.Object
{{
{fields}

  .method assembly hidebysig static void Init() cil managed
  {{
    .maxstack 6
    .locals init (int32 V_0)
{stores}
    ret
  }}

{cctor}
  .method assembly hidebysig static void Unrelated() cil managed
  {{
    .maxstack 8
    ret
  }}
}}
""")

    # A custom candidate must precede the constants type in metadata order.
    header = """.assembly extern mscorlib { .ver 4:0:0:0 }
.assembly cflow { }
.module cflow.dll
"""
    body = "\n".join(blocks)
    if candidate is not None:
        return header + candidate + body
    loads = "\n".join(f"    ldsfld int32 {r}" for r in reads)
    adds = "\n".join("    add" for _ in range(len(reads) - 1))
    helper_body = helper_body or f"    call void {helper_for}::Init()"
    helper = "" if helper_for is None else f"""
  .method public hidebysig static void Helper() cil managed
  {{
    .maxstack 8
{helper_body}
    ret
  }}
"""
    return header + f"""
{body}
.class public auto ansi beforefieldinit Target extends [mscorlib]System.Object
{{
  .method public hidebysig static int32 Run() cil managed
  {{
    .maxstack 4
{loads}
{adds}
    ret
  }}
{helper}}}
"""



def costura_host_il() -> str:
    """A Costura-packed host: one plain assembly, one raw-deflated, one .pdb, one non-PE."""
    return """.assembly extern mscorlib { .ver 4:0:0:0 }
.assembly costura_host { }
.module costura_host.dll
.mresource public 'costura.plain.dll' { }
.mresource public 'costura.packed.dll.compressed' { }
.mresource public 'costura.notes.pdb' { }
.mresource public 'costura.bogus.dll' { }
.class public auto ansi abstract sealed beforefieldinit Target
    extends [mscorlib]System.Object
{
  .method public hidebysig static void Run() cil managed { .maxstack 1  ret }
}
"""


def costura_blobs() -> dict:
    """
    The resources the host embeds. The two assemblies are real ones -- a hand-rolled PE header is
    not enough, because what consumes them further down loads them as assemblies.
    """
    import zlib
    payload = _assemble_payload()
    deflated = zlib.compressobj(9, zlib.DEFLATED, -15)          # raw deflate, as Costura writes it
    return {
        "costura.plain.dll": payload,
        "costura.packed.dll.compressed": deflated.compress(payload) + deflated.flush(),
        "costura.notes.pdb": b"not an assembly, and must be skipped rather than written out",
        "costura.bogus.dll": b"named like an assembly, but has no MZ and must not be claimed",
    }


_payload_cache = {}


def _assemble_payload() -> bytes:
    if "bytes" not in _payload_cache:
        ilasm = find_ilasm(False)
        with tempfile.TemporaryDirectory() as tmp:
            tmp = Path(tmp)
            (tmp / "p.il").write_text(
                ".assembly extern mscorlib { .ver 4:0:0:0 }\n.assembly payload { }\n"
                ".module payload.dll\n"
                ".class public auto ansi abstract sealed P extends [mscorlib]System.Object\n"
                "{ .method public hidebysig static void Go() cil managed { .maxstack 1  ret } }\n")
            flag = "/" if sys.platform == "win32" else "-"
            subprocess.run([str(ilasm), f"{flag}dll", f"{flag}quiet", str(tmp / "p.il"),
                            f"{flag}output={tmp / 'payload.dll'}"], capture_output=True, check=True)
            _payload_cache["bytes"] = (tmp / "payload.dll").read_bytes()
    return _payload_cache["bytes"]

# ------------------------------------------------------------------ generated generic-decrypter IL

DECRYPTED_TEXT = "generic decrypter fixture"
DECRYPTED_ARRAY = (11, 22, 33)


def generic_decrypter_il(arg_type: str) -> str:
    """
    A `!!0 Get<T>(arg_type)` constant decrypter over a byte[] that the module's .cctor fills, called
    for one string from Target::Run and one int32[] from Target::Values.

    The body only has to match what GenericConstantDecrypter reads out of it: nothing calls it at
    run time, because extraction runs the .cctor alone. The string's argument has its top bit
    set, so as a uint32 it is out of int32's range once boxed.
    """
    mul, xor = 0x9E3779B1, 0x5A17C3E5
    text = DECRYPTED_TEXT.encode()
    data = len(text).to_bytes(4, "little") + text
    data += bytes(-len(data) % 4)
    array_offset = len(data)
    # An array is the byte count of the rest, its element count, then the elements. The byte count
    # therefore covers the element count too: taking it for the size of the elements alone reads one
    # int32 too many, here the trailing guard value.
    data += b"".join(v.to_bytes(4, "little")
                     for v in (4 + 4 * len(DECRYPTED_ARRAY), len(DECRYPTED_ARRAY), *DECRYPTED_ARRAY, 99))

    def argument(flag: int, offset: int) -> int:
        # Inverse of the decrypter's `(arg * mul) ^ xor`. The result's top two bits pick the kind,
        # and the low 30 are the offset / 4.
        value = ((flag << 30 | offset >> 2) ^ xor) * pow(mul, -1, 1 << 32) % (1 << 32)
        return value - (1 << 32) if value >> 31 else value

    assert argument(0, 0) < 0, "the constants must give an argument with the top bit set"

    stores = "\n".join(f"    dup\n    ldc.i4 {i}\n    ldc.i4 {b}\n    stelem.i1"
                       for i, b in enumerate(data))
    return f""".assembly extern mscorlib {{ .ver 4:0:0:0 }}
.assembly generic {{ }}
.module generic.dll

.field assembly static uint8[] data

.method private hidebysig specialname rtspecialname static void .cctor() cil managed
{{
  .maxstack 4
    ldc.i4 {len(data)}
    newarr [mscorlib]System.Byte
{stores}
    stsfld uint8[] data
    ret
}}

.method assembly hidebysig static !!0 Get<T>({arg_type} id) cil managed
{{
  .maxstack 3
  .locals init (!!0 V_0)
    ldarg.0
    ldc.i4 {mul - (1 << 32)}
    mul
    ldc.i4 {xor}
    xor
    starg.s id
    ldsfld uint8[] data
    pop
    ldloc.0
    ret
}}

.class public auto ansi beforefieldinit Target extends [mscorlib]System.Object
{{
  .method public hidebysig static string Run() cil managed
  {{
    .maxstack 2
    ldc.i4 {argument(0, 0)}
    call !!0 Get<string>({arg_type})
    ret
  }}
  .method public hidebysig static int32[] Values() cil managed
  {{
    .maxstack 2
    ldc.i4 {argument(2, array_offset)}
    call !!0 Get<int32[]>({arg_type})
    ret
  }}
}}
"""


EXPECTATIONS = [
    # The shape slice 1 exists for: two sites, every transition determined, no payload block
    # entered twice. Must collapse to straight-line code calling A then B in that order.
    Expectation("two_site_linear", resolved=True, switch_gone=True, calls=["A", "B"]),

    # The same payload REGION is reached in two configurations -- A() twice, then B(), then exit --
    # so it must be specialised into two copies. Collapsing a state-dependent region to one answer is
    # the historic corruption; refusing it was slice 1's correct-but-limited behaviour.
    Expectation("shared_payload", resolved=True, switch_gone=True, calls=["A", "A", "B"]),

    # AFTER_FIRST reads a state set two dispatches earlier. Another known state also lands in range
    # there, but selects the exit, so taking the first one that fits deletes the loop.
    Expectation("state_through_outer", switch_gone=True, calls=["A", "B"], body_lacks=["rem.un"],
                body_pattern=r"(IL_\w+):\s+call\s+void Marker::B\(\)(?s:.*)\badd\b(?s:.*)\bbr(?:\.s)?\s+\1\b"),

    # The dispatch value comes out of a call, so nothing about it is knowable. Must refuse.
    Expectation("call_dependent", outcome="Undetermined", resolved=False),

    # --- StateMachineTracer: proving a machine cannot terminate ---------------------------------
    # The exit is a switch target in both, so it is CFG-reachable and the body verifies. What differs
    # is whether any value the machine can produce selects it -- which is the distinction a plain
    # reachability walk cannot make, and the reason one was tried and reverted.

    # Both full states choose the same runtime switch. The default must
    # still depend on the sign of the input after the outer dispatch folds.
    Expectation("runtime_shared_state", body_lacks=["rem.un"],
                body_pattern=r"(?s)\b(?:blt|bge)(?:\.s)?\s+IL_\w+.*\bswitch\b.*\bswitch\b",
                il_contains=["ldc.i4.m1"]),
    # The two states now produce the same default (2 and 14 modulo 6).
    # Only one table and no redundant sign test should remain.
    Expectation("runtime_equivalent", body_lacks=["rem.un", "blt", "bge"],
                source=lambda: (FIXTURES / "runtime_shared_state.il").read_text()
                    .replace("ldc.i4.s 18", "ldc.i4.2\n      mul\n      ldc.i4.s 17"),
                switch_returns=([0, 1, 2], -1)),
    Expectation("runtime_shifted", body_lacks=["rem.un"],
                source=lambda: (FIXTURES / "runtime_shared_state.il").read_text()
                    .replace("switch (FIRST", "ldc.i4.1\n      sub\n      switch (FIRST"),
                body_pattern=r"(?s)\b(?:blt|bge)(?:\.s)?\s+IL_\w+.*\bsub\b.*\bswitch\b.*\bsub\b.*\bswitch\b",
                il_contains=["ldc.i4.m1"]),
    # A polling loop forces the per-site resolver. The private default
    # must inherit state 1 even though the selector subtracts a lower bound.
    Expectation("runtime_offset_default", body_lacks=["rem.un"], switch_returns=([0, 1, 2], -1),
                body_pattern=r"(?s)\bsub\b.*\bswitch\b",
                source=lambda: (FIXTURES / "runtime_default.il").read_text()
                    .replace("READ:\n", "READ:\n      ldsfld int32 Target::selection\n      brfalse READ\n")
                    .replace("switch (FIRST", "ldc.i4.1\n      sub\n      switch (FIRST")),
    Expectation("runtime_default", body_lacks=["rem.un"], switch_returns=([0, 1, 2], -1)),
    # A payload before the selector must run once, and the unmatched
    # selection must still see the state that entered this case.
    Expectation("runtime_payload", body_lacks=["rem.un"], switch_returns=([0, 1, 2], -1),
                body_pattern=r"stsfld\s+int32 Target::observed",
                source=lambda: (FIXTURES / "runtime_default.il").read_text()
                    .replace("int32 selection", "int32 selection\n  .field public static int32 observed")
                    .replace("CHOOSE:\n", "CHOOSE:\n      ldloc.1\n      stsfld int32 Target::observed\n")),
    Expectation("runtime_argument", body_lacks=["rem.un"], switch_returns=([0, 1, 2], -1),
                source=lambda: (FIXTURES / "runtime_default.il").read_text()
                    .replace("Run()", "Run(int32)")
                    .replace("ldloc.1", "ldarg.0")),

    # Neither version has a reachable exit. Preserve the original A -> B -> A cycle.
    Expectation("dead_exit_constant_states",
                log_lacks=["Dispatch resolution rejected"], calls=["A", "B"],
                body_pattern=r"(IL_\w+):\s+call\s+void Marker::A\(\)\s+"
                             r"IL_\w+:\s+call\s+void Marker::B\(\)\s+IL_\w+:\s+br(?:\.s)?\s+\1\b"),

    # The feeder is a call, so every target stays possible and the exit is reachable. Must NOT be
    # rejected -- the safety direction, where imprecision costs a missed defect and never a deleted
    # correct resolution.
    Expectation("dead_exit_unknown_feeder",
                log_lacks=["Dispatch resolution rejected"]),

    # One arm returns, the other cycles forever, and the branch is untracked. The exit shows up in
    # the widened set, so the verdict must be exit-reachable -- which is precisely NOT a proof that
    # the method terminates, and is why the verdict carries that name. Nothing may be rejected here.
    Expectation("exit_reachable_not_proven",
                # The verdict itself is not observable here -- the end-of-run gate only reports
                # methods that still carry a switch. What IS observable is the claim that matters,
                # and it is the exact inverse of dead_exit_constant_states, which reports
                # "1 non-terminating" for a body of otherwise identical shape.
                log_contains=["State-machine trace: 0 non-terminating"],
                log_lacks=["Dispatch resolution rejected"]),

    # --- Costura.Fody extraction ---------------------------------------------------------------
    # Four resources, and only two are assemblies. The two that are must come out byte-identical --
    # including through raw deflate -- and the .pdb and the non-PE must be declined rather than
    # written somewhere that can only fail to load them.
    Expectation("costura_host",
                source=costura_host_il,
                blobs=costura_blobs,
                log_contains=["Costura: extracting 2 embedded"],
                log_lacks=["notes.pdb", "bogus.dll", "could not write"],
                files_written=["plain.dll", "packed.dll"]),

    # --- CflowConstantsInliner: the premise check -------------------------------------------------
    # The corpus cannot test any of this. There the .cctor always calls the initialiser, so the
    # refusal path never runs and a regression in it would be invisible until an assembly that needs
    # it shows up -- as a silently wrong branch, since these constants feed opaque predicates.

    Expectation("cflow_candidate", source=cflow_candidate_il, calls=["A", "B"],
                switch_gone=True, body_pattern=r"brfalse(?:\.s)?\s+(IL_\w+)\s+"
                r"IL_\w+:\s+call\s+void Marker::A\(\)\s+IL_\w+:\s+call\s+void Marker::B\(\)\s+\1:\s+ret\b"),

    # Justified: the type's .cctor calls the initialiser, so the CLR runs it before the first read of
    # any field on that type. Fold, and the now-unused constants type goes away.
    Expectation("cflow_cctor_calls_init",
                source=lambda: cflow_constants_il([("Consts", "    call void Consts::Init()")],
                                                  reads=["Consts::f7", "Consts::f11"]),
                log_contains=["Cflow constants:", "inlined at"],
                log_lacks=["not folding"],
                body_lacks=["ldsfld"],
                il_lacks=["Consts"]),

    # No .cctor at all: nothing makes the stores happen before the reads, so the constants must be
    # left alone -- AND the type must survive, because the ldsfld sites still refer to it.
    Expectation("cflow_no_cctor",
                source=lambda: cflow_constants_il([("Consts", None)],
                                                  reads=["Consts::f7", "Consts::f11"]),
                log_contains=["not folding", ".cctor does not call it"],
                il_contains=["Consts", "ldsfld"]),

    # The discriminating case: the initialiser IS called, but from an ordinary method rather than
    # the .cctor. A check that counted callers would accept this; nothing here says Helper() ever
    # runs, so the fields may well still be 0 when Run() reads them. Must refuse.
    # #15: the first shape match fails the premise and the second passes. Selection must move on
    # rather than treat the first as final -- ConstsB's constants are foldable and forfeiting them
    # would be a silent readability loss. ConstsA's reads must survive untouched.
    Expectation("cflow_second_candidate",
                source=lambda: cflow_constants_il(
                    [("ConstsA", None), ("ConstsB", "    call void ConstsB::Init()")],
                    reads=["ConstsA::f3", "ConstsB::f7"]),
                log_contains=["not folding", "ConstsA::Init", "ConstsB::Init", "inlined at"],
                il_contains=["ConstsA", "ConstsA::f3"],
                il_lacks=["ConstsB::f7"]),

    Expectation("cflow_called_outside_cctor",
                source=lambda: cflow_constants_il([("Consts", "    call void Consts::Unrelated()")],
                                                  reads=["Consts::f7", "Consts::f11"],
                                                  helper_for="Consts"),
                log_contains=["not folding", "Target::Helper"],
                il_contains=["Consts", "ldsfld"]),

    # The initialiser stores nothing the module shows, as when its body was virtualized. The values
    # can still be read back after running the .cctor, and nothing visible changes them later.
    Expectation("cflow_hidden_stores",
                source=lambda: cflow_constants_il([("Consts", "    call void Consts::Init()")],
                                                  reads=["Consts::f7", "Consts::f11"],
                                                  hidden=True, visibility="assembly"),
                log_contains=[f"Cflow constants: {CONST_COUNT} constant(s)", "inlined at 2 site(s)"],
                # f7 + f11, folded: 1007 + 1011.
                body_pattern=r"ldc\.i4\s+0x7e2\b",
                body_lacks=["ldsfld"]),

    # The same fields with one address taken elsewhere: a value read back once is only a snapshot, so
    # it must not be folded.
    Expectation("cflow_hidden_stores_address_taken",
                source=lambda: cflow_constants_il([("Consts", "    call void Consts::Init()")],
                                                  reads=["Consts::f7", "Consts::f11"],
                                                  hidden=True, visibility="assembly",
                                                  helper_for="Consts",
                                                  helper_body="    ldsflda int32 Consts::f7\n    ldc.i4.0\n    stind.i4"),
                log_lacks=["Cflow constants:"],
                il_contains=["Consts::f7", "Consts::f11"]),

    # Public fields could be written by another assembly.
    Expectation("cflow_hidden_stores_public",
                source=lambda: cflow_constants_il([("Consts", "    call void Consts::Init()")],
                                                  reads=["Consts::f7", "Consts::f11"], hidden=True),
                log_lacks=["Cflow constants:"],
                il_contains=["Consts::f7", "Consts::f11"]),

    # The .cctor runs but sets nothing. All zeros is a failed extraction, not 120 constants.
    Expectation("cflow_hidden_stores_never_run",
                source=lambda: cflow_constants_il([("Consts", "    call void Consts::Unrelated()")],
                                                  reads=["Consts::f7", "Consts::f11"],
                                                  hidden=True, visibility="assembly"),
                log_contains=["could not read the"],
                il_contains=["Consts::f7", "Consts::f11"]),

    # A stub declared as an instance method of a class its `this` never is. The call must end up on
    # the target it forwards to, and the stub must go. One whose target is not public stays, as an
    # honest static method, because its callers may not be allowed to name the target.
    Expectation("fake_instance_stub",
                log_contains=["Converted 2 fake-instance proxy stub(s) to static"],
                body_pattern=r"System\.Type::GetMethod\(",
                body_lacks=["Holder::Fake"],
                il_contains=["Holder::KeptStub"],
                il_lacks=["Holder::FakeGetMethod"]),

    # --- GenericConstantDecrypter: the 32-bit argument may be declared either way ----------------
    # The transform cannot observe the signedness, so both must decrypt. Accepting uint32 in the
    # signature alone is not enough: the inliner boxes the argument as the parameter's own type.
    *(Expectation(f"generic_decrypter_{arg_type}",
                  source=lambda arg_type=arg_type: generic_decrypter_il(arg_type),
                  log_contains=["Found 1 generic constant decrypter method(s)",
                                f'Decrypted string: "{DECRYPTED_TEXT}"',
                                f"Decrypted generic array: {4 * len(DECRYPTED_ARRAY)} bytes"],
                  body_pattern=f'ldstr\\s+"{DECRYPTED_TEXT}"',
                  il_contains=["RuntimeHelpers::InitializeArray"],
                  il_lacks=["Get<string>", "Get<int32[]>"])
      for arg_type in ("int32", "uint32")),

    # --- DotNetReactorCflowDeobfuscator: folding a call-based opaque predicate ------------------
    # Three bodies in the same position, differing only in what the callee can be proven to return.
    # Getting one of these wrong deletes a live arm and leaves a method that still verifies and still
    # terminates, so no gate downstream reports it -- these fixtures are the only thing that does.

    # Nothing assigns the tested field, so the predicate is a constant and the Dead arm is not code.
    Expectation("opaque_fold",
                log_contains=["Reactor cflow: folded predicate", "Pred::Test"],
                log_lacks=["fold declined"],
                calls=["Live"],
                body_lacks=["Marker::Dead"]),

    # The same fold on an internal field rather than a private one -- the visibility rule's happy
    # path, and the shape Reactor actually emits.
    Expectation("opaque_field_compare_null",
                log_contains=["Reactor cflow: folded predicate", "Pred::Test"],
                log_lacks=["fold declined"],
                calls=["Live"],
                body_lacks=["Marker::Dead"]),

    # `return Pick() > 0` in the same position: a real branch that ends in `cgt; ret`, which is what
    # the previous last-instruction heuristic mistook for a predicate. Both arms must survive.
    Expectation("opaque_real_computation",
                log_contains=["Reactor cflow: predicate fold declined", "Pred::Test",
                              "ends in cgt"],
                log_lacks=["folded predicate"],
                il_contains=["Marker::Dead", "Marker::Live"]),

    # The field IS assigned -- through ldsflda, so the module contains no store to find. A write check
    # that looks for stsfld folds this one and is wrong about which arm runs.
    Expectation("opaque_field_written_by_address",
                log_contains=["Reactor cflow: predicate fold declined", "Pred::Test",
                              "the field is assigned somewhere in the module"],
                log_lacks=["folded predicate"],
                il_contains=["Marker::Dead", "Marker::Live"]),
]



def find_ilasm(fetch: bool) -> Path:
    return _find_tool("ilasm", ILASM_PKG, fetch, required=True)


def find_ildasm(fetch: bool) -> Path | None:
    """
    Optional: without it the IL assertions cannot run. They are not silently skipped, though -- a
    fixture that needs the disassembly and does not have it fails, because a check nobody ran is
    indistinguishable from a check that passed.
    """
    return _find_tool("ildasm", ILDASM_PKG, fetch, required=False)


def _find_tool(name: str, package: str, fetch: bool, required: bool) -> Path | None:
    found = shutil.which(name)
    if found:
        return Path(found)
    cached = (Path.home() / ".nuget" / "packages" / package.lower() / ILASM_VER
              / "runtimes" / RID / "native" / f"{name}{EXE}")
    if cached.exists():
        return cached
    if not fetch:
        message = (f"{name} not found on PATH or at {cached}\n"
                   f"  Re-run with --fetch-tools to restore {package} {ILASM_VER} from NuGet.")
        if required:
            sys.exit(f"error: {message}")
        print(f"warning: {message}")
        return None

    print(f"Restoring {package} {ILASM_VER} ...")
    with tempfile.TemporaryDirectory() as tmp:
        proj = Path(tmp) / "fetch.csproj"
        proj.write_text(
            '<Project Sdk="Microsoft.NET.Sdk">'
            '<PropertyGroup><TargetFramework>net10.0</TargetFramework></PropertyGroup>'
            f'<ItemGroup><PackageDownload Include="{package}" Version="[{ILASM_VER}]" /></ItemGroup>'
            '</Project>')
        subprocess.run(["dotnet", "restore", str(proj)], check=True,
                       stdout=subprocess.DEVNULL, stderr=subprocess.STDOUT)
    if not cached.exists():
        sys.exit(f"error: restore completed but {cached} is still missing")
    cached.chmod(0o755)
    return cached


def find_de4dot() -> list[str]:
    """The built de4dot, discovered rather than hardcoded -- the target framework moves upstream."""
    candidates = list((ROOT / "Release").glob(f"net*/{RID}/de4dot.dll"))
    if not candidates:
        sys.exit(f"error: no de4dot build under {ROOT / 'Release'}/net*/{RID}/\n"
                 f"  Build it first:  dotnet build -c Release de4dot.net.slnf")
    # Highest framework version, compared as numbers. Sorting the paths as text picks net8.0 over
    # net10.0, and Release/net8.0 holds the pinned constdata worker's tree rather than a current host
    # build -- so the whole suite silently runs a de4dot that may be months old.
    def framework(path: Path) -> tuple:
        match = re.match(r"net(\d+)\.(\d+)$", path.parent.parent.name)
        return (int(match.group(1)), int(match.group(2))) if match else (0, 0)

    return ["dotnet", str(max(candidates, key=framework))]


OUTCOME_RE = re.compile(r"relational: outcome=(\w+)")
RESOLVED_RE = re.compile(r"XOR-switch relational: resolved (\d+) (?:edge|step)")


def check_switch_returns(body, cases, default):
    """Follow the branches of a single switch whose arms return small integer literals."""
    code = re.findall(r"(IL_\w+):\s+([\w.]+)\s*(.*?)(?=\s*IL_\w+:|\Z)", body, re.S)
    labels = {label: i for i, (label, _, _) in enumerate(code)}
    sites = [i for i, (_, op, _) in enumerate(code) if op == "switch"]
    if len(sites) != 1:
        return [f"expected one runtime switch, found {len(sites)}"]
    site = sites[0]
    targets = re.findall(r"IL_\w+", code[site][2])
    if len(targets) != len(cases):
        return [f"wrong number of switch arms: {targets}"]
    for index in [-1, *range(len(cases)), len(cases)]:
        valid = 0 <= index < len(cases)
        pos = labels.get(targets[index]) if valid else site + 1
        expected = cases[index] if valid else default
        seen = set()
        while pos is not None and pos < len(code) and pos not in seen:
            seen.add(pos)
            _, op, arg = code[pos]
            if op in ("br", "br.s"):
                pos = labels.get(arg.strip())
            elif op == "nop":
                pos += 1
            else:
                literal = "ldc.i4.m1" if expected == -1 else f"ldc.i4.{expected}"
                if op == literal and pos + 1 < len(code) and code[pos + 1][1] == "ret":
                    break
                return [f"selection {index} should return {expected}, reached {op}"]
        else:
            return [f"selection {index} loops or has a missing target"]
    return []


def run_fixture(exp: Expectation, ilasm: Path, ildasm: Path | None, de4dot: list[str],
                workdir: Path) -> list[str]:
    """Returns a list of failure descriptions; empty means the fixture passed."""
    if exp.blobs is not None:
        for blob_name, blob in exp.blobs().items():
            (workdir / blob_name).write_bytes(blob)

    if exp.source is not None:
        # Generated: write it into the workspace so --keep leaves the exact IL that was assembled,
        # not a template that has to be re-rendered to be read.
        src = workdir / f"{exp.name}.il"
        src.write_text(exp.source())
    else:
        src = FIXTURES / f"{exp.name}.il"
        if not src.exists():
            return [f"fixture source missing: {src}"]

    dll = workdir / f"{exp.name}.dll"
    out = workdir / f"{exp.name}-out.dll"
    # Option prefix differs by platform: the Windows build takes /DLL, the Unix build -dll.
    flag = "/" if sys.platform == "win32" else "-"
    asm = subprocess.run([str(ilasm), f"{flag}dll", f"{flag}quiet", str(src),
                          f"{flag}output={dll}"], capture_output=True, text=True, cwd=workdir)
    if asm.returncode != 0 or not dll.exists():
        return [f"ilasm failed:\n{asm.stdout[-1500:]}{asm.stderr[-1500:]}"]

    env = dict(os.environ, DE4DOT_XORSWITCH_TRACE="Run")
    # `-p dr4` forces the .NET Reactor v4 deobfuscator: these fixtures carry no Reactor markers, so
    # detection would score them as something else and the pass under test would never run. It is a
    # PER-FILE option, so it follows the filename -- de4dot silently mis-parses it before. `-v`
    # is global and must precede the file; the resolver logs its decision at verbose level.
    proc = subprocess.run(de4dot + ["-v", str(dll), "-p", "dr4", "-o", str(out)],
                          capture_output=True, text=True, env=env)
    log = proc.stdout + proc.stderr
    (workdir / f"{exp.name}.log").write_text(log)
    if proc.returncode != 0 or not out.exists():
        return [f"de4dot failed (exit {proc.returncode}):\n{log[-1500:]}"]

    failures = []
    outcomes = OUTCOME_RE.findall(log)
    applied = RESOLVED_RE.search(log) is not None

    if exp.resolved is True and not applied:
        failures.append(f"expected the resolver to apply a plan; outcomes seen: {outcomes or 'none'}")
    if exp.resolved is False and applied:
        failures.append("resolver applied a plan, but this fixture must be refused")
    if exp.outcome and exp.outcome not in outcomes:
        failures.append(f"expected outcome {exp.outcome}, got {outcomes or 'none'}")

    for name in exp.files_written:
        if not (workdir / name).exists():
            failures.append(f"expected de4dot to write {name} beside its output")

    for text in exp.log_contains:
        if text not in log:
            failures.append(f"expected {text!r} in de4dot's output")
    for text in exp.log_lacks:
        if text in log:
            failures.append(f"did not expect {text!r} in de4dot's output")

    if exp.il_contains or exp.il_lacks:
        full = disassemble(out, workdir, exp.name, ildasm)
        if full is None:
            failures.append("could not disassemble the output module")
        else:
            for text in exp.il_contains:
                if text not in full:
                    failures.append(f"expected {text!r} to survive in the output module")
            for text in exp.il_lacks:
                if text in full:
                    failures.append(f"expected {text!r} to be gone from the output module")

    if exp.switch_gone is not None or exp.calls is not None or exp.body_lacks or exp.body_pattern or exp.switch_returns:
        body = disassemble_run(out, workdir, exp.name, ildasm)
        if body is None:
            failures.append("could not read Target::Run back out of the output")
        else:
            if exp.switch_gone and "switch" in body:
                failures.append("a switch survived in Target::Run; the machine was not collapsed")
            if exp.calls is not None:
                got = re.findall(r"Marker::(\w+)\(\)", body)
                if got != exp.calls:
                    failures.append(f"payload sequence is {got}, expected {exp.calls}")
            if exp.switch_returns:
                failures.extend(check_switch_returns(body, *exp.switch_returns))
            if exp.body_pattern and not re.search(exp.body_pattern, body):
                failures.append(f"unexpected Target::Run control flow:\n{body}")
            for text in exp.body_lacks:
                if text in body:
                    failures.append(f"expected {text!r} to be gone from Target::Run")
    return failures


def disassemble(dll: Path, workdir: Path, name: str, ildasm: Path | None) -> str | None:
    """The whole output module, or None when there is no ildasm to produce it."""
    if ildasm is None:
        return None
    dump = workdir / f"{name}-out.il"
    flag = "/" if sys.platform == "win32" else "-"
    proc = subprocess.run([str(ildasm), str(dll), f"{flag}out={dump}"], capture_output=True, text=True)
    if proc.returncode != 0 or not dump.exists():
        return None
    return dump.read_text(errors="ignore")


def disassemble_run(dll: Path, workdir: Path, name: str, ildasm: Path | None) -> str | None:
    """Target::Run's body alone."""
    text = disassemble(dll, workdir, name, ildasm)
    if text is None:
        return None
    match = re.search(r"\.method[^{]*?Run\((?:int32(?:\s+\w+)?)?\)[^{]*?\{(.*?)\n  \}", text, re.S)
    return match.group(1) if match else None


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--fetch-tools", action="store_true",
                        help="restore ilasm and ildasm from NuGet if they are not already available")
    parser.add_argument("--keep", action="store_true", help="keep the working directory")
    args = parser.parse_args()

    ilasm = find_ilasm(args.fetch_tools)
    ildasm = find_ildasm(args.fetch_tools)
    de4dot = find_de4dot()
    workdir = Path(tempfile.mkdtemp(prefix="reactor-tests-"))

    failed = 0
    try:
        for exp in EXPECTATIONS:
            problems = run_fixture(exp, ilasm, ildasm, de4dot, workdir)
            if problems:
                failed += 1
                print(f"FAIL  {exp.name}")
                for line in problems:
                    print(f"        {line}")
            else:
                print(f"ok    {exp.name}")
    finally:
        if args.keep:
            print(f"\nworking directory kept: {workdir}")
        else:
            shutil.rmtree(workdir, ignore_errors=True)

    print(f"\n{len(EXPECTATIONS) - failed}/{len(EXPECTATIONS)} passed")
    return 1 if failed else 0


if __name__ == "__main__":
    raise SystemExit(main())
