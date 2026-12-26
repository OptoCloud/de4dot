// The outer state advances 0 -> 1 -> 2 on unmatched input. Reusing
// state 0 for the default sends it back to the runtime switch forever.
.assembly extern mscorlib { .ver 4:0:0:0 }
.assembly runtime_default { }
.module runtime_default.dll

.class public auto ansi abstract sealed Target extends [mscorlib]System.Object
{
  .field public static int32 selection

  .method public static int32 Run() cil managed
  {
    .maxstack 2
    .locals init (uint32 V_0, int32 V_1)
      ldc.i4.s 17
    DISPATCH:
      ldc.i4.s 17
      xor
      dup
      stloc.0
      ldc.i4.6
      rem.un
      switch (READ, CHOOSE, DEFAULT_RESULT, FIRST, SECOND, THIRD)
      br DEFAULT_RESULT
    READ:
      ldsfld int32 Target::selection
      stloc.1
      ldloc.0
      ldc.i4.3
      mul
      ldc.i4.s 16
      xor
      br DISPATCH
    CHOOSE:
      ldloc.1
      switch (FIRST, SECOND, THIRD)
      ldloc.0
      ldc.i4.3
      mul
      ldc.i4.s 16
      xor
      br DISPATCH
    DEFAULT_RESULT:
      ldc.i4.m1
      ret
    FIRST:
      ldc.i4.0
      ret
    SECOND:
      ldc.i4.1
      ret
    THIRD:
      ldc.i4.2
      ret
  }
}
