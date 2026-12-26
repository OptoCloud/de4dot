// Both incoming states select CHOOSE, but its default depends on the
// full state. Negative inputs return 1 and inputs >= 3 return -1.
.assembly extern mscorlib { .ver 4:0:0:0 }
.assembly runtime_shared_state { }
.module runtime_shared_state.dll

.class public auto ansi abstract sealed Target extends [mscorlib]System.Object
{
  .method public static int32 Run(int32 x) cil managed
  {
    .maxstack 2
    .locals init (uint32 V_0)
      ldarg.0
      ldc.i4.0
      blt NEGATIVE
      ldc.i4.s 17
      br DISPATCH
    NEGATIVE:
      ldc.i4.s 22
    DISPATCH:
      ldc.i4.s 17
      xor
      dup
      stloc.0
      ldc.i4.6
      rem.un
      switch (READ, CHOOSE, OTHER, FIRST, SECOND, THIRD)
      br OTHER
    READ:
      ldloc.0
      ldc.i4.s 16
      xor
      br DISPATCH
    CHOOSE:
      ldarg.0
      switch (FIRST, SECOND, THIRD)
      ldloc.0
      ldc.i4.s 18
      xor
      br DISPATCH
    OTHER:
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
