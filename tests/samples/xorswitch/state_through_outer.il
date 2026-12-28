.assembly extern mscorlib { .ver 4:0:0:0 }
.assembly state_through_outer { }
.module state_through_outer.dll

.class public auto ansi abstract sealed beforefieldinit Marker
    extends [mscorlib]System.Object
{
  .method public hidebysig static void A() cil managed { .maxstack 1  ret }
  .method public hidebysig static void B() cil managed { .maxstack 1  ret }
}

// A(); for (int i = 0; i < count; i++) B();
.class public auto ansi abstract sealed beforefieldinit Target
    extends [mscorlib]System.Object
{
  .method public hidebysig static void Run(int32 count) cil managed
  {
    .maxstack 4
    .locals init (int32 V_0, uint32 V_1, int32 V_2)
      ldc.i4.4
      stloc.2
      br LOAD

    LOAD:
      ldloc.2

    OUTER:
      switch (AFTER_FIRST, AFTER_NEXT, AFTER_BODY, ZERO, START)
      br AFTER_FIRST

    FIRST:
      call void Marker::A()
      ldc.i4.3
      br OUTER

    ZERO:
      ldc.i4.0
      stloc.0
      ldc.i4.0
      br OUTER

    AFTER_NEXT:
      ldloc.1
      ldc.i4 -1498842189
      mul
      ldc.i4 1743460617
      xor
      br INNER

    AFTER_BODY:                  // tried first, and a wrong seed for AFTER_FIRST
      ldc.i4 1162275143
      br INNER

    AFTER_FIRST:                 // reads the state that entered FIRST, two dispatches ago
      ldloc.1
      ldc.i4 -59040503
      mul
      ldc.i4 89638126
      xor
      br INNER

    TEST:
      ldloc.0
      ldarg.0
      bge DONE
      ldc.i4 -1080658178
      br INNER

    NEXT:
      ldloc.0
      ldc.i4.1
      add
      stloc.0
      ldc.i4.1
      br OUTER

    BODY:
      call void Marker::B()
      ldc.i4.2
      br OUTER

    START:
      ldc.i4 -1663810176

    INNER:
      ldc.i4 1022362247
      xor
      dup
      stloc.1
      ldc.i4.6
      rem.un
      switch (START, FIRST, TEST, DONE, NEXT, BODY)
      br START

    DONE:
      ret
  }
}
