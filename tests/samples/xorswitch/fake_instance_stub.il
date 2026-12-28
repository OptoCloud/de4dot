.assembly extern mscorlib { .ver 4:0:0:0 }
.assembly stub { }
.module stub.dll

.class private auto ansi beforefieldinit Hidden extends [mscorlib]System.Object
{
  .method assembly hidebysig instance int32 Compute(int32 x) cil managed noinlining
  {
    .maxstack 2
    ldarg.1
    ldarg.1
    mul
    ret
  }
  .method public hidebysig specialname rtspecialname instance void .ctor() cil managed
  {
    .maxstack 1
    ldarg.0
    call instance void [mscorlib]System.Object::.ctor()
    ret
  }
}

.class private auto ansi beforefieldinit Holder extends [mscorlib]System.Object
{
  // `this` is really a System.Type.
  .method assembly hidebysig instance class [mscorlib]System.Reflection.MethodInfo
      FakeGetMethod(string name, valuetype [mscorlib]System.Reflection.BindingFlags bindingAttr) cil managed noinlining
  {
    .maxstack 3
    ldarg.0
    ldarg.1
    ldarg.2
    call instance class [mscorlib]System.Reflection.MethodInfo [mscorlib]System.Type::GetMethod(string, valuetype [mscorlib]System.Reflection.BindingFlags)
    ret
  }
  // `this` is really a Hidden, whose method is not public.
  .method assembly hidebysig instance int32 KeptStub(int32 x) cil managed noinlining
  {
    .maxstack 2
    ldarg.0
    ldarg.1
    call instance int32 Hidden::Compute(int32)
    ret
  }
}

.class public auto ansi beforefieldinit Target extends [mscorlib]System.Object
{
  .method public hidebysig static class [mscorlib]System.Reflection.MethodInfo Run() cil managed
  {
    .maxstack 3
    ldtoken [mscorlib]System.String
    call class [mscorlib]System.Type [mscorlib]System.Type::GetTypeFromHandle(valuetype [mscorlib]System.RuntimeTypeHandle)
    ldstr "Concat"
    ldc.i4.s 40
    call instance class [mscorlib]System.Reflection.MethodInfo Holder::FakeGetMethod(string, valuetype [mscorlib]System.Reflection.BindingFlags)
    ret
  }
  .method public hidebysig static int32 Other() cil managed
  {
    .maxstack 2
    newobj instance void Hidden::.ctor()
    ldc.i4.5
    call instance int32 Holder::KeptStub(int32)
    ret
  }
}
