///|
fn lower_source_for_test(source : String) -> String {
  match @julia_lowering.parse_source_value(source) {
    Some(value) =>
      @julia_lowering.print_ir(
        @julia_lowering.lower_expr_with_source(
          @julia_lowering.last_statement(value),
          source,
        ),
      )
    None => "PARSE_ERROR"
  }
}

///|
test "JuliaLowering simple call linear IR" {
  assert_eq(
    lower_source_for_test("f(x, y)"),
    "1   TestMod.f\n" +
    "2   TestMod.x\n" +
    "3   TestMod.y\n" +
    "4   (call %₁ %₂ %₃)\n" +
    "5   (return %₄)",
  )
}

///|
test "JuliaLowering getproperty linear IR" {
  assert_eq(
    lower_source_for_test("x.a"),
    "1   TestMod.x\n" +
    "2   (call top.getproperty %₁ :a)\n" +
    "3   (return %₂)",
  )
}

///|
test "JuliaLowering literal pow and comparison chain" {
  assert_eq(
    lower_source_for_test("x^42"),
    "1   TestMod.^\n" +
    "2   TestMod.x\n" +
    "3   (call core.apply_type top.Val 42)\n" +
    "4   (call %₃)\n" +
    "5   (call top.literal_pow %₁ %₂ %₄)\n" +
    "6   (return %₅)",
  )
  assert_eq(
    lower_source_for_test("x < y(1) < z"),
    "1   TestMod.<\n" +
    "2   TestMod.x\n" +
    "3   TestMod.y\n" +
    "4   (call %₃ 1)\n" +
    "5   (call %₁ %₂ %₄)\n" +
    "6   (gotoifnot %₅ label₁₁)\n" +
    "7   TestMod.<\n" +
    "8   TestMod.z\n" +
    "9   (call %₇ %₄ %₈)\n" +
    "10  (return %₉)\n" +
    "11  (return false)",
  )
}

///|
test "JuliaLowering function code info" {
  assert_eq(
    lower_source_for_test("function f(x, y::T)\n    x + y\nend"),
    "1   (call core.define_method TestMod :f)\n" +
    "2   latestworld\n" +
    "3   TestMod.f\n" +
    "4   (call core.TypeEqOf %₃)\n" +
    "5   TestMod.T\n" +
    "6   (call core.svec %₄ core.Any %₅)\n" +
    "7   (call core.svec)\n" +
    "8   SourceLocation:1\n" +
    "9   (call core.svec %₆ %₇ %₈)\n" +
    "10  (call core.define_method TestMod TestMod.f %₉\n" +
    "    --- code_info\n" +
    "    slots: [slot₁/#self#(!read) slot₂/x slot₃/y]\n" +
    "    1   TestMod.+\n" +
    "    2   (call %₁ slot₂/x slot₃/y)\n" +
    "    3   (return %₂)\n" +
    "11  latestworld\n" +
    "12  TestMod.f\n" +
    "13  (return %₁₂)",
  )
}

///|
test "JuliaLowering def-use proves destructured locals defined" {
  let ir = lower_source_for_test(
    "function f(ex)\n    b, def = ex\n    return (b, def)\nend",
  )
  assert_true(ir.contains("/b(single_assign)"))
  assert_true(ir.contains("/def(single_assign)"))
  assert_true(!ir.contains("(newvar slot"))
}

///|
test "JuliaLowering top-level module is accepted" {
  let source = "module M\nx = 1\nend"
  let value = @julia_lowering.last_statement(
    @julia_lowering.parse_source_value(source).unwrap(),
  )
  assert_eq(@julia_lowering.validate_lowering(value).length(), 0)
  assert_eq(
    @julia_lowering.print_ir(
      @julia_lowering.lower_expr_with_source(value, source),
    ),
    "1   (call JuliaLowering.at_eval_hook TestMod (syntaxinert (toplevel (module true M (block (= x 1))))))\n" +
    "2   latestworld\n" +
    "3   (return %₁)",
  )
}

///|
test "JuliaLowering nested module is still rejected" {
  let value = @julia_lowering.last_statement(
    @julia_lowering.parse_source_value("begin\nmodule M\nend\nend").unwrap(),
  )
  let diagnostics = @julia_lowering.validate_lowering(value)
  assert_true(
    diagnostics.any(fn(diagnostic) {
      diagnostic.message().contains("`module` is only allowed at top level")
    }),
  )
}

///|
test "JuliaLowering unsupported macro is reported instead of serialized" {
  let source = "Base.@kwdef struct A\n  x::Int\nend"
  let value = @julia_lowering.last_statement(
    @julia_lowering.parse_source_value(source).unwrap(),
  )
  let lowered = @julia_lowering.lower_expr_with_source_info(
    value,
    source,
    filename="t.jl",
  )
  assert_true(!lowered.errors().is_empty())
  let message = lowered.errors()[0]
  assert_true(message.contains("unsupported lowering form `macrocall`"))
  assert_true(message.contains("t.jl:1"))
  assert_true(message.contains("kwdef"))
  assert_true(!@julia_lowering.print_ir(lowered).contains(":macrocall"))
}

///|
test "JuliaLowering supported macro still lowers" {
  let source = "@assert 1 + 1 == 2"
  let value = @julia_lowering.last_statement(
    @julia_lowering.parse_source_value(source).unwrap(),
  )
  let lowered = @julia_lowering.lower_expr_with_source(value, source)
  assert_eq(lowered.errors().length(), 0)
  assert_true(!@julia_lowering.print_ir(lowered).is_empty())
}
