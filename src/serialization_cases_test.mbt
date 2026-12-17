///|
/// Structural portion of JuliaSyntax test/serialization.jl. Julia's opaque
/// runtime `serialize`/`deserialize` has no MoonBit equivalent; deterministic
/// structural equality and the sexpr representation are checked instead.
test "SyntaxNode and GreenNode equality" {
  let x = @julia_syntax.parse_statement_syntax("f(x) = x + 2")
  let y = @julia_syntax.parse_statement_syntax("f(x) = x + 2")
  let z = @julia_syntax.parse_statement_syntax("f(x) = 2 + x")
  assert_eq(x, y)
  assert_true(x != z)
  assert_true(y != z)

  let gx = @julia_syntax.parse_statement_green("f(x) = x + 2")
  let gy = @julia_syntax.parse_statement_green("f(x) = x + 2")
  let gz = @julia_syntax.parse_statement_green("f(x) = 2 + x")
  assert_eq(gx, gy)
  assert_true(gx != gz)
  assert_true(gy != gz)
}

///|
test "parsed trees are reproducible" {
  for text in ["f(x) = x ⋅ 2", "a * b + c", "for i = 1:10\n println(i)\nend"] {
    assert_eq(
      @julia_syntax.parse_all_syntax(text),
      @julia_syntax.parse_all_syntax(text),
    )
    assert_eq(
      @julia_syntax.parse_all_green(text),
      @julia_syntax.parse_all_green(text),
    )
    assert_eq(
      @julia_syntax.parse_all_syntax(text).to_sexpr(),
      @julia_syntax.parse_all_syntax(text).to_sexpr(),
    )
  }
}
