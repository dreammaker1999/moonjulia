///|
/// Structural portion of JuliaSyntax test/serialization.jl. Julia's opaque
/// runtime `serialize`/`deserialize` has no MoonBit equivalent; deterministic
/// structural equality and the sexpr representation are checked instead.
test "SyntaxNode and GreenNode equality" {
  let x = parse_statement_syntax("f(x) = x + 2")
  let y = parse_statement_syntax("f(x) = x + 2")
  let z = parse_statement_syntax("f(x) = 2 + x")
  assert_eq(x, y)
  assert_true(x != z)
  assert_true(y != z)

  let gx = parse_statement_green("f(x) = x + 2")
  let gy = parse_statement_green("f(x) = x + 2")
  let gz = parse_statement_green("f(x) = 2 + x")
  assert_eq(gx, gy)
  assert_true(gx != gz)
  assert_true(gy != gz)
}

///|
test "parsed trees are reproducible" {
  for text in ["f(x) = x ⋅ 2", "a * b + c", "for i = 1:10\n println(i)\nend"] {
    assert_eq(parse_all_syntax(text), parse_all_syntax(text))
    assert_eq(parse_all_green(text), parse_all_green(text))
    assert_eq(
      parse_all_syntax(text).to_sexpr(),
      parse_all_syntax(text).to_sexpr(),
    )
  }
}
