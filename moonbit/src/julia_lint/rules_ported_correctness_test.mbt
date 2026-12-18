///|
fn p10_select_rule(id : String) -> @julia_lint.LintSettings {
  { select: [id], extend_select: [], ignore: [], }
}

///|
fn p10_lint_count(source : String, id : String) -> Int32 raise {
  let output = @julia_lint.lint_source(source, settings=p10_select_rule(id))
  assert_false(output.parse_failed)
  output.findings.filter(fn(finding) { finding.rule == id }).length()
}

///|
fn p10_expect_no_public_finding(source : String, id : String) -> Unit raise {
  let count = p10_lint_count(source, id)
  if count != 0 {
    fail("unexpected `" + id + "` x" + count.to_string() + " for:\n" + source)
  }
}

// Registry wiring is intentionally outside this file. The positive and
// negative checker tests live beside the implementation and call the exact
// check_* functions; these black-box cases exercise public rule selection.

///|
test "p10 public const rules parse and accept global forms" {
  p10_expect_no_public_finding(
    "const P10_PUBLIC_LIMIT = 10\nmodule P10PublicModule\nconst X = 1\nend\n", "const-local",
  )
  p10_expect_no_public_finding("const P10_PUBLIC_LOCAL_OK = 1\n", "local-const")
  p10_expect_no_public_finding(
    "for p10_i in 1:2\n  global const P10_PUBLIC_LOOP_X = p10_i\nend\n", "global-const-in-function",
  )
}

///|
test "p10 public signature rules accept distinct or matching forms" {
  p10_expect_no_public_finding(
    "p10_pub_dup(x::Int) = 1\np10_pub_dup(x::String) = 2\n", "duplicate-method",
  )
  p10_expect_no_public_finding(
    "p10_pub_kw(; x::Int = 1) = x\n", "kwarg-default-mismatch",
  )
  p10_expect_no_public_finding(
    "p10_pub_noteq(a, b) = a != b\n", "noteq-definition",
  )
  p10_expect_no_public_finding(
    "function p10_pub_type(x::T) where {T}\n  x\nend\n", "unused-type-parameter",
  )
}

///|
test "p10 public scope and import rules accept ordinary forms" {
  p10_expect_no_public_finding(
    "using Base: sum\nprintln(sum([1]))\n", "unused-import",
  )
  p10_expect_no_public_finding(
    "for p10_i in 1:3\n  for p10_j in 1:2\n    println(p10_i, p10_j)\n  end\nend\n",
    "loop-variable-shadow",
  )
  p10_expect_no_public_finding(
    "module P10PublicParent\nmodule P10PublicChild\nend\nend\n", "module-shadows-parent",
  )
}
