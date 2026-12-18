///|
fn lower_compiler_test_source(source : String) -> @julia_lowering.LinearIR {
  let parsed = @julia_lowering.parse_source_value(source).unwrap()
  @julia_lowering.lower_expr(@julia_lowering.last_statement(parsed))
}

///|
test "lowered CodeInfo preserves valid slots SSA labels and nested methods" {
  let sources = [
    "function f(n)\n  s = 0\n  while n > 0\n    s += n\n    n -= 1\n  end\n  s\nend",
    "function f(x)\n  if x > 0\n    return x\n  else\n    return -x\n  end\nend",
    "function f(x)\n  try\n    return unsafe(x)\n  catch e\n    return e\n  end\nend",
    "function f(x)\n  local y\n  y = x\n  y\nend", "function f(x)\n  g(y) = x + y\n  g\nend",
  ]
  for source in sources {
    let ir = lower_compiler_test_source(source)
    let ci = @julia_compiler.code_info_from_linear(ir)
    let issues = @julia_compiler.validate_code_info(ci)
    assert_eq(
      issues.map(fn(issue) { "\{issue.code}@\{issue.inst}: \{issue.message}" }),
      [],
    )
    let cfg = @julia_compiler.compute_cfg(ci)
    assert_eq(cfg.inst_blocks.length(), ci.code.length())
    let formatted = @julia_compiler.format_code_info(ci)
    assert_true(formatted.contains("CODEINFO"))
    assert_true(formatted.contains("DEFUSE"))
  }
}

///|
test "literal conversion retains Julia integer types and char values" {
  let ir = lower_compiler_test_source("'a'")
  let ci = @julia_compiler.code_info_from_linear(ir)
  let text = @julia_compiler.format_code_info(ci)
  assert_true(text.contains("Literal(Char,97)"))
}

///|
test "quoted dollar symbols are escaped like Julia repr" {
  let ci = @julia_compiler.CodeInfo::new("Main")
  ci.code = [
    @julia_compiler.IRStatement::Return(
      Some(@julia_compiler.IRValue::Symbol("$")),
    ),
  ]
  let text = @julia_compiler.format_code_info(ci)
  assert_true(text.contains("Symbol(\"\\$\")"))
}

///|
test "top qualifier resolves to Base in CodeInfo global refs" {
  let ir = @julia_lowering.LinearIR::new()
  let tree = @julia_lowering.SyntaxTree::leaf("globalref", value="top.Dict")
  ir.statements.push(tree)
  let ci = @julia_compiler.code_info_from_linear(ir)
  assert_true(
    @julia_compiler.format_code_info(ci).contains("Global(Base.Dict)"),
  )
}
