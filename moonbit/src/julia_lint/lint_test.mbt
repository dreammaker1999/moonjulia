///|
fn findings(source : String) -> Array[@julia_lint.Finding] {
  @julia_lint.lint_source(source).findings
}

///|
fn rule_findings(source : String, rule : String) -> Array[@julia_lint.Finding] {
  findings(source).filter(fn(finding) { finding.rule == rule })
}

///|
fn expect_rule(source : String, rule : String) -> Unit raise {
  if rule_findings(source, rule).is_empty() {
    fail("expected `" + rule + "` for:\n" + source)
  }
}

///|
fn expect_no_rule(source : String, rule : String) -> Unit raise {
  let hits = rule_findings(source, rule)
  if !hits.is_empty() {
    fail(
      "unexpected `" +
      rule +
      "` x" +
      hits.length().to_string() +
      " for:\n" +
      source,
    )
  }
}

///|
fn expect_single(source : String, rule : String) -> @julia_lint.Finding raise {
  let hits = rule_findings(source, rule)
  if hits.length() != 1 {
    fail(
      "expected exactly one `" + rule + "`, got " + hits.length().to_string(),
    )
  }
  hits[0]
}

///|
fn selected(ids : Array[String]) -> @julia_lint.LintSettings {
  { select: ids, extend_select: [], ignore: [], }
}

///|
test "catalog has all 32 stable rule ids" {
  let rules = @julia_lint.all_rules()
  assert_eq(rules.length(), 32)
  let ids = rules.map(fn(info) { info.id })
  assert_true(ids.contains("break-outside-loop"))
  assert_true(ids.contains("nothing-comparison"))
  assert_true(ids.contains("unused-binding"))
  assert_true(@julia_lint.is_known_rule("outdated-suppression"))
  assert_false(@julia_lint.is_known_rule("not-a-rule"))
  let enabled = @julia_lint.enabled_rule_ids(@julia_lint.LintSettings::new())
  assert_eq(enabled.length(), 31)
  assert_false(enabled.contains("unexplained-suppression"))
  assert_true(
    @julia_lint.enabled_rule_ids(selected(["all"])).contains("unused-binding"),
  )
}

///|
test "rule selection, extension and ignore" {
  let source = "break\nx == nothing\n"
  let only_nothing = @julia_lint.lint_source(
    source,
    settings=selected(["nothing-comparison"]),
  )
  assert_eq(only_nothing.findings.length(), 1)
  assert_eq(only_nothing.findings[0].rule, "nothing-comparison")
  let ignored : @julia_lint.LintSettings = {
    select: [],
    extend_select: [],
    ignore: ["nothing-comparison"],
  }
  let without_nothing = @julia_lint.lint_source(source, settings=ignored)
  assert_false(
    without_nothing.findings.any(fn(f) { f.rule == "nothing-comparison" }),
  )
  let extended : @julia_lint.LintSettings = {
    select: ["break-outside-loop"],
    extend_select: ["nothing-comparison"],
    ignore: [],
  }
  let both = @julia_lint.lint_source(source, settings=extended)
  assert_eq(both.findings.length(), 2)
}

///|
test "severity and applicability string forms" {
  assert_eq(@julia_lint.Severity::Error.as_str(), "error")
  assert_eq(@julia_lint.Severity::Hint.as_str(), "hint")
  assert_eq(@julia_lint.FixApplicability::Safe.as_str(), "safe")
  assert_eq(@julia_lint.FixApplicability::Unsafe.as_str(), "unsafe")
}

///|
test "parse failure is explicit and never crashes" {
  for source in ["function f(\n", "if true\n", "\"unterminated\n"] {
    let output = @julia_lint.lint_source(source, filename="bad.jl")
    assert_true(output.parse_failed)
    assert_true(output.findings.is_empty())
    assert_false(output.parse_errors.is_empty())
    assert_true(@julia_syntax.any_error(output.parse_errors))
  }
  let empty = @julia_lint.lint_source("", filename="empty.jl")
  assert_false(empty.parse_failed)
  assert_true(empty.findings.is_empty())
  let literal = @julia_lint.lint_source("x = 'ab'\n")
  assert_true(literal.parse_failed)
  assert_eq(literal.parse_errors.length(), 1)
}
