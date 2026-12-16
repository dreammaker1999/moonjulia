///|
test "legacy fatou-ignore next statement and reason" {
  let source = "# fatou-ignore nothing-comparison: legacy code\nx == nothing\n"
  let output = @julia_lint.lint_source(source)
  assert_false(output.findings.any(fn(f) { f.rule == "nothing-comparison" }))
  assert_false(output.findings.any(fn(f) { f.rule == "outdated-suppression" }))
  let unexplained = @julia_lint.lint_source(
    "# fatou-ignore unused-binding\nfunction f()\n  x = 1\nend\n",
    settings=selected(["unused-binding", "unexplained-suppression"]),
  )
  assert_true(
    unexplained.findings.any(fn(f) { f.rule == "unexplained-suppression" }),
  )
}

///|
test "legacy blanket and misnamed suppression diagnostics" {
  let blanket = @julia_lint.lint_source("# fatou-ignore-file\nx == nothing\n")
  assert_false(blanket.findings.any(fn(f) { f.rule == "nothing-comparison" }))
  assert_eq(
    rule_findings("# fatou-ignore-file\n", "blanket-suppression").length(),
    1,
  )
  let named_file = @julia_lint.lint_source(
    "# fatou-ignore-file nothing-comparison: known exception\nx == nothing\n",
  )
  assert_false(
    named_file.findings.any(fn(f) { f.rule == "nothing-comparison" }),
  )
  assert_false(
    named_file.findings.any(fn(f) { f.rule == "blanket-suppression" }),
  )
  let misnamed = @julia_lint.lint_source(
    "# fatou-ignore no-such-rule: reason\nx = 1\n",
  )
  assert_eq(
    rule_findings(
      "# fatou-ignore no-such-rule: reason\nx = 1\n", "misnamed-suppression",
    ).length(),
    1,
  )
  assert_true(misnamed.findings.any(fn(f) { f.rule == "misnamed-suppression" }))
}

///|
test "outdated suppression only fires for enabled known rules" {
  let source = "# fatou-ignore assignment-in-condition: stale\nx = 1\n"
  let output = @julia_lint.lint_source(source)
  assert_eq(
    output.findings.filter(fn(f) { f.rule == "outdated-suppression" }).length(),
    1,
  )
  let ignored = @julia_lint.lint_source(source, settings={
    select: [],
    extend_select: [],
    ignore: ["outdated-suppression"],
  })
  assert_false(ignored.findings.any(fn(f) { f.rule == "outdated-suppression" }))
}

///|
test "julia-lint ignore disable enable and line comments" {
  let ignored = @julia_lint.lint_source(
    "# julia-lint ignore: nothing-comparison\nx == nothing\n",
  )
  assert_false(ignored.findings.any(fn(f) { f.rule == "nothing-comparison" }))
  let range = @julia_lint.lint_source(
    "# julia-lint disable nothing-comparison\nx == nothing\n# julia-lint enable nothing-comparison\nx == nothing\n",
  )
  assert_eq(
    range.findings.filter(fn(f) { f.rule == "nothing-comparison" }).length(),
    1,
  )
  let line = @julia_lint.lint_source(
    "x == nothing # julia-lint ignore nothing-comparison\n",
  )
  assert_false(line.findings.any(fn(f) { f.rule == "nothing-comparison" }))
}

///|
test "finding ranges count UTF-8 bytes rather than runes" {
  // `λ` and `é` are each two UTF-8 bytes; `x == nothing` is 12 bytes.
  let source = "λ = \"é\"; x == nothing\n"
  let finding = expect_single(source, "nothing-comparison")
  assert_eq(finding.start, 11)
  assert_eq(finding.end, 23)
  let bytes = @julia_syntax.SourceBytes::new(source)
  assert_eq(bytes.slice(finding.start, finding.end), "x == nothing")
}
