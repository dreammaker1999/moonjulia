///|
fn finding_less(a : Finding, b : Finding) -> Bool {
  if a.start != b.start {
    a.start < b.start
  } else if a.end != b.end {
    a.end < b.end
  } else {
    a.rule < b.rule
  }
}

///|
/// Lint one Julia source string.
///
/// Offsets in findings and edits are zero-based UTF-8 byte offsets with an
/// exclusive end. If parsing emits an error, no syntactic rules are run and
/// `parse_failed` is true; parser diagnostics are still returned. `filename`
/// is accepted for API compatibility and future diagnostic rendering.
pub fn lint_source(
  source : String,
  filename~ : String = "",
  settings~ : LintSettings = LintSettings::new(),
) -> LintOutput {
  let _ = filename
  // parse_all_stream already performs literal validation; validating again
  // would append duplicate diagnostics for malformed character/string tokens.
  let stream = @julia_syntax.parse_all_stream(source)
  let diagnostics = stream.diagnostics()
  if @julia_syntax.any_error(diagnostics) {
    return { findings: [], parse_failed: true, parse_errors: diagnostics, }
  }
  let root = @julia_syntax.build_expr_syntax_tree(stream)
  // Literal validation can add errors while building the tree.
  let diagnostics = stream.diagnostics()
  if @julia_syntax.any_error(diagnostics) {
    return { findings: [], parse_failed: true, parse_errors: diagnostics, }
  }
  {
    findings: lint_tree(source, root, settings~),
    parse_failed: false,
    parse_errors: diagnostics,
  }
}

///|
/// Run rules over an already parsed and error-free expression CST. Language
/// servers use this to avoid parsing the same document once for diagnostics
/// and again for linting. Offsets and suppression scanning are unchanged.
pub fn lint_tree(
  source : String,
  root : @julia_syntax.SyntaxNode,
  settings~ : LintSettings = LintSettings::new(),
) -> Array[Finding] {
  lint_tree_with_rules(source, root, enabled_rule_ids(settings))
}

///|
/// Internal entry point used by the rule dispatcher after selection.
fn lint_tree_with_rules(
  source : String,
  root : @julia_syntax.SyntaxNode,
  enabled : Array[String],
) -> Array[Finding] {
  let ctx : LintCtx = {
    source: @julia_syntax.SourceBytes::new(source),
    enabled,
    findings: [],
  }
  let directives = scan_suppressions(ctx, root)
  run_rules(ctx, root)
  let kept = apply_suppressions(directives, ctx.findings)
  ctx.findings = kept
  run_suppression_rules(ctx, directives, enabled)
  ctx.findings.sort_by(fn(a, b) {
    if finding_less(a, b) {
      -1
    } else if finding_less(b, a) {
      1
    } else {
      0
    }
  })
  ctx.findings
}
