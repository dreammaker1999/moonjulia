///|
/// Severity level of a lint finding, matching the original fatou-compatible API.
#derive(Eq, Debug)
pub(all) enum Severity {
  Error
  Warning
  Info
  Hint
}

///|
pub fn Severity::as_str(self : Severity) -> String {
  match self {
    Error => "error"
    Warning => "warning"
    Info => "info"
    Hint => "hint"
  }
}

///|
pub impl Show for Severity with fn output(self, logger) {
  logger.write_string(self.as_str())
}

///|
#derive(Eq, Debug)
pub(all) enum FixApplicability {
  Safe
  Unsafe
}

///|
pub fn FixApplicability::as_str(self : FixApplicability) -> String {
  match self {
    Safe => "safe"
    Unsafe => "unsafe"
  }
}

///|
/// A minimal source replacement. Byte offsets are UTF-8 based and exclusive
/// at `end`, consistent with `@julia_syntax.SyntaxNode`.
#derive(Eq, Debug)
pub(all) struct TextEdit {
  start : Int32
  end : Int32
  replacement : String
  applicability : FixApplicability
  description : String
}

///|
/// A lint diagnostic. `start` and `end` are zero-based UTF-8 byte offsets;
/// `end` is exclusive.
#derive(Eq, Debug)
pub(all) struct Finding {
  rule : String
  severity : Severity
  start : Int32
  end : Int32
  message : String
  fix : TextEdit?
}

///|
/// Rule selection settings, mirroring fatou's `[lint]` table.
#derive(Eq, Debug)
pub(all) struct LintSettings {
  select : Array[String]
  extend_select : Array[String]
  ignore : Array[String]
}

///|
pub fn LintSettings::new() -> LintSettings {
  { select: [], extend_select: [], ignore: [], }
}

///|
pub(all) struct LintOutput {
  findings : Array[Finding]
  parse_failed : Bool
  /// Parser diagnostics are retained when parsing succeeds with warnings.
  /// On a hard parse failure, findings are empty but diagnostics are available.
  parse_errors : Array[@julia_syntax.Diagnostic]
}

///|
#derive(Eq, Debug)
pub(all) struct RuleInfo {
  id : String
  severity : Severity
  default_on : Bool
}

///|
fn rule_info(
  id : String,
  severity : Severity,
  default_on~ : Bool = true,
) -> RuleInfo {
  { id, severity, default_on, }
}

///|
/// Complete public catalog (32 rules). Not every catalog entry has a checker in
/// this first port; `rule_specs` records implementation status separately so
/// selection and suppression semantics remain stable as checks are added.
pub fn all_rules() -> Array[RuleInfo] {
  [
    rule_info("assignment-in-condition", Warning),
    rule_info("blanket-suppression", Warning),
    rule_info("break-outside-loop", Error),
    rule_info("comparison-negation", Warning),
    rule_info("const-local", Error),
    rule_info("constant-condition", Warning),
    rule_info("discouraged-function", Warning),
    rule_info("duplicate-argument", Error),
    rule_info("duplicate-keyword-argument", Error),
    rule_info("duplicate-method", Warning),
    rule_info("eager-broadcast", Warning),
    rule_info("global-const-in-function", Error),
    rule_info("index-from-length", Warning),
    rule_info("kwarg-default-mismatch", Warning),
    rule_info("length-findall", Warning),
    rule_info("length-zero", Warning),
    rule_info("local-const", Error),
    rule_info("loop-variable-shadow", Warning),
    rule_info("misnamed-suppression", Warning),
    rule_info("missing-comparison", Error),
    rule_info("module-shadows-parent", Warning),
    rule_info("noteq-definition", Warning),
    rule_info("nothing-comparison", Error),
    rule_info("outdated-suppression", Warning),
    rule_info("redundant-boolean", Warning),
    rule_info("sorted-extremum", Warning),
    rule_info("typeof-comparison", Warning),
    rule_info("unexplained-suppression", Warning, default_on=false),
    rule_info("unreachable-code", Warning),
    rule_info("unused-binding", Warning),
    rule_info("unused-import", Warning),
    rule_info("unused-type-parameter", Warning),
  ]
}

///|
pub fn is_known_rule(id : String) -> Bool {
  all_rules().any(fn(info) { info.id == id })
}

///|
fn list_contains(list : Array[String], id : String) -> Bool {
  list.contains("all") || list.contains(id)
}

///|
/// Compute active rule ids. An empty `select` means all default-on rules;
/// non-empty `select` replaces that baseline, and `extend_select` augments it.
pub fn enabled_rule_ids(settings : LintSettings) -> Array[String] {
  let infos = all_rules()
  let enabled : Array[String] = []
  if settings.select.is_empty() {
    for info in infos {
      if info.default_on {
        enabled.push(info.id)
      }
    }
  } else {
    for info in infos {
      if list_contains(settings.select, info.id) {
        enabled.push(info.id)
      }
    }
  }
  for info in infos {
    if list_contains(settings.extend_select, info.id) &&
      !enabled.contains(info.id) {
      enabled.push(info.id)
    }
  }
  enabled.filter(fn(id) { !settings.ignore.contains(id) })
}
