///|
#derive(Eq)
enum SuppressAction {
  IgnoreNext
  Disable
  Enable
}

///|
priv struct SuppressionDirective {
  action : SuppressAction
  file_level : Bool
  rule_ids : Array[String]
  all_rules : Bool
  has_reason : Bool
  report_blanket : Bool
  legacy_style : Bool
  comment_start : Int32
  comment_end : Int32
  line_start : Int32
  line_end : Int32
  mut target_start : Int32
  mut target_end : Int32
  used : Array[Bool]
}

///|
fn find_bytes(
  source : @julia_syntax.SourceBytes,
  start : Int32,
  end : Int32,
  needle : String,
) -> Int32? {
  let bytes = @utf8.encode(needle[:])
  let n = bytes.length()
  if n == 0 || start + n > end {
    return None
  }
  let mut i = start
  while i + n <= end {
    let mut matches = true
    for j in 0..<n {
      if source.byte(i + j) != bytes[j].to_int() {
        matches = false
        break
      }
    }
    if matches {
      return Some(i)
    }
    i = i + 1
  }
  None
}

///|
fn is_id_separator(byte : Int32) -> Bool {
  byte == 32 ||
  byte == 9 ||
  byte == 44 ||
  byte == 58 ||
  byte == 61 ||
  byte == 13 ||
  byte == 10
}

///|
/// Parse comma/whitespace separated rule ids before the optional `: reason`.
fn parse_rule_ids(
  source : @julia_syntax.SourceBytes,
  start : Int32,
  end : Int32,
) -> (Array[String], Bool) {
  let ids : Array[String] = []
  let mut has_reason = false
  let mut i = start
  let mut token_start = -1
  let mut finished_ids = false
  while i < end {
    let b = source.byte(i)
    if b == 58 && !finished_ids {
      if token_start >= 0 {
        let id = source.slice(token_start, i).trim().to_string()
        if !id.is_empty() {
          ids.push(id)
        }
        token_start = -1
      }
      finished_ids = true
      let reason = source.slice(i + 1, end).trim().to_string()
      has_reason = !reason.is_empty()
      break
    }
    if !finished_ids &&
      (b == 44 || b == 61 || b == 32 || b == 9 || b == 13 || b == 10) {
      if token_start >= 0 {
        let id = source.slice(token_start, i).trim().to_string()
        if !id.is_empty() {
          ids.push(id)
        }
        token_start = -1
      }
      i = i + 1
      continue
    }
    if !finished_ids &&
      token_start < 0 &&
      b != 32 &&
      b != 9 &&
      b != 44 &&
      b != 61 {
      token_start = i
    }
    i = i + 1
  }
  if token_start >= 0 && !finished_ids {
    let id = source.slice(token_start, end).trim().to_string()
    if !id.is_empty() {
      ids.push(id)
    }
  }
  (ids, has_reason)
}

///|
/// Legacy `fatou-ignore` accepts one rule id as the first whitespace-delimited
/// word before the optional `: reason`. Other text before the colon is ignored,
/// matching the original parser.
fn parse_fatou_rule_id(
  source : @julia_syntax.SourceBytes,
  start : Int32,
  end : Int32,
) -> (Array[String], Bool) {
  let mut i = start
  while i < end && (source.byte(i) == 32 || source.byte(i) == 9) {
    i = i + 1
  }
  if i < end && source.byte(i) == 58 {
    let reason = source.slice(i + 1, end).trim().to_owned()
    return ([], !reason.is_empty())
  }
  let id_start = i
  while i < end {
    let b = source.byte(i)
    if b == 32 || b == 9 || b == 13 || b == 10 || b == 58 {
      break
    }
    i = i + 1
  }
  let ids : Array[String] = []
  if i > id_start {
    ids.push(source.slice(id_start, i))
  }
  let colon = find_bytes(source, i, end, ":")
  let has_reason = match colon {
    Some(pos) => !source.slice(pos + 1, end).trim().is_empty()
    None => false
  }
  (ids, has_reason)
}

///|
fn line_bounds(
  source : @julia_syntax.SourceBytes,
  start : Int32,
) -> (Int32, Int32) {
  let mut line_start = start
  while line_start > 0 && source.byte(line_start - 1) != 10 {
    line_start = line_start - 1
  }
  let mut line_end = start
  while line_end < source.length() && source.byte(line_end) != 10 {
    line_end = line_end + 1
  }
  (line_start, line_end)
}

///|
fn directive_from_comment(
  ctx : LintCtx,
  token : @julia_syntax.RawToken,
) -> SuppressionDirective? {
  let start = token.start
  let end = token.end
  let source = ctx.source
  let mut action = IgnoreNext
  let mut file_level = false
  let mut report_blanket = false
  let mut keyword_end = end
  let mut new_style = false
  let mut legacy_style = false
  let mut matched = false
  match find_bytes(source, start, end, "fatou-ignore-file") {
    Some(pos) => {
      matched = true
      legacy_style = true
      file_level = true
      report_blanket = true
      keyword_end = pos + "fatou-ignore-file".length()
    }
    None =>
      match find_bytes(source, start, end, "fatou-ignore") {
        Some(pos) => {
          matched = true
          legacy_style = true
          keyword_end = pos + "fatou-ignore".length()
        }
        None => ()
      }
  }
  if !matched {
    match find_bytes(source, start, end, "julia-lint") {
      Some(pos) => {
        let mut i = pos + "julia-lint".length()
        while i < end &&
              (
                source.byte(i) == 32 ||
                source.byte(i) == 9 ||
                source.byte(i) == 58
              ) {
          i = i + 1
        }
        let action_start = i
        while i < end && !is_id_separator(source.byte(i)) {
          i = i + 1
        }
        let word = source.slice(action_start, i)
        if word == "disable" {
          action = Disable
          matched = true
          new_style = true
          keyword_end = i
        } else if word == "enable" {
          action = Enable
          matched = true
          new_style = true
          keyword_end = i
        } else if word == "ignore" {
          action = IgnoreNext
          matched = true
          new_style = true
          keyword_end = i
        }
      }
      None => ()
    }
  }
  if !matched {
    return None
  }
  if !legacy_style && keyword_end < end && source.byte(keyword_end) == 58 {
    keyword_end = keyword_end + 1
  }
  let (rule_ids, has_reason) = if legacy_style {
    parse_fatou_rule_id(source, keyword_end, end)
  } else {
    parse_rule_ids(source, keyword_end, end)
  }
  let all_rules = if rule_ids.is_empty() {
    file_level || action == Disable || action == Enable || new_style
  } else {
    false
  }
  let (line_start, line_end) = line_bounds(source, start)
  Some({
    action,
    file_level,
    rule_ids,
    all_rules,
    has_reason,
    report_blanket: report_blanket && rule_ids.is_empty(),
    legacy_style,
    comment_start: start,
    comment_end: end,
    line_start,
    line_end,
    target_start: -1,
    target_end: -1,
    used: Array::make(
      if rule_ids.is_empty() {
        1
      } else {
        rule_ids.length()
      },
      false,
    ),
  })
}

///|
fn collect_target_candidates(
  node : @julia_syntax.SyntaxNode,
  after : Int32,
  candidates : Array[@julia_syntax.SyntaxNode],
) -> Unit {
  if !node.is_leaf() && node.start() >= after {
    candidates.push(node)
  }
  for child in children(node) {
    collect_target_candidates(child, after, candidates)
  }
}

///|
fn attach_ignore_targets(
  root : @julia_syntax.SyntaxNode,
  directives : Array[SuppressionDirective],
) -> Unit {
  for directive in directives {
    if directive.action != IgnoreNext || directive.file_level {
      continue
    }
    let candidates : Array[@julia_syntax.SyntaxNode] = []
    collect_target_candidates(root, directive.comment_end, candidates)
    let mut best : @julia_syntax.SyntaxNode? = None
    for candidate in candidates {
      match best {
        None => best = Some(candidate)
        Some(current) =>
          if candidate.start() < current.start() ||
            (
              candidate.start() == current.start() &&
              candidate.span() > current.span()
            ) {
            best = Some(candidate)
          }
      }
    }
    match best {
      Some(target) => {
        directive.target_start = target.start()
        directive.target_end = target.start() + target.span()
      }
      None => ()
    }
  }
}

///|
fn scan_suppressions(
  ctx : LintCtx,
  root : @julia_syntax.SyntaxNode,
) -> Array[SuppressionDirective] {
  let directives : Array[SuppressionDirective] = []
  for token in @julia_syntax.tokenize_bytes(ctx.source) {
    if token.kind == @julia_syntax.k_comment {
      match directive_from_comment(ctx, token) {
        Some(directive) => directives.push(directive)
        None => ()
      }
    }
  }
  attach_ignore_targets(root, directives)
  directives
}

///|
fn rule_id_index(ids : Array[String], rule : String) -> Int32 {
  for i in 0..<ids.length() {
    if ids[i] == rule {
      return i
    }
  }
  -1
}

///|
fn directive_matches_rule(
  directive : SuppressionDirective,
  rule : String,
) -> Bool {
  if directive.rule_ids.is_empty() {
    directive.all_rules
  } else {
    directive.rule_ids.contains(rule)
  }
}

///|
fn ignore_applies(directive : SuppressionDirective, finding : Finding) -> Bool {
  if !directive_matches_rule(directive, finding.rule) {
    return false
  }
  if directive.file_level {
    return true
  }
  let in_target = directive.target_start >= 0 &&
    finding.start >= directive.target_start &&
    finding.end <= directive.target_end
  let on_comment_line = finding.start >= directive.line_start &&
    finding.start < directive.line_end
  in_target || on_comment_line
}

///|
fn disabled_at(
  directives : Array[SuppressionDirective],
  rule : String,
  offset : Int32,
) -> Bool {
  let mut disabled = false
  for directive in directives {
    if directive.comment_start > offset {
      break
    }
    if directive.action == Disable && directive_matches_rule(directive, rule) {
      disabled = true
    } else if directive.action == Enable &&
      directive_matches_rule(directive, rule) {
      disabled = false
    }
  }
  disabled
}

///|
fn apply_suppressions(
  directives : Array[SuppressionDirective],
  findings : Array[Finding],
) -> Array[Finding] {
  let kept : Array[Finding] = []
  for finding in findings {
    let mut suppressed = disabled_at(directives, finding.rule, finding.start)
    if !suppressed {
      for i in 0..<directives.length() {
        let directive = directives[i]
        if directive.action == IgnoreNext && ignore_applies(directive, finding) {
          suppressed = true
          let index = if directive.rule_ids.is_empty() {
            0
          } else {
            rule_id_index(directive.rule_ids, finding.rule)
          }
          if index >= 0 && index < directive.used.length() {
            directive.used[index] = true
          }
          break
        }
      }
    }
    if !suppressed {
      kept.push(finding)
    }
  }
  kept
}

///|
fn run_suppression_rules(
  ctx : LintCtx,
  directives : Array[SuppressionDirective],
  enabled : Array[String],
) -> Unit {
  for directive in directives {
    if directive.report_blanket && enabled.contains("blanket-suppression") {
      push_finding(
        ctx,
        "blanket-suppression",
        Warning,
        directive.comment_start,
        directive.comment_end,
        "This suppression has no rule id; name the rules to ignore",
        None,
      )
    }
    for i in 0..<directive.rule_ids.length() {
      let id = directive.rule_ids[i]
      if !is_known_rule(id) {
        if enabled.contains("misnamed-suppression") {
          push_finding(
            ctx,
            "misnamed-suppression",
            Warning,
            directive.comment_start,
            directive.comment_end,
            "Unknown lint rule `" + id + "` in suppression comment",
            None,
          )
        }
        continue
      }
      if !directive.has_reason &&
        directive.legacy_style &&
        enabled.contains("unexplained-suppression") {
        push_finding(
          ctx,
          "unexplained-suppression",
          Warning,
          directive.comment_start,
          directive.comment_end,
          "Suppression is missing a justification after `:`",
          None,
        )
      }
      if directive.action == IgnoreNext &&
        !directive.file_level &&
        !directive.used[i] &&
        enabled.contains("outdated-suppression") &&
        enabled.contains(id) {
        push_finding(
          ctx,
          "outdated-suppression",
          Warning,
          directive.comment_start,
          directive.comment_end,
          "This suppression does not match any lint finding",
          None,
        )
      }
    }
  }
}
