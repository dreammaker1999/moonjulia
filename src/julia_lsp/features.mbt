///|
/// 安全的基础格式化：只删除行尾空白并统一文件末尾换行，不改变缩进、
/// 运算符或 AST 结构。完整的 fatou 风格格式化器可替换此实现而不改 LSP。
pub fn format_source(source : String) -> String {
  let normalized = source
    .replace(old="\r\n", new="\n")
    .replace(old="\r", new="\n")
  let lines = normalized.split("\n").to_array()
  let mut out = ""
  for i, line in lines {
    let trimmed = line.trim_end().to_owned()
    out += trimmed
    if i + 1 < lines.length() {
      out += "\n"
    }
  }
  if !out.is_empty() && !out.has_suffix("\n") {
    out += "\n"
  }
  out
}

///|
fn parser_diagnostic_json(
  map : SourceMap,
  start : Int32,
  end : Int32,
  severity : Int32,
  message : String,
  source_name : String,
) -> @json.Json {
  let range = range_json(map, { start, end: Int32::max(start, end), })
  object([
    ("range", range),
    ("severity", json_number(severity)),
    ("source", json_string(source_name)),
    ("message", json_string(message)),
  ])
}

///|
pub fn diagnostic_position(source : String, offset : Int32) -> (Int32, Int32) {
  let position = source_map(source).position(offset)
  (position.line + 1, position.character + 1)
}

///|
fn Document::parsed(self : Document) -> ParsedDocument {
  match self.cached_parse {
    Some(parsed) => parsed
    None => {
      let mut stream = None
      match self.incremental_base {
        Some(base) if base.text != self.text =>
          match @julia_syntax.reparse_single_trivia_edit(
            base.stream, self.text, base.edit_start, base.edit_end,
          ) {
            Some(candidate) => {
              let mut accepted = true
              if self.strict_incremental_oracle {
                let fresh = @julia_syntax.parse_all_stream(self.text)
                accepted =
                  @julia_syntax.parse_output_fingerprint(candidate) ==
                    @julia_syntax.parse_output_fingerprint(fresh)
              }
              if accepted {
                self.incremental_token_hits += 1
                stream = Some(candidate)
              } else {
                self.incremental_equivalence_rejects += 1
                self.incremental_fallbacks += 1
              }
            }
            None => self.incremental_fallbacks += 1
          }
        Some(_) => self.incremental_fallbacks += 1
        None => if self.has_parsed { self.incremental_fallbacks += 1 }
      }
      self.incremental_base = None
      self.has_parsed = true
      let parsed = match stream {
        Some(candidate) => {
          // Trivia-only reuse carries the old literal diagnostics forward;
          // rerunning validate_tokens would append duplicates.
          make_parsed_document(self.text, candidate)
        }
        None => {
          let full = @julia_syntax.parse_all_stream(self.text)
          make_parsed_document(self.text, full)
        }
      }
      self.cached_parse = Some(parsed)
      parsed
    }
  }
}

///|
fn make_parsed_document(
  text : String,
  stream : @julia_syntax.ParseStream,
) -> ParsedDocument {
  let initial = stream.diagnostics()
  let root = if @julia_syntax.any_error(initial) {
    None
  } else {
    let tree = @julia_syntax.build_expr_syntax_tree(stream)
    if @julia_syntax.any_error(stream.diagnostics()) {
      None
    } else {
      Some(tree)
    }
  }
  let mut offset = 0
  let whitespace_spans : Array[SourceRange] = []
  for node in stream.output_nodes() {
    if node.is_terminal() && node.kind() != @julia_syntax.k_tombstone {
      let next = offset + node.byte_span
      if node.kind() == @julia_syntax.k_whitespace ||
        node.kind() == @julia_syntax.k_newline_ws {
        let mut horizontal_start = offset
        if node.kind() == @julia_syntax.k_newline_ws {
          for i in offset..<next {
            let b = stream.text_bytes().byte(i)
            if b == 10 || b == 13 {
              horizontal_start = i + 1
            }
          }
        }
        whitespace_spans.push({ start: horizontal_start, end: next, })
      }
      offset = next
    }
  }
  {
    text,
    stream,
    root,
    diagnostics: stream.diagnostics(),
    whitespace_spans,
  }
}

///|
fn diagnostic_json_with_range(
  map : SourceMap,
  diagnostic : @json.Json,
  span : SourceRange,
) -> @json.Json {
  let fields : Array[(String, @json.Json)] = []
  match diagnostic {
    @json.Json::Object(values) =>
      for (key, value) in values {
        if key == "range" {
          fields.push(("range", range_json(map, span)))
        } else {
          fields.push((key, value))
        }
      }
    _ => ()
  }
  object(fields)
}

///|
fn publish_diagnostics(
  doc : Document,
  lint_enabled~ : Bool = true,
) -> @json.Json {
  if doc.diagnostics_valid && doc.diagnostics_include_lint == lint_enabled {
    return notification(
      "textDocument/publishDiagnostics",
      object([
        ("uri", json_string(doc.uri)),
        ("version", json_number(doc.version)),
        ("diagnostics", @json.Json::array(doc.last_diagnostics)),
      ]),
    )
  }
  let map = doc.map
  let parsed = doc.parsed()
  doc.whitespace_spans = parsed.whitespace_spans
  let diagnostics : Array[@json.Json] = []
  let spans : Array[SourceRange] = []
  for diagnostic in parsed.diagnostics {
    let severity = if diagnostic.is_error() { 1 } else { 2 }
    let span = {
      start: diagnostic.first_byte(),
      end: diagnostic.last_byte() + 1,
    }
    diagnostics.push(
      parser_diagnostic_json(
        map,
        span.start,
        span.end,
        severity,
        diagnostic.message(),
        "julia-syntax",
      ),
    )
    spans.push(span)
  }
  if lint_enabled {
    // `didSave` and configuration changes frequently republish an unchanged
    // document. Reuse parse and lint results; edits explicitly invalidate both.
    let output_findings = match doc.cached_lint {
      Some(findings) => findings
      None =>
        match parsed.root {
          Some(root) => {
            let findings = @julia_lint.lint_tree(doc.text, root)
            doc.cached_lint = Some(findings)
            findings
          }
          None => []
        }
    }
    for finding in output_findings {
      let span = { start: finding.start, end: finding.end, }
      let severity = match finding.severity {
        @julia_lint.Error => 1
        @julia_lint.Warning => 2
        @julia_lint.Info => 3
        @julia_lint.Hint => 4
      }
      diagnostics.push(
        object([
          ("range", range_json(map, span)),
          ("severity", json_number(severity)),
          ("code", json_string(finding.rule)),
          ("source", json_string("julia-lint")),
          ("message", json_string(finding.message)),
        ]),
      )
      spans.push(span)
    }
  }
  doc.last_diagnostics = diagnostics
  doc.diagnostic_spans = spans
  doc.diagnostics_include_lint = lint_enabled
  doc.diagnostics_valid = true
  notification(
    "textDocument/publishDiagnostics",
    object([
      ("uri", json_string(doc.uri)),
      ("version", json_number(doc.version)),
      ("diagnostics", @json.Json::array(doc.last_diagnostics)),
    ]),
  )
}

///|
fn document_symbols(doc : Document) -> @json.Json {
  let bytes = @utf8.encode(doc.text)
  let map = source_map(doc.text)
  let symbols : Array[@json.Json] = []
  let lines = doc.text.split("\n")
  let mut offset = 0
  let keywords = ["function", "macro", "struct", "module", "baremodule"]
  for line in lines {
    let trimmed = line.trim_start()
    for keyword in keywords {
      if trimmed.has_prefix(keyword + " ") {
        let after = trimmed[keyword.length() + 1:].to_owned().trim_start()
        let mut name_end = 0
        let chars = after.to_array()
        while name_end < chars.length() {
          let c = chars[name_end]
          let code = c.to_int()
          let alnum = (code >= 48 && code <= 57) ||
            (code >= 65 && code <= 90) ||
            (code >= 97 && code <= 122)
          if alnum || c == '_' || c == '!' {
            name_end += 1
          } else {
            break
          }
        }
        if name_end > 0 {
          let leading = line.length() - trimmed.length()
          let name = after.to_owned()[0:name_end].to_owned()
          let start = offset +
            leading +
            keyword.length() +
            1 +
            (after.length() - after.trim_start().length())
          let range = { start, end: start + name.length(), }
          symbols.push(
            object([
              ("name", json_string(name)),
              (
                "kind",
                json_number(
                  if keyword == "module" {
                    2
                  } else if keyword == "struct" {
                    23
                  } else {
                    12
                  },
                ),
              ),
              (
                "range",
                range_json(map, { start: offset, end: offset + line.length(), }),
              ),
              ("selectionRange", range_json(map, range)),
            ]),
          )
        }
        break
      }
    }
    offset += line.length() + 1
  }
  ignore(bytes)
  @json.Json::array(symbols)
}

///|
fn completion_items(
  doc : Document,
  offset : Int32,
  workspace_names~ : Array[String] = [],
) -> @json.Json {
  let prefix = match identifier_at(doc.text, offset) {
    Some(range) =>
      @utf8.decode_lossy(@utf8.encode(doc.text)[range.start:range.end])
    None => ""
  }
  let names = [
    "function", "macro", "struct", "module", "baremodule", "if", "elseif", "else",
    "end", "for", "while", "break", "continue", "return", "try", "catch", "finally",
    "let", "local", "global", "const", "true", "false", "nothing", "missing", "println",
    "print", "error", "throw", "rethrow", "isdefined", "typeof", "sizeof", "length",
    "size", "axes", "eachindex", "first", "last", "push!", "pop!", "getindex", "setindex!",
    "iterate", "map", "filter", "reduce", "foldl", "sum", "prod", "any", "all", "sort",
  ]
  let items : Array[@json.Json] = []
  let emit = fn(name : String, kind : Int32) {
    if (prefix.is_empty() || name.has_prefix(prefix)) &&
      !items.any(fn(item) { string_field(Some(item), "label") == Some(name) }) {
      items.push(
        object([
          ("label", json_string(name)),
          ("kind", json_number(kind)),
          ("insertText", json_string(name)),
        ]),
      )
    }
  }
  for name in names {
    let kind = if name == "function" ||
      name == "macro" ||
      name == "struct" ||
      name == "module" {
      14
    } else {
      3
    }
    emit(name, kind)
  }
  for name in workspace_names {
    emit(name, 2)
  }
  @json.Json::array(items)
}

///|
fn hover_result(doc : Document, offset : Int32) -> @json.Json? {
  let range = match identifier_at(doc.text, offset) {
    Some(range) => range
    None => return None
  }
  let name = @utf8.decode_lossy(@utf8.encode(doc.text)[range.start:range.end])
  let known = match name {
    "println" =>
      Some("println([io], xs...)\n\nPrint values followed by a newline.")
    "length" =>
      Some(
        "length(collection) -> Integer\n\nNumber of elements in a collection.",
      )
    "isdefined" =>
      Some(
        "isdefined(object, index)\n\nTest whether a field or local binding is defined.",
      )
    "push!" =>
      Some(
        "push!(collection, items...)\n\nAppend items to a collection in place.",
      )
    "iterate" =>
      Some("iterate(iter[, state])\n\nAdvance the Julia iteration protocol.")
    _ => None
  }
  match known {
    Some(contents) =>
      Some(
        object([
          (
            "contents",
            object([
              ("kind", json_string("markdown")),
              ("value", json_string("```julia\n" + contents + "\n```")),
            ]),
          ),
          ("range", range_json(source_map(doc.text), range)),
        ]),
      )
    None =>
      Some(
        object([
          (
            "contents",
            object([
              ("kind", json_string("markdown")),
              (
                "value",
                json_string(
                  "`" +
                  name +
                  "`\n\nNo index metadata available in the current single-document session.",
                ),
              ),
            ]),
          ),
          ("range", range_json(source_map(doc.text), range)),
        ]),
      )
  }
}

///|
fn references_in_document(
  uri : String,
  doc : Document,
  offset : Int32,
  include_declaration : Bool,
) -> @json.Json {
  let target = match identifier_at(doc.text, offset) {
    Some(range) => range
    None => return @json.Json::array([])
  }
  let name = @utf8.decode_lossy(doc.map.bytes[target.start:target.end])
  references_named_in_document(
    uri,
    doc,
    name,
    target.start,
    include_declaration,
  )
}

///|
fn references_named_in_document(
  uri : String,
  doc : Document,
  name : String,
  target_start : Int32,
  include_declaration : Bool,
) -> @json.Json {
  let bytes = doc.map.bytes
  let locations : Array[@json.Json] = []
  let mut i = 0
  while i < bytes.length() {
    match identifier_at_bytes(bytes, i) {
      Some(range) if range.start == i => {
        let candidate = @utf8.decode_lossy(bytes[range.start:range.end])
        if candidate == name &&
          (include_declaration || range.start != target_start) {
          locations.push(location_json(uri, doc.map, range))
        }
        i = range.end
      }
      _ => i += 1
    }
  }
  @json.Json::array(locations)
}
