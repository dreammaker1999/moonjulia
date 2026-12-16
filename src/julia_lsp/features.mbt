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
    let trimmed = line.trim_end().to_string()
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
fn publish_diagnostics(
  doc : Document,
  lint_enabled~ : Bool = true,
) -> @json.Json {
  let map = source_map(doc.text)
  let stream = @julia_syntax.parse_all_stream(doc.text)
  @julia_syntax.validate_tokens(stream)
  let diagnostics : Array[@json.Json] = []
  for diagnostic in stream.diagnostics() {
    let severity = if diagnostic.is_error() { 1 } else { 2 }
    diagnostics.push(
      parser_diagnostic_json(
        map,
        diagnostic.first_byte(),
        diagnostic.last_byte(),
        severity,
        diagnostic.message(),
        "julia-syntax",
      ),
    )
  }
  if lint_enabled && !@julia_syntax.any_error(stream.diagnostics()) {
    let output = @julia_lint.lint_source(doc.text, filename=doc.uri)
    for finding in output.findings {
      let severity = match finding.severity {
        @julia_lint.Error => 1
        @julia_lint.Warning => 2
        @julia_lint.Info => 3
        @julia_lint.Hint => 4
      }
      diagnostics.push(
        object([
          (
            "range",
            range_json(map, { start: finding.start, end: finding.end, }),
          ),
          ("severity", json_number(severity)),
          ("code", json_string(finding.rule)),
          ("source", json_string("julia-lint")),
          ("message", json_string(finding.message)),
        ]),
      )
    }
  }
  notification(
    "textDocument/publishDiagnostics",
    object([
      ("uri", json_string(doc.uri)),
      ("version", json_number(doc.version)),
      ("diagnostics", @json.Json::array(diagnostics)),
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
        let after = trimmed
          .to_string()
          .substring(start=keyword.length() + 1)
          .trim_start()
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
          let name = after.to_string().substring(start=0, end=name_end)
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
fn completion_items(doc : Document, offset : Int32) -> @json.Json {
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
  for name in names {
    if prefix.is_empty() || name.has_prefix(prefix) {
      let kind = if name == "function" ||
        name == "macro" ||
        name == "struct" ||
        name == "module" {
        14
      } else {
        3
      }
      items.push(
        object([
          ("label", json_string(name)),
          ("kind", json_number(kind)),
          ("insertText", json_string(name)),
        ]),
      )
    }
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
  let bytes = @utf8.encode(doc.text)
  let name = @utf8.decode_lossy(bytes[target.start:target.end])
  let map = source_map(doc.text)
  let locations : Array[@json.Json] = []
  let mut i = 0
  while i < bytes.length() {
    match identifier_at(doc.text, i) {
      Some(range) if range.start == i => {
        let candidate = @utf8.decode_lossy(bytes[range.start:range.end])
        if candidate == name &&
          (include_declaration || range.start != target.start) {
          locations.push(location_json(uri, map, range))
        }
        i = range.end
      }
      _ => i += 1
    }
  }
  @json.Json::array(locations)
}
