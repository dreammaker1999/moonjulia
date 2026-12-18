///|
struct Document {
  uri : String
  mut text : String
  mut version : Int32
  mut map : SourceMap
  mut cached_parse : ParsedDocument?
  mut persisted_symbols : DocumentSymbols?
  mut incremental_base : IncrementalBase?
  mut incremental_token_hits : Int32
  mut incremental_top_level_hits : Int32
  mut incremental_fallbacks : Int32
  mut incremental_equivalence_rejects : Int32
  strict_incremental_oracle : Bool
  mut has_parsed : Bool
  analysis : AnalysisDb
  mut diagnostics_valid : Bool
  mut diagnostics_include_lint : Bool
  mut last_diagnostics : Array[@json.Json]
  mut diagnostic_spans : Array[SourceRange]
  mut whitespace_spans : Array[SourceRange]
}

///|
priv struct ParsedDocument {
  text : String
  stream : @julia_syntax.ParseStream
  root : @julia_syntax.SyntaxNode?
  diagnostics : Array[@julia_syntax.Diagnostic]
  whitespace_spans : Array[SourceRange]
}

///|
priv struct IncrementalBase {
  text : String
  stream : @julia_syntax.ParseStream
  edit_start : Int32
  edit_end : Int32
}

///|
pub struct IncrementalStats {
  token_hits : Int32
  top_level_hits : Int32
  fallbacks : Int32
  equivalence_rejects : Int32
}

///|
pub fn Document::incremental_stats(self : Document) -> IncrementalStats {
  {
    token_hits: self.incremental_token_hits,
    top_level_hits: self.incremental_top_level_hits,
    fallbacks: self.incremental_fallbacks,
    equivalence_rejects: self.incremental_equivalence_rejects,
  }
}

///|
fn make_document(
  uri : String,
  text : String,
  version : Int32,
  strict_incremental_oracle~ : Bool = false,
  analysis? : AnalysisDb,
) -> Document {
  let analysis = analysis.unwrap_or(AnalysisDb::new())
  analysis.register(uri)
  {
    uri,
    text,
    version,
    map: source_map(text),
    cached_parse: None,
    persisted_symbols: None,
    incremental_base: None,
    incremental_token_hits: 0,
    incremental_top_level_hits: 0,
    incremental_fallbacks: 0,
    incremental_equivalence_rejects: 0,
    strict_incremental_oracle,
    has_parsed: false,
    analysis,
    diagnostics_valid: false,
    diagnostics_include_lint: true,
    last_diagnostics: [],
    diagnostic_spans: [],
    whitespace_spans: [],
  }
}

///|
fn Document::replace(
  self : Document,
  start : Int32,
  end : Int32,
  replacement : String,
  version : Int32,
) -> Unit {
  let old_len = self.map.bytes.length()
  let start = Int32::max(0, Int32::min(start, old_len))
  let end = Int32::max(start, Int32::min(end, old_len))
  let replacement_bytes = @utf8.encode(replacement)
  let delta = replacement_bytes.length() - (end - start)
  let shifted = self.shifted_diagnostic_spans(start, end, replacement_bytes)
  let previous_parse = self.cached_parse
  let previous_text = self.text
  self.map = self.map.patch(start, end, replacement)
  self.text = self.map.text
  self.version = version
  self.persisted_symbols = None
  match previous_parse {
    Some(parsed) if parsed.text == previous_text &&
      self.incremental_base is None =>
      self.incremental_base = Some({
        text: previous_text,
        stream: parsed.stream,
        edit_start: start,
        edit_end: end,
      })
    _ => self.incremental_base = None
  }
  self.cached_parse = None
  match shifted {
    Some((spans, whitespace_index)) => {
      for i in 0..<self.last_diagnostics.length() {
        self.last_diagnostics[i] = diagnostic_json_with_range(
          self.map,
          self.last_diagnostics[i],
          spans[i],
        )
      }
      self.diagnostic_spans = spans
      self.whitespace_spans = shift_whitespace_spans(
        self.whitespace_spans,
        start,
        end,
        delta,
        whitespace_index,
      )
    }
    None => {
      self.diagnostics_valid = false
      self.diagnostic_spans = []
    }
  }
}

///|
/// Whitespace-only edits can preserve every diagnostic only when they stay
/// inside one existing ASCII horizontal-whitespace token and do not delete the
/// whole separator. Diagnostic ranges touching the edited interval are
/// rejected rather than assigned an ambiguous boundary affinity.
fn Document::shifted_diagnostic_spans(
  self : Document,
  start : Int32,
  end : Int32,
  replacement_bytes : Bytes,
) -> (Array[SourceRange], Int32)? {
  if !self.diagnostics_valid {
    return None
  }
  let replacement_len = replacement_bytes.length()
  for i in 0..<replacement_len {
    let b = replacement_bytes[i].to_int()
    if b != 32 && b != 9 {
      return None
    }
  }
  let mut whitespace_index = -1
  for index, span in self.whitespace_spans {
    let insertion_at_end = start == end && start == span.end
    if start >= span.start &&
      end <= span.end &&
      (start < span.end || insertion_at_end) {
      let mut ascii_space = true
      for i in span.start..<span.end {
        let b = self.map.bytes[i].to_int()
        if b != 32 && b != 9 {
          ascii_space = false
        }
      }
      if ascii_space && span.end - (end - start) + replacement_len > span.start {
        whitespace_index = index
      }
      break
    }
  }
  if whitespace_index < 0 {
    return None
  }
  let delta = replacement_len - (end - start)
  let shifted : Array[SourceRange] = []
  for span in self.diagnostic_spans {
    if span.end < start || (span.end == start && span.start < start) {
      shifted.push(span)
    } else if span.start > end ||
      (span.start == end && span.end > span.start && end > start) {
      shifted.push({ start: span.start + delta, end: span.end + delta, })
    } else if span.start >= end && span.end <= start && end == start {
      // A zero-width diagnostic at the insertion point has no reliable side.
      return None
    } else {
      return None
    }
  }
  Some((shifted, whitespace_index))
}

///|
fn shift_whitespace_spans(
  spans : Array[SourceRange],
  start : Int32,
  end : Int32,
  delta : Int32,
  edited_index : Int32,
) -> Array[SourceRange] {
  let mut index = 0
  spans.map(fn(span) {
    let current = index
    index += 1
    if current == edited_index {
      { start: span.start, end: span.end + delta, }
    } else if span.end <= start {
      span
    } else if span.start >= end {
      { start: span.start + delta, end: span.end + delta, }
    } else {
      span
    }
  })
}

///|
fn Document::replace_all(
  self : Document,
  text : String,
  version : Int32,
) -> Unit {
  self.text = text
  self.version = version
  self.map = source_map(text)
  self.cached_parse = None
  self.persisted_symbols = None
  self.incremental_base = None
  self.diagnostics_valid = false
  self.diagnostic_spans = []
  self.whitespace_spans = []
}

///|
priv struct SourceMap {
  text : String
  bytes : Bytes
  line_starts : Array[Int32]
}

///|
#derive(Eq, Debug)
struct TextPosition {
  line : Int32
  character : Int32
}

///|
struct SourceRange {
  start : Int32
  end : Int32
}

///|
fn source_map(text : String) -> SourceMap {
  let bytes = @utf8.encode(text)
  let starts = [0]
  let mut i = 0
  while i < bytes.length() {
    if bytes[i] == 10 {
      starts.push(i + 1)
    }
    i += 1
  }
  { text, bytes, line_starts: starts, }
}

///|
/// 移植 fatou `LineStarts::patch`：仅删除/替换编辑区间内的行起点，
/// 并平移区间后的行号偏移，避免每次击键重新扫描整个文件。
fn SourceMap::patch(
  self : SourceMap,
  start : Int32,
  end : Int32,
  replacement : String,
) -> SourceMap {
  let old_len = self.bytes.length()
  let start = Int32::max(0, Int32::min(start, old_len))
  let end = Int32::max(start, Int32::min(end, old_len))
  // first/last 是第一个严格大于编辑端点的行起点。二分查找使击键路径
  // 不必从文件头扫描所有行。
  let first = upper_bound_starts(self.line_starts, start, 0)
  let last = upper_bound_starts(self.line_starts, end, first)
  let replacement_bytes = @utf8.encode(replacement)
  let delta = replacement_bytes.length() - (end - start)
  let starts : Array[Int32] = []
  for i in 0..<first {
    starts.push(self.line_starts[i])
  }
  for i in 0..<replacement_bytes.length() {
    if replacement_bytes[i] == 10 {
      starts.push(start + i + 1)
    }
  }
  for i in last..<self.line_starts.length() {
    starts.push(self.line_starts[i] + delta)
  }
  let bytes = self.bytes[0:start].to_owned() +
    replacement_bytes +
    self.bytes[end:old_len].to_owned()
  { text: @utf8.decode_lossy(bytes), bytes, line_starts: starts, }
}

///|
fn upper_bound_starts(
  starts : Array[Int32],
  value : Int32,
  minimum : Int32,
) -> Int32 {
  let mut low = minimum
  let mut high = starts.length()
  while low < high {
    let middle = low + (high - low) / 2
    if starts[middle] <= value {
      low = middle + 1
    } else {
      high = middle
    }
  }
  low
}

///|
/// LSP character 是 UTF-16 code unit；解析器 offset 是 UTF-8 byte。
fn SourceMap::offset(self : SourceMap, position : TextPosition) -> Int32 {
  if position.line < 0 || position.line >= self.line_starts.length() {
    return self.bytes.length()
  }
  let line_start = self.line_starts[position.line]
  let mut line_end = if position.line + 1 < self.line_starts.length() {
    self.line_starts[position.line + 1] - 1
  } else {
    self.bytes.length()
  }
  let bytes = self.bytes
  if line_end > line_start && bytes[line_end - 1] == 13 {
    line_end -= 1
  }
  let mut offset = line_start
  let mut utf16 = 0
  while offset < line_end && utf16 < position.character {
    let width = utf8_char_width(bytes[offset])
    let units = if width == 4 { 2 } else { 1 }
    offset += width
    utf16 += units
    // 落在代理对中间时，与 fatou 一样前进到该码点结束。
    if utf16 >= position.character {
      break
    }
  }
  offset
}

///|
fn SourceMap::position(self : SourceMap, offset : Int32) -> TextPosition {
  let bytes = self.bytes
  let clamped = Int32::max(0, Int32::min(offset, bytes.length()))
  let line = upper_bound_starts(self.line_starts, clamped, 0) - 1
  let line_start = self.line_starts[line]
  let mut current = line_start
  let mut character = 0
  while current < clamped && current < bytes.length() {
    let width = utf8_char_width(bytes[current])
    character += if width == 4 { 2 } else { 1 }
    current += width
  }
  { line, character, }
}

///|
fn utf8_char_width(first : Byte) -> Int32 {
  let value = first.to_int()
  if value < 0x80 {
    1
  } else if (value & 0xE0) == 0xC0 {
    2
  } else if (value & 0xF0) == 0xE0 {
    3
  } else if (value & 0xF8) == 0xF0 {
    4
  } else {
    1
  }
}

///|
fn range_json(map : SourceMap, range : SourceRange) -> @json.Json {
  let start = map.position(range.start)
  let end = map.position(range.end)
  object([("start", position_json(start)), ("end", position_json(end))])
}

///|
fn position_json(position : TextPosition) -> @json.Json {
  object([
    ("line", json_number(position.line)),
    ("character", json_number(position.character)),
  ])
}

///|
fn location_json(
  uri : String,
  map : SourceMap,
  range : SourceRange,
) -> @json.Json {
  object([("uri", json_string(uri)), ("range", range_json(map, range))])
}

///|
fn identifier_at(text : String, offset : Int32) -> SourceRange? {
  identifier_at_bytes(@utf8.encode(text), offset)
}

///|
fn identifier_at_bytes(bytes : Bytes, offset : Int32) -> SourceRange? {
  if offset < 0 || offset > bytes.length() {
    return None
  }
  let is_ident = fn(b : Int32) {
    (b >= 65 && b <= 90) ||
    (b >= 97 && b <= 122) ||
    (b >= 48 && b <= 57) ||
    b == 95 ||
    b >= 128
  }
  let mut start = Int32::min(offset, bytes.length() - 1)
  if start < 0 || !is_ident(bytes[start].to_int()) {
    if start > 0 && is_ident(bytes[start - 1].to_int()) {
      start -= 1
    } else {
      return None
    }
  }
  while start > 0 && is_ident(bytes[start - 1].to_int()) {
    start -= 1
  }
  let mut end = start
  while end < bytes.length() && is_ident(bytes[end].to_int()) {
    end += utf8_char_width(bytes[end])
  }
  Some({ start, end, })
}

///|
fn _replace_range(
  text : String,
  range : SourceRange,
  replacement : String,
) -> String {
  let bytes = @utf8.encode(text)
  let before = @utf8.decode_lossy(bytes[0:range.start])
  let after = @utf8.decode_lossy(bytes[range.end:bytes.length()])
  before + replacement + after
}
