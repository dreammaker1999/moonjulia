///|
struct Document {
  uri : String
  text : String
  version : Int32
}

///|
struct SourceMap {
  text : String
  line_starts : Array[Int32]
}

///|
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
  { text, line_starts: starts, }
}

///|
/// LSP character 是 UTF-16 code unit；解析器 offset 是 UTF-8 byte。
fn SourceMap::offset(self : SourceMap, position : TextPosition) -> Int32 {
  if position.line < 0 || position.line >= self.line_starts.length() {
    return self.text.length()
  }
  let line_start = self.line_starts[position.line]
  let mut line_end = if position.line + 1 < self.line_starts.length() {
    self.line_starts[position.line + 1] - 1
  } else {
    @utf8.encode(self.text).length()
  }
  let bytes = @utf8.encode(self.text)
  if line_end > line_start && bytes[line_end - 1] == 13 {
    line_end -= 1
  }
  let mut offset = line_start
  let mut utf16 = 0
  while offset < line_end && utf16 < position.character {
    let width = utf8_char_width(bytes[offset])
    let units = if width == 4 { 2 } else { 1 }
    if utf16 + units > position.character {
      break
    }
    offset += width
    utf16 += units
  }
  offset
}

///|
fn SourceMap::position(self : SourceMap, offset : Int32) -> TextPosition {
  let bytes = @utf8.encode(self.text)
  let clamped = Int32::max(0, Int32::min(offset, bytes.length()))
  let mut line = 0
  for i, start in self.line_starts {
    if start <= clamped {
      line = i
    } else {
      break
    }
  }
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
  let bytes = @utf8.encode(text)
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
fn replace_range(
  text : String,
  range : SourceRange,
  replacement : String,
) -> String {
  let bytes = @utf8.encode(text)
  let before = @utf8.decode_lossy(bytes[0:range.start])
  let after = @utf8.decode_lossy(bytes[range.end:bytes.length()])
  before + replacement + after
}
