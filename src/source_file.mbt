///|
/// UTF-8 source text and line index. `byte_offset` is a zero-based offset of
/// this chunk within a larger source. `first_line` and `first_index` retain
/// JuliaSyntax's public numbering convention (both start at 1 by default).
pub struct SourceFile {
  code : String
  bytes : SourceBytes
  byte_offset : Int32
  filename : String?
  first_line : Int32
  line_starts : Array[Int32]
}

///|
pub fn SourceFile::new(
  code : String,
  filename~ : String? = None,
  first_line~ : Int32 = 1,
  first_index~ : Int32 = 1,
) -> SourceFile {
  SourceFile::from_bytes(
    SourceBytes::new(code),
    code~,
    filename~,
    first_line~,
    first_index~,
  )
}

///|
pub fn SourceFile::from_source_bytes(
  bytes : SourceBytes,
  filename~ : String? = None,
  first_line~ : Int32 = 1,
  first_index~ : Int32 = 1,
) -> SourceFile {
  SourceFile::from_bytes(
    bytes,
    code=bytes.slice(0, bytes.length()),
    filename~,
    first_line~,
    first_index~,
  )
}

///|
fn SourceFile::from_bytes(
  bytes : SourceBytes,
  code~ : String,
  filename~ : String?,
  first_line~ : Int32,
  first_index~ : Int32,
) -> SourceFile {
  let line_starts : Array[Int32] = [0]
  let mut i = 0
  while i < bytes.length() {
    if bytes.byte(i) == 10 {
      line_starts.push(i + 1)
    }
    let (_, width) = bytes.decode_at(i)
    i += if width > 0 { width } else { 1 }
  }
  {
    code,
    bytes,
    byte_offset: first_index - 1,
    filename,
    first_line,
    line_starts,
  }
}

///|
pub fn SourceFile::sourcetext(self : SourceFile) -> String {
  self.code
}

///|
pub fn SourceFile::filename(self : SourceFile) -> String {
  match self.filename {
    Some(name) => name
    None => ""
  }
}

///|
/// Julia `_source_line_index(source, byte_index)`: zero-based line index.
pub fn SourceFile::source_line_index(
  self : SourceFile,
  byte_index : Int32,
) -> Int32 {
  // Public byte indices are 1-based; line_starts are zero-based relative.
  let relative = byte_index - self.byte_offset - 1
  let mut lo = 0
  let mut hi = self.line_starts.length() - 1
  while lo < hi {
    let mid = (lo + hi + 1) >> 1
    if self.line_starts[mid] <= relative {
      lo = mid
    } else {
      hi = mid - 1
    }
  }
  lo
}

///|
pub fn SourceFile::source_line(self : SourceFile, byte_index : Int32) -> Int32 {
  self.source_line_index(byte_index) + self.first_line
}

///|
/// Return one-based `(line, column)` at a zero-based byte offset.
pub fn SourceFile::source_location(
  self : SourceFile,
  byte_index : Int32,
) -> (Int32, Int32) {
  let idx = self.source_line_index(byte_index)
  let line_start = self.line_starts[idx]
  let limit = byte_index - self.byte_offset - 1
  let mut i = line_start
  let mut column = 1
  while i < limit && i < self.bytes.length() {
    let (_, width) = self.bytes.decode_at(i)
    i += if width > 0 { width } else { 1 }
    column += 1
  }
  (idx + self.first_line, column)
}

///|
/// Return the inclusive byte range of the requested buffered source lines,
/// expressed as zero-based offsets in the outer source.
pub fn SourceFile::source_line_range(
  self : SourceFile,
  byte_index : Int32,
  context_lines_before~ : Int32 = 0,
  context_lines_after~ : Int32 = 0,
) -> (Int32, Int32) {
  let idx = self.source_line_index(byte_index)
  let first_idx = idx - context_lines_before
  let first_idx = if first_idx < 0 { 0 } else { first_idx }
  let last_idx = idx + context_lines_after
  let first_byte = self.line_starts[first_idx]
  let last_byte = if last_idx >= self.line_starts.length() - 1 {
    self.bytes.length()
  } else {
    self.line_starts[last_idx + 1]
  }
  // Return Julia-style 1-based inclusive byte indices.
  (first_byte + self.byte_offset + 1, last_byte + self.byte_offset)
}

///|
/// Inclusive 1-based byte range (Julia `source[first:last]`).
pub fn SourceFile::byte_slice(
  self : SourceFile,
  start : Int32,
  end : Int32,
) -> String {
  self.bytes.slice(start - self.byte_offset - 1, end - self.byte_offset)
}

///|
/// Julia `getindex(source, range)`: inclusive 1-based byte range, rounded
/// inward to character boundaries.
pub fn SourceFile::slice(
  self : SourceFile,
  first : Int32,
  last : Int32,
) -> String {
  if first > last {
    return ""
  }
  let mut start = first - self.byte_offset - 1
  let mut end = last - self.byte_offset
  if start < 0 || start >= self.bytes.length() {
    return ""
  }
  // Julia converts the inclusive last byte to a character index with
  // `prevind(code, last+1)`, i.e. rounds down to the character containing
  // `last`; the resulting substring ends after that whole character.
  if end > 0 && end <= self.bytes.length() {
    let mut i = end - 1
    while i > 0 {
      let b = self.bytes.byte(i)
      if b >= 0x80 && b <= 0xBF {
        i -= 1
      } else {
        break
      }
    }
    let (_, width) = self.bytes.decode_at(i)
    end = i + (if width > 0 { width } else { 1 })
  }
  // `first` may point inside a character too; round forward to the next
  // character boundary unless it is already one.
  if start > 0 && start < self.bytes.length() {
    let b = self.bytes.byte(start)
    if b >= 0x80 && b <= 0xBF {
      let mut i = start
      while i < self.bytes.length() {
        let c = self.bytes.byte(i)
        if c < 0x80 || c >= 0xC0 {
          break
        }
        i += 1
      }
      start = i
    }
  }
  if end > self.bytes.length() {
    end = self.bytes.length()
  }
  if start >= end {
    return ""
  }
  self.bytes.slice(start, end)
}

///|
/// Julia `thisind`: if `index` points inside a multi-byte character, return
/// the first byte index of that character.
pub fn SourceFile::thisind(self : SourceFile, index : Int32) -> Int32 {
  let rel = index - self.byte_offset - 1
  if rel <= 0 {
    return self.byte_offset + 1
  }
  if rel >= self.bytes.length() {
    return self.byte_offset + self.bytes.length() + 1
  }
  let mut i = rel
  let mut steps = 0
  while i > 0 && steps < 4 {
    let b = self.bytes.byte(i)
    if b >= 0x80 && b <= 0xBF {
      i -= 1
      steps += 1
    } else {
      break
    }
  }
  self.byte_offset + i + 1
}

///|
/// Julia `nextind`: advance past the character starting at `index`.
pub fn SourceFile::nextind(self : SourceFile, index : Int32) -> Int32 {
  let rel = index - self.byte_offset - 1
  if rel < 0 {
    return self.byte_offset + 1
  }
  if rel >= self.bytes.length() {
    return self.byte_offset + self.bytes.length() + 1
  }
  let (_, width) = self.bytes.decode_at(rel)
  let w = if width > 0 { width } else { 1 }
  self.byte_offset + rel + w + 1
}

///|
pub fn SourceFile::firstindex(self : SourceFile) -> Int32 {
  self.byte_offset + 1
}

///|
pub fn SourceFile::lastindex(self : SourceFile) -> Int32 {
  self.byte_offset + self.bytes.length()
}

///|
/// Inclusive byte range covered by a syntax node in Julia's 1-based indexing.
pub fn SyntaxNode::byte_range(self : SyntaxNode) -> (Int32, Int32) {
  (self.start + 1, self.start + self.span)
}

///|
/// Julia `sourcetext(node)`: source text covered by this node.
pub fn SyntaxNode::sourcetext(self : SyntaxNode, source : SourceFile) -> String {
  source.byte_slice(self.start + 1, self.start + self.span)
}

///|
pub fn SyntaxNode::source_line(self : SyntaxNode, source : SourceFile) -> Int32 {
  source.source_line(self.start + 1)
}

///|
pub fn SyntaxNode::source_location(
  self : SyntaxNode,
  source : SourceFile,
) -> (Int32, Int32) {
  source.source_location(self.start + 1)
}

///|
/// Character-index range corresponding to a node's byte range.
pub fn SourceFile::char_range_of_node(
  self : SourceFile,
  node : SyntaxNode,
) -> (Int32, Int32) {
  let (first, last) = node.byte_range()
  (first, self.thisind(last))
}

///|
fn display_width(text : String) -> Int32 {
  let mut w = 0
  for c in text {
    if c == '\t' {
      w += 4
    } else if c.to_int() < 0x20 {
      w += 0
    } else {
      // East Asian wide/fullwidth ranges (adequate for source highlighting).
      let cp = c.to_int()
      let wide = cp >= 0x1100 &&
        (
          cp <= 0x115F ||
          cp == 0x2329 ||
          cp == 0x232A ||
          (cp >= 0x2E80 && cp <= 0xA4CF && cp != 0x303F) ||
          (cp >= 0xAC00 && cp <= 0xD7A3) ||
          (cp >= 0xF900 && cp <= 0xFAFF) ||
          (cp >= 0xFE10 && cp <= 0xFE19) ||
          (cp >= 0xFE30 && cp <= 0xFE6F) ||
          (cp >= 0xFF00 && cp <= 0xFF60) ||
          (cp >= 0xFFE0 && cp <= 0xFFE6) ||
          (cp >= 0x1F300 && cp <= 0x1F64F) ||
          (cp >= 0x20000 && cp <= 0x3FFFD)
        )
      w += if wide { 2 } else { 1 }
    }
  }
  w
}

///|
fn marker_indent(prefix : String) -> String {
  let mut indent = ""
  let mut first = true
  for c in prefix {
    if c.is_whitespace() {
      indent += c.to_string()
    } else {
      indent += " ".repeat(display_width(c.to_string()))
    }
    if first && !indent.is_empty() {
      first = false
    }
  }
  if !indent.is_empty() {
    let chars = indent.to_array()
    if chars[0] == '\t' {
      indent = "#" + indent.substring(start=1, end=indent.length())
    } else {
      indent = "#" + indent.substring(start=1, end=indent.length())
    }
  }
  indent
}

///|
fn print_marker_line(
  prefix : String,
  marker_text : String,
  underline : Bool,
  singleline : Bool,
  note : String?,
) -> String {
  let indent = marker_indent(prefix)
  let w = display_width(marker_text)
  let (startstr, endstr, singlestart) = if underline {
    ("└", "┘", "╙")
  } else {
    ("┌", "┐", "╓")
  }
  let markline = if singleline {
    if note is None && w < 2 {
      indent + "⊔"
    } else if w == 0 {
      indent + startstr
    } else if w == 1 {
      indent + singlestart
    } else {
      indent + startstr + "─".repeat(w - 2) + endstr
    }
  } else if underline && indent.is_empty() && w > 1 {
    "#" + "─".repeat(w - 2) + endstr
  } else {
    let (s, e) = if underline { ("", endstr) } else { (startstr, "") }
    if w == 0 {
      indent + s + e
    } else {
      indent + s + "─".repeat(w - 1) + e
    }
  }
  match note {
    Some(n) => markline + " ── " + n
    None => markline
  }
}

///|
/// Julia `highlight(source, first:last)` with plain (uncolored) output.
pub fn SourceFile::highlight_range(
  self : SourceFile,
  first : Int32,
  last : Int32,
  context_lines_before~ : Int32 = 2,
  context_lines_inner~ : Int32 = 1,
  context_lines_after~ : Int32 = 2,
  note~ : String? = None,
) -> String {
  let p = first
  let q = last
  // Julia ignores q for empty ranges: q1=max(q,p), and hitext is empty when
  // q<p, while line selection still uses q1.
  let empty_range = q < p
  let (x, y) = self.source_line_range(
    p,
    context_lines_before~,
    context_lines_after=context_lines_inner,
  )
  let (a, b) = self.source_line_range(p)
  let q1 = if q > p { q } else { p }
  let (c, d) = self.source_line_range(q1)
  let (z, w) = self.source_line_range(
    q1,
    context_lines_before=context_lines_inner,
    context_lines_after~,
  )
  let p_line = self.source_line(p)
  let q_line = self.source_line(q)
  let mut out = ""
  if p_line >= q_line {
    let hitext = if empty_range { "" } else { self.slice(p, q) }
    out += self.slice(x, p - 1)
    out += hitext
    let after_q = if empty_range { p } else { self.nextind(q) }
    out += self.slice(after_q, d)
    if d >= self.firstindex() {
      let dc = self.thisind(d)
      if self.slice(dc, dc) != "\n" {
        out += "\n"
      }
    }
    out += print_marker_line(self.slice(a, p - 1), hitext, true, true, note)
  } else {
    let prefix1 = self.slice(a, p - 1)
    out += self.slice(x, a - 1)
    out += print_marker_line(prefix1, self.slice(p, b), false, false, None)
    out += "\n"
    out += prefix1
    if q_line - p_line - 1 <= 2 * context_lines_inner {
      out += self.slice(p, q)
    } else {
      out += self.slice(p, y)
      out += "⋮\n"
      out += self.slice(z, q)
    }
    out += self.slice(self.nextind(q), d)
    let dc = self.thisind(d)
    if self.slice(dc, dc) != "\n" {
      out += "\n"
    }
    let qline = self.slice(c, q)
    out += print_marker_line("", qline, true, false, note)
  }
  if context_lines_after > 0 && d + 1 <= self.lastindex() {
    out += "\n"
    let wc = self.thisind(w)
    let w1 = if self.slice(wc, wc) == "\n" { w - 1 } else { w }
    out += self.slice(d + 1, w1)
  }
  out
}

///|
pub fn SourceFile::byte(self : SourceFile, index : Int32) -> Int32 {
  self.bytes.byte(index - self.byte_offset - 1)
}

///|
pub fn first_byte_of_range(start : Int32, _end : Int32) -> Int32 {
  start
}

///|
pub fn last_byte_of_range(_start : Int32, end : Int32) -> Int32 {
  end - 1
}
