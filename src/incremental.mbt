///|
/// Structural oracle for incremental reparsing. The flat output sequence is in
/// postorder, so kind/flags/original-kind/node-span/byte-span plus terminal
/// bytes describe the complete green tree without relying on pretty-printing.
/// Diagnostic ranges use the parser's zero-based inclusive convention.
pub fn parse_output_fingerprint(stream : ParseStream) -> String {
  let source = stream.text_bytes()
  let nodes = stream.output_nodes()
  let mut out = "v1 source=\{source.length()} next=\{stream.next_byte()} nodes=\{nodes.length() - 1}\n"
  let mut pos = 0
  for i in 1..<nodes.length() {
    let node = nodes[i]
    if node.is_terminal() && node.kind() != k_tombstone {
      let end = pos + node.byte_span
      out += "T \{node.kind().value} \{node.flags()} \{node.orig_kind().value} \{node.byte_span} "
      for b in source.bytes.unsafe_view(start=pos, end~) {
        out += "\{b.to_int()},"
      }
      out += "\n"
      pos = end
    } else {
      out += "N \{node.kind().value} \{node.flags()} \{node.orig_kind().value} \{node.byte_span} \{node.node_span()}\n"
      if node.kind() == k_tombstone && node.is_terminal() {
        pos += node.byte_span
      }
    }
  }
  let diagnostics = stream.diagnostics()
  out += "D \{diagnostics.length()}\n"
  for diagnostic in diagnostics {
    let level = match diagnostic.level {
      DiagnosticLevel::Error => 0
      DiagnosticLevel::Warning => 1
      DiagnosticLevel::Note => 2
      DiagnosticLevel::Info => 3
    }
    let message = diagnostic.message
    out += "\{diagnostic.first_byte} \{diagnostic.last_byte} \{level} \{message.length()}:\{message}\n"
  }
  out
}

///|
/// Number of output nodes after the initial tombstone. Intended for bounded
/// incremental policies and tests rather than semantic inspection.
pub fn parse_output_node_count(stream : ParseStream) -> Int32 {
  stream.output_nodes().length() - 1
}

///|
/// Replace one lexically independent trivia leaf without reparsing grammar.
/// This is deliberately limited to ASCII horizontal whitespace and line
/// comments whose leading `#` is preserved. The complete old and new leaves are
/// lexed in isolation and must each produce exactly the expected token. All
/// other edits return None; callers must then perform a full parse.
pub fn reparse_single_trivia_edit(
  old : ParseStream,
  new_text : String,
  edit_start : Int32,
  edit_end : Int32,
) -> ParseStream? {
  let old_source = old.text_bytes()
  let new_source = SourceBytes::new(new_text)
  let old_len = old_source.length()
  if old.next_byte() != old_len ||
    edit_start < 0 ||
    edit_end < edit_start ||
    edit_end > old_len {
    return None
  }
  let delta = new_source.length() - old_len
  // The caller supplies the exact replacement through `new_text`; verify the
  // unchanged prefix and suffix before using absolute offsets in the new text.
  let replacement_len = new_source.length() - old_len + edit_end - edit_start
  let replacement_end = edit_start + replacement_len
  if !byte_range_equal(old_source, 0, edit_start, new_source, 0, edit_start) ||
    !byte_range_equal(
      old_source,
      edit_end,
      old_len,
      new_source,
      replacement_end,
      new_source.length(),
    ) {
    return None
  }
  let nodes = old.output_nodes()
  let mut pos = 0
  let mut edited_index = -1
  let mut horizontal_start = 0
  for i in 1..<nodes.length() {
    let node = nodes[i]
    if !node.is_terminal() {
      continue
    }
    let end = pos + node.byte_span
    if node.kind() != k_tombstone &&
      edit_start >= pos &&
      edit_end <= end &&
      (
        edit_start < end ||
        edit_end < end ||
        edit_start == pos ||
        edited_index < 0
      ) {
      let mut allowed = false
      if node.kind() == k_whitespace {
        allowed = edit_start >= pos &&
          edit_end <= end &&
          ascii_horizontal(old_source, pos, end) &&
          ascii_horizontal(new_source, pos, end + delta)
        horizontal_start = pos
      } else if node.kind() == k_newline_ws {
        horizontal_start = horizontal_suffix_start(old_source, pos, end)
        allowed = edit_start >= horizontal_start &&
          ascii_horizontal(old_source, horizontal_start, end) &&
          ascii_horizontal(new_source, horizontal_start, end + delta)
      } else if node.kind() == k_comment {
        allowed = pos + 1 < end &&
          old_source.byte(pos) == 35 &&
          old_source.byte(pos + 1) != 61 &&
          edit_start >= pos + 2 &&
          edit_end <= end &&
          !range_contains_newline(old_source, pos, end) &&
          !range_contains_newline(new_source, pos, end + delta)
        horizontal_start = pos
      }
      let old_lex_kind = if node.kind() == k_newline_ws {
        k_whitespace
      } else {
        node.kind()
      }
      if allowed &&
        isolated_trivia_token(old_source, horizontal_start, end, old_lex_kind) &&
        isolated_trivia_token(
          new_source,
          horizontal_start,
          end + delta,
          old_lex_kind,
        ) {
        if edited_index >= 0 {
          return None
        }
        edited_index = i
      }
    }
    pos = end
  }
  if edited_index < 0 {
    return None
  }
  let output = nodes.map(fn(node) { node })
  let edited = output[edited_index]
  output[edited_index] = RawGreenNode::terminal(
    edited.kind(),
    edited.flags(),
    edited.byte_span + delta,
    edited.orig_kind(),
  )
  for i in 1..<output.length() {
    let node = output[i]
    if node.is_nonterminal() && i > edited_index {
      let subtree_start = i - node.node_span()
      if subtree_start <= edited_index {
        output[i] = RawGreenNode::nonterminal(
          node.kind(),
          node.flags(),
          node.byte_span + delta,
          node.node_span(),
        )
      }
    }
  }
  let diagnostics : Array[Diagnostic] = []
  for diagnostic in old.diagnostics() {
    let first = diagnostic.first_byte
    let last = diagnostic.last_byte
    // Parser diagnostics are normally inclusive. EOF/empty diagnostics may use
    // first=position, last=position-1; normalize those to an insertion point.
    let is_empty = first > last
    let covered_last = if is_empty { first } else { last + 1 }
    if covered_last <= edit_start && !(is_empty && first == edit_start) {
      diagnostics.push(diagnostic)
    } else if first >= edit_end && !(first == edit_start && first == edit_end) {
      diagnostics.push(Diagnostic::{
        first_byte: first + delta,
        last_byte: last + delta,
        level: diagnostic.level,
        message: diagnostic.message,
      })
    } else {
      // A diagnostic touches the edited interval or sits exactly at an
      // ambiguous insertion boundary. Reparsing is the conservative choice.
      return None
    }
  }
  Some(ParseStream::{
    source_bytes: new_source,
    start_byte: 0,
    lexer: Lexer::new(new_source),
    lookahead: [],
    lookahead_index: 0,
    output,
    next_byte: new_source.length(),
    diagnostics,
    peek_count: 0,
    last_peek_had_whitespace: old.last_peek_had_whitespace,
    parser_steps: 0,
    version: old.version,
  })
}

///|
fn byte_range_equal(
  a : SourceBytes,
  a_start : Int32,
  a_end : Int32,
  b : SourceBytes,
  b_start : Int32,
  b_end : Int32,
) -> Bool {
  if a_end - a_start != b_end - b_start {
    return false
  }
  let mut i = 0
  while a_start + i < a_end {
    if a.byte(a_start + i) != b.byte(b_start + i) {
      return false
    }
    i += 1
  }
  true
}

///|
fn ascii_horizontal(source : SourceBytes, start : Int32, end : Int32) -> Bool {
  for i in start..<end {
    let b = source.byte(i)
    if b != 32 && b != 9 {
      return false
    }
  }
  true
}

///|
fn horizontal_suffix_start(
  source : SourceBytes,
  start : Int32,
  end : Int32,
) -> Int32 {
  let mut result = start
  for i in start..<end {
    let b = source.byte(i)
    if b == 10 || b == 13 {
      result = i + 1
    }
  }
  result
}

///|
fn range_contains_newline(
  source : SourceBytes,
  start : Int32,
  end : Int32,
) -> Bool {
  for i in start..<end {
    let b = source.byte(i)
    if b == 10 || b == 13 {
      return true
    }
  }
  false
}

///|
fn isolated_trivia_token(
  source : SourceBytes,
  start : Int32,
  end : Int32,
  expected : Kind,
) -> Bool {
  if start < 0 || end < start || end > source.length() {
    return false
  }
  let text = source.slice(start, end)
  let tokens = tokenize_bytes(SourceBytes::new(text))
  tokens.length() == 2 &&
  tokens[0].kind == expected &&
  tokens[0].start == 0 &&
  tokens[0].end == end - start &&
  tokens[1].kind == k_end_marker
}

///|
/// Prefix-reuse tier for ordinary code edits inside one top-level statement.
/// The suffix beginning after the previous top-level statement is reparsed to
/// EOF, so this does not yet preserve untouched following statements. It saves
/// the prefix parse while avoiding assumptions about a local grammar seam.
pub fn reparse_top_level_prefix_edit(
  old : ParseStream,
  new_text : String,
  edit_start : Int32,
  edit_end : Int32,
) -> ParseStream? {
  let old_source = old.text_bytes()
  let new_source = SourceBytes::new(new_text)
  let old_len = old_source.length()
  if old.diagnostics().length() != 0 ||
    old.first_byte() != 0 ||
    old.next_byte() != old_len ||
    edit_start <= 0 ||
    edit_end < edit_start ||
    edit_end > old_len ||
    range_contains_newline(old_source, edit_start, edit_end) {
    return None
  }
  let replacement_len = new_source.length() - old_len + edit_end - edit_start
  let replacement_end = edit_start + replacement_len
  if replacement_len < 0 ||
    !byte_range_equal(old_source, 0, edit_start, new_source, 0, edit_start) ||
    !byte_range_equal(
      old_source,
      edit_end,
      old_len,
      new_source,
      replacement_end,
      new_source.length(),
    ) ||
    range_contains_newline(new_source, edit_start, replacement_end) {
    return None
  }
  let boundaries = top_level_statement_ranges(old)
  let mut previous_end = 0
  let mut previous_root_index = -1
  let mut found_edit_statement = false
  for (start, end, root_index) in boundaries {
    if start <= edit_start && edit_end <= end {
      found_edit_statement = true
      break
    }
    if end <= edit_start {
      previous_end = end
      previous_root_index = root_index
    }
  }
  let cut = previous_end
  if !found_edit_statement || previous_root_index < 0 || cut >= edit_start {
    return None
  }
  let output : Array[RawGreenNode] = []
  for i in 0..<(previous_root_index + 1) {
    output.push(old.output[i])
  }
  let suffix = ParseStream::with_start_index(
    new_text,
    cut + 1,
    version=old.version,
  )
  ignore(parse_bang(suffix, rule="all"))
  if suffix.diagnostics().length() != 0 {
    return None
  }
  for i in 1..<(suffix.output.length() - 1) {
    output.push(suffix.output[i])
  }
  let suffix_root = suffix.output[suffix.output.length() - 1]
  output.push(
    RawGreenNode::nonterminal(
      k_toplevel,
      suffix_root.flags(),
      new_source.length(),
      output.length() - 1,
    ),
  )
  let root = output[output.length() - 1]
  if root.kind() != k_toplevel || root.node_span() != output.length() - 2 {
    return None
  }
  Some(ParseStream::{
    source_bytes: new_source,
    start_byte: 0,
    lexer: suffix.lexer,
    lookahead: suffix.lookahead,
    lookahead_index: suffix.lookahead_index,
    output,
    next_byte: new_source.length(),
    diagnostics: [],
    peek_count: 0,
    last_peek_had_whitespace: suffix.last_peek_had_whitespace,
    parser_steps: 0,
    version: old.version,
  })
}

///|
/// Byte ranges of direct children of the outer top-level root. Trivia emitted
/// before a child belongs to that child's postorder extent.
fn top_level_statement_ranges(
  old : ParseStream,
) -> Array[(Int32, Int32, Int32)] {
  let nodes = old.output_nodes()
  let root_index = nodes.length() - 1
  let root = nodes[root_index]
  if !root.is_nonterminal() {
    return []
  }
  let root_start = root_index - root.node_span()
  let ranges : Array[(Int32, Int32, Int32)] = []
  let mut i = root_index - 1
  let mut end = old.first_byte() + root.byte_span
  while i >= root_start {
    let node = nodes[i]
    let start = end - node.byte_span
    if node.is_nonterminal() {
      ranges.push((start, end, i))
    }
    let size = if node.is_nonterminal() { node.node_span() + 1 } else { 1 }
    i -= size
    end = start
  }
  let ordered : Array[(Int32, Int32, Int32)] = []
  for k in 0..<ranges.length() {
    ordered.push(ranges[ranges.length() - 1 - k])
  }
  ordered
}
