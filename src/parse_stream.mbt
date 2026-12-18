///|
/// A syntax head combines a Kind with parser-maintained flags.
#derive(Eq, Debug)
pub struct SyntaxHead {
  kind : Kind
  flags : Int32
}

///|
pub fn SyntaxHead::new(kind : Kind, flags~ : Int32 = 0) -> SyntaxHead {
  { kind, flags, }
}

///|
pub fn SyntaxHead::kind(self : SyntaxHead) -> Kind {
  self.kind
}

///|
pub fn SyntaxHead::flags(self : SyntaxHead) -> Int32 {
  self.flags
}

///|
/// One entry in the flat output stream. For a terminal, `node_span_or_orig_kind`
/// is the original Kind. For a nonterminal it is the number of descendant
/// output nodes (excluding the emitted node itself).
pub struct RawGreenNode {
  head : SyntaxHead
  byte_span : Int32
  node_span_or_orig_kind : Int32
  orig_kind : Kind
}

///|
pub fn RawGreenNode::terminal(
  kind : Kind,
  flags : Int32,
  byte_span : Int32,
  orig_kind : Kind,
) -> RawGreenNode {
  {
    head: { kind, flags, },
    byte_span,
    node_span_or_orig_kind: orig_kind.value,
    orig_kind,
  }
}

///|
pub fn RawGreenNode::nonterminal(
  kind : Kind,
  flags : Int32,
  byte_span : Int32,
  node_span : Int32,
) -> RawGreenNode {
  {
    head: { kind, flags: flags | NON_TERMINAL_FLAG, },
    byte_span,
    node_span_or_orig_kind: node_span,
    orig_kind: k_none,
  }
}

///|
pub fn RawGreenNode::is_terminal(self : RawGreenNode) -> Bool {
  !has_flags(self.head.flags, NON_TERMINAL_FLAG)
}

///|
pub fn RawGreenNode::is_nonterminal(self : RawGreenNode) -> Bool {
  has_flags(self.head.flags, NON_TERMINAL_FLAG)
}

///|
pub fn RawGreenNode::kind(self : RawGreenNode) -> Kind {
  self.head.kind
}

///|
pub fn RawGreenNode::flags(self : RawGreenNode) -> Int32 {
  self.head.flags
}

///|
pub fn RawGreenNode::orig_kind(self : RawGreenNode) -> Kind {
  Kind::{ value: self.node_span_or_orig_kind, }
}

///|
pub fn RawGreenNode::node_span(self : RawGreenNode) -> Int32 {
  if self.is_nonterminal() {
    self.node_span_or_orig_kind
  } else {
    0
  }
}

///|
#derive(Eq, Debug)
pub(all) struct ParseStreamPosition {
  byte_index : Int32
  node_index : Int32
}

///|
pub fn no_position() -> ParseStreamPosition {
  { byte_index: 0, node_index: 0, }
}

///|
pub struct ParseStream {
  source_bytes : SourceBytes
  priv start_byte : Int32
  lexer : Lexer
  lookahead : Array[RawToken]
  mut lookahead_index : Int32
  output : Array[RawGreenNode]
  mut next_byte : Int32
  diagnostics : Array[Diagnostic]
  mut peek_count : Int32
  mut last_peek_had_whitespace : Bool
  mut parser_steps : Int32
  version : (Int32, Int32)
}

///|
pub fn ParseStream::new(
  text : String,
  version~ : (Int32, Int32) = (1, 15),
) -> ParseStream {
  ParseStream::from_bytes(SourceBytes::new(text), version~)
}

///|
pub fn ParseStream::from_bytes(
  source_bytes : SourceBytes,
  version~ : (Int32, Int32) = (1, 15),
) -> ParseStream {
  let lexer = Lexer::new(source_bytes)
  let sentinel = RawGreenNode::terminal(k_tombstone, 0, 0, k_tombstone)
  {
    source_bytes,
    start_byte: 0,
    lexer,
    lookahead: [],
    lookahead_index: 0,
    output: [sentinel],
    next_byte: 0,
    diagnostics: [],
    peek_count: 0,
    last_peek_had_whitespace: false,
    parser_steps: 0,
    version,
  }
}

///|
/// Create a stream starting at a Julia-style 1-based byte `index`.  Bytes
/// before the index are represented by the initial TOMBSTONE sentinel span,
/// matching JuliaSyntax.ParseStream(text, index).
pub fn ParseStream::with_start_index(
  text : String,
  index : Int32,
  version~ : (Int32, Int32) = (1, 15),
) -> ParseStream {
  let source = SourceBytes::new(text)
  let mut start = index - 1
  if start < 0 {
    start = 0
  }
  if start > source.length() {
    start = source.length()
  }
  let sentinel = RawGreenNode::terminal(k_tombstone, start, 0, k_tombstone)
  let lexer = Lexer::new_at(source, start)
  {
    source_bytes: source,
    start_byte: start,
    lexer,
    lookahead: [],
    lookahead_index: 0,
    output: [sentinel],
    next_byte: start,
    diagnostics: [],
    peek_count: 0,
    last_peek_had_whitespace: false,
    parser_steps: 0,
    version,
  }
}

///|
pub fn ParseStream::text_bytes(self : ParseStream) -> SourceBytes {
  self.source_bytes
}

///|
pub fn ParseStream::diagnostics(self : ParseStream) -> Array[Diagnostic] {
  self.diagnostics
}

///|
pub fn ParseStream::output_nodes(self : ParseStream) -> Array[RawGreenNode] {
  self.output
}

///|
/// Original lexer kind of the most recent nontrivia output node.
pub fn ParseStream::last_orig_kind(self : ParseStream) -> Kind {
  let mut i = self.output.length() - 1
  while i > 0 {
    let node = self.output[i]
    if node.is_terminal() && !is_trivia_flags(node.flags()) {
      return node.orig_kind
    }
    i -= 1
  }
  k_none
}

///|
pub fn ParseStream::next_byte(self : ParseStream) -> Int32 {
  self.next_byte
}

///|
/// Julia `unsafe_textbuf(stream)`: the source byte buffer backing the stream.
pub fn ParseStream::unsafe_textbuf(self : ParseStream) -> SourceBytes {
  self.source_bytes
}

///|
/// Julia `lookahead_token_first_byte(stream, i)`: 1-based first byte of the
/// i-th buffered lookahead token. `i=1` refers to the next byte after output.
pub fn ParseStream::lookahead_token_first_byte(
  self : ParseStream,
  i : Int32,
) -> Int32 {
  if i == 1 {
    self.next_byte
  } else {
    self.lookahead[i - 2].end + 1
  }
}

///|
/// Julia `lookahead_token_last_byte(stream, i)`: 1-based inclusive last byte.
pub fn ParseStream::lookahead_token_last_byte(
  self : ParseStream,
  i : Int32,
) -> Int32 {
  self.lookahead[i - 1].end
}

///|
/// Julia `acquire_positions(stream)`: positions are scratch arrays reused by
/// string parsing. MoonBit allocates a fresh array per acquisition.
pub fn acquire_positions(_stream : ParseStream) -> Array[ParseStreamPosition] {
  []
}

///|
/// Julia `release_positions(stream, positions)`: return scratch storage to
/// the pool; MoonBit's GC reclaims it.
pub fn release_positions(
  _stream : ParseStream,
  _positions : Array[ParseStreamPosition],
) -> Unit {
  ()
}

///|
/// Julia `last_non_whitespace_byte(stream)`: zero-based byte offset just after
/// the last nontrivia terminal (i.e. the last byte itself), or the initial
/// sentinel byte when only trivia was emitted.
pub fn ParseStream::last_non_whitespace_byte(self : ParseStream) -> Int32 {
  let mut byte_pos = self.next_byte
  let mut i = self.output.length() - 1
  while i >= 0 {
    let node = self.output[i]
    if node.is_terminal() {
      let k = node.kind()
      if k == k_comment ||
        k == k_whitespace ||
        k == k_newline_ws ||
        k == k_error_eof_multi_comment ||
        (k == k_error && node.byte_span == 0) {
        byte_pos -= node.byte_span
      } else {
        return byte_pos - 1
      }
    }
    i -= 1
  }
  self.first_byte()
}

///|
pub fn ParseStream::first_byte(self : ParseStream) -> Int32 {
  self.start_byte
}

///|
pub fn ParseStream::last_byte(self : ParseStream) -> Int32 {
  self.next_byte - 1
}

///|
/// Next Julia-style 1-based byte index after the parsed prefix.
pub fn ParseStream::next_index(self : ParseStream) -> Int32 {
  self.next_byte + 1
}

///|
/// Whether the next nontrivia token is the end marker.
pub fn ParseStream::at_end(self : ParseStream) -> Bool {
  self.peek(skip_newlines=true) == k_end_marker
}

///|
fn ParseStream::buffer_lookahead_tokens(self : ParseStream) -> Unit {
  let mut token_count = 0
  let mut had_whitespace = false
  let mut done = false
  while !done {
    let token = self.lexer.next_token()
    done = token.kind == k_end_marker
    let was_whitespace = is_whitespace_kind(token.kind)
    had_whitespace = had_whitespace || was_whitespace
    token.preceding_whitespace = had_whitespace
    self.lookahead.push(token)
    token_count += 1
    if !was_whitespace {
      had_whitespace = false
      if token_count > 100 && !done {
        done = true
      }
    }
  }
}

///|
fn ParseStream::lookahead_index(
  self : ParseStream,
  n : Int32,
  skip_newlines : Bool,
) -> Int32 {
  let mut target = if n < 1 { 1 } else { n }
  let mut i = self.lookahead_index
  let mut saw_trivia = i > 0 && is_whitespace_kind(self.lookahead[i - 1].kind)
  let mut done = false
  while !done {
    if i >= self.lookahead.length() {
      self.buffer_lookahead_tokens()
    } else {
      let k = self.lookahead[i].kind
      let trivia = k == k_whitespace ||
        k == k_comment ||
        (k == k_newline_ws && skip_newlines)
      if !trivia {
        if target == 1 {
          self.last_peek_had_whitespace = saw_trivia || is_whitespace_kind(k)
          done = true
        } else {
          target -= 1
          i += 1
          saw_trivia = false
        }
      } else {
        saw_trivia = true
        i += 1
      }
    }
  }
  i
}

///|
pub fn ParseStream::peek_token(
  self : ParseStream,
  n~ : Int32 = 1,
  skip_newlines~ : Bool = false,
) -> RawToken {
  self.peek_count += 1
  self.parser_steps += 1
  if self.peek_count > 100_000 || self.parser_steps > 2_000_000 {
    abort("The parser seems stuck at byte \{self.next_byte}")
  }
  let i = self.lookahead_index(n, skip_newlines)
  self.lookahead[i]
}

///|
pub fn ParseStream::peek(
  self : ParseStream,
  n~ : Int32 = 1,
  skip_newlines~ : Bool = false,
) -> Kind {
  self.peek_token(n~, skip_newlines~).kind
}

///|
pub fn ParseStream::peek_full_token(
  self : ParseStream,
  n~ : Int32 = 1,
  skip_newlines~ : Bool = false,
) -> RawToken {
  self.peek_token(n~, skip_newlines~)
}

///|
pub fn ParseStream::preceding_whitespace(
  self : ParseStream,
  token : RawToken,
) -> Bool {
  ignore(self)
  token.preceding_whitespace
}

///|
/// First byte of the nontrivia token returned by peek_token. Lexer token
/// offsets start at the token itself, while the parser's `next_byte` includes
/// all trivia already copied to the output.
pub fn ParseStream::token_first_byte(
  _self : ParseStream,
  token : RawToken,
) -> Int32 {
  token.start
}

///|
pub fn ParseStream::position(self : ParseStream) -> ParseStreamPosition {
  // Julia uses 1-based `length(output)` (including its initial sentinel).
  // Our output array also starts with a sentinel, so `length` is exactly the
  // same numeric `node_index`; node at that position is output[node_index-1]
  // and the next emitted nonterminal will be pushed at output[node_index].
  { byte_index: self.next_byte, node_index: self.output.length(), }
}

///|
fn ParseStream::bump_until_n(
  self : ParseStream,
  n : Int32,
  new_flags : Int32,
  remap_kind : Kind,
) -> Unit {
  if n < self.lookahead_index {
    return
  }
  let mut i = self.lookahead_index
  let mut done = false
  while i <= n && !done {
    let tok = self.lookahead[i]
    let k = tok.kind
    if k == k_end_marker {
      done = true
    } else {
      let is_ws = is_whitespace_kind(k)
      let trivia_flags = if is_ws { TRIVIA_FLAG } else { 0 }
      let precedence_flags = if k == k_operator ||
        tok.precedence == PREC_COMPOUND_ASSIGN {
        tok.precedence << 8
      } else {
        0
      }
      let flags = new_flags | precedence_flags | trivia_flags
      let outkind = if is_ws || remap_kind == k_none { k } else { remap_kind }
      let byte_span = tok.end - self.next_byte
      self.output.push(RawGreenNode::terminal(outkind, flags, byte_span, k))
      self.next_byte += byte_span
    }
    i += 1
  }
  self.lookahead_index = n + 1
  self.peek_count = 0
}

///|
pub fn ParseStream::bump(
  self : ParseStream,
  flags~ : Int32 = EMPTY_FLAGS,
  skip_newlines~ : Bool = false,
  remap_kind~ : Kind = k_none,
  error~ : String? = None,
) -> ParseStreamPosition {
  let emark = self.position()
  let n = self.lookahead_index(1, skip_newlines)
  self.bump_until_n(n, flags, remap_kind)
  match error {
    Some(message) =>
      self.emit(emark, k_error, flags~, error=Some(message)) |> ignore
    None => ()
  }
  self.position()
}

///|
pub fn ParseStream::bump_trivia(
  self : ParseStream,
  flags~ : Int32 = EMPTY_FLAGS,
  skip_newlines~ : Bool = true,
  error~ : String? = None,
) -> ParseStreamPosition {
  let emark = self.position()
  let n = self.lookahead_index(1, skip_newlines) - 1
  self.bump_until_n(n, EMPTY_FLAGS, k_none)
  match error {
    Some(message) =>
      self.emit(emark, k_error, flags~, error=Some(message)) |> ignore
    None => ()
  }
  self.position()
}

///|
pub fn ParseStream::bump_invisible(
  self : ParseStream,
  kind : Kind,
  flags~ : Int32 = EMPTY_FLAGS,
  error~ : String? = None,
) -> ParseStreamPosition {
  let byte = self.next_byte
  self.output.push(RawGreenNode::terminal(kind, flags, 0, kind))
  match error {
    Some(message) =>
      self.emit_diagnostic_range(byte, byte - 1, error=Some(message))
    None => ()
  }
  self.peek_count = 0
  self.position()
}

///|
pub fn ParseStream::bump_glue(
  self : ParseStream,
  kind : Kind,
  flags~ : Int32 = EMPTY_FLAGS,
) -> ParseStreamPosition {
  let i = self.lookahead_index
  let first = self.lookahead[i]
  let second = self.lookahead[i + 1]
  let start_byte = self.next_byte
  let end_byte = second.end
  let span = end_byte - start_byte
  let orig = if first.kind == k_sym_u2d { first.kind } else { second.kind }
  self.output.push(RawGreenNode::terminal(kind, flags, span, orig))
  self.next_byte += span
  self.lookahead_index = i + 2
  self.peek_count = 0
  self.position()
}

///|
/// Julia: steal_token_bytes!(stream, pos, numbytes).
/// Move `numbytes` from output[pos+1] into output[pos].
pub fn ParseStream::steal_token_bytes(
  self : ParseStream,
  pos : ParseStreamPosition,
  numbytes : Int32,
) -> Bool {
  let i = pos.node_index // 1-based index of t1 == zero-based index of t2
  let t1 = self.output[i - 1]
  let t2 = self.output[i]
  self.output[i - 1] = RawGreenNode::terminal(
    t1.head.kind,
    t1.head.flags,
    t1.byte_span + numbytes,
    t1.orig_kind,
  )
  let t2_is_empty = t2.byte_span == numbytes
  if t2_is_empty {
    self.output[i] = RawGreenNode::terminal(
      k_tombstone,
      EMPTY_FLAGS,
      0,
      t2.orig_kind,
    )
  } else {
    self.output[i] = RawGreenNode::terminal(
      t2.head.kind,
      t2.head.flags,
      t2.byte_span - numbytes,
      t2.orig_kind,
    )
  }
  t2_is_empty
}

///|
/// Julia `remove_flags(n, fs...)`: clear every bit set in the supplied masks.
pub fn remove_flags(flags : Int32, mask : Int32) -> Int32 {
  flags & (0x7FFFFFFF ^ mask)
}

///|
/// Julia `_reset_node_head(node, k, f)`: replace kind/flags while preserving
/// the NON_TERMINAL bit of the original node.
pub fn reset_node_head(
  node : RawGreenNode,
  kind : Kind?,
  flags : Int32?,
) -> SyntaxHead {
  let f = match flags {
    Some(f) =>
      (f & (0x7FFFFFFF ^ NON_TERMINAL_FLAG)) |
      (node.head.flags & NON_TERMINAL_FLAG)
    None => node.head.flags
  }
  let k = match kind {
    Some(k) => k
    None => node.head.kind
  }
  SyntaxHead::new(k, flags=f)
}

///|
pub fn ParseStream::reset_node(
  self : ParseStream,
  pos : ParseStreamPosition,
  kind~ : Kind? = None,
  flags~ : Int32? = None,
) -> Unit {
  let i = pos.node_index - 1
  let old = self.output[i]
  let head = reset_node_head(old, kind, flags)
  self.output[i] = { ..old, head, }
}

///|
pub fn ParseStream::emit(
  self : ParseStream,
  mark : ParseStreamPosition,
  kind : Kind,
  flags~ : Int32 = EMPTY_FLAGS,
  error~ : String? = None,
  warning~ : String? = None,
) -> ParseStreamPosition {
  let byte_span = self.next_byte - mark.byte_index
  let node_span = self.output.length() - mark.node_index
  let node = RawGreenNode::nonterminal(kind, flags, byte_span, node_span)
  if error is Some(message) {
    self.emit_diagnostic_range(
      mark.byte_index,
      self.next_byte - 1,
      error=Some(message),
    )
  }
  if warning is Some(message) {
    self.emit_diagnostic_range(
      mark.byte_index,
      self.next_byte - 1,
      warning=Some(message),
    )
  }
  self.output.push(node)
  self.position()
}

///|
pub fn ParseStream::emit_diagnostic_range(
  self : ParseStream,
  first : Int32,
  last : Int32,
  error~ : String? = None,
  warning~ : String? = None,
) -> Unit {
  match error {
    Some(message) =>
      self.diagnostics.push(Diagnostic::error(first, last, message))
    None =>
      match warning {
        Some(message) =>
          self.diagnostics.push(Diagnostic::warning(first, last, message))
        None => ()
      }
  }
}

///|
pub fn ParseStream::emit_diagnostic_at_token(
  self : ParseStream,
  whitespace~ : Bool = false,
  error~ : String? = None,
  warning~ : String? = None,
) -> Unit {
  if whitespace {
    // The diagnostic covers the unconsumed trivia between the current parse
    // position and the next non-trivia token.
    let i = self.lookahead_index(1, true)
    let nt = self.lookahead.get(i)
    let fbyte = self.next_byte
    let lbyte = match nt {
      Some(t) if t.start > fbyte => t.start - 1
      _ => fbyte
    }
    self.emit_diagnostic_range(fbyte, lbyte, error~, warning~)
    return
  }
  let i = self.lookahead_index(1, true)
  let first = self.lookahead.get(i)
  let fbyte = match first {
    Some(t) => t.start
    None => self.next_byte
  }
  let lbyte = match first {
    Some(t) => t.end - 1
    None => self.next_byte - 1
  }
  self.emit_diagnostic_range(fbyte, lbyte, error~, warning~)
}

///|
pub fn ParseStream::peek_behind_pos(
  self : ParseStream,
  skip_trivia~ : Bool = true,
  skip_parens~ : Bool = true,
) -> ParseStreamPosition {
  let mut node_idx = self.output.length()
  let mut byte_idx = self.next_byte
  if skip_parens {
    let mut done = false
    while node_idx > 0 && !done {
      let node = self.output[node_idx - 1]
      if node.is_nonterminal() && node.kind() == k_parens {
        node_idx -= 1
      } else {
        done = true
      }
    }
  }
  let mut done = false
  while node_idx > 0 && !done {
    let node = self.output[node_idx - 1]
    if node.kind() == k_tombstone ||
      (skip_trivia && is_trivia_flags(node.flags())) {
      byte_idx -= node.byte_span
      if node.is_nonterminal() {
        node_idx -= 1 + node.node_span()
      } else {
        node_idx -= 1
      }
    } else {
      done = true
    }
  }
  { byte_index: byte_idx, node_index: node_idx, }
}

///|
pub fn ParseStream::peek_behind(
  self : ParseStream,
  pos~ : ParseStreamPosition? = None,
  skip_trivia~ : Bool = true,
  skip_parens~ : Bool = true,
) -> SyntaxHead {
  let p = match pos {
    Some(p) => p
    None => self.peek_behind_pos(skip_trivia~, skip_parens~)
  }
  if p.node_index > 0 && p.node_index <= self.output.length() {
    self.output[p.node_index - 1].head
  } else {
    SyntaxHead::new(k_none)
  }
}

///|
pub fn ParseStream::empty_bang(self : ParseStream) -> Unit {
  self.output.truncate(1)
  self.next_byte = 0
  self.lookahead.clear()
  self.lookahead_index = 0
  self.diagnostics.clear()
}
