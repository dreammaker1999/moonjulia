///|
/// Parser context corresponding to JuliaSyntax.ParseState.
pub struct ParseState {
  stream : ParseStream
  range_colon_enabled : Bool
  space_sensitive : Bool
  for_generator : Bool
  end_symbol : Bool
  whitespace_newline : Bool
  where_enabled : Bool
  paren_content_byte_index : Int32
}

///|
pub fn ParseState::new(stream : ParseStream) -> ParseState {
  {
    stream,
    range_colon_enabled: true,
    space_sensitive: false,
    for_generator: false,
    end_symbol: false,
    whitespace_newline: false,
    where_enabled: true,
    // -1 is the "not inside bare parens" sentinel; 0 is a valid byte index.
    paren_content_byte_index: -1,
  }
}

///|
pub fn ParseState::with_options(
  self : ParseState,
  range_colon_enabled~ : Bool? = None,
  space_sensitive~ : Bool? = None,
  for_generator~ : Bool? = None,
  end_symbol~ : Bool? = None,
  whitespace_newline~ : Bool? = None,
  where_enabled~ : Bool? = None,
  paren_content_byte_index~ : Int32? = None,
) -> ParseState {
  {
    stream: self.stream,
    range_colon_enabled: range_colon_enabled.unwrap_or(self.range_colon_enabled),
    space_sensitive: space_sensitive.unwrap_or(self.space_sensitive),
    for_generator: for_generator.unwrap_or(self.for_generator),
    end_symbol: end_symbol.unwrap_or(self.end_symbol),
    whitespace_newline: whitespace_newline.unwrap_or(self.whitespace_newline),
    where_enabled: where_enabled.unwrap_or(self.where_enabled),
    paren_content_byte_index: paren_content_byte_index.unwrap_or(
      self.paren_content_byte_index,
    ),
  }
}

///|
pub fn ParseState::normal_context(self : ParseState) -> ParseState {
  self.with_options(
    range_colon_enabled=Some(true),
    space_sensitive=Some(false),
    where_enabled=Some(true),
    for_generator=Some(false),
    end_symbol=Some(false),
    whitespace_newline=Some(false),
  )
}

///|
pub fn ParseState::with_space_sensitive(self : ParseState) -> ParseState {
  self.with_options(space_sensitive=Some(true), whitespace_newline=Some(false))
}

///|
pub fn ParseState::peek(
  self : ParseState,
  n~ : Int32 = 1,
  skip_newlines~ : Bool? = None,
) -> Kind {
  self.stream.peek(
    n~,
    skip_newlines=skip_newlines.unwrap_or(self.whitespace_newline),
  )
}

///|
pub fn ParseState::peek_token(
  self : ParseState,
  n~ : Int32 = 1,
  skip_newlines~ : Bool? = None,
) -> RawToken {
  self.stream.peek_token(
    n~,
    skip_newlines=skip_newlines.unwrap_or(self.whitespace_newline),
  )
}

///|
pub fn ParseState::bump(
  self : ParseState,
  flags~ : Int32 = EMPTY_FLAGS,
  skip_newlines~ : Bool? = None,
  remap_kind~ : Kind = k_none,
  error~ : String? = None,
) -> ParseStreamPosition {
  self.stream.bump(
    flags~,
    skip_newlines=skip_newlines.unwrap_or(self.whitespace_newline),
    remap_kind~,
    error~,
  )
}

///|
pub fn ParseState::bump_trivia(
  self : ParseState,
  flags~ : Int32 = EMPTY_FLAGS,
  skip_newlines~ : Bool = true,
  error~ : String? = None,
) -> ParseStreamPosition {
  self.stream.bump_trivia(flags~, skip_newlines~, error~)
}

///|
pub fn ParseState::bump_invisible(
  self : ParseState,
  kind : Kind,
  flags~ : Int32 = EMPTY_FLAGS,
  error~ : String? = None,
) -> ParseStreamPosition {
  self.stream.bump_invisible(kind, flags~, error~)
}

///|
pub fn ParseState::position(self : ParseState) -> ParseStreamPosition {
  self.stream.position()
}

///|
pub fn ParseState::emit(
  self : ParseState,
  mark : ParseStreamPosition,
  kind : Kind,
  flags~ : Int32 = EMPTY_FLAGS,
  error~ : String? = None,
  warning~ : String? = None,
) -> ParseStreamPosition {
  self.stream.emit(mark, kind, flags~, error~, warning~)
}

///|
pub fn ParseState::emit_diagnostic(
  self : ParseState,
  error~ : String? = None,
  warning~ : String? = None,
  whitespace~ : Bool = false,
) -> Unit {
  self.stream.emit_diagnostic_at_token(whitespace~, error~, warning~)
}

///|
/// Emit a diagnostic over the byte range from `mark` to the current position
/// (or to just before `end_mark` when supplied).
pub fn ParseState::emit_diagnostic_range(
  self : ParseState,
  mark : ParseStreamPosition,
  end_mark~ : ParseStreamPosition? = None,
  error~ : String? = None,
  warning~ : String? = None,
) -> Unit {
  let last = match end_mark {
    Some(end) => end.byte_index - 1
    None => self.stream.next_byte() - 1
  }
  self.stream.emit_diagnostic_range(mark.byte_index, last, error~, warning~)
}

///|
/// Julia `min_supported_version_err(ps, mark, message, min_ver)`: emit the
/// "not supported in Julia version" error node.
pub fn min_supported_version_err(
  ps : ParseState,
  mark : ParseStreamPosition,
  min_ver : (Int32, Int32),
  message : String,
) -> Unit {
  let version = ps.stream.version
  let msg = "\{message} not supported in Julia version \{version.0}.\{version.1} < \{min_ver.0}.\{min_ver.1}"
  ps.emit(mark, k_error, error=Some(msg)) |> ignore
}

///|
pub fn min_supported_version(
  ps : ParseState,
  mark : ParseStreamPosition,
  min_ver : (Int32, Int32),
  message : String,
) -> Unit {
  let version = ps.stream.version
  if version < min_ver {
    min_supported_version_err(ps, mark, min_ver, message)
  }
}

///|
pub fn ParseState::reset_node(
  self : ParseState,
  pos : ParseStreamPosition,
  kind~ : Kind? = None,
  flags~ : Int32? = None,
) -> Unit {
  self.stream.reset_node(pos, kind~, flags~)
}

///|
pub fn is_closing_token(ps : ParseState, k : Kind) -> Bool {
  k == k_sym_u29 ||
  k == k_else ||
  k == k_elseif ||
  k == k_catch ||
  k == k_finally ||
  k == k_sym_u2c ||
  k == k_sym_u29 ||
  k == k_sym_u5d ||
  k == k_sym_u7d ||
  k == k_sym_u3b ||
  k == k_end_marker ||
  (k == k_end && !ps.end_symbol)
}

///|
pub fn is_block_continuation_keyword(ps : ParseState, k : Kind) -> Bool {
  is_block_continuation_keyword_kind(k) && !(ps.end_symbol && k == k_end)
}

///|
pub fn is_closer_or_newline(ps : ParseState, k : Kind) -> Bool {
  is_closing_token(ps, k) || k == k_newline_ws
}

///|
pub fn is_nd_resword_closer(ps : ParseState, k : Kind) -> Bool {
  is_closer_or_newline(ps, k) || (k == k_sym_u3a && !ps.range_colon_enabled)
}

///|
pub fn is_initial_reserved_word(ps : ParseState, k0 : Kind) -> Bool {
  let k = k0
  if k == k_begin && ps.end_symbol {
    return false
  }
  if k == k_typegroup && ps.stream.version < (1, 14) {
    return false
  }
  k == k_begin ||
  k == k_while ||
  k == k_if ||
  k == k_for ||
  k == k_try ||
  k == k_return ||
  k == k_break ||
  k == k_continue ||
  k == k_function ||
  k == k_macro ||
  k == k_quote ||
  k == k_let ||
  k == k_local ||
  k == k_global ||
  k == k_const ||
  k == k_do ||
  k == k_struct ||
  k == k_typegroup ||
  k == k_module ||
  k == k_baremodule ||
  k == k_using ||
  k == k_import ||
  k == k_export
}

///|
pub fn is_reserved_word(k : Kind) -> Bool {
  is_keyword_kind(k) && !is_contextual_keyword_kind(k)
}

///|
pub fn peek_initial_reserved_words(ps : ParseState) -> Bool {
  let k = ps.peek()
  if is_initial_reserved_word(ps, k) {
    return true
  }
  if is_contextual_keyword_kind(k) {
    let k2 = ps.peek(n=2, skip_newlines=Some(false))
    return (k == k_mutable && k2 == k_struct) ||
      (k == k_primitive && k2 == k_type) ||
      (k == k_abstract && k2 == k_type)
  }
  if k == k_typegroup && ps.stream.version < (1, 14) {
    let k2 = ps.peek(n=2, skip_newlines=Some(false))
    return k2 == k_struct ||
      k2 == k_mutable ||
      k2 == k_abstract ||
      k2 == k_sym_u40 ||
      k2 == k_sym_u22 ||
      k2 == k_sym_u22_u22_u22
  }
  false
}

///|
pub fn is_block_form(k : Kind) -> Bool {
  k == k_block ||
  k == k_quote ||
  k == k_if ||
  k == k_for ||
  k == k_while ||
  k == k_let ||
  k == k_function ||
  k == k_macro ||
  k == k_abstract ||
  k == k_primitive ||
  k == k_struct ||
  k == k_typegroup ||
  k == k_try ||
  k == k_module
}

///|
pub fn is_syntactic_unary_op(k : Kind) -> Bool {
  k == k_sym_u24 || k == k_sym_u26 || k == k_sym_u3a_u3a
}

///|
pub fn is_type_operator(t : RawToken, isdot : Bool) -> Bool {
  (t.kind == k_sym_u3c_u3a || t.kind == k_sym_u3e_u3a) && !isdot
}

///|
pub fn is_unary_op(t : RawToken, isdot : Bool) -> Bool {
  let k = t.kind
  ((k == k_sym_u3c_u3a || k == k_sym_u3e_u3a) && !isdot) ||
  k == k_sym_u2b ||
  k == k_sym_u2b_u25 ||
  k == k_sym_u2d ||
  k == k_sym_u2d_u25 ||
  k == k_sym_u21 ||
  k == k_sym_u7e ||
  k == k_sym_uac ||
  k == k_sym_u221a ||
  k == k_sym_u221b ||
  k == k_sym_u221c ||
  k == k_sym_u22c6 ||
  k == k_sym_ub1 ||
  k == k_sym_u2213
}

///|
pub fn is_both_unary_and_binary(t : RawToken, isdot : Bool) -> Bool {
  let k = t.kind
  k == k_sym_u2b ||
  k == k_sym_u2b_u25 ||
  k == k_sym_u2d ||
  k == k_sym_u2d_u25 ||
  k == k_sym_u22c6 ||
  k == k_sym_ub1 ||
  k == k_sym_u2213 ||
  ((k == k_sym_u24 || k == k_sym_u26 || k == k_sym_u7e) && !isdot)
}

///|
pub fn is_string_macro_suffix(k : Kind) -> Bool {
  k == k_identifier ||
  is_keyword_kind(k) ||
  is_word_operator_kind(k) ||
  is_number_kind(k)
}

///|
pub fn is_valid_identifier(k : Kind) -> Bool {
  !is_syntactic_operator_kind(k) && k != k_sym_u3f && k != k_sym_u2e_u27
}

///|
/// Julia: is_syntactic_operator — `&& || . ... -> = := .= op= .op=`.
pub fn is_syntactic_operator_kind(k : Kind) -> Bool {
  k == k_sym_u26_u26 ||
  k == k_sym_u7c_u7c ||
  k == k_sym_u2e ||
  k == k_sym_u2e_u2e_u2e ||
  k == k_sym_u2d_u3e ||
  k == k_sym_u3d ||
  k == k_sym_u3a_u3d ||
  k == k_sym_u2e_u3d ||
  k == k_sym_o_p_u3d ||
  k == k_sym_u2e_o_p_u3d
}

///|
pub fn is_prec_pair(t : RawToken) -> Bool {
  t.kind == k_operator && numeric_flags(t.precedence << 8) == PREC_PAIRARROW
}

///|
pub fn is_prec_arrow(t : RawToken) -> Bool {
  (t.kind == k_operator && t.precedence == PREC_ARROW) ||
  t.kind == k_sym_u2d_u2d_u3e
}

///|
pub fn is_prec_lazy_or(t : RawToken) -> Bool {
  (t.kind == k_operator && t.precedence == PREC_LAZYOR) ||
  t.kind == k_sym_u7c_u7c
}

///|
pub fn is_prec_lazy_and(t : RawToken) -> Bool {
  (t.kind == k_operator && t.precedence == PREC_LAZYAND) ||
  t.kind == k_sym_u26_u26
}

///|
pub fn is_prec_comparison(t : RawToken) -> Bool {
  (t.kind == k_operator && t.precedence == PREC_COMPARISON) ||
  t.kind == k_sym_u3c_u3a ||
  t.kind == k_sym_u3e_u3a ||
  t.kind == k_in ||
  t.kind == k_isa ||
  t.kind == k_sym_u3c ||
  t.kind == k_sym_u3e ||
  t.kind == k_sym_u2208
}

///|
pub fn is_prec_pipe_lt(t : RawToken) -> Bool {
  t.kind == k_operator && t.precedence == PREC_PIPE_LT
}

///|
pub fn is_prec_pipe_gt(t : RawToken) -> Bool {
  t.kind == k_operator && t.precedence == PREC_PIPE_GT
}

///|
pub fn is_prec_colon(t : RawToken) -> Bool {
  (t.kind == k_operator && t.precedence == PREC_COLON) ||
  t.kind == k_sym_u2e_u2e
}

///|
pub fn is_prec_plus(t : RawToken) -> Bool {
  (t.kind == k_operator && t.precedence == PREC_PLUS) ||
  t.kind == k_sym_u2b ||
  t.kind == k_sym_u2b_u25 ||
  t.kind == k_sym_u2d ||
  t.kind == k_sym_u2d_u25 ||
  t.kind == k_sym_ub1 ||
  t.kind == k_sym_u2213 ||
  t.kind == k_sym_u24 ||
  t.kind == k_sym_u2b_u2b
}

///|
pub fn is_prec_times(t : RawToken) -> Bool {
  (t.kind == k_operator && t.precedence == PREC_TIMES) ||
  t.kind == k_sym_u2a ||
  t.kind == k_sym_u2a_u25 ||
  t.kind == k_sym_u22c6 ||
  t.kind == k_sym_u26
}

///|
pub fn is_prec_rational(t : RawToken) -> Bool {
  t.kind == k_operator && t.precedence == PREC_RATIONAL
}

///|
pub fn is_prec_bitshift(t : RawToken) -> Bool {
  t.kind == k_operator && t.precedence == PREC_BITSHIFT
}

///|
pub fn is_prec_power(t : RawToken) -> Bool {
  t.kind == k_operator && t.precedence == PREC_POWER
}

///|
pub fn is_prec_decl(t : RawToken) -> Bool {
  t.kind == k_sym_u3a_u3a
}

///|
pub fn is_prec_where(t : RawToken) -> Bool {
  t.kind == k_where
}

///|
pub fn is_prec_quote(t : RawToken) -> Bool {
  (t.kind == k_operator && t.precedence == PREC_QUOTE) || t.kind == k_sym_u27
}

///|
pub fn peek_dotted_op_token(ps : ParseState) -> (Bool, Bool, RawToken) {
  let mut t = ps.peek_token()
  let mut isdot = t.kind == k_sym_u2e
  if isdot {
    let t2 = ps.peek_token(n=2)
    if ps.stream.preceding_whitespace(t2) || !is_operator_kind(t2.kind) {
      isdot = false
    } else if t2.kind == k_sym_u2e && ps.peek(n=3) == k_sym_u2e {
      isdot = false
    } else {
      t = t2
    }
  }
  let isassign = t.precedence == PREC_COMPOUND_ASSIGN
  (isdot, isassign, t)
}

///|
pub fn bump_dotted(
  ps : ParseState,
  isdot : Bool,
  t : RawToken,
  flags~ : Int32 = EMPTY_FLAGS,
  emit_dot_node~ : Bool = false,
  remap_kind~ : Kind = k_none,
) -> ParseStreamPosition {
  let mut pos = ps.position()
  let mut dotmark = pos
  if isdot {
    dotmark = pos
    ps.bump(flags=TRIVIA_FLAG) |> ignore
    if t.kind == k_sym_u2e {
      ps.bump(flags=TRIVIA_FLAG) |> ignore
      pos = ps.emit(dotmark, k_dots_identifier, flags=set_numeric_flags(2))
      let nt = ps.peek_token()
      if is_operator_kind(nt.kind) &&
        !ps.stream.preceding_whitespace(nt) &&
        !(nt.kind == k_sym_u3a ||
        nt.kind == k_sym_u3a_u3a ||
        nt.kind == k_sym_u24 ||
        nt.kind == k_sym_u27) {
        ps.bump_invisible(
          k_error,
          flags=TRIVIA_FLAG,
          error=Some(
            "`..` here is interpreted as a binary operator. A space is required if followed by another operator.",
          ),
        )
        |> ignore
      }
      return pos
    }
  }
  min_supported_wrapping_arithmetic_op(ps, pos, t)
  pos = ps.bump(flags~, remap_kind~)
  if isdot && emit_dot_node {
    // Julia returns the position of the emitted `.` nonterminal so callers
    // can reset it later (e.g. dotted prefix calls turn it into TOMBSTONE).
    pos = ps.emit(dotmark, k_sym_u2e)
  }
  pos
}

///|
/// JuliaSyntax `min_supported_wrapping_arithmetic_op`: `+%`, `-%`, `*%`
/// require Julia 1.14. The version check happens for every operator bumped
/// through `bump_dotted`, including prefix, assignment and import paths.
pub fn min_supported_wrapping_arithmetic_op(
  ps : ParseState,
  mark : ParseStreamPosition,
  t : RawToken,
) -> Unit {
  if t.kind == k_sym_u2b_u25 ||
    t.kind == k_sym_u2d_u25 ||
    t.kind == k_sym_u2a_u25 {
    min_supported_version(
      ps,
      mark,
      (1, 14),
      "wrapping arithmetic operators `+%`, `-%`, and `*%`",
    )
  }
}

///|
pub fn dotted_kind(k : Kind, t_prec~ : Int32 = PREC_NONE) -> Kind {
  if k == k_sym_u7c_u7c {
    k_sym_u2e_u7c_u7c
  } else if k == k_sym_u26_u26 {
    k_sym_u2e_u26_u26
  } else if k == k_sym_u3d {
    k_sym_u2e_u3d
  } else if k == k_sym_o_p_u3d || k == k_operator {
    if t_prec == PREC_COMPOUND_ASSIGN ||
      t_prec == PREC_PLUS ||
      t_prec == PREC_TIMES ||
      t_prec == PREC_RATIONAL ||
      t_prec == PREC_BITSHIFT ||
      t_prec == PREC_POWER ||
      t_prec == PREC_COMPARISON ||
      t_prec == PREC_PIPE_LT ||
      t_prec == PREC_PIPE_GT ||
      t_prec == PREC_ARROW ||
      t_prec == PREC_PAIRARROW ||
      t_prec == PREC_COLON {
      k_sym_u2e_o_p_u3d
    } else {
      abort("Unexpected dotted operator: \{k.name()}")
    }
  } else {
    abort("Unexpected dotted operator: \{k.name()}")
  }
}

///|
pub fn bump_closing_token(
  ps : ParseState,
  closing_kind : Kind,
  alternative_closer_hint~ : String = "",
) -> Unit {
  if ps.peek() == closing_kind {
    ps.bump_trivia() |> ignore
    ps.bump(flags=TRIVIA_FLAG) |> ignore
    return
  }
  let message = "Expected `\{closing_kind.name()}`\{alternative_closer_hint}"
  let mark = ps.position()
  ps.stream.emit_diagnostic_range(
    mark.byte_index,
    mark.byte_index - 1,
    error=Some(message),
  )
  let mut done = false
  while !done {
    let k = ps.peek()
    if is_closing_token(ps, k) && k != k_sym_u2c && k != k_sym_u3b {
      done = true
    } else {
      ps.bump() |> ignore
    }
  }
  ps.emit(mark, k_error, flags=TRIVIA_FLAG) |> ignore
  if ps.peek() == closing_kind {
    ps.bump(flags=TRIVIA_FLAG) |> ignore
  }
}

///|
pub fn recover_tokens(
  ps : ParseState,
  is_closer : (ParseState, Kind) -> Bool,
  flags~ : Int32 = EMPTY_FLAGS,
  mark~ : ParseStreamPosition? = None,
  error~ : String = "unexpected tokens",
) -> Unit {
  let start = mark.unwrap_or(ps.position())
  let mut done = false
  while !done {
    let k = ps.peek()
    if k == k_end_marker {
      ps.bump_invisible(
        k_error,
        flags=TRIVIA_FLAG,
        error=Some("premature end of input"),
      )
      |> ignore
      done = true
    } else if is_closer(ps, k) {
      done = true
    } else {
      ps.bump() |> ignore
    }
  }
  ps.emit(start, k_error, flags~, error=Some(error)) |> ignore
}
