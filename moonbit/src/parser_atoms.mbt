///|
pub fn parse_atom(
  ps : ParseState,
  check_identifiers~ : Bool = true,
  has_unary_prefix~ : Bool = false,
) -> Unit {
  ps.bump_trivia() |> ignore
  let mark = ps.position()
  let (leading_dot, leading_isassign, leading_tok) = peek_dotted_op_token(ps)
  let leading_kind = leading_tok.kind
  if leading_dot && is_operator_kind(leading_kind) {
    parse_operator_atom(
      ps, mark, leading_dot, leading_isassign, leading_tok, check_identifiers,
    )
  } else if leading_dot {
    ps.bump(remap_kind=k_identifier) |> ignore
    if check_identifiers {
      ps.emit(mark, k_error, error=Some("invalid identifier")) |> ignore
    }
  } else if leading_kind == k_sym_u2e &&
    ps.peek(n=2) == k_sym_u2e &&
    ps.peek(n=3) == k_sym_u2e {
    ps.bump(flags=TRIVIA_FLAG) |> ignore
    ps.bump(flags=TRIVIA_FLAG) |> ignore
    ps.bump(flags=TRIVIA_FLAG) |> ignore
    ps.emit(mark, k_dots_identifier, flags=set_numeric_flags(3)) |> ignore
    if check_identifiers {
      ps.emit(mark, k_error, error=Some("invalid identifier")) |> ignore
    }
  } else if is_error_kind(leading_kind) {
    ps.bump() |> ignore
  } else if leading_kind == k_sym_u27 {
    parse_char_atom(ps, mark)
  } else if leading_kind == k_char {
    ps.bump(remap_kind=k_identifier) |> ignore
  } else if leading_kind == k_sym_u3a {
    parse_quote_atom(ps, mark)
  } else if check_identifiers &&
    leading_kind == k_sym_u3d &&
    ps.peek_token().kind == k_sym_u3d &&
    !leading_dot {
    ps.bump(error=Some("unexpected `=`")) |> ignore
  } else if leading_kind == k_identifier {
    ps.bump() |> ignore
  } else if is_word_operator_kind(leading_kind) {
    ps.bump(remap_kind=k_identifier) |> ignore
  } else if is_operator_kind(leading_kind) {
    parse_operator_atom(
      ps, mark, leading_dot, leading_isassign, leading_tok, check_identifiers,
    )
  } else if is_keyword_kind(leading_kind) {
    if leading_kind == k_var {
      let t2 = ps.peek_token(n=2)
      if t2.kind == k_sym_u22 && !ps.stream.preceding_whitespace(t2) {
        parse_var_string(ps, mark)
      } else if check_identifiers && is_closing_token(ps, leading_kind) {
        ps.bump(error=Some("invalid identifier")) |> ignore
      } else {
        ps.bump(remap_kind=k_identifier) |> ignore
      }
    } else if check_identifiers && is_closing_token(ps, leading_kind) {
      ps.bump(error=Some("invalid identifier")) |> ignore
    } else {
      ps.bump(remap_kind=k_identifier) |> ignore
    }
  } else if leading_kind == k_sym_u28 {
    parse_paren(ps, check_identifiers~, has_unary_prefix~)
  } else if leading_kind == k_sym_u5b {
    ps.bump(flags=TRIVIA_FLAG) |> ignore
    let cat = parse_cat(ps, k_sym_u5d, end_is_symbol=ps.end_symbol)
    ps.emit(mark, cat.kind, flags=cat.flags | set_numeric_flags(cat.dim))
    |> ignore
    check_ncat_compat(ps, mark, cat.kind)
  } else if leading_kind == k_sym_u7b {
    ps.bump(flags=TRIVIA_FLAG) |> ignore
    let cat = parse_cat(ps, k_sym_u7d, end_is_symbol=ps.end_symbol)
    emit_braces(ps, mark, cat.kind, cat.flags, cat.dim)
  } else if leading_kind == k_sym_u40 {
    ps.bump(flags=TRIVIA_FLAG) |> ignore
    parse_macro_name(ps)
    parse_call_chain(ps, mark, is_macrocall=true)
  } else if is_string_delim_kind(leading_kind) {
    parse_string(ps, false)
  } else if leading_kind == k_sym_u60 || leading_kind == k_sym_u60_u60_u60 {
    parse_string(ps, true)
  } else if is_literal_kind(leading_kind) {
    ps.bump() |> ignore
  } else if is_closing_token(ps, leading_kind) {
    let msg = if leading_kind == k_end_marker {
      "premature end of input"
    } else {
      "unexpected `\{leading_kind.name()}`"
    }
    ps.emit_diagnostic(error=Some(msg))
    ps.bump_invisible(k_error) |> ignore
  } else {
    ps.bump(error=Some("invalid syntax atom")) |> ignore
  }
}

///|
fn parse_operator_atom(
  ps : ParseState,
  mark : ParseStreamPosition,
  leading_dot : Bool,
  leading_isassign : Bool,
  leading_tok : RawToken,
  check_identifiers : Bool,
) -> Unit {
  let leading_kind = leading_tok.kind
  let compound = !is_prec_assignment_kind(leading_kind) && leading_isassign
  let remap = if leading_kind == k_sym_u26_u26 ||
    leading_kind == k_sym_u7c_u7c ||
    leading_kind == k_sym_u2e ||
    leading_kind == k_sym_u2d_u3e ||
    is_prec_assignment_kind(leading_kind) {
    leading_kind
  } else {
    k_identifier
  }
  bump_dotted(
    ps,
    leading_dot,
    leading_tok,
    emit_dot_node=!compound,
    remap_kind=remap,
  )
  |> ignore
  if compound {
    ps.bump(flags=TRIVIA_FLAG) |> ignore
    ps.emit(mark, if leading_dot { k_sym_u2e_o_p_u3d } else { k_sym_o_p_u3d })
    |> ignore
    if check_identifiers {
      ps.emit(mark, k_error, error=Some("invalid identifier")) |> ignore
    }
  } else if check_identifiers &&
    !(is_valid_identifier(leading_kind) ||
    (leading_dot && leading_kind == k_sym_u2e)) {
    ps.emit(mark, k_error, error=Some("invalid identifier")) |> ignore
  }
}

///|
fn parse_char_atom(ps : ParseState, mark : ParseStreamPosition) -> Unit {
  ps.bump(flags=TRIVIA_FLAG) |> ignore
  let k = ps.peek()
  if k == k_sym_u27 {
    ps.bump_invisible(k_error, error=Some("empty character literal")) |> ignore
    ps.bump(flags=TRIVIA_FLAG) |> ignore
  } else if k == k_end_marker {
    ps.bump_invisible(k_error, error=Some("unterminated character literal"))
    |> ignore
  } else {
    if k == k_char || is_error_kind(k) {
      ps.bump() |> ignore
    } else {
      ps.bump(remap_kind=k_char) |> ignore
    }
    if ps.peek() == k_sym_u27 {
      ps.bump(flags=TRIVIA_FLAG) |> ignore
    } else {
      ps.bump_invisible(
        k_error,
        flags=TRIVIA_FLAG,
        error=Some("unterminated character literal"),
      )
      |> ignore
    }
  }
  ps.emit(mark, k_char_2) |> ignore
}

///|
fn parse_quote_atom(ps : ParseState, mark : ParseStreamPosition) -> Unit {
  let t = ps.peek_token(n=2)
  let k = t.kind
  if is_closing_token(ps, k) &&
    (!is_keyword_kind(k) || ps.stream.preceding_whitespace(t)) {
    ps.bump() |> ignore
    return
  }
  ps.bump(flags=TRIVIA_FLAG) |> ignore
  // Whitespace is forbidden between `:` and the quoted atom.
  if ps.stream.preceding_whitespace(t) {
    ignore(
      ps.bump_trivia(
        flags=TRIVIA_FLAG,
        error=Some("whitespace not allowed after `:` used for quoting"),
      ),
    )
  }
  let quoted_ps = ps.with_options(end_symbol=Some(false))
  parse_atom(quoted_ps, check_identifiers=false)
  ps.emit(mark, k_quote, flags=COLON_QUOTE) |> ignore
}

///|
fn parse_var_string(ps : ParseState, mark : ParseStreamPosition) -> Unit {
  ps.bump(flags=TRIVIA_FLAG) |> ignore
  ps.bump(flags=TRIVIA_FLAG) |> ignore
  if ps.peek() == k_string {
    ps.bump(flags=RAW_STRING_FLAG, remap_kind=k_identifier) |> ignore
  } else {
    ps.bump_invisible(k_identifier, flags=RAW_STRING_FLAG) |> ignore
  }
  if ps.peek() == k_sym_u22 {
    ps.bump(flags=TRIVIA_FLAG) |> ignore
  } else {
    ps.bump_invisible(
      k_error,
      flags=TRIVIA_FLAG,
      error=Some("unterminated `var\"\"` identifier"),
    )
    |> ignore
  }
  let t = ps.peek_token()
  let k = t.kind
  if ps.stream.preceding_whitespace(t) ||
    is_operator_kind(k) ||
    k == k_sym_u28 ||
    k == k_sym_u29 ||
    k == k_sym_u5b ||
    k == k_sym_u5d ||
    k == k_sym_u7b ||
    k == k_sym_u7d ||
    k == k_sym_u2c ||
    k == k_sym_u3b ||
    k == k_sym_u40 ||
    k == k_end_marker {
    // Allowed following token.
  } else if is_string_macro_suffix_kind(k) {
    ps.bump(
      flags=TRIVIA_FLAG,
      error=Some("suffix not allowed after `var\"...\"` syntax"),
    )
    |> ignore
  } else if k == k_sym_u60 ||
    k == k_sym_u22 ||
    k == k_sym_u22_u22_u22 ||
    k == k_sym_u60_u60_u60 {
    ps.bump_invisible(
      k_error,
      flags=TRIVIA_FLAG,
      error=Some("`var\"...\"` syntax not supported as string macro name"),
    )
    |> ignore
  }
  ps.emit(mark, k_var) |> ignore
}

///|
fn is_string_macro_suffix_kind(k : Kind) -> Bool {
  is_identifier_kind(k) ||
  is_keyword_kind(k) ||
  is_literal_kind(k) ||
  k == k_integer ||
  k == k_float ||
  k == k_float32
}

///|
pub fn parse_string(ps : ParseState, raw : Bool) -> Unit {
  let mark = ps.position()
  let delim_k = ps.peek()
  let triple = delim_k == k_sym_u22_u22_u22 || delim_k == k_sym_u60_u60_u60
  let chunk_kind = if delim_k == k_sym_u22 || delim_k == k_sym_u22_u22_u22 {
    k_string
  } else {
    k_cmd_string
  }
  let chunk_flags = if raw { RAW_STRING_FLAG } else { 0 }
  let source = ps.stream.text_bytes()
  let mut indent_ref_start = -1
  let mut indent_ref_len = 0x7FFFFFFF
  let indent_chunks : Array[ParseStreamPosition] = []
  ps.bump(flags=TRIVIA_FLAG) |> ignore
  let mut first_chunk = true
  let mut n_chunks = 0
  let mut prev_chunk_newline = false
  let mut done = false
  while !done {
    let t = ps.stream.peek_full_token()
    let k = t.kind
    if k == k_sym_u24 && !raw {
      if prev_chunk_newline {
        indent_ref_start = t.start
        indent_ref_len = 0
      }
      ps.bump(flags=TRIVIA_FLAG) |> ignore
      let k2 = ps.peek()
      if k2 == k_sym_u28 {
        let m = ps.position()
        ps.bump(flags=TRIVIA_FLAG) |> ignore
        let opts = parse_brackets(ps, k_sym_u29)
        let behind = ps.stream.peek_behind()
        if !opts.simple_interp || behind.kind == k_generator {
          ps.emit(m, k_error, error=Some("invalid interpolation syntax"))
          |> ignore
        }
        ps.emit(m, k_parens) |> ignore
      } else if k2 == k_var {
        ps.bump(remap_kind=k_identifier) |> ignore
      } else if k2 == k_identifier ||
        is_keyword_kind(k2) ||
        is_word_operator_kind(k2) {
        parse_atom(ps)
      } else {
        ps.bump_invisible(
          k_error,
          error=Some(
            "identifier or parenthesized expression expected after $ in string",
          ),
        )
        |> ignore
      }
      first_chunk = false
      n_chunks += 1
      prev_chunk_newline = false
    } else if k == chunk_kind {
      let span = t.end - t.start
      let first_b = source.byte(t.start)
      let last_b = source.byte(t.end - 1)
      if triple && first_chunk && first_b == 13 && last_b == 10 && span == 2 {
        ps.bump(flags=TRIVIA_FLAG) |> ignore
        first_chunk = false
        prev_chunk_newline = true
      } else if triple &&
        first_chunk &&
        span == 1 &&
        (last_b == 10 || last_b == 13) {
        // First line of a triple string is a newline only: trivia.
        ps.bump(flags=TRIVIA_FLAG) |> ignore
        first_chunk = false
        prev_chunk_newline = true
      } else {
        if triple {
          if prev_chunk_newline && first_b != 10 && first_b != 13 {
            if indent_ref_start == -1 {
              // Find initial spaces/tabs; these establish the reference.
              let mut i = t.start
              while i < t.end && is_indentation_byte(source.byte(i)) {
                i += 1
              }
              indent_ref_start = t.start
              indent_ref_len = i - t.start
            } else {
              // Longest common prefix with the reference indentation.
              let mut j = 0
              while j < span && j < indent_ref_len {
                if source.byte(t.start + j) != source.byte(indent_ref_start + j) {
                  break
                }
                j += 1
              }
              if j < indent_ref_len {
                indent_ref_len = j
              }
            }
            indent_chunks.push(ps.bump_invisible(k_tombstone))
          }
          prev_chunk_newline = last_b == 10 || last_b == 13
        }
        ps.bump(flags=chunk_flags) |> ignore
        first_chunk = false
        n_chunks += 1
      }
    } else if k == k_whitespace &&
      !raw &&
      t.start < t.end &&
      source.byte(t.start) == 92 {
      // A backslash-newline continuation is lexed as whitespace; it is
      // already trivia and must not terminate the string chunk loop.
      ps.bump(flags=TRIVIA_FLAG) |> ignore
    } else if k == k_error_invalid_interpolation_terminator ||
      k == k_error_bidi_formatting ||
      k == k_error_invalid_utf8 {
      ps.bump() |> ignore
      n_chunks += 1
    } else {
      done = true
    }
  }
  let had_end = ps.peek() == delim_k
  if triple && prev_chunk_newline && had_end {
    // Newline at end of string: do not dedent the final line.
    indent_ref_len = 0
  }
  if triple && indent_ref_len > 0 {
    for pos in indent_chunks {
      ps.stream.reset_node(
        pos,
        kind=Some(k_whitespace),
        flags=Some(TRIVIA_FLAG),
      )
      let rhs_empty = ps.stream.steal_token_bytes(pos, indent_ref_len)
      if rhs_empty {
        n_chunks -= 1
      }
    }
  }
  if had_end {
    if n_chunks == 0 {
      ps.bump_invisible(chunk_kind, flags=chunk_flags) |> ignore
    }
    ps.bump(flags=TRIVIA_FLAG) |> ignore
  } else {
    ps.bump_invisible(
      k_error,
      flags=TRIVIA_FLAG,
      error=Some("unterminated string literal"),
    )
    |> ignore
  }
  let kind = if chunk_kind == k_string { k_string_2 } else { k_cmdstring }
  let flags = (if triple { TRIPLE_STRING_FLAG } else { 0 }) |
    (if raw { RAW_STRING_FLAG } else { 0 })
  ps.emit(mark, kind, flags~) |> ignore
}

///|
fn is_indentation_byte(b : Int32) -> Bool {
  b == 32 || b == 9
}
