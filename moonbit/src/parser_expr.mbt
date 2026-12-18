///|
/// Function signatures in this file intentionally mirror parser.jl's
/// parse_* entry points. Higher-order callbacks are used for precedence
/// descent just like the Julia implementation.
pub type ParserFn = (ParseState) -> Unit

///|
pub fn parse_toplevel(ps : ParseState) -> Unit {
  let mark = ps.position()
  let mut done = false
  while !done {
    if ps.stream.peek(skip_newlines=true) == k_end_marker {
      ps.bump_trivia() |> ignore
      done = true
    } else {
      ps.bump_trivia() |> ignore
      parse_stmts(ps)
    }
  }
  ps.emit(mark, k_toplevel) |> ignore
}

///|
pub fn parse_block(
  ps : ParseState,
  down~ : ParserFn = parse_eq,
  mark~ : ParseStreamPosition? = None,
) -> ParseStreamPosition {
  let start = mark.unwrap_or(ps.position())
  ignore(parse_block_inner(ps, down~))
  ps.emit(start, k_block)
}

///|
pub fn parse_block_inner(ps : ParseState, down~ : ParserFn) -> Bool {
  parse_nary(ps, down, delimiters=[k_newline_ws, k_sym_u3b], closing=[
    k_end, k_else, k_elseif, k_catch, k_finally,
  ])
}

///|
pub fn parse_nary(
  ps : ParseState,
  down : ParserFn,
  delimiters~ : Array[Kind],
  closing~ : Array[Kind],
) -> Bool {
  ps.bump_trivia() |> ignore
  let mut k = ps.peek()
  if closing.contains(k) {
    return true
  }
  let mut n_delims = 0
  if delimiters.contains(k) {
    // leading delimiters are ignored
  } else {
    down(ps)
  }
  let mut done = false
  while !done {
    k = ps.peek()
    if !delimiters.contains(k) {
      done = true
    } else {
      ps.bump(flags=TRIVIA_FLAG) |> ignore
      n_delims += 1
      k = ps.peek()
      if k == k_end_marker || closing.contains(k) {
        done = true
      } else if delimiters.contains(k) {
        // ignore empty sections
      } else {
        down(ps)
        // A docstring consumes its attached expression; continue scanning
        // delimiters from the new position.
      }
    }
  }
  n_delims != 0
}

///|
pub fn parse_stmts(ps : ParseState) -> Unit {
  let mark = ps.position()
  let do_emit = parse_nary(ps, parse_public, delimiters=[k_sym_u3b], closing=[
    k_newline_ws,
  ])
  let junk_mark = ps.position()
  while ps.peek() != k_end_marker && ps.peek() != k_newline_ws {
    ps.bump() |> ignore
  }
  if junk_mark != ps.position() {
    ps.emit(
      junk_mark,
      k_error,
      flags=TRIVIA_FLAG,
      error=Some("extra tokens after end of expression"),
    )
    |> ignore
  }
  if do_emit {
    ps.emit(mark, k_toplevel, flags=TOPLEVEL_SEMICOLONS_FLAG) |> ignore
  }
  ignore(junk_mark)
}

///|
pub fn parse_public(ps : ParseState) -> Unit {
  if ps.stream.version >= (1, 11) && ps.peek() == k_public {
    let k2 = ps.peek(n=2)
    if k2 == k_sym_u28 || k2 == k_sym_u3d || k2 == k_sym_u5b {
      ps.emit_diagnostic(
        warning=Some("using public as an identifier is deprecated"),
      )
    } else {
      parse_resword(ps)
      return
    }
  }
  parse_docstring(ps)
}

///|
pub fn parse_docstring(ps : ParseState, down~ : ParserFn = parse_eq) -> Unit {
  let mark = ps.position()
  down(ps)
  if ps.stream.peek_behind().kind == k_string_2 ||
    ps.stream.peek_behind().kind == k_cmdstring {
    let mut is_doc = true
    let k = ps.peek()
    if is_closing_token(ps, k) {
      is_doc = false
    } else if k == k_newline_ws {
      let k2 = ps.peek(n=2)
      if is_closing_token(ps, k2) || k2 == k_newline_ws {
        is_doc = false
      } else {
        ps.bump(flags=TRIVIA_FLAG) |> ignore
      }
    }
    if is_doc {
      down(ps)
      ps.emit(mark, k_doc) |> ignore
    }
  }
}

///|
pub fn parse_eq(ps : ParseState) -> Unit {
  parse_assignment(ps, fn(q) { ignore(parse_comma(q)) })
}

///|
pub fn parse_eq_star(ps : ParseState) -> Unit {
  let k = ps.peek()
  let k2 = ps.peek(n=2)
  if (is_literal_kind(k) || k == k_identifier) &&
    (k2 == k_sym_u2c || k2 == k_sym_u29 || k2 == k_sym_u7d || k2 == k_sym_u5d) {
    ps.bump() |> ignore
  } else {
    parse_assignment(ps, parse_pair)
  }
}

///|
pub fn parse_assignment(ps : ParseState, down : ParserFn) -> Unit {
  let mark = ps.position()
  down(ps)
  parse_assignment_with_initial_ex(ps, mark, down)
}

///|
pub fn parse_assignment_with_initial_ex(
  ps : ParseState,
  mark : ParseStreamPosition,
  down : ParserFn,
) -> Unit {
  let (isdot, is_compound, t) = peek_dotted_op_token(ps)
  let k = t.kind
  if !is_prec_assignment_kind(k) && !is_compound {
    return
  }
  if k == k_sym_u7e {
    if ps.space_sensitive &&
      ps.stream.preceding_whitespace(t) &&
      !ps.stream.preceding_whitespace(ps.peek_token(n=2)) {
      // Unary ~ in space-sensitive context: [a ~b] is hcat a (~b).
      // Return without consuming `~`; the array separator logic still knows
      // there is whitespace before it, so `~b` starts the next hcat element.
      return
    }
    bump_dotted(ps, isdot, t, remap_kind=k_identifier) |> ignore
    ps.bump_trivia() |> ignore
    parse_assignment(ps, down)
    ps.emit(mark, if isdot { k_dotcall } else { k_call }, flags=INFIX_FLAG)
    |> ignore
  } else {
    let is_short_form = k == k_sym_u3d && !isdot && was_eventually_call(ps)
    let mut emit_kind = if isdot && k == k_sym_u3d { k_sym_u2e_u3d } else { k }
    let mut emit_flags = t.precedence << 8
    if is_compound {
      ps.bump_trivia() |> ignore
      bump_dotted(ps, isdot, t, remap_kind=k_identifier) |> ignore
      ps.bump(flags=TRIVIA_FLAG) |> ignore
      emit_kind = k_sym_o_p_u3d
    } else {
      bump_dotted(ps, isdot, t, flags=TRIVIA_FLAG) |> ignore
    }
    ps.bump_trivia() |> ignore
    parse_assignment(ps, down)
    if is_short_form {
      emit_kind = k_function
      emit_flags = SHORT_FORM_FUNCTION_FLAG
    } else if isdot {
      emit_kind = dotted_kind(k, t_prec=t.precedence)
    }
    ps.emit(mark, emit_kind, flags=emit_flags) |> ignore
  }
}

///|
pub fn parse_comma(ps : ParseState, do_emit~ : Bool = true) -> Int32 {
  let mark = ps.position()
  let mut n_commas = 0
  parse_pair(ps)
  let mut done = false
  while !done {
    if ps.peek() != k_sym_u2c {
      if do_emit && n_commas >= 1 {
        ps.emit(mark, k_tuple) |> ignore
      }
      done = true
    } else {
      ps.bump(flags=TRIVIA_FLAG) |> ignore
      n_commas += 1
      if ps.peek_token().kind == k_sym_u3d {
        // trailing comma before =
      } else {
        parse_pair(ps)
      }
    }
  }
  n_commas
}

///|
pub fn parse_pair(ps : ParseState) -> Unit {
  parse_r_to_l(ps, parse_cond, is_prec_pair, parse_pair)
}

///|
pub fn parse_cond(ps : ParseState) -> Unit {
  let mark = ps.position()
  parse_arrow(ps)
  let mut t = ps.peek_token()
  if t.kind != k_sym_u3f {
    return
  }
  if !ps.stream.preceding_whitespace(t) {
    ps.bump_invisible(
      k_error,
      flags=TRIVIA_FLAG,
      error=Some("space required before `?` operator"),
    )
    |> ignore
  }
  ps.bump(flags=TRIVIA_FLAG) |> ignore
  t = ps.peek_token()
  if !ps.stream.preceding_whitespace(t) {
    ps.bump_invisible(
      k_error,
      flags=TRIVIA_FLAG,
      error=Some("space required after `?` operator"),
    )
    |> ignore
  }
  parse_eq_star(ps.with_options(range_colon_enabled=Some(false)))
  t = ps.peek_token()
  if !ps.stream.preceding_whitespace(t) {
    ps.bump_invisible(
      k_error,
      flags=TRIVIA_FLAG,
      error=Some("space required before `:` in `?` expression"),
    )
    |> ignore
  }
  if t.kind == k_sym_u3a {
    ps.bump(flags=TRIVIA_FLAG) |> ignore
  } else {
    ps.bump_invisible(
      k_error,
      flags=TRIVIA_FLAG,
      error=Some("`:` expected in `?` expression"),
    )
    |> ignore
  }
  t = ps.peek_token(skip_newlines=Some(true))
  if !ps.stream.preceding_whitespace(t) {
    ps.bump_invisible(
      k_error,
      flags=TRIVIA_FLAG,
      error=Some("space required after `:` in `?` expression"),
    )
    |> ignore
  }
  if is_block_continuation_keyword(ps, t.kind) {
    ps.bump_invisible(
      k_error,
      flags=TRIVIA_FLAG,
      error=Some("unexpected `\{t.kind.name()}`"),
    )
    |> ignore
    ps.emit(mark, k_if) |> ignore
  } else {
    parse_eq_star(ps)
    ps.emit(mark, k_sym_u3f) |> ignore
  }
}

///|
pub fn parse_arrow(ps : ParseState) -> Unit {
  let mark = ps.position()
  parse_or(ps)
  let (isdot, _, t) = peek_dotted_op_token(ps)
  if is_prec_arrow(t) {
    if t.kind == k_sym_u2d_u2d_u3e && !isdot {
      ps.bump(flags=TRIVIA_FLAG) |> ignore
      parse_arrow(ps)
      ps.emit(mark, t.kind, flags=t.precedence << 8) |> ignore
    } else {
      bump_dotted(ps, isdot, t, remap_kind=k_identifier) |> ignore
      parse_arrow(ps)
      ps.emit(mark, if isdot { k_dotcall } else { k_call }, flags=INFIX_FLAG)
      |> ignore
    }
  }
}

///|
pub fn parse_lazy_cond(
  ps : ParseState,
  down : ParserFn,
  is_op : (RawToken) -> Bool,
  self_fn : ParserFn,
) -> Unit {
  let mark = ps.position()
  down(ps)
  let (isdot, _, t) = peek_dotted_op_token(ps)
  if is_op(t) {
    bump_dotted(ps, isdot, t, flags=TRIVIA_FLAG) |> ignore
    self_fn(ps)
    let k = if isdot {
      dotted_kind(t.kind, t_prec=t.precedence)
    } else {
      t.kind
    }
    if isdot && ps.stream.version < (1, 7) {
      ps.emit(mark, k, flags=t.precedence << 8) |> ignore
      ps.emit(
        mark,
        k_error,
        error=Some("dotted lazy operators require Julia 1.7"),
      )
      |> ignore
    } else {
      ps.emit(mark, k, flags=t.precedence << 8) |> ignore
    }
  }
}

///|
pub fn parse_or(ps : ParseState) -> Unit {
  parse_lazy_cond(ps, parse_and, is_prec_lazy_or, parse_or)
}

///|
pub fn parse_and(ps : ParseState) -> Unit {
  parse_lazy_cond(
    ps,
    fn(q) { parse_comparison(q) },
    is_prec_lazy_and,
    parse_and,
  )
}

///|
pub fn parse_comparison(
  ps : ParseState,
  subtype_comparison~ : Bool = false,
) -> Unit {
  let mark = ps.position()
  if subtype_comparison && is_reserved_word(ps.peek()) {
    let name = ps.peek().name()
    ps.bump() |> ignore
    ps.emit(mark, k_error, error=Some("Invalid type name `\{name}`")) |> ignore
  } else {
    parse_pipe_lt(ps)
  }
  let initial = peek_dotted_op_token(ps)
  let mut n_comparisons = 0
  let mut op_pos = no_position()
  let mut op_dotted = false
  let mut done = false
  while !done {
    let (isdot, _, t) = peek_dotted_op_token(ps)
    if !is_prec_comparison(t) {
      done = true
    } else {
      n_comparisons += 1
      op_dotted = isdot
      op_pos = bump_dotted(
        ps,
        isdot,
        t,
        emit_dot_node=true,
        remap_kind=k_identifier,
      )
      parse_pipe_lt(ps)
    }
  }
  if n_comparisons == 1 {
    if is_type_operator(initial.2, initial.0) {
      ps.reset_node(op_pos, flags=Some(TRIVIA_FLAG))
      ps.emit(mark, initial.2.kind) |> ignore
    } else {
      if op_dotted {
        ps.reset_node(op_pos, kind=Some(k_tombstone), flags=Some(TRIVIA_FLAG))
      }
      ps.emit(
        mark,
        if op_dotted {
          k_dotcall
        } else {
          k_call
        },
        flags=INFIX_FLAG,
      )
      |> ignore
    }
  } else if n_comparisons > 1 {
    ps.emit(mark, k_comparison) |> ignore
  }
}

///|
pub fn parse_pipe_lt(ps : ParseState) -> Unit {
  parse_r_to_l(ps, parse_pipe_gt, is_prec_pipe_lt, parse_pipe_lt)
}

///|
pub fn parse_pipe_gt(ps : ParseState) -> Unit {
  parse_l_to_r(ps, parse_range, is_prec_pipe_gt)
}

///|
pub fn parse_l_to_r(
  ps : ParseState,
  down : ParserFn,
  is_op : (RawToken) -> Bool,
) -> Unit {
  let mark = ps.position()
  down(ps)
  let mut done = false
  while !done {
    let (isdot, isassign, t) = peek_dotted_op_token(ps)
    if !is_op(t) || isassign {
      done = true
    } else {
      if isdot {
        ps.bump(flags=TRIVIA_FLAG) |> ignore
      }
      ps.bump(remap_kind=k_identifier) |> ignore
      down(ps)
      ps.emit(mark, if isdot { k_dotcall } else { k_call }, flags=INFIX_FLAG)
      |> ignore
    }
  }
}

///|
pub fn parse_r_to_l(
  ps : ParseState,
  down : ParserFn,
  is_op : (RawToken) -> Bool,
  self_fn : ParserFn,
) -> Unit {
  let mark = ps.position()
  down(ps)
  let (isdot, isassign, t) = peek_dotted_op_token(ps)
  if is_op(t) && !isassign {
    bump_dotted(ps, isdot, t, remap_kind=k_identifier) |> ignore
    self_fn(ps)
    ps.emit(mark, if isdot { k_dotcall } else { k_call }, flags=INFIX_FLAG)
    |> ignore
  }
}

///|
pub fn parse_expr(ps : ParseState) -> Unit {
  parse_with_chains(ps, parse_term, is_prec_plus, [
    k_sym_u2b, k_sym_u2b_u25, k_sym_u2b_u2b,
  ])
}

///|
pub fn parse_term(ps : ParseState) -> Unit {
  parse_with_chains(ps, parse_rational, is_prec_times, [
    k_sym_u2a, k_sym_u2a_u25,
  ])
}

///|
pub fn parse_with_chains(
  ps : ParseState,
  down : ParserFn,
  is_op : (RawToken) -> Bool,
  chain_ops : Array[Kind],
) -> Unit {
  let mark = ps.position()
  down(ps)
  let mut done = false
  while !done {
    let (isdot, isassign, t) = peek_dotted_op_token(ps)
    if !is_op(t) || isassign {
      done = true
    } else if ps.space_sensitive &&
      ps.stream.preceding_whitespace(t) &&
      is_both_unary_and_binary(t, isdot) &&
      !ps.stream.preceding_whitespace(ps.peek_token(n=2)) {
      done = true
    } else {
      let op_kind = t.kind
      bump_dotted(ps, isdot, t, remap_kind=k_identifier) |> ignore
      down(ps)
      if chain_ops.contains(op_kind) && !isdot {
        parse_chain(ps, down, op_kind)
      }
      ps.emit(mark, if isdot { k_dotcall } else { k_call }, flags=INFIX_FLAG)
      |> ignore
    }
  }
}

///|
pub fn parse_chain(ps : ParseState, down : ParserFn, op_kind : Kind) -> Unit {
  let mut done = false
  while !done {
    let (isdot, _, t) = peek_dotted_op_token(ps)
    if t.kind != op_kind || isdot {
      done = true
    } else if ps.space_sensitive &&
      ps.stream.preceding_whitespace(t) &&
      is_both_unary_and_binary(t, false) &&
      !ps.stream.preceding_whitespace(ps.peek_token(n=2)) {
      done = true
    } else {
      ps.bump(flags=TRIVIA_FLAG) |> ignore
      down(ps)
    }
  }
}

///|
pub fn parse_rational(ps : ParseState) -> Unit {
  parse_l_to_r(ps, parse_shift, is_prec_rational)
}

///|
pub fn parse_shift(ps : ParseState) -> Unit {
  parse_l_to_r(ps, parse_unary_subtype, is_prec_bitshift)
}

///|
pub fn parse_range(ps : ParseState) -> Unit {
  let mark = ps.position()
  parse_invalid_ops(ps)
  let initial = peek_dotted_op_token(ps)
  let initial_kind = initial.2.kind
  if initial_kind != k_sym_u3a &&
    (is_prec_colon(initial.2) || (initial.0 && initial_kind == k_sym_u2e)) {
    bump_dotted(ps, initial.0, initial.2, remap_kind=k_identifier) |> ignore
    parse_invalid_ops(ps)
    let kind = if initial.0 && initial_kind != k_sym_u2e {
      k_dotcall
    } else {
      k_call
    }
    ps.emit(mark, kind, flags=INFIX_FLAG) |> ignore
  } else if initial_kind == k_sym_u3a && ps.range_colon_enabled {
    let mut n_colons = 0
    let mut done = false
    let mut broke_for_space = false
    while !done && ps.peek() == k_sym_u3a {
      if ps.space_sensitive &&
        ps.stream.preceding_whitespace(ps.peek_token()) &&
        !ps.stream.preceding_whitespace(ps.peek_token(n=2)) {
        // [1 2:3 :a]  ==>  (hcat 1 (call-i 2 : 3) (quote-: a))
        done = true
        broke_for_space = true
      } else {
        let t2 = ps.peek_token(n=2)
        if (t2.kind == k_sym_u3c || t2.kind == k_sym_u3e) &&
          !ps.stream.preceding_whitespace(t2) {
          ps.bump_trivia(skip_newlines=false) |> ignore
          let emark = ps.position()
          ps.bump(remap_kind=k_identifier) |> ignore
          let ks = ps.peek().name()
          ps.bump(remap_kind=k_identifier) |> ignore
          ps.emit(
            emark,
            k_error,
            error=Some("Invalid `:\{ks}` found, maybe replace with `\{ks}:`"),
          )
          |> ignore
          parse_invalid_ops(ps)
          ps.emit(mark, k_call, flags=INFIX_FLAG) |> ignore
          done = true
        } else {
          n_colons += 1
          let flags = if n_colons == 1 { EMPTY_FLAGS } else { TRIVIA_FLAG }
          ps.bump(flags~, remap_kind=k_identifier) |> ignore
          let had_newline = ps.peek() == k_newline_ws
          let t = ps.peek_token()
          if is_closing_token(ps, t.kind) {
            ps.bump_invisible(
              k_error,
              error=Some("missing last argument in range expression"),
            )
            |> ignore
            ps.emit(mark, k_call, flags=INFIX_FLAG) |> ignore
            ps.emit_diagnostic(error=Some("found unexpected closing token"))
            done = true
          } else if had_newline {
            ps.emit_diagnostic(
              whitespace=true,
              error=Some("line break after `:` in range expression"),
            )
            ps.bump_invisible(k_error) |> ignore
            ps.emit(mark, k_call, flags=INFIX_FLAG) |> ignore
            done = true
          } else {
            parse_invalid_ops(ps)
            if n_colons == 2 {
              ps.emit(mark, k_call, flags=INFIX_FLAG) |> ignore
              n_colons = 0
            }
          }
        }
      }
    }
    if n_colons > 0 && (!done || broke_for_space) {
      ps.emit(mark, k_call, flags=INFIX_FLAG) |> ignore
    }
  }
  if ps.peek() == k_sym_u2e &&
    ps.peek(n=2) == k_sym_u2e &&
    ps.peek(n=3) == k_sym_u2e {
    ps.bump(flags=TRIVIA_FLAG) |> ignore
    ps.bump(flags=TRIVIA_FLAG) |> ignore
    ps.bump(flags=TRIVIA_FLAG) |> ignore
    ps.emit(mark, k_sym_u2e_u2e_u2e) |> ignore
  }
}

///|
pub fn parse_invalid_ops(ps : ParseState) -> Unit {
  let mark = ps.position()
  parse_expr(ps)
  let mut done = false
  while !done {
    let (isdot, _, t) = peek_dotted_op_token(ps)
    if t.kind != k_error_invalid_operator && t.kind != k_sym_e_r_r_o_r_u2a_u2a {
      done = true
    } else {
      ps.bump_trivia() |> ignore
      bump_dotted(ps, isdot, t) |> ignore
      parse_expr(ps)
      ps.emit(mark, if isdot { k_dotcall } else { k_call }, flags=INFIX_FLAG)
      |> ignore
    }
  }
}
