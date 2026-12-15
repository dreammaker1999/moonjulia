///|
pub fn parse_call_chain(
  ps : ParseState,
  mark : ParseStreamPosition,
  is_macrocall~ : Bool = false,
) -> Unit {
  if is_number_kind(ps.stream.peek_behind().kind) && ps.peek() == k_sym_u28 {
    return
  }
  let mut macrocall = is_macrocall
  let mut macro_name_wrapped = false
  let mut last_identifier_orig_kind = ps.stream.last_orig_kind()
  let mut saw_misplaced_atsym = false
  let mut misplaced_name_pos : ParseStreamPosition? = None
  let mut misplaced_at_pos : ParseStreamPosition? = None
  let mut done = false
  while !done {
    let t = ps.peek_token()
    let k = t.kind
    let space = ps.stream.preceding_whitespace(t)
    if !macrocall &&
      ps.space_sensitive &&
      space &&
      (
        k == k_sym_u28 ||
        k == k_sym_u5b ||
        k == k_sym_u7b ||
        is_string_delim_kind(k) ||
        k == k_sym_u60 ||
        k == k_sym_u60_u60_u60
      ) {
      done = true
    } else if macrocall &&
      (
        space ||
        !(k == k_sym_u28 ||
        k == k_sym_u5b ||
        k == k_sym_u7b ||
        k == k_sym_u27 ||
        k == k_sym_u2e)
      ) {
      if !macro_name_wrapped {
        ps.emit(mark, k_macro_name) |> ignore
      }
      let macro_ps = ps.with_space_sensitive()
      if macro_name_wrapped || ps.stream.peek_behind().kind == k_macro_name {
        last_identifier_orig_kind = macro_name_last_orig_kind(ps, mark)
      }
      let eats_newlines = ps.paren_content_byte_index == mark.byte_index
      let n_args = parse_space_separated_exprs(
        macro_ps,
        macro_eats_newlines=eats_newlines,
      )
      if n_args == 1 && last_identifier_orig_kind == k_doc {
        // @doc x\ny  ==>  (macrocall (macro_name doc) x y)
        let k2 = macro_ps.peek(n=2)
        if macro_ps.peek() == k_newline_ws &&
          !is_closing_token(macro_ps, k2) &&
          k2 != k_newline_ws {
          macro_ps.bump() |> ignore
          parse_eq(macro_ps)
        }
      }
      ps.emit(mark, k_macrocall) |> ignore
      done = true
    } else if k == k_sym_u28 {
      if macrocall && !macro_name_wrapped {
        ps.emit(mark, k_macro_name) |> ignore
      }
      bump_disallowed_space(ps)
      ps.bump(flags=TRIVIA_FLAG) |> ignore
      let opts = parse_call_arglist(ps, k_sym_u29)
      if ps.peek() == k_do {
        parse_do(ps)
      }
      let flags = if macrocall {
        PARENS_FLAG | opts.delim_flags
      } else {
        opts.delim_flags
      }
      ps.emit(mark, if macrocall { k_macrocall } else { k_call }, flags~)
      |> ignore
      macrocall = false
      macro_name_wrapped = false
    } else if k == k_sym_u5b {
      if macrocall && !macro_name_wrapped {
        ps.emit(mark, k_macro_name) |> ignore
      }
      let m = ps.position()
      bump_disallowed_space(ps)
      ps.bump(flags=TRIVIA_FLAG) |> ignore
      let cat = parse_cat(ps, k_sym_u5d, end_is_symbol=ps.end_symbol)
      if macrocall {
        if cat.kind == k_ncat && ps.stream.version < (1, 7) {
          ps.emit(m, cat.kind, flags=cat.flags | set_numeric_flags(cat.dim))
          |> ignore
          ps.emit(m, k_error) |> ignore
        } else {
          ps.emit(m, cat.kind, flags=cat.flags | set_numeric_flags(cat.dim))
          |> ignore
        }
        ps.emit(mark, k_macrocall) |> ignore
        macrocall = false
      } else {
        let outk = if cat.kind == k_vect {
          k_ref
        } else if cat.kind == k_hcat {
          k_typed_hcat
        } else if cat.kind == k_vcat {
          k_typed_vcat
        } else if cat.kind == k_comprehension {
          k_typed_comprehension
        } else if cat.kind == k_ncat {
          k_typed_ncat
        } else {
          k_ref
        }
        ps.emit(mark, outk, flags=cat.flags | set_numeric_flags(cat.dim))
        |> ignore
        check_ncat_compat(ps, mark, cat.kind)
      }
    } else if k == k_sym_u2e {
      let k2 = ps.peek(n=2)
      if is_operator_kind(k2) &&
        !is_word_operator_kind(k2) &&
        k2 != k_sym_u3a &&
        k2 != k_sym_u24 &&
        k2 != k_sym_u27 &&
        k2 != k_sym_u3f {
        done = true
      } else {
        // x .y  ==>  (. x (error-t) y)
        bump_disallowed_space(ps)
        ps.bump(flags=TRIVIA_FLAG) |> ignore
        let k = ps.peek()
        if k == k_sym_u28 {
          if macrocall {
            if !macro_name_wrapped {
              ps.emit(mark, k_macro_name) |> ignore
              macro_name_wrapped = true
            }
            ps.bump_invisible(k_error, flags=TRIVIA_FLAG) |> ignore
            ps.emit_diagnostic_range(
              mark,
              error=Some("dot call syntax not supported for macros"),
            )
          }
          bump_disallowed_space(ps)
          ps.bump(flags=TRIVIA_FLAG) |> ignore
          let opts = parse_call_arglist(ps, k_sym_u29)
          ps.emit(mark, k_dotcall, flags=opts.delim_flags) |> ignore
          if macrocall {
            ps.emit(mark, k_macrocall) |> ignore
            macrocall = false
          }
        } else if k == k_sym_u3a {
          let m = ps.position()
          ps.bump(flags=TRIVIA_FLAG) |> ignore
          bump_disallowed_space(ps)
          parse_atom(ps, check_identifiers=false)
          ps.emit(m, k_quote, flags=COLON_QUOTE) |> ignore
          ps.emit(mark, k_sym_u2e) |> ignore
        } else if k == k_sym_u24 {
          let m = ps.position()
          ps.bump(flags=TRIVIA_FLAG) |> ignore
          parse_atom(ps)
          if macrocall {
            ps.emit(m, k_error, error=Some("invalid macro name")) |> ignore
          } else {
            ps.emit(m, k_sym_u24) |> ignore
          }
          last_identifier_orig_kind = k_sym_u24
          ps.emit(mark, k_sym_u2e) |> ignore
        } else if k == k_sym_u40 {
          let m = ps.position()
          let repeated_at = macrocall
          let mut at_after : ParseStreamPosition? = None
          if repeated_at {
            // `@A.B.@x`: the second `@` is misplaced. Emit it as a trivia
            // error node but keep parsing the name component.
            at_after = Some(
              ps.bump(
                flags=TRIVIA_FLAG,
                error=Some("repeated `@` in macro module path"),
              ),
            )
            saw_misplaced_atsym = true
          } else {
            at_after = Some(ps.bump(flags=TRIVIA_FLAG))
          }
          parse_macro_name(ps)
          last_identifier_orig_kind = ps.stream.last_orig_kind()
          if !repeated_at {
            let name_pos = ps.emit(m, k_macro_name)
            macro_name_wrapped = true
            if ps.peek() == k_sym_u2e {
              // `A.@B.x`: this `@` is not on the last component. Defer the
              // recovery until the following component is parsed.
              misplaced_name_pos = Some(name_pos)
              misplaced_at_pos = at_after
              saw_misplaced_atsym = true
              match at_after {
                Some(at_pos) => {
                  let at_start = at_pos.byte_index - 1
                  ps.stream.emit_diagnostic_range(
                    at_start,
                    name_pos.byte_index - 1,
                    error=Some(
                      "`@` must appear on first or last macro name component",
                    ),
                  )
                }
                None => ()
              }
            }
          }
          macrocall = true
          ps.emit(mark, k_sym_u2e) |> ignore
        } else if k == k_sym_u27 {
          let emark = ps.position()
          ps.bump(remap_kind=k_identifier) |> ignore
          ps.emit(
            emark,
            k_error,
            error=Some("the .' operator for transpose is discontinued"),
          )
          |> ignore
          ps.emit(mark, k_dotcall, flags=POSTFIX_OP_FLAG) |> ignore
        } else if k == k_sym_u5b || k == k_sym_u7b {
          let close = if k == k_sym_u5b { k_sym_u5d } else { k_sym_u7d }
          ps.bump(flags=TRIVIA_FLAG) |> ignore
          let _ = parse_cat(ps, close, end_is_symbol=ps.end_symbol)
          ps.emit(
            mark,
            k_error,
            error=Some("brackets are not allowed after `.`"),
          )
          |> ignore
        } else {
          match misplaced_name_pos {
            Some(p) => ps.reset_node(p, kind=Some(k_tombstone))
            None => ()
          }
          match misplaced_at_pos {
            Some(p) => ps.reset_node(p, kind=Some(k_error))
            None => ()
          }
          let mut name_mark : ParseStreamPosition? = None
          if saw_misplaced_atsym {
            name_mark = Some(ps.position())
            ps.bump_invisible(k_error, flags=TRIVIA_FLAG) |> ignore
          }
          parse_atom(ps, check_identifiers=false)
          match name_mark {
            Some(m) => ps.emit(m, k_macro_name) |> ignore
            None => ()
          }
          last_identifier_orig_kind = ps.stream.last_orig_kind()
          ps.emit(mark, k_sym_u2e) |> ignore
          misplaced_name_pos = None
          misplaced_at_pos = None
          saw_misplaced_atsym = false
        }
      }
    } else if is_prec_quote(t) && !space {
      ps.bump(remap_kind=k_identifier) |> ignore
      ps.emit(mark, k_call, flags=POSTFIX_OP_FLAG) |> ignore
    } else if k == k_sym_u7b {
      if macrocall && !macro_name_wrapped {
        ps.emit(mark, k_macro_name) |> ignore
      }
      let m = ps.position()
      bump_disallowed_space(ps)
      ps.bump(flags=TRIVIA_FLAG) |> ignore
      let opts = parse_call_arglist(ps, k_sym_u7d)
      if macrocall {
        ps.emit(m, k_braces, flags=opts.delim_flags) |> ignore
        ps.emit(mark, k_macrocall) |> ignore
        macrocall = false
      } else {
        ps.emit(mark, k_curly, flags=opts.delim_flags) |> ignore
      }
    } else if (
        k == k_sym_u22 ||
        k == k_sym_u22_u22_u22 ||
        k == k_sym_u60 ||
        k == k_sym_u60_u60_u60
      ) &&
      !space &&
      (
        ps.stream.last_orig_kind() == k_identifier ||
        is_contextual_keyword_kind(ps.stream.last_orig_kind()) ||
        is_word_operator_kind(ps.stream.last_orig_kind())
      ) {
      let raw = k == k_sym_u60 || k == k_sym_u60_u60_u60
      let behind = ps.stream.peek_behind_pos()
      let behind_nodes = ps.stream.output_nodes()
      let mut name_pos = behind
      let bi = behind.node_index - 1
      if bi >= 0 &&
        behind_nodes[bi].is_nonterminal() &&
        behind_nodes[bi].kind() == k_sym_u2e {
        // `A.x` was folded into a `.` nonterminal; rename its last child `x`,
        // keeping the dot structure: (. A @x_str).
        let child_count = behind_nodes[bi].node_span()
        let last_child_idx = bi - 1
        ignore(child_count)
        name_pos = {
          byte_index: behind.byte_index,
          node_index: last_child_idx + 1,
        }
      }
      ps.reset_node(
        name_pos,
        kind=Some(if raw { k_cmd_macro_name } else { k_str_macro_name }),
      )
      parse_string(ps, true)
      let st = ps.peek_token()
      let sk = st.kind
      if !ps.stream.preceding_whitespace(st) && is_string_macro_suffix(sk) {
        let suffix_kind = if sk == k_identifier ||
          is_keyword_kind(sk) ||
          is_word_operator_kind(sk) {
          k_string
        } else {
          sk
        }
        ps.bump(remap_kind=suffix_kind) |> ignore
      }
      ps.emit(mark, k_macrocall) |> ignore
    } else {
      done = true
    }
  }
}

///|
/// Original kind of the last identifier-like terminal in the macro name
/// parsed after `mark` (before macro arguments are consumed).
fn macro_name_last_orig_kind(
  ps : ParseState,
  mark : ParseStreamPosition,
) -> Kind {
  let nodes = ps.stream.output_nodes()
  let mut i = nodes.length() - 1
  let lo = mark.node_index
  while i >= lo {
    let n = nodes[i]
    if n.is_terminal() && !is_trivia_flags(n.flags()) {
      return n.orig_kind
    }
    i -= 1
  }
  k_none
}

///|
fn macro_name_text(ps : ParseState, mark : ParseStreamPosition) -> String {
  let nodes = ps.stream.output_nodes()
  let start = mark.node_index
  let mut i = nodes.length() - 1
  let mut found = ""
  while i >= start && found.length() == 0 {
    let n = nodes[i]
    if n.is_terminal() && n.kind() == k_identifier {
      // Recover source text from the byte range of this terminal.
      let mut pos = 0
      let mut j = 0
      while j <= i {
        if nodes[j].is_terminal() {
          pos += nodes[j].byte_span
        }
        j += 1
      }
      let begin = pos - n.byte_span
      found = ps.stream.text_bytes().slice(begin, pos)
    }
    i -= 1
  }
  found
}

///|
pub fn parse_space_separated_exprs(
  ps : ParseState,
  macro_eats_newlines~ : Bool = false,
) -> Int32 {
  let inner = ps.with_space_sensitive()
  let mut n = 0
  let mut done = false
  while !done {
    let k = inner.peek()
    if is_closing_token(inner, k) || (inner.for_generator && k == k_for) {
      done = true
    } else if k == k_newline_ws {
      let k2 = inner.peek(skip_newlines=Some(true))
      if !macro_eats_newlines ||
        is_closing_token(inner, k2) ||
        k2 == k_for ||
        (is_operator_kind(k2) && k2 != k_sym_u27) {
        done = true
      } else {
        inner.bump_trivia() |> ignore
      }
    } else {
      parse_eq(inner)
      n += 1
    }
  }
  n
}

///|
pub fn parse_call_arglist(ps : ParseState, closer : Kind) -> BracketOptions {
  let inner = ps.with_options(for_generator=Some(true))
  parse_brackets(inner, closer, generator_is_last=false, needs_parameters=true)
}

///|
pub fn parse_brackets(
  ps : ParseState,
  closing_kind : Kind,
  generator_is_last~ : Bool = true,
  bare_parens~ : Bool = false,
  needs_parameters~ : Bool = false,
  function_sig_mark~ : ParseStreamPosition? = None,
  check_arrow~ : Bool = false,
  has_unary_prefix~ : Bool = false,
) -> BracketOptions {
  let inner = ps.with_options(
    range_colon_enabled=Some(true),
    space_sensitive=Some(false),
    where_enabled=Some(true),
    whitespace_newline=Some(true),
  )
  let mut num_subexprs = 0
  let mut num_semis = 0
  let mut had_commas = false
  let mut had_splat = false
  let mut trailing_comma = false
  let param_marks : Array[ParseStreamPosition] = []
  let mut param_start : ParseStreamPosition? = None
  let mut done = false
  while !done {
    let k = inner.peek()
    if k == closing_kind {
      done = true
    } else if k == k_sym_u3b {
      match param_start {
        Some(mark) => {
          let pos = inner.emit(mark, k_tombstone)
          param_marks.push(pos)
        }
        None => ()
      }
      num_semis += 1
      param_start = Some(inner.position())
      inner.bump(flags=TRIVIA_FLAG) |> ignore
      inner.bump_trivia() |> ignore
    } else if is_closing_token(inner, k) {
      trailing_comma = false
      done = true
    } else {
      let mark = inner.position()
      let allow_paren_content = bare_parens &&
        num_subexprs == 0 &&
        num_semis == 0 &&
        inner.stream.version >= (1, 14)
      if allow_paren_content {
        let tok = inner.peek_token()
        let content_ps = inner.with_options(
          paren_content_byte_index=Some(tok.start),
        )
        parse_eq_star(content_ps)
      } else {
        parse_eq_star(inner)
      }
      trailing_comma = false
      num_subexprs += 1
      if num_subexprs == 1 {
        had_splat = inner.stream.peek_behind().kind == k_sym_u2e_u2e_u2e
      }
      let k2 = inner.peek(skip_newlines=Some(true))
      if k2 == k_for {
        parse_generator(inner, mark)
        if generator_is_last {
          done = true
        }
      }
      let k3 = inner.peek(skip_newlines=Some(true))
      if !done {
        if k3 == k_sym_u2c {
          had_commas = true
          inner.bump(flags=TRIVIA_FLAG) |> ignore
          trailing_comma = true
        } else if k3 == k_sym_u3b || k3 == closing_kind {
          // handled by the outer loop
        } else {
          done = true
        }
      }
    }
  }
  match param_start {
    Some(mark) =>
      if inner.position() != mark {
        let pos = inner.emit(mark, k_tombstone)
        param_marks.push(pos)
      }
    None => ()
  }
  if needs_parameters {
    for pos in param_marks {
      inner.reset_node(pos, kind=Some(k_parameters))
    }
  }
  let mut maybe_grouping_parens = false
  let mut parsed_call = false
  let mut needs_parse_call = false
  let mut is_anon_func = false
  let mut ambiguous_parens = false
  let mut arrow_tuple = false
  if check_arrow {
    arrow_tuple = inner.peek(n=2) == k_sym_u2d_u3e &&
      inner.stream.peek_behind().kind != k_where &&
      !has_unary_prefix
  }
  match function_sig_mark {
    Some(sig_mark) => {
      parsed_call = num_semis == 0 &&
        inner.stream.peek_behind_pos().node_index > sig_mark.node_index &&
        was_eventually_call(inner)
      maybe_grouping_parens = !had_commas &&
        !had_splat &&
        num_semis == 0 &&
        num_subexprs == 1
      let next_token_pos = if inner.peek(n=1, skip_newlines=Some(false)) ==
        closing_kind {
        2
      } else {
        3
      }
      let token_after_paren = inner.peek(
        n=next_token_pos,
        skip_newlines=Some(false),
      )
      let has_newline_after_paren = maybe_grouping_parens &&
        token_after_paren == k_newline_ws
      let next_kind = inner.peek(
        n=2,
        skip_newlines=Some(maybe_grouping_parens && !has_newline_after_paren),
      )
      needs_parse_call = next_kind == k_sym_u28 || next_kind == k_sym_u2e
      is_anon_func = (!needs_parse_call && !parsed_call) || had_commas
      if is_anon_func {
        for pos in param_marks {
          inner.reset_node(pos, kind=Some(k_parameters))
        }
      }
      ambiguous_parens = maybe_grouping_parens &&
        (
          inner.stream.peek_behind().kind == k_macrocall ||
          inner.stream.peek_behind().kind == k_sym_u24
        )
    }
    None => ()
  }
  bump_closing_token(inner, closing_kind, alternative_closer_hint=" or `,`")
  let delim_flags = if trailing_comma { TRAILING_COMMA_FLAG } else { 0 }
  let is_tuple = had_commas ||
    (had_splat && num_semis >= 1) ||
    (num_semis > 0 && (num_semis == 1 || num_subexprs > 0))
  let is_paren_call = had_commas || had_splat || num_subexprs == 0
  {
    needs_parameters,
    is_tuple,
    is_block: num_semis > 0,
    is_paren_call,
    simple_interp: !had_commas && num_semis == 0 && num_subexprs == 1,
    num_subexprs,
    num_semis,
    had_commas,
    had_splat,
    delim_flags,
    parameter_positions: param_marks,
    maybe_grouping_parens,
    parsed_call,
    needs_parse_call,
    is_anon_func,
    ambiguous_parens,
    arrow_tuple,
  }
}

///|
pub fn parse_paren(
  ps : ParseState,
  check_identifiers~ : Bool = true,
  has_unary_prefix~ : Bool = false,
) -> Unit {
  let inner = ps.with_options(
    range_colon_enabled=Some(true),
    space_sensitive=Some(false),
    where_enabled=Some(true),
    whitespace_newline=Some(true),
  )
  let mark = inner.position()
  inner.bump(flags=TRIVIA_FLAG) |> ignore
  let (_, isassign, tok) = peek_dotted_op_token(inner)
  let k = tok.kind
  if k == k_sym_u29 {
    inner.bump(flags=TRIVIA_FLAG) |> ignore
    inner.emit(mark, k_tuple, flags=PARENS_FLAG) |> ignore
  } else if is_syntactic_operator_kind(k) || isassign {
    parse_atom(inner, check_identifiers~)
    bump_closing_token(inner, k_sym_u29)
    inner.emit(mark, k_parens) |> ignore
  } else if !check_identifiers &&
    k == k_sym_u3a_u3a &&
    inner.peek(n=2, skip_newlines=Some(true)) == k_sym_u29 {
    // :(::)  ==>  (quote-: (parens ::))
    inner.bump() |> ignore
    inner.bump(flags=TRIVIA_FLAG, skip_newlines=Some(true)) |> ignore
    inner.emit(mark, k_parens) |> ignore
  } else {
    let initial_semi = inner.peek() == k_sym_u3b
    let opts = parse_brackets(
      inner,
      k_sym_u29,
      bare_parens=true,
      check_arrow=true,
      has_unary_prefix~,
    )
    let arrow_tuple = opts.arrow_tuple
    let is_tuple = opts.had_commas ||
      (opts.had_splat && opts.num_semis >= 1) ||
      (initial_semi && (opts.num_semis == 1 || opts.num_subexprs > 0)) ||
      arrow_tuple
    if is_tuple {
      for pos in opts.parameter_positions {
        inner.reset_node(pos, kind=Some(k_parameters))
      }
      inner.emit(mark, k_tuple, flags=PARENS_FLAG | opts.delim_flags) |> ignore
    } else if opts.is_block {
      // Blocks: semicolons are statement separators, not parameter lists.
      for pos in opts.parameter_positions {
        inner.reset_node(pos, kind=Some(k_tombstone))
      }
      inner.emit(mark, k_block, flags=PARENS_FLAG) |> ignore
    } else {
      inner.emit(mark, k_parens) |> ignore
    }
  }
}

///|
pub fn parse_generator(ps : ParseState, mark : ParseStreamPosition) -> Unit {
  let mut done = false
  while !done && ps.peek_token().kind == k_for {
    let t = ps.peek_token()
    if !ps.stream.preceding_whitespace(t) {
      ps.bump_invisible(
        k_error,
        flags=TRIVIA_FLAG,
        error=Some("Expected space before `for` in generator"),
      )
      |> ignore
    }
    ps.bump(flags=TRIVIA_FLAG) |> ignore
    let iter_mark = ps.position()
    parse_iteration_specs(ps)
    if ps.peek() == k_if {
      ps.bump(flags=TRIVIA_FLAG) |> ignore
      parse_cond(ps)
      ps.emit(iter_mark, k_filter) |> ignore
    }
    done = ps.peek_token().kind != k_for
  }
  ps.emit(mark, k_generator) |> ignore
}

///|
pub fn parse_iteration_specs(ps : ParseState) -> Unit {
  let mark = ps.position()
  let mut done = false
  while !done {
    parse_iteration_spec(ps)
    if ps.peek() == k_sym_u2c {
      ps.bump(flags=TRIVIA_FLAG) |> ignore
    } else {
      done = true
    }
  }
  ps.emit(mark, k_iteration) |> ignore
}

///|
/// Julia `peek_skip_newline_in_gen(ps, n=1)`: for backwards compatibility a
/// newline before `=`/`in`/`∈` is ignored inside generators.
pub fn peek_skip_newline_in_gen(ps : ParseState, n~ : Int32 = 1) -> Kind {
  let mut k = ps.peek(n~)
  if ps.for_generator && k == k_newline_ws {
    k = ps.peek(n=n + 1)
  }
  k
}

///|
/// Julia `bump_semicolon_trivia(ps)`: semicolons and newlines as trivia.
pub fn bump_semicolon_trivia(ps : ParseState) -> Unit {
  let mut done = false
  while !done {
    let k = ps.peek()
    if k == k_sym_u3b || k == k_newline_ws {
      ps.bump(flags=TRIVIA_FLAG) |> ignore
    } else {
      done = true
    }
  }
}

///|
/// Julia `parse_subtype_spec(ps)`: `A<:B` in type definitions.
pub fn parse_subtype_spec(ps : ParseState) -> Unit {
  parse_comparison(ps, subtype_comparison=true)
}

///|
fn parse_iteration_spec(ps : ParseState) -> Unit {
  let mark = ps.position()
  let start_pos = ps.position()
  parse_pipe_lt(ps.with_space_sensitive())
  let behind_pos = ps.stream.peek_behind_pos()
  let nodes = ps.stream.output_nodes()
  let behind_orig = if behind_pos.node_index > 0 {
    nodes[behind_pos.node_index - 1].orig_kind
  } else {
    k_none
  }
  if behind_orig == k_outer && start_pos.node_index != ps.position().node_index {
    let next_k = peek_skip_newline_in_gen(ps)
    if !(next_k == k_sym_u3d || next_k == k_in || next_k == k_sym_u2208) {
      // `outer i = rhs` / `outer (x,y) = rhs`
      ps.stream.reset_node(
        behind_pos,
        kind=Some(k_outer),
        flags=Some(TRIVIA_FLAG),
      )
      parse_pipe_lt(ps)
      ps.emit(mark, k_outer) |> ignore
    }
  }
  let next_k = peek_skip_newline_in_gen(ps)
  if next_k == k_sym_u3d || next_k == k_in || next_k == k_sym_u2208 {
    ps.bump(flags=TRIVIA_FLAG) |> ignore
    parse_pipe_lt(ps)
  } else {
    recover_tokens(
      ps,
      fn(q, k) { k == k_sym_u2c || k == k_newline_ws || is_closing_token(q, k) },
      error="invalid iteration spec: expected one of `=` `in` or `∈`",
    )
  }
  ps.emit(mark, k_in) |> ignore
}

///|
pub fn parse_comma_separated_values(ps : ParseState, down : ParserFn) -> Int32 {
  let mut n = 0
  let mut done = false
  while !done {
    down(ps)
    n += 1
    if ps.peek() == k_sym_u2c {
      ps.bump(flags=TRIVIA_FLAG) |> ignore
    } else {
      done = true
    }
  }
  n
}

///|
/// Julia `_is_valid_macro_name(peektok)`.
pub fn is_valid_macro_name(kind : Kind, is_leaf : Bool) -> Bool {
  !is_error_kind(kind) && (is_leaf || kind == k_var)
}

///|
pub fn parse_macro_name(ps : ParseState) -> Unit {
  bump_disallowed_space(ps)
  ps.bump_trivia() |> ignore
  let mark = ps.position()
  parse_atom(ps, check_identifiers=false)
  let bpos = ps.stream.peek_behind_pos(skip_parens=false)
  let b = ps.stream.peek_behind(pos=Some(bpos))
  let is_leaf = is_output_leaf_at(ps, bpos)
  if b.kind == k_parens {
    ps.emit_diagnostic_range(
      mark,
      warning=Some("parenthesizing macro names is unnecessary"),
    )
  } else if !is_valid_macro_name(b.kind, is_leaf) {
    ps.emit(mark, k_error, error=Some("invalid macro name")) |> ignore
  }
}

///|
/// Julia `check_ncat_compat(ps, mark, k)`: multidimensional concatenation
/// syntax requires Julia 1.7.
pub fn check_ncat_compat(
  ps : ParseState,
  mark : ParseStreamPosition,
  k : Kind,
) -> Unit {
  if k == k_ncat {
    min_supported_version(ps, mark, (1, 7), "multidimensional array syntax")
  }
}

///|
pub struct CatResult {
  kind : Kind
  flags : Int32
  dim : Int32
}

///|
/// Julia `parse_vect(ps, closer, prefix_trailing_comma)`: comma-separated
/// vector syntax with optional leading/trailing semicolon parameters.
pub fn parse_vect(
  ps : ParseState,
  closer : Kind,
  prefix_trailing_comma : Bool,
) -> CatResult {
  let opts = parse_brackets(ps, closer, needs_parameters=true)
  let mut flags = opts.delim_flags
  if opts.num_subexprs == 0 && prefix_trailing_comma {
    flags = flags | TRAILING_COMMA_FLAG
  }
  { kind: k_vect, flags, dim: 0, }
}

///|
/// Julia `parse_comprehension(ps, mark, closer)`.
pub fn parse_comprehension(
  ps : ParseState,
  mark : ParseStreamPosition,
  closer : Kind,
) -> CatResult {
  let inner = ps.with_options(
    whitespace_newline=Some(true),
    space_sensitive=Some(false),
    end_symbol=Some(false),
  )
  parse_generator(inner, mark)
  bump_closing_token(inner, closer)
  { kind: k_comprehension, flags: EMPTY_FLAGS, dim: 0, }
}

///|
pub fn parse_cat(
  ps : ParseState,
  closer : Kind,
  end_is_symbol~ : Bool = false,
) -> CatResult {
  let inner = ps.with_options(
    range_colon_enabled=Some(true),
    space_sensitive=Some(true),
    where_enabled=Some(true),
    whitespace_newline=Some(false),
    for_generator=Some(true),
    // The first expression is parsed with `end` as a symbol; parse_array
    // switches to `end_is_symbol` for separator and recovery handling.
    end_symbol=Some(true),
  )
  let mark = inner.position()
  let k0 = inner.peek(skip_newlines=Some(true))
  if k0 == closer {
    inner.bump(flags=TRIVIA_FLAG) |> ignore
    return { kind: k_vect, flags: 0, dim: 0, }
  }
  if k0 == k_sym_u3b {
    let empty_mark = inner.position()
    inner.bump_trivia() |> ignore
    let dim = count_array_semicolons(inner)
    if dim == 2 && inner.stream.version < (1, 8) {
      inner.emit(empty_mark, k_error) |> ignore
    }
    bump_closing_token(inner, closer)
    return { kind: k_ncat, flags: 0, dim, }
  }
  parse_eq_star(inner)
  let k = inner.peek(skip_newlines=Some(true))
  if k == k_sym_u2c || (is_closing_token(inner, k) && k != k_sym_u3b) {
    let prefix_trailing_comma = k == k_sym_u2c
    if prefix_trailing_comma {
      // [x,]  ==>  (vect x)
      inner.bump(flags=TRIVIA_FLAG, skip_newlines=Some(true)) |> ignore
    }
    return parse_vect(inner, closer, prefix_trailing_comma)
  }
  if k == k_for {
    // [x for a in as] and [x \n\n for ...]
    return parse_comprehension(inner, mark, closer)
  }
  parse_array_body(inner, mark, closer, end_is_symbol~)
}

///|
fn count_array_semicolons(ps : ParseState) -> Int32 {
  let mut n = 0
  let mut done = false
  while !done && ps.peek() == k_sym_u3b {
    ps.bump(flags=TRIVIA_FLAG) |> ignore
    n += 1
    if ps.peek() == k_newline_ws {
      ps.bump_trivia() |> ignore
    }
    if ps.peek() != k_sym_u3b {
      done = true
    }
  }
  n
}

///|
/// Julia: parse_array_separator(ps, array_order) -> (dim, binding_power).
/// `array_order`: 0 = unknown, 1 = row_major, 2 = column_major.
const ARRAY_ORDER_UNKNOWN : Int32 = 0

///|
const ARRAY_ORDER_ROW_MAJOR : Int32 = 1

///|
const ARRAY_ORDER_COLUMN_MAJOR : Int32 = 2

///|
const ARRAY_BP_MIN : Int32 = -1_000_000_000

///|
fn parse_array_separator(
  ps : ParseState,
  array_order : Ref[Int32],
) -> (Int32, Int32) {
  let sep_mismatch_err = "cannot mix space and ;; separators in an array expression, except to wrap a line"
  let mark = ps.position()
  let t = ps.peek_token(skip_newlines=Some(true))
  if t.kind == k_sym_u3b {
    ps.bump_trivia() |> ignore
    let mut n_semis = 1
    let mut semi_done = false
    while !semi_done {
      ps.bump(flags=TRIVIA_FLAG) |> ignore
      let t2 = ps.peek_token()
      if t2.kind != k_sym_u3b {
        semi_done = true
      } else {
        if ps.stream.preceding_whitespace(t2) {
          bump_disallowed_space(ps)
        }
        n_semis += 1
      }
    }
    let had_newline = ps.peek() == k_newline_ws
    ps.bump_trivia() |> ignore
    if n_semis == 2 {
      if array_order.val == ARRAY_ORDER_ROW_MAJOR {
        if had_newline {
          return (2, 0)
        } else {
          ps.emit(
            mark,
            k_error,
            flags=TRIVIA_FLAG,
            error=Some(sep_mismatch_err),
          )
          |> ignore
        }
      } else {
        array_order.val = ARRAY_ORDER_COLUMN_MAJOR
      }
    }
    return (n_semis, -n_semis)
  }
  let t = ps.peek_token()
  let k = t.kind
  if k == k_newline_ws {
    ps.bump_trivia() |> ignore
    if ps.peek() == k_sym_u5d ||
      ps.peek() == k_sym_u7d ||
      ps.peek() == k_end_marker {
      // Linebreaks not significant before closing `]`/`}`.
      return (ARRAY_BP_MIN, ARRAY_BP_MIN)
    } else {
      return (1, -1)
    }
  } else if k == k_sym_u2c {
    ps.bump(
      flags=TRIVIA_FLAG,
      error=Some("unexpected comma in array expression"),
    )
    |> ignore
    return (1, -1)
  } else if ps.stream.preceding_whitespace(t) && !is_closing_token(ps, k) {
    if array_order.val == ARRAY_ORDER_COLUMN_MAJOR {
      ps.bump_trivia(flags=TRIVIA_FLAG, error=Some(sep_mismatch_err)) |> ignore
    } else {
      array_order.val = ARRAY_ORDER_ROW_MAJOR
    }
    return (2, 0)
  } else {
    return (ARRAY_BP_MIN, ARRAY_BP_MIN)
  }
}

///|
fn bump_disallowed_space(ps : ParseState) -> Unit {
  if ps.stream.preceding_whitespace(ps.peek_token()) {
    ps.bump_trivia(
      flags=TRIVIA_FLAG,
      skip_newlines=false,
      error=Some("whitespace is not allowed here"),
    )
    |> ignore
  }
}

///|
/// Julia: parse_array_inner(ps, binding_power, array_order) -> (dim, bp).
fn parse_array_inner(
  ps : ParseState,
  binding_power : Int32,
  array_order : Ref[Int32],
) -> (Int32, Int32) {
  let mut mark = no_position()
  let mut dim = -1
  let mut bp = binding_power
  let mut done = false
  while !done {
    if bp < binding_power {
      return (dim, bp)
    }
    if is_closing_token(ps, ps.peek()) {
      return (ARRAY_BP_MIN, ARRAY_BP_MIN)
    }
    if bp == binding_power {
      mark = ps.position()
      parse_eq_star(ps)
      let (next_dim, next_bp) = parse_array_separator(ps, array_order)
      dim = next_dim
      bp = next_bp
    } else {
      let (next_dim, next_bp) = parse_array_inner(ps, bp, array_order)
      if bp == 0 {
        ps.emit(mark, k_row) |> ignore
      } else {
        ps.emit(mark, k_nrow, flags=set_numeric_flags(dim)) |> ignore
      }
      dim = next_dim
      bp = next_bp
    }
    if bp == ARRAY_BP_MIN {
      done = true
    }
  }
  (dim, bp)
}

///|
fn parse_array_body(
  ps0 : ParseState,
  mark : ParseStreamPosition,
  closer : Kind,
  end_is_symbol~ : Bool,
) -> CatResult {
  let ps = ps0.with_options(end_symbol=Some(end_is_symbol))
  let array_order : Ref[Int32] = { val: ARRAY_ORDER_UNKNOWN, }
  let (initial_dim, initial_bp) = parse_array_separator(ps, array_order)
  let mut dim = initial_dim
  let mut binding_power = initial_bp
  if binding_power == ARRAY_BP_MIN {
    // [x@y  ==>  (hcat x (error-t ✘ y))
    bump_closing_token(ps, closer)
    return { kind: k_hcat, flags: 0, dim: 0, }
  }
  let mut done = false
  while !done {
    let (next_dim, next_bp) = parse_array_inner(ps, binding_power, array_order)
    if next_bp == ARRAY_BP_MIN {
      done = true
    } else {
      if binding_power == 0 {
        ps.emit(mark, k_row) |> ignore
      } else {
        ps.emit(mark, k_nrow, flags=set_numeric_flags(dim)) |> ignore
      }
      dim = next_dim
      binding_power = next_bp
    }
  }
  bump_closing_token(ps, closer)
  if binding_power == -1 {
    { kind: k_vcat, flags: 0, dim: 0, }
  } else if binding_power == 0 {
    { kind: k_hcat, flags: 0, dim: 0, }
  } else {
    { kind: k_ncat, flags: 0, dim, }
  }
}

///|
pub fn emit_braces(
  ps : ParseState,
  mark : ParseStreamPosition,
  ckind : Kind,
  cflags : Int32,
  dim : Int32,
) -> Unit {
  if ckind == k_hcat {
    ps.emit(mark, k_row, flags=cflags & (0x7FFFFFFF - TRAILING_COMMA_FLAG))
    |> ignore
  } else if ckind == k_ncat {
    ps.emit(mark, k_nrow, flags=set_numeric_flags(dim)) |> ignore
  }
  let outk = if ckind == k_vect || ckind == k_comprehension {
    k_braces
  } else {
    k_bracescat
  }
  let flags = if outk == k_braces { cflags & TRAILING_COMMA_FLAG } else { 0 }
  ps.emit(mark, outk, flags~) |> ignore
}
