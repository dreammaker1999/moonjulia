///|
pub struct BracketOptions {
  needs_parameters : Bool
  is_tuple : Bool
  is_block : Bool
  is_paren_call : Bool
  simple_interp : Bool
  num_subexprs : Int32
  num_semis : Int32
  had_commas : Bool
  had_splat : Bool
  delim_flags : Int32
  parameter_positions : Array[ParseStreamPosition]
  // Only populated when `function_sig_mark` is passed.
  maybe_grouping_parens : Bool
  parsed_call : Bool
  needs_parse_call : Bool
  is_anon_func : Bool
  ambiguous_parens : Bool
  arrow_tuple : Bool
}

///|
pub fn parse_unary_subtype(ps : ParseState) -> Unit {
  let t = ps.peek_token()
  if is_type_operator(t, false) {
    let k2 = ps.peek(n=2)
    if is_closing_token(ps, k2) || k2 == k_newline_ws || k2 == k_sym_u3d {
      ps.bump() |> ignore
    } else if k2 == k_sym_u7b || k2 == k_sym_u28 {
      parse_where(ps, parse_juxtapose)
    } else {
      let mark = ps.position()
      ps.bump(flags=TRIVIA_FLAG) |> ignore
      parse_unary_subtype(ps)
      ps.emit(mark, t.kind, flags=PREFIX_OP_FLAG) |> ignore
    }
  } else {
    parse_where(ps, parse_juxtapose)
  }
}

///|
pub fn parse_where(ps : ParseState, down : ParserFn) -> Unit {
  let mark = ps.position()
  down(ps)
  if ps.where_enabled && ps.peek() == k_where {
    let chain_ps = ps.with_options(where_enabled=Some(false))
    let mut done = false
    while !done && chain_ps.peek() == k_where {
      chain_ps.bump(flags=TRIVIA_FLAG) |> ignore
      chain_ps.bump_trivia() |> ignore
      let k = chain_ps.peek()
      if k == k_sym_u7b {
        let m = chain_ps.position()
        chain_ps.bump(flags=TRIVIA_FLAG) |> ignore
        let cat = parse_cat(
          chain_ps,
          k_sym_u7d,
          end_is_symbol=chain_ps.end_symbol,
        )
        emit_braces(chain_ps, m, cat.kind, cat.flags, cat.dim)
        chain_ps.emit(mark, k_where) |> ignore
      } else {
        parse_comparison(chain_ps)
        chain_ps.emit(mark, k_where) |> ignore
      }
      done = chain_ps.peek() != k_where
    }
  }
}

///|
pub fn parse_juxtapose(ps : ParseState) -> Unit {
  let mark = ps.position()
  parse_unary(ps)
  let mut n_terms = 1
  let mut done = false
  while !done {
    let t = ps.peek_token()
    let k = t.kind
    let prev_k = ps.stream.peek_behind().kind
    let mut is_juxtapose = false
    if !ps.stream.preceding_whitespace(t) &&
      (
        is_number_kind(prev_k) ||
        (
          !is_number_kind(k) &&
          k != k_sym_u40 &&
          !(is_block_form(prev_k) ||
          is_syntactic_unary_op(prev_k) ||
          is_initial_reserved_word(ps, prev_k))
        )
      ) &&
      (!is_operator_kind(k) || is_radical_op_kind(k)) &&
      !(k == k_sym_u7e && ps.space_sensitive) &&
      !is_closing_token(ps, k) &&
      k != k_error_invalid_operator &&
      k != k_sym_e_r_r_o_r_u2a_u2a {
      if prev_k == k_string_2 ||
        prev_k == k_cmdstring ||
        is_string_delim_kind(k) {
        ps.bump_invisible(
          k_error,
          flags=TRIVIA_FLAG,
          error=Some("cannot juxtapose string literal"),
        )
        |> ignore
        is_juxtapose = true
      } else if !is_initial_reserved_word(ps, k) {
        is_juxtapose = true
      }
    }
    if !is_juxtapose {
      done = true
    } else {
      if is_radical_op_kind(k) {
        parse_unary(ps)
      } else {
        parse_factor(ps)
      }
      n_terms += 1
    }
  }
  if n_terms > 1 {
    ps.emit(mark, k_juxtapose) |> ignore
  }
}

///|
pub fn parse_unary(ps : ParseState) -> Unit {
  let mark = ps.position()
  ps.bump_trivia() |> ignore
  let (op_dotted, _op_isassign, op_t) = peek_dotted_op_token(ps)
  let op_k = op_t.kind
  if !is_operator_kind(op_k) ||
    is_word_operator_kind(op_k) ||
    op_k == k_sym_u3a ||
    op_k == k_sym_u27 ||
    op_k == k_sym_u2e_u27 ||
    (is_syntactic_unary_op(op_k) && !op_dotted) ||
    is_syntactic_operator_kind(op_k) {
    parse_factor(ps)
    return
  }
  let t2 = ps.peek_token(n=if op_dotted { 3 } else { 2 })
  let k2 = t2.kind
  if (op_k == k_sym_u2d || op_k == k_sym_u2b) &&
    !op_dotted &&
    !ps.stream.preceding_whitespace(t2) &&
    (
      k2 == k_integer ||
      k2 == k_float ||
      k2 == k_float32 ||
      (
        op_k == k_sym_u2b &&
        (k2 == k_bin_int || k2 == k_hex_int || k2 == k_oct_int)
      )
    ) {
    let t3 = ps.peek_token(n=3)
    let k3 = t3.kind
    if is_prec_power(t3) || k3 == k_sym_u5b || k3 == k_sym_u7b {
      ps.bump(remap_kind=k_identifier) |> ignore
      parse_factor(ps)
      ps.emit(mark, k_call, flags=PREFIX_OP_FLAG) |> ignore
    } else {
      // Signed numeric literal: glue sign and digits into one terminal.
      ps.stream.bump_glue(k2) |> ignore
      parse_factor_with_initial_ex(ps, mark)
    }
    return
  }
  if is_closing_token(ps, k2) || k2 == k_newline_ws || k2 == k_sym_u3d {
    parse_atom(ps)
  } else if k2 == k_sym_u7b ||
    (!is_unary_op(op_t, op_dotted) && k2 == k_sym_u28) {
    parse_factor(ps)
  } else if k2 == k_sym_u28 {
    let op_pos = bump_dotted(
      ps,
      op_dotted,
      op_t,
      emit_dot_node=true,
      remap_kind=k_identifier,
    )
    let space_before_paren = ps.stream.preceding_whitespace(t2)
    let mut ws_error_pos : ParseStreamPosition? = None
    let mut ws_range : (ParseStreamPosition, ParseStreamPosition)? = None
    if space_before_paren {
      let ws_mark = ps.position()
      ps.bump_trivia() |> ignore
      let ws_mark_end = ps.position()
      ws_error_pos = Some(ps.emit(ws_mark, k_tombstone))
      ws_range = Some((ws_mark, ws_mark_end))
    }
    let mark_before_paren = ps.position()
    ps.bump(flags=TRIVIA_FLAG) |> ignore
    let initial_semi = ps.peek(skip_newlines=Some(true)) == k_sym_u3b
    let opts = parse_brackets(
      ps,
      k_sym_u29,
      generator_is_last=true,
      needs_parameters=true,
    )
    let is_paren_call = opts.had_commas ||
      opts.had_splat ||
      (initial_semi && opts.num_subexprs > 0) ||
      (initial_semi && opts.num_semis == 1) ||
      (opts.num_semis == 0 && opts.num_subexprs == 0)
    if is_paren_call {
      match ws_error_pos {
        Some(pos) => ps.reset_node(pos, kind=Some(k_error))
        None => ()
      }
      match ws_range {
        Some((ws_mark, ws_mark_end)) =>
          ps.emit_diagnostic_range(
            ws_mark,
            end_mark=Some(ws_mark_end),
            error=Some(
              "whitespace not allowed between prefix function call and argument list",
            ),
          )
        None => ()
      }
      if is_type_operator(op_t, op_dotted) {
        ps.emit(mark, op_k, flags=opts.delim_flags) |> ignore
        ps.reset_node(op_pos, kind=Some(op_k), flags=Some(TRIVIA_FLAG))
      } else {
        ps.emit(mark, k_call, flags=opts.delim_flags) |> ignore
      }
      parse_call_chain(ps, mark)
      parse_factor_with_initial_ex(ps, mark)
    } else {
      if opts.num_semis > 0 {
        for pos in opts.parameter_positions {
          ps.reset_node(pos, kind=Some(k_tombstone))
        }
        ps.emit(mark_before_paren, k_block, flags=PARENS_FLAG) |> ignore
      } else {
        ps.emit(mark_before_paren, k_parens) |> ignore
      }
      parse_call_chain(ps, mark_before_paren)
      parse_factor_with_initial_ex(ps, mark_before_paren)
      if is_type_operator(op_t, op_dotted) {
        ps.emit(mark, op_k, flags=PREFIX_OP_FLAG) |> ignore
        ps.reset_node(op_pos, flags=Some(TRIVIA_FLAG))
      } else if op_dotted {
        ps.emit(mark, k_dotcall, flags=PREFIX_OP_FLAG) |> ignore
        ps.reset_node(op_pos, kind=Some(k_tombstone))
      } else {
        ps.emit(mark, k_call, flags=PREFIX_OP_FLAG) |> ignore
      }
    }
  } else if is_unary_op(op_t, op_dotted) {
    let op_pos = bump_dotted(ps, op_dotted, op_t, remap_kind=k_identifier)
    parse_unary(ps)
    if is_type_operator(op_t, op_dotted) {
      ps.reset_node(op_pos, flags=Some(TRIVIA_FLAG))
      ps.emit(mark, op_k, flags=PREFIX_OP_FLAG) |> ignore
    } else {
      ps.emit(
        mark,
        if op_dotted {
          k_dotcall
        } else {
          k_call
        },
        flags=PREFIX_OP_FLAG,
      )
      |> ignore
    }
  } else {
    bump_dotted(
      ps,
      op_dotted,
      op_t,
      emit_dot_node=true,
      remap_kind=k_identifier,
    )
    |> ignore
    ps.emit(mark, k_error, error=Some("not a unary operator")) |> ignore
    parse_unary(ps)
    ps.emit(
      mark,
      if op_dotted {
        k_dotcall
      } else {
        k_call
      },
      flags=PREFIX_OP_FLAG,
    )
    |> ignore
  }
}

///|
pub fn parse_factor(ps : ParseState) -> Unit {
  let mark = ps.position()
  parse_call(ps)
  parse_factor_with_initial_ex(ps, mark)
}

///|
pub fn parse_factor_with_initial_ex(
  ps : ParseState,
  mark : ParseStreamPosition,
) -> Unit {
  parse_decl_with_initial_ex(ps, mark)
  let (isdot, isassign, t) = peek_dotted_op_token(ps)
  if is_prec_power(t) && !isassign {
    bump_dotted(ps, isdot, t, remap_kind=k_identifier) |> ignore
    parse_factor_after(ps)
    ps.emit(mark, if isdot { k_dotcall } else { k_call }, flags=INFIX_FLAG)
    |> ignore
  }
}

///|
pub fn parse_factor_after(ps : ParseState) -> Unit {
  parse_r_to_l(ps, parse_juxtapose, is_prec_power, parse_factor_after)
}

///|
pub fn parse_decl_with_initial_ex(
  ps : ParseState,
  mark : ParseStreamPosition,
) -> Unit {
  while ps.peek() == k_sym_u3a_u3a {
    ps.bump(flags=TRIVIA_FLAG) |> ignore
    parse_where(ps, parse_call)
    ps.emit(mark, k_sym_u3a_u3a, flags=INFIX_FLAG) |> ignore
  }
  if ps.peek() == k_sym_u2d_u3e {
    let kb = ps.stream.peek_behind().kind
    if kb != k_tuple && kb != k_where {
      ps.emit(mark, k_tuple) |> ignore
    }
    ps.bump(flags=TRIVIA_FLAG) |> ignore
    parse_eq_star(ps)
    ps.emit(mark, k_sym_u2d_u3e) |> ignore
  }
}

///|
pub fn parse_call(ps : ParseState) -> Unit {
  if peek_initial_reserved_words(ps) {
    parse_resword(ps)
  } else {
    let mark = ps.position()
    parse_unary_prefix(ps)
    parse_call_chain(ps, mark)
  }
}

///|
pub fn parse_unary_prefix(
  ps : ParseState,
  has_unary_prefix~ : Bool = false,
) -> Unit {
  let mark = ps.position()
  let (op_dotted, _, t) = peek_dotted_op_token(ps)
  let k = t.kind
  if is_syntactic_unary_op(k) && !op_dotted {
    let k2 = ps.peek(n=2)
    if (k == k_sym_u26 || k == k_sym_u24) &&
      (is_closing_token(ps, k2) || k2 == k_newline_ws) {
      ps.bump() |> ignore
    } else {
      ps.bump(flags=TRIVIA_FLAG) |> ignore
      if k == k_sym_u26 || k == k_sym_u3a_u3a {
        parse_where(ps, parse_call)
      } else {
        parse_unary_prefix(ps, has_unary_prefix=true)
      }
      let flags = if k == k_sym_u3a_u3a { PREFIX_OP_FLAG } else { EMPTY_FLAGS }
      ps.emit(mark, k, flags~) |> ignore
    }
  } else {
    parse_atom(ps, check_identifiers=true, has_unary_prefix~)
  }
}

///|
pub fn was_eventually_call(ps : ParseState) -> Bool {
  let mut p = ps.stream.peek_behind_pos()
  let mut done = false
  let mut result = false
  while !done {
    let b = ps.stream.peek_behind(pos=Some(p))
    if b.kind == k_call {
      result = true
      done = true
    } else if b.kind == k_where ||
      b.kind == k_parens ||
      (b.kind == k_sym_u3a_u3a && is_infix_op_call_flags(b.flags)) {
      if b.kind == k_sym_u3a_u3a {
        let p_last = last_child_position(ps, p)
        if p.node_index == p_last.node_index {
          done = true
        } else {
          p = first_child_position(ps, p)
        }
      } else {
        p = first_child_position(ps, p)
      }
    } else {
      done = true
    }
  }
  result
}

///|
/// Return the direct children of the nonterminal at `i` as (output index,
/// byte start offset) pairs, in source order.
fn direct_children(
  nodes : Array[RawGreenNode],
  i : Int32,
  parent_end : Int32,
) -> Array[(Int32, Int32)] {
  let node = nodes[i]
  let result : Array[(Int32, Int32)] = []
  if !node.is_nonterminal() || node.node_span() == 0 {
    return result
  }
  let lo = i - node.node_span()
  // Children are in postorder. Walk backwards from the last child, skipping
  // each nonterminal's complete descendant range.
  let mut j = i - 1
  let mut end_byte = parent_end
  while j >= lo {
    let child = nodes[j]
    let start = end_byte - child.byte_span
    result.push((j, start))
    let size = if child.is_nonterminal() { 1 + child.node_span() } else { 1 }
    end_byte = start
    j -= size
  }
  let ordered : Array[(Int32, Int32)] = []
  let mut ridx = result.length() - 1
  while ridx >= 0 {
    ordered.push(result[ridx])
    ridx -= 1
  }
  ordered
}

///|
/// Convert a `ParseStreamPosition` byte index to the exclusive zero-based end
/// offset of the node at `pos.node_index`.  Stream positions use
/// `next_byte` directly, while cursor-derived child positions store
/// `byte_end+1` in Julia's 1-based convention.
fn position_source_end(
  ps : ParseState,
  nodes : Array[RawGreenNode],
  _i : Int32,
  pos : ParseStreamPosition,
) -> Int32 {
  if pos.node_index == nodes.length() && pos.byte_index == ps.stream.next_byte() {
    pos.byte_index
  } else {
    pos.byte_index - 1
  }
}

///|
pub fn first_child_position(
  ps : ParseState,
  pos : ParseStreamPosition,
) -> ParseStreamPosition {
  let nodes = ps.stream.output_nodes()
  let i = pos.node_index - 1
  if i < 0 || i >= nodes.length() {
    return no_position()
  }
  let node = nodes[i]
  if !node.is_nonterminal() {
    return no_position()
  }
  let parent_end = position_source_end(ps, nodes, i, pos)
  let children = direct_children(nodes, i, parent_end)
  // `reverse(cursor)` visits children last-to-first and keeps overwriting the
  // candidate, so the final result is the first non-trivia child.
  for pair in children {
    let (j, start) = pair
    let child = nodes[j]
    if !is_trivia_flags(child.head.flags()) {
      // Cursor positions are 1-based: byte_index is the byte just after the
      // child's end, which is start+span+1 in our zero-based offsets.
      let byte = start + child.byte_span + 1
      return { byte_index: byte, node_index: j + 1, }
    }
  }
  // No non-trivia direct child: return the last non-trivia terminal nested
  // inside a trivia node, matching Julia's fallback scan.
  let mut fallback : ParseStreamPosition? = None
  for pair in children {
    let (j, start) = pair
    let child = nodes[j]
    if child.is_nonterminal() {
      let lo = j - child.node_span()
      let mut k = lo
      let mut off = start
      while k < j {
        let n = nodes[k]
        let size = if n.is_nonterminal() { 1 + n.node_span() } else { 1 }
        if n.is_terminal() && !is_trivia_flags(n.head.flags()) {
          fallback = Some({
            byte_index: off + n.byte_span + 1,
            node_index: k + 1,
          })
        }
        off += n.byte_span
        k += size
      }
    } else if !is_trivia_flags(child.head.flags()) {
      fallback = Some({
        byte_index: start + child.byte_span + 1,
        node_index: j + 1,
      })
    }
  }
  match fallback {
    Some(p) => p
    None => no_position()
  }
}

///|
pub fn last_child_position(
  ps : ParseState,
  pos : ParseStreamPosition,
) -> ParseStreamPosition {
  let nodes = ps.stream.output_nodes()
  let i = pos.node_index - 1
  if i < 0 || i >= nodes.length() {
    return no_position()
  }
  let node = nodes[i]
  if !node.is_nonterminal() {
    return no_position()
  }
  let parent_end = position_source_end(ps, nodes, i, pos)
  let children = direct_children(nodes, i, parent_end)
  let mut idx = children.length() - 1
  while idx >= 0 {
    let (j, start) = children[idx]
    let child = nodes[j]
    if !is_trivia_flags(child.head.flags()) {
      let byte = start + child.byte_span + 1
      return { byte_index: byte, node_index: j + 1, }
    }
    idx -= 1
  }
  no_position()
}
