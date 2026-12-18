///|
/// Parse a block terminated by one of `end`, `else`, `elseif`, `catch` or
/// `finally`. The caller emits the outer syntactic node.
pub fn parse_block_until(ps : ParseState, down~ : ParserFn = parse_eq) -> Unit {
  parse_block_inner(ps, down~) |> ignore
}

///|
pub fn parse_resword(ps0 : ParseState) -> Unit {
  ps0.bump_trivia() |> ignore
  let k0 = ps0.peek()
  let ps = if k0 == k_break || k0 == k_continue || k0 == k_return {
    ps0.with_options(
      space_sensitive=Some(false),
      where_enabled=Some(true),
      for_generator=Some(false),
      whitespace_newline=Some(false),
    )
  } else {
    ps0.normal_context()
  }
  let k = ps.peek()
  let mark = ps.position()
  if k == k_return {
    parse_return_like(ps, mark, k_return)
  } else if k == k_break || k == k_continue {
    parse_break_continue(ps, mark, k)
  } else if k == k_begin {
    ps.bump(flags=TRIVIA_FLAG) |> ignore
    parse_block_inner(ps, down=fn(q) { parse_docstring(q) }) |> ignore
    bump_closing_token(ps, k_end)
    ps.emit(mark, k_block) |> ignore
  } else if k == k_quote {
    ps.bump(flags=TRIVIA_FLAG) |> ignore
    parse_block_inner(ps, down=fn(q) { parse_docstring(q) }) |> ignore
    bump_closing_token(ps, k_end)
    ps.emit(mark, k_block) |> ignore
    ps.emit(mark, k_quote) |> ignore
  } else if k == k_if {
    parse_if(ps, mark)
  } else if k == k_while {
    parse_while(ps, mark)
  } else if k == k_for {
    parse_for(ps, mark)
  } else if k == k_function {
    parse_function_like(ps, mark, k_function)
  } else if k == k_macro {
    parse_function_like(ps, mark, k_macro)
  } else if k == k_struct {
    parse_struct(ps, mark, false)
  } else if k == k_typegroup {
    ps.bump(flags=TRIVIA_FLAG) |> ignore
    parse_block(ps, down=fn(q) { parse_docstring(q) }) |> ignore
    bump_closing_token(ps, k_end)
    ps.emit(mark, k_typegroup) |> ignore
    if ps.stream.version < (1, 14) {
      ps.emit(
        mark,
        k_error,
        error=Some("typegroup not supported in this Julia version"),
      )
      |> ignore
    }
  } else if k == k_mutable {
    parse_struct(ps, mark, true)
  } else if k == k_module {
    parse_module(ps, mark, k_module)
  } else if k == k_baremodule {
    parse_module(ps, mark, k_baremodule)
  } else if k == k_try {
    parse_try(ps, mark)
  } else if k == k_let {
    parse_let(ps, mark)
  } else if k == k_do {
    parse_do(ps)
  } else if k == k_local {
    parse_global_local_const(ps, mark, k_local)
  } else if k == k_global {
    parse_global_local_const(ps, mark, k_global)
  } else if k == k_const {
    parse_global_local_const(ps, mark, k_const)
  } else if k == k_export || k == k_public {
    ps.bump(flags=TRIVIA_FLAG) |> ignore
    ignore(
      parse_comma_separated_values(ps, fn(q) {
        parse_import_atsym(q, allow_quotes=false)
      }),
    )
    ps.emit(mark, k) |> ignore
  } else if k == k_import || k == k_using {
    parse_imports(ps, mark, k)
  } else if k == k_abstract {
    parse_abstract_primitive(ps, mark, k_abstract)
  } else if k == k_primitive {
    parse_abstract_primitive(ps, mark, k_primitive)
  } else {
    let msg = "reserved word parser not yet implemented: \{k.name()}"
    ps.bump(error=Some(msg)) |> ignore
    ps.emit(mark, k_error, error=Some(msg)) |> ignore
  }
}

///|
fn parse_break_continue(
  ps : ParseState,
  mark : ParseStreamPosition,
  word : Kind,
) -> Unit {
  ps.bump(flags=TRIVIA_FLAG) |> ignore
  let k = ps.peek()
  if ps.stream.version >= (1, 14) {
    if is_nd_resword_closer(ps, k) {
      ps.emit(mark, word) |> ignore
      return
    }
    ps.bump_trivia() |> ignore
    let emark = ps.position()
    parse_unary_prefix(ps)
    let b = ps.stream.peek_behind()
    let orig = ps.stream.last_orig_kind()
    let valid_label = orig == k_identifier ||
      is_contextual_keyword_kind(orig) ||
      b.kind == k_sym_u24 ||
      b.kind == k_var
    if valid_label {
      if word == k_break {
        let t2 = ps.peek_token()
        if !is_nd_resword_closer(ps, t2.kind) {
          if !ps.stream.preceding_whitespace(t2) {
            ps.bump_invisible(
              k_error,
              flags=TRIVIA_FLAG,
              error=Some("expected space after break label"),
            )
            |> ignore
          }
          parse_eq(ps)
        }
      }
    } else {
      ps.emit(
        emark,
        k_error,
        flags=TRIVIA_FLAG,
        error=Some("expected identifier for break label"),
      )
      |> ignore
    }
    ps.emit(mark, word) |> ignore
    if !is_nd_resword_closer(ps, ps.peek()) {
      recover_tokens(
        ps,
        fn(q, k2) { is_nd_resword_closer(q, k2) },
        flags=TRIVIA_FLAG,
        error="unexpected token after \{word.name()}",
      )
    }
  } else if k == k_newline_ws ||
    k == k_sym_u3b ||
    k == k_sym_u29 ||
    k == k_sym_u3a ||
    k == k_end_marker ||
    (k == k_end && !ps.end_symbol) {
    ps.emit(mark, word) |> ignore
  } else {
    recover_tokens(
      ps,
      fn(q, k2) { is_closer_or_newline(q, k2) },
      flags=TRIVIA_FLAG,
      error="unexpected token after \{word.name()}",
    )
    ps.emit(mark, word) |> ignore
    if k == k_identifier ||
      is_contextual_keyword_kind(k) ||
      k == k_sym_u24 ||
      k == k_var {
      min_supported_version(ps, mark, (1, 14), "labeled `break` and `continue`")
    }
  }
}

///|
fn parse_do(ps : ParseState) -> Unit {
  let mark = ps.position()
  ps.bump(flags=TRIVIA_FLAG) |> ignore
  let inner = ps.normal_context()
  let m = inner.position()
  if inner.peek() == k_newline_ws || inner.peek() == k_sym_u3b {
    inner.bump(flags=TRIVIA_FLAG) |> ignore
  } else {
    parse_comma(inner, do_emit=false) |> ignore
  }
  inner.emit(m, k_tuple) |> ignore
  parse_block(inner) |> ignore
  bump_closing_token(inner, k_end)
  inner.emit(mark, k_do) |> ignore
}

///|
fn parse_return_like(
  ps : ParseState,
  mark : ParseStreamPosition,
  kind : Kind,
) -> Unit {
  ps.bump(flags=TRIVIA_FLAG) |> ignore
  if !is_nd_resword_closer(ps, ps.peek()) {
    parse_eq(ps)
  }
  ps.emit(mark, kind) |> ignore
}

///|
fn parse_if(ps : ParseState, mark : ParseStreamPosition) -> Unit {
  parse_if_elseif(ps)
  ignore(mark)
}

///|
pub fn parse_if_elseif(
  ps : ParseState,
  is_elseif~ : Bool = false,
  is_elseif_whitespace_err~ : Bool = false,
) -> Unit {
  let mark = ps.position()
  let mut word = ps.peek()
  if is_elseif_whitespace_err {
    word = k_elseif
  } else {
    ps.bump(flags=TRIVIA_FLAG) |> ignore
  }
  if ps.peek() == k_newline_ws || ps.peek() == k_end {
    ps.bump_trivia(error=Some("missing condition in `\{word.name()}`"))
    |> ignore
  } else {
    parse_cond(ps)
  }
  parse_block(ps) |> ignore
  ps.bump_trivia() |> ignore
  let k = ps.peek()
  if k == k_elseif {
    parse_if_elseif(ps, is_elseif=true)
  } else if k == k_else {
    let else_mark = ps.position()
    ps.bump(flags=TRIVIA_FLAG) |> ignore
    if ps.peek() == k_if {
      // `else if` recovery: pretend this was `elseif` and emit an error node
      // covering the extra `else`.
      ps.bump(flags=TRIVIA_FLAG) |> ignore
      ps.emit(
        else_mark,
        k_error,
        flags=TRIVIA_FLAG,
        error=Some("use `elseif` instead of `else if`"),
      )
      |> ignore
      parse_if_elseif(ps, is_elseif=true, is_elseif_whitespace_err=true)
    } else {
      parse_block(ps) |> ignore
    }
  }
  if !is_elseif {
    bump_closing_token(ps, k_end)
  }
  ps.emit(mark, word) |> ignore
}

///|
fn parse_while(ps : ParseState, mark : ParseStreamPosition) -> Unit {
  ps.bump(flags=TRIVIA_FLAG) |> ignore
  parse_cond(ps)
  parse_block(ps) |> ignore
  bump_closing_token(ps, k_end)
  ps.emit(mark, k_while) |> ignore
}

///|
fn parse_for(ps : ParseState, mark : ParseStreamPosition) -> Unit {
  ps.bump(flags=TRIVIA_FLAG) |> ignore
  parse_iteration_specs(ps)
  parse_block(ps) |> ignore
  bump_closing_token(ps, k_end)
  ps.emit(mark, k_for) |> ignore
}

///|
fn parse_function_like(
  ps : ParseState,
  mark : ParseStreamPosition,
  kind : Kind,
) -> Unit {
  ps.bump(flags=TRIVIA_FLAG) |> ignore
  ps.bump_trivia() |> ignore
  let is_function = kind == k_function
  let sig_mark = ps.position()
  let mut is_anon = false
  let mut needs_parse_call = true
  if !is_function {
    parse_unary_prefix(ps)
    let orig = ps.stream.last_orig_kind()
    if is_initial_reserved_word(ps, orig) {
      ps.emit(sig_mark, k_error, error=Some("invalid macro name")) |> ignore
    }
  } else if ps.peek() == k_sym_u28 {
    let result = parse_function_paren_signature(ps, sig_mark)
    is_anon = result.0
    needs_parse_call = result.1
  } else {
    parse_unary_prefix(ps)
  }
  if !is_anon && is_function {
    let orig = ps.stream.last_orig_kind()
    if is_reserved_word(orig) {
      ps.emit(sig_mark, k_error, error=Some("invalid function name")) |> ignore
    }
  }
  let has_body = true
  if needs_parse_call {
    parse_call_chain(ps, mark)
    let sig_kind = ps.stream.peek_behind().kind
    if (sig_kind == k_identifier || sig_kind == k_var || sig_kind == k_sym_u24) &&
      ps.peek(skip_newlines=Some(true)) == k_end {
      // function f end  ==>  (function f)
      ps.bump(flags=TRIVIA_FLAG, skip_newlines=Some(true)) |> ignore
      ps.emit(mark, kind) |> ignore
      return
    } else if sig_kind == k_macrocall {
      min_supported_version(
        ps,
        mark,
        (1, 12),
        "macro call as function signature",
      )
    } else if sig_kind != k_call {
      ps.emit(sig_mark, k_error, error=Some("Invalid signature in definition"))
      |> ignore
    }
  }
  // Function return type and where clause belong to the signature.
  if is_function && ps.peek() == k_sym_u3a_u3a {
    ps.bump(flags=TRIVIA_FLAG) |> ignore
    parse_call(ps)
    ps.emit(mark, k_sym_u3a_u3a, flags=INFIX_FLAG) |> ignore
  }
  if ps.peek() == k_where {
    parse_where_chain_entry(ps, mark)
  }
  if !has_body {
    ps.emit(mark, kind) |> ignore
    return
  }
  parse_block(ps) |> ignore
  bump_closing_token(ps, k_end)
  ps.emit(mark, kind) |> ignore
}

///|
/// Parse the leading parenthesized part of a function signature. Returns
/// (is_anon_func, needs_parse_call), matching parse_function_signature.
fn parse_function_paren_signature(
  ps : ParseState,
  sig_mark : ParseStreamPosition,
) -> (Bool, Bool) {
  let is_empty_tuple = ps.peek(n=2, skip_newlines=Some(true)) == k_sym_u29
  ps.bump(flags=TRIVIA_FLAG) |> ignore
  let opts = parse_brackets(
    ps,
    k_sym_u29,
    bare_parens=true,
    function_sig_mark=Some(sig_mark),
  )
  let is_anon = opts.is_anon_func
  let needs_parse_call = opts.needs_parse_call
  if is_anon {
    ps.emit(sig_mark, k_tuple, flags=PARENS_FLAG | opts.delim_flags) |> ignore
    if opts.ambiguous_parens {
      ps.emit(
        sig_mark,
        k_error,
        error=Some(
          "Ambiguous signature. Add a trailing comma if this is a 1-argument anonymous function; remove parentheses if this is a macro call acting as function signature.",
        ),
      )
      |> ignore
    }
  } else if is_empty_tuple {
    ps.emit(sig_mark, k_tuple, flags=PARENS_FLAG) |> ignore
  } else {
    ps.emit(sig_mark, k_parens, flags=PARENS_FLAG) |> ignore
  }
  (is_anon, needs_parse_call)
}

///|
fn parse_where_chain_entry(ps : ParseState, mark : ParseStreamPosition) -> Unit {
  let chain_ps = ps.with_options(where_enabled=Some(false))
  while chain_ps.peek() == k_where {
    chain_ps.bump(flags=TRIVIA_FLAG) |> ignore
    chain_ps.bump_trivia() |> ignore
    if chain_ps.peek() == k_sym_u7b {
      let m = chain_ps.position()
      chain_ps.bump(flags=TRIVIA_FLAG) |> ignore
      let cat = parse_cat(
        chain_ps,
        k_sym_u7d,
        end_is_symbol=chain_ps.end_symbol,
      )
      emit_braces(chain_ps, m, cat.kind, cat.flags, cat.dim)
    } else {
      parse_comparison(chain_ps)
    }
    chain_ps.emit(mark, k_where) |> ignore
  }
}

///|
fn parse_struct(
  ps : ParseState,
  mark : ParseStreamPosition,
  mutable : Bool,
) -> Unit {
  if mutable {
    ps.bump(flags=TRIVIA_FLAG) |> ignore
  }
  ps.bump(flags=TRIVIA_FLAG) |> ignore // struct
  parse_subtype_spec(ps)
  parse_block(ps, down=fn(q) { parse_docstring(q, down=parse_struct_field) })
  |> ignore
  bump_closing_token(ps, k_end)
  ps.emit(mark, k_struct, flags=if mutable { MUTABLE_FLAG } else { 0 })
  |> ignore
}

///|
pub fn parse_struct_field(ps : ParseState) -> Unit {
  let mark = ps.position()
  let const_field = ps.peek() == k_const
  if const_field {
    ps.bump(flags=TRIVIA_FLAG) |> ignore
  }
  parse_eq(ps)
  if const_field {
    ps.emit(mark, k_const) |> ignore
    if ps.stream.version < (1, 8) {
      ps.emit(mark, k_error, error=Some("`const` struct field")) |> ignore
    }
  }
}

///|
fn parse_module(
  ps : ParseState,
  mark : ParseStreamPosition,
  kind : Kind,
) -> Unit {
  ps.bump(flags=TRIVIA_FLAG) |> ignore
  if is_reserved_word(ps.peek()) {
    ps.bump(error=Some("Invalid module name")) |> ignore
  } else {
    parse_unary_prefix(ps)
  }
  parse_block(ps, down=parse_public) |> ignore
  bump_closing_token(ps, k_end)
  let flags = if kind == k_baremodule { BARE_MODULE_FLAG } else { 0 }
  ps.emit(mark, k_module, flags~) |> ignore
}

///|
fn parse_try(ps : ParseState, mark : ParseStreamPosition) -> Unit {
  ps.bump(flags=TRIVIA_FLAG) |> ignore
  parse_block(ps) |> ignore
  let mut has_catch = false
  let mut has_finally = false
  ps.bump_trivia() |> ignore
  if ps.peek() == k_catch {
    has_catch = true
    parse_catch(ps)
  }
  ps.bump_trivia() |> ignore
  if ps.peek() == k_else {
    let else_mark = ps.position()
    ps.bump(flags=TRIVIA_FLAG) |> ignore
    parse_block(ps) |> ignore
    if !has_catch {
      ps.emit(else_mark, k_error, error=Some("Expected `catch` before `else`"))
      |> ignore
    }
    if ps.stream.version < (1, 8) {
      ps.emit(
        else_mark,
        k_error,
        error=Some("`else` after `catch` requires Julia 1.8"),
      )
      |> ignore
    }
    ps.emit(else_mark, k_else) |> ignore
  }
  ps.bump_trivia() |> ignore
  if ps.peek() == k_finally {
    let finally_mark = ps.position()
    has_finally = true
    ps.bump(flags=TRIVIA_FLAG) |> ignore
    parse_block(ps) |> ignore
    ps.emit(finally_mark, k_finally) |> ignore
  }
  ps.bump_trivia() |> ignore
  if !has_catch && ps.peek() == k_catch {
    let catch_mark = ps.position()
    parse_catch(ps)
    ps.emit_diagnostic_range(
      catch_mark,
      warning=Some("`catch` after `finally` will execute out of order"),
    )
  }
  let missing_recovery = !has_catch && !has_finally
  if missing_recovery {
    ps.bump_invisible(k_error, flags=TRIVIA_FLAG) |> ignore
  }
  bump_closing_token(ps, k_end)
  ps.emit(mark, k_try) |> ignore
  if missing_recovery {
    ps.emit_diagnostic_range(mark, error=Some("try without catch or finally"))
  }
}

///|
fn parse_catch(ps : ParseState) -> Unit {
  let mark = ps.position()
  ps.bump(flags=TRIVIA_FLAG) |> ignore
  let k = ps.peek()
  if k == k_newline_ws || k == k_sym_u3b || is_closing_token(ps, k) {
    ps.bump_invisible(k_placeholder) |> ignore
  } else {
    let m = ps.position()
    parse_eq_star(ps)
    let behind = ps.stream.peek_behind().kind
    if !(behind == k_identifier || behind == k_var || behind == k_sym_u24) {
      ps.emit(
        m,
        k_error,
        error=Some("a variable name is expected after `catch`"),
      )
      |> ignore
    }
  }
  parse_block(ps) |> ignore
  ps.emit(mark, k_catch) |> ignore
}

///|
fn parse_let(ps : ParseState, mark : ParseStreamPosition) -> Unit {
  ps.bump(flags=TRIVIA_FLAG) |> ignore
  let vars_mark = ps.position()
  if ps.peek() != k_newline_ws && ps.peek() != k_sym_u3b {
    ignore(parse_comma_separated_values(ps, parse_eq_star))
  }
  ps.emit(vars_mark, k_block) |> ignore
  if ps.peek() == k_newline_ws || ps.peek() == k_sym_u3b {
    ps.bump(flags=TRIVIA_FLAG) |> ignore
  }
  parse_block(ps) |> ignore
  bump_closing_token(ps, k_end)
  ps.emit(mark, k_let) |> ignore
}

///|
fn parse_global_local_const(
  ps : ParseState,
  mark : ParseStreamPosition,
  kind : Kind,
) -> Unit {
  ps.bump(flags=TRIVIA_FLAG) |> ignore
  if kind == k_const {
    let scope_k = ps.peek()
    let mut scope_mark : ParseStreamPosition? = None
    if scope_k == k_local || scope_k == k_global {
      scope_mark = Some(ps.position())
      ps.bump(flags=TRIVIA_FLAG) |> ignore
    }
    let had_assignment = parse_global_local_const_vars(ps)
    match scope_mark {
      Some(m) => ps.emit(m, scope_k) |> ignore
      None => ()
    }
    ps.emit(mark, k_const) |> ignore
    if !had_assignment {
      ps.emit(mark, k_error, error=Some("expected assignment after `const`"))
      |> ignore
    }
  } else {
    let mut const_mark : ParseStreamPosition? = None
    if ps.peek() == k_const {
      const_mark = Some(ps.position())
      ps.bump(flags=TRIVIA_FLAG) |> ignore
    }
    let had_assignment = parse_global_local_const_vars(ps)
    match const_mark {
      Some(m) => {
        ps.emit(m, k_const) |> ignore
        if !had_assignment {
          ps.emit(
            mark,
            k_error,
            error=Some("expected assignment after `const`"),
          )
          |> ignore
        }
      }
      None => ()
    }
    ps.emit(mark, kind) |> ignore
  }
}

///|
/// Julia: parse_global_local_const_vars. Returns true for a plain `=`.
fn parse_global_local_const_vars(ps : ParseState) -> Bool {
  let mark = ps.position()
  let n_commas = parse_comma(ps, do_emit=false)
  let (isdot, isassign, t) = peek_dotted_op_token(ps)
  let is_assignment = is_prec_assignment_kind(t.kind) || isassign
  if is_assignment {
    if n_commas >= 1 {
      ps.emit(mark, k_tuple) |> ignore
    }
    parse_assignment_with_initial_ex(ps, mark, fn(q) { ignore(parse_comma(q)) })
  }
  t.kind == k_sym_u3d && !isdot
}

///|
fn _parse_import_export(
  ps : ParseState,
  mark : ParseStreamPosition,
  kind : Kind,
) -> Unit {
  ps.bump(flags=TRIVIA_FLAG) |> ignore
  while !is_nd_resword_closer(ps, ps.peek()) {
    if ps.peek() == k_sym_u2c || ps.peek() == k_sym_u3a {
      ps.bump(flags=TRIVIA_FLAG) |> ignore
    } else {
      parse_atom(ps)
    }
  }
  ps.emit(mark, kind) |> ignore
}

///|
fn parse_abstract_primitive(
  ps : ParseState,
  mark : ParseStreamPosition,
  kind : Kind,
) -> Unit {
  ps.bump(flags=TRIVIA_FLAG) |> ignore
  if ps.peek() == k_type {
    ps.bump(flags=TRIVIA_FLAG) |> ignore
  }
  if kind == k_primitive {
    let inner = ps.with_space_sensitive()
    parse_subtype_spec(inner)
    parse_cond(inner)
  } else {
    parse_subtype_spec(ps)
  }
  // Consume all semicolons/newlines before `end` as trivia.
  bump_semicolon_trivia(ps)
  bump_closing_token(ps, k_end)
  ps.emit(mark, if kind == k_abstract { k_abstract } else { k_primitive })
  |> ignore
}
