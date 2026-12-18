///|
pub fn parse_import_atsym(ps : ParseState, allow_quotes~ : Bool = true) -> Unit {
  ps.bump_trivia() |> ignore
  if ps.peek() == k_sym_u40 {
    let mark = ps.position()
    ps.bump(flags=TRIVIA_FLAG) |> ignore
    parse_macro_name(ps)
    ps.emit(mark, k_macro_name) |> ignore
  } else {
    let mark = ps.position()
    if allow_quotes &&
      ps.peek() == k_sym_u3a &&
      !is_closing_token(ps, ps.peek(n=2)) {
      ps.emit_diagnostic(warning=Some("quoting with `:` is not required here"))
    }
    parse_unary_prefix(ps)
    let mut pos = ps.position()
    let mut warn_parens = false
    let mut b = ps.stream.peek_behind(pos=Some(pos))
    if b.kind == k_parens {
      match first_child_position_opt(ps, pos) {
        Some(p) => pos = p
        None => ()
      }
      warn_parens = true
    }
    b = ps.stream.peek_behind(pos=Some(pos))
    if allow_quotes && b.kind == k_quote {
      match first_child_position_opt(ps, pos) {
        Some(p) => pos = p
        None => ()
      }
      b = ps.stream.peek_behind(pos=Some(pos))
      if b.kind == k_parens {
        match first_child_position_opt(ps, pos) {
          Some(p) => pos = p
          None => ()
        }
        warn_parens = true
      }
    }
    b = ps.stream.peek_behind(pos=Some(pos))
    let is_leaf = is_output_leaf_at(ps, pos)
    let ok = (is_leaf && (b.kind == k_identifier || is_operator_kind(b.kind))) ||
      (
        !is_leaf &&
        (b.kind == k_sym_u24 || b.kind == k_var || b.kind == k_dots_identifier)
      )
    if warn_parens && b.kind != k_dots_identifier {
      ps.emit_diagnostic_range(
        mark,
        warning=Some("parentheses are not required here"),
      )
    }
    if !ok {
      ps.emit(mark, k_error, error=Some("expected identifier")) |> ignore
    }
  }
}

///|
/// First non-trivia child position, or None.
fn first_child_position_opt(
  ps : ParseState,
  pos : ParseStreamPosition,
) -> ParseStreamPosition? {
  let p = first_child_position(ps, pos)
  if p.node_index <= 0 {
    None
  } else {
    Some(p)
  }
}

///|
/// Whether the output node at `pos` is a terminal.
fn is_output_leaf_at(ps : ParseState, pos : ParseStreamPosition) -> Bool {
  let i = pos.node_index - 1
  if i < 0 || i >= ps.stream.output_nodes().length() {
    return true
  }
  ps.stream.output_nodes()[i].is_terminal()
}

///|
pub fn parse_import_path(ps : ParseState) -> Unit {
  let mark = ps.position()
  ps.bump_trivia() |> ignore
  let mut first_dot = true
  while ps.peek() == k_sym_u2e {
    let t = ps.peek_token()
    if !first_dot && ps.stream.preceding_whitespace(t) {
      ps.emit_diagnostic(
        whitespace=true,
        warning=Some("space between dots in import path"),
      )
    }
    ps.bump() |> ignore
    first_dot = false
  }
  parse_import_atsym(ps, allow_quotes=false)
  let mut done = false
  while !done {
    let t = ps.peek_token()
    if t.kind == k_sym_u2e {
      let next_tok = ps.stream.peek_full_token(n=2)
      if is_operator_kind(next_tok.kind) &&
        !(next_tok.kind == k_sym_u2e && ps.peek(n=3) == k_sym_u2e) &&
        ps.stream.preceding_whitespace(t) {
        ps.emit_diagnostic(
          whitespace=true,
          warning=Some("space between dots in import path"),
        )
      } else if !is_operator_kind(next_tok.kind) {
        bump_disallowed_space(ps)
      }
      ps.bump(flags=TRIVIA_FLAG) |> ignore
      parse_import_atsym(ps)
    } else if t.kind == k_newline_ws ||
      t.kind == k_sym_u3b ||
      t.kind == k_sym_u2c ||
      t.kind == k_sym_u3a ||
      t.kind == k_end_marker {
      done = true
    } else {
      done = true
    }
  }
  ps.emit(mark, k_importpath) |> ignore
}

///|
pub fn parse_import(
  ps : ParseState,
  word~ : Kind = k_import,
  has_prefix~ : Bool = false,
) -> Bool {
  let mark = ps.position()
  parse_import_path(ps)
  if ps.peek() == k_as {
    ps.bump(flags=TRIVIA_FLAG) |> ignore
    parse_import_atsym(ps, allow_quotes=false)
    ps.emit(mark, k_as) |> ignore
    if (word == k_using && !has_prefix) || ps.stream.version < (1, 6) {
      ps.emit(
        mark,
        k_error,
        error=Some(
          "`using` with `as` renaming requires a `:` and context module",
        ),
      )
      |> ignore
    }
    true
  } else {
    false
  }
}

///|
pub fn parse_imports(
  ps : ParseState,
  mark : ParseStreamPosition,
  word : Kind,
) -> Unit {
  ps.bump(flags=TRIVIA_FLAG) |> ignore
  let emark = ps.position()
  let initial_as = parse_import(ps, word~, has_prefix=false)
  let t = ps.peek_token()
  let mut has_prefix = false
  let mut has_comma = false
  if t.kind == k_sym_u3a && !ps.stream.preceding_whitespace(t) {
    ps.bump(flags=TRIVIA_FLAG) |> ignore
    has_prefix = true
    if initial_as {
      ps.emit(emark, k_error, error=Some("`as` before `:` in import/using"))
      |> ignore
    }
  } else if t.kind == k_sym_u2c {
    ps.bump(flags=TRIVIA_FLAG) |> ignore
    has_comma = true
  }
  if has_prefix || has_comma {
    let mut done = false
    while !done {
      parse_import(ps, word~, has_prefix~) |> ignore
      if ps.peek() == k_sym_u2c {
        ps.bump(flags=TRIVIA_FLAG) |> ignore
      } else {
        done = true
      }
    }
    if ps.peek() == k_sym_u3a {
      let emark2 = ps.position()
      ps.bump(flags=TRIVIA_FLAG) |> ignore
      let mut more = true
      while more {
        parse_import(ps, word~, has_prefix~) |> ignore
        if ps.peek() == k_sym_u2c {
          ps.bump(flags=TRIVIA_FLAG) |> ignore
        } else {
          more = false
        }
      }
      ps.emit(
        emark2,
        k_error,
        flags=TRIVIA_FLAG,
        error=Some("`:` can only be used when importing a single module"),
      )
      |> ignore
    }
  }
  if has_prefix {
    ps.emit(mark, k_sym_u3a) |> ignore
  }
  ps.emit(mark, word) |> ignore
}
