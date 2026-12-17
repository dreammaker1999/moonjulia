///|
/// Tests converted from JuliaSyntax test/parser_api.jl.
fn parse_expr_json(
  text : String,
  rule : String,
  context~ : @julia_syntax.ExprContext? = None,
) -> Json {
  let stream = @julia_syntax.ParseStream::new(text)
  ignore(@julia_syntax.parse_bang(stream, rule~))
  let tree = @julia_syntax.build_expr_syntax_tree(stream)
  let ctx = match context {
    Some(c) => c
    None => @julia_syntax.ExprContext::new()
  }
  let json_text = @julia_syntax.syntax_node_to_expr(
    tree,
    stream.text_bytes(),
    context=ctx,
  ).to_json()
  @json.parse(json_text) catch {
    _ => abort("invalid Expr JSON")
  }
}

///|
fn expr_array(json : Json) -> Array[Json] {
  match json {
    Json::Array(a) => a
    _ => []
  }
}

///|
fn expr_string(json : Json) -> String {
  match json {
    Json::String(s) => s
    _ => ""
  }
}

///|
test "parser API entry rules and trivia" {
  // parsestmt(Expr, " x ") == :x
  let stmt = parse_expr_json(" x ", "statement")
  match stmt {
    Json::Array(a) => {
      assert_eq(a.length(), 2)
      assert_eq(expr_string(a[0]), "sym")
      assert_eq(expr_string(a[1]), "x")
    }
    _ => fail("expected symbol")
  }
  // parseatom(Expr, " x ") == :x
  let atom = parse_expr_json(" x ", "atom")
  assert_eq(atom, stmt)
  // parseatom(Expr, "(x)") == :x
  assert_eq(parse_expr_json("(x)", "atom"), stmt)
  let sum = parse_expr_json("x+y", "statement")
  assert_eq(expr_string(expr_array(sum)[1]), "call")
}

///|
test "parser API versions and warnings" {
  // [a ;; b] is an error before 1.7 and ncat afterwards.
  let old = @julia_syntax.ParseStream::new("[a ;; b]", version=(1, 6))
  ignore(@julia_syntax.parse_bang(old, rule="all"))
  let old_tree = @julia_syntax.build_syntax_tree(old)
  let old_sexpr = old_tree.to_sexpr()
  assert_true(
    old.diagnostics().any(fn(d) { d.is_error() }) || old_sexpr.contains("error"),
    msg=old_sexpr,
  )
  let new = @julia_syntax.ParseStream::new("[a ;; b]", version=(1, 7))
  ignore(@julia_syntax.parse_bang(new, rule="all"))
  let tree = @julia_syntax.build_expr_syntax_tree(new)
  let ex = @julia_syntax.syntax_node_to_expr(tree, new.text_bytes())
  let found_ncat = match ex {
    EExpr("ncat", _) => true
    EExpr("toplevel", args) =>
      args.any(fn(a) {
        match a {
          EExpr("ncat", _) => true
          _ => false
        }
      })
    _ => false
  }
  assert_true(found_ncat)

  let import_stream = @julia_syntax.ParseStream::new("import . .A")
  ignore(@julia_syntax.parse_bang(import_stream, rule="statement"))
  assert_true(import_stream.diagnostics().any(fn(d) { !d.is_error() }))
}

///|
test "parser API line numbers and filename" {
  let ctx = @julia_syntax.ExprContext::new(
    filename=Some("foo.jl"),
    first_line=55,
  )
  let ex = parse_expr_json("begin\na\nend", "statement", context=Some(ctx))
  let args = expr_array(ex)
  assert_eq(expr_string(args[1]), "block")
  let body = args
  // ["expr","block",["line",56,"foo.jl"],["sym","a"]]
  let first_line = body[2]
  let line_args = expr_array(first_line)
  assert_eq(expr_string(line_args[0]), "line")
  match line_args[1] {
    Json::Number(n, ..) => assert_eq(n.to_int(), 56)
    _ => fail("expected line number")
  }
  assert_eq(expr_string(line_args[2]), "foo.jl")

  let top = parse_expr_json("a\nb", "all")
  let top_args = expr_array(top)
  assert_eq(expr_string(top_args[1]), "toplevel")
  // Two statements, each preceded by a LineNumberNode with no filename.
  let mut lines = 0
  for a in top_args {
    let arr = expr_array(a)
    if arr.length() > 0 && expr_string(arr[0]) == "line" {
      lines += 1
      match arr[2] {
        Json::Null => ()
        _ => fail("expected no filename")
      }
    }
  }
  assert_eq(lines, 2)
}

///|
test "parser API string index resume" {
  // parsestmt(Expr, "x+y\nz", 1) == (:(x+y), 4)
  let s1 = @julia_syntax.ParseStream::with_start_index("x+y\nz", 1)
  s1.bump_trivia() |> ignore
  ignore(@julia_syntax.parse_bang(s1, rule="statement"))
  assert_eq(s1.next_index(), 4)
  let ex1 = @julia_syntax.syntax_node_to_expr(
    @julia_syntax.build_expr_syntax_tree(s1),
    s1.text_bytes(),
  )
  assert_true(
    match ex1 {
      EExpr("call", _) => true
      _ => false
    },
  )

  // parseatom(Expr, "x+y\nz", 1) == (:x, 2)
  let a1 = @julia_syntax.ParseStream::with_start_index("x+y\nz", 1)
  a1.bump_trivia() |> ignore
  ignore(@julia_syntax.parse_bang(a1, rule="atom"))
  assert_eq(a1.next_index(), 2)

  // parseatom(Expr, "x+y\nz", 5) == (:z, 6)
  let a5 = @julia_syntax.ParseStream::with_start_index("x+y\nz", 5)
  a5.bump_trivia() |> ignore
  ignore(@julia_syntax.parse_bang(a5, rule="atom"))
  assert_eq(a5.next_index(), 6)
  let z = @julia_syntax.syntax_node_to_expr(
    @julia_syntax.build_expr_syntax_tree(a5),
    a5.text_bytes(),
  )
  assert_true(
    match z {
      ESymbol("z") => true
      _ => false
    },
  )

  // Unicode: parsestmt(Expr, SubString("α+x\ny"), 1) consumes bytes 1..4.
  let alpha = @julia_syntax.ParseStream::with_start_index("α+x\ny", 1)
  alpha.bump_trivia() |> ignore
  ignore(@julia_syntax.parse_bang(alpha, rule="statement"))
  assert_eq(alpha.next_index(), 5)

  // parseatom at index 3 of "x+1.0" starts the float and ends at byte 6.
  let f = @julia_syntax.ParseStream::with_start_index("x+1.0", 3)
  f.bump_trivia() |> ignore
  ignore(@julia_syntax.parse_bang(f, rule="atom"))
  assert_eq(f.next_index(), 6)
}

///|
test "tokenize API operator lowering and ranges" {
  let src = "a .+ β"
  let toks = @julia_syntax.output_tokens(src)
  let source = @julia_syntax.SourceBytes::new(src)
  let pairs = toks.map(fn(t) { "\{t.kind().name()}=>\{t.untokenize(source)}" })
  assert_eq(pairs, [
    "Identifier=>a", "Whitespace=> ", ".=>.", "Identifier=>+", "Whitespace=> ", "Identifier=>β",
  ])
  let ops = @julia_syntax.output_tokens(src, operators_as_identifiers=false)
  let op_pairs = ops.map(fn(t) { "\{t.kind().name()}=>\{t.untokenize(source)}" })
  assert_eq(op_pairs, [
    "Identifier=>a", "Whitespace=> ", ".=>.", "+=>+", "Whitespace=> ", "Identifier=>β",
  ])

  let outer = @julia_syntax.output_tokens("outer = 1")
  assert_eq(outer[0].kind(), @julia_syntax.k_identifier)
  let where_ops = @julia_syntax.output_tokens(
    "where = 1",
    operators_as_identifiers=false,
  )
  assert_eq(where_ops[0].kind(), @julia_syntax.k_identifier)
  let sub = @julia_syntax.output_tokens("+₁")
  assert_eq(sub.length(), 1)
  assert_eq(sub[0].kind(), @julia_syntax.k_identifier)
  assert_eq(sub[0].range(), (1, 4))

  // "'\\" tokenizes as quote, invalid escape, and a zero-width error token.
  let bad = @julia_syntax.output_tokens("'\\")
  assert_true(bad.length() >= 2)
  assert_eq(bad[0].kind(), @julia_syntax.k_sym_u27)
  assert_eq(bad[1].kind(), @julia_syntax.k_error_invalid_escape_sequence)
}

///|
test "parser API error recovery trees" {
  let stream = @julia_syntax.ParseStream::new("[a; b, c]")
  ignore(@julia_syntax.parse_bang(stream, rule="all"))
  let tree = @julia_syntax.build_syntax_tree(stream, keep_parens=true)
  let sexpr = tree.to_sexpr()
  // With errors retained, the unexpected comma becomes an error-t trivia
  // marker inside the vcat tree.
  assert_true(sexpr.contains("error"), msg=sexpr)

  let bad_string = @julia_syntax.ParseStream::new("\"\\z\"")
  ignore(@julia_syntax.parse_bang(bad_string, rule="all"))
  let st = @julia_syntax.build_syntax_tree(bad_string)
  assert_true(st.to_sexpr().contains("ErrorInvalidEscapeSequence"))
  let bad_char = @julia_syntax.ParseStream::new("'abc'")
  ignore(@julia_syntax.parse_bang(bad_char, rule="all"))
  assert_true(
    @julia_syntax.build_syntax_tree(bad_char)
    .to_sexpr()
    .contains("ErrorOverLongCharacter"),
  )
  let overflow = @julia_syntax.ParseStream::new("1e1000")
  ignore(@julia_syntax.parse_bang(overflow, rule="all"))
  assert_true(
    @julia_syntax.build_syntax_tree(overflow)
    .to_sexpr()
    .contains("ErrorNumericOverflow"),
  )
}
