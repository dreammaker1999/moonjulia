///|
/// Julia test/parse_stream.jl `parse_sexpr`: manually emit a paren tree from
/// an S-expression, marking parentheses as trivia (as the test helper does).
fn parse_sexpr_stream(code : String) -> ParseState {
  let stream = ParseStream::new(code)
  let ps = ParseState::new(stream)
  let stack : Array[ParseStreamPosition] = []
  let mut done = false
  while !done {
    let k = ps.peek()
    if k == k_sym_u28 {
      stack.push(ps.position())
      ignore(ps.bump(flags=TRIVIA_FLAG))
    } else if k == k_sym_u29 {
      let mark = stack.pop()
      match mark {
        Some(m) => {
          ignore(ps.bump(flags=TRIVIA_FLAG))
          ignore(ps.emit(m, k_parens))
        }
        None => {
          ignore(ps.bump(error=Some("Mismatched `)` with no opening `(`")))
          done = true
        }
      }
    } else if k == k_identifier || k == k_integer {
      ignore(ps.bump())
    } else if k == k_newline_ws {
      ignore(ps.bump(flags=TRIVIA_FLAG))
    } else if k == k_end_marker {
      done = true
    } else {
      ignore(ps.bump(error=Some("Unexpected token")))
    }
  }
  ps
}

///|
fn pos(byte : Int32, node : Int32) -> ParseStreamPosition {
  { byte_index: byte, node_index: node, }
}

///|
test "ParseStream manual emit/bump event sequence" {
  let code = "for i = 1:10\n    xx[i] + 2\n    # hi\n    yy\nend\n"
  let st = ParseStream::new(code)
  let ps = ParseState::new(st)
  let p1 = ps.position()
  assert_eq(ps.peek(), k_for)
  ignore(ps.bump(flags=TRIVIA_FLAG))
  let p2 = ps.position()
  assert_eq(ps.peek(), k_identifier)
  ignore(ps.bump())
  assert_eq(ps.peek(), k_sym_u3d)
  ignore(ps.bump(flags=TRIVIA_FLAG))
  let p3 = ps.position()
  assert_eq(ps.peek(), k_integer)
  ignore(ps.bump())
  assert_eq(ps.peek(), k_sym_u3a)
  ignore(ps.bump())
  assert_eq(ps.peek(), k_integer)
  ignore(ps.bump())
  ignore(ps.emit(p3, k_call, flags=INFIX_FLAG))
  ignore(ps.emit(p2, k_sym_u3d))
  assert_eq(ps.peek(), k_newline_ws)
  ignore(ps.bump(flags=TRIVIA_FLAG))
  let p4 = ps.position()
  let p5 = ps.position()
  let p6 = ps.position()
  assert_eq(ps.peek(), k_identifier)
  ignore(ps.bump())
  assert_eq(ps.peek(), k_sym_u5b)
  ignore(ps.bump(flags=TRIVIA_FLAG))
  assert_eq(ps.peek(), k_identifier)
  ignore(ps.bump())
  assert_eq(ps.peek(), k_sym_u5d)
  ignore(ps.bump(flags=TRIVIA_FLAG))
  ignore(ps.emit(p6, k_ref))
  assert_eq(ps.peek(), k_sym_u2b)
  ignore(ps.bump())
  assert_eq(ps.peek(), k_integer)
  ignore(ps.bump())
  ignore(ps.emit(p5, k_call, flags=INFIX_FLAG))
  assert_eq(ps.peek(), k_newline_ws)
  ignore(ps.bump(flags=TRIVIA_FLAG))
  assert_eq(ps.peek(), k_newline_ws)
  ignore(ps.bump(flags=TRIVIA_FLAG))
  assert_eq(ps.peek(), k_identifier)
  ignore(ps.bump())
  ignore(ps.emit(p4, k_block))
  assert_eq(ps.peek(), k_newline_ws)
  ignore(ps.bump(flags=TRIVIA_FLAG))
  ignore(ps.bump(flags=TRIVIA_FLAG))
  ignore(ps.emit(p1, k_for))
  assert_eq(ps.peek(), k_newline_ws)
  ignore(ps.bump(flags=TRIVIA_FLAG))
  ignore(ps.emit(p1, k_toplevel))
  let green = build_green_tree(st)
  assert_eq(green.kind(), k_toplevel)
}

///|
test "ParseStream incomplete do does not underflow" {
  for text in ["do", "do ", " do", "do\n"] {
    let stream = ParseStream::new(text)
    ignore(parse_bang(stream, rule="all"))
    // Reaching EOF with diagnostics and without crashing is the regression.
    assert_true(stream.at_end(), msg=text)
  }
}

///|
test "ParseStream first/last child positions" {
  let ps = parse_sexpr_stream("((a b) c)")
  let root = ps.position()
  let child1 = first_child_position(ps, root)
  assert_eq(child1, pos(7, 8))
  assert_eq(first_child_position(ps, child1), pos(4, 4))
  assert_eq(last_child_position(ps, root), pos(9, 10))
  assert_eq(last_child_position(ps, child1), pos(6, 6))

  let ps = parse_sexpr_stream("( (a b) c)")
  let root = ps.position()
  let child1 = first_child_position(ps, root)
  assert_eq(child1, pos(8, 9))
  assert_eq(first_child_position(ps, child1), pos(5, 5))
  assert_eq(last_child_position(ps, root), pos(10, 11))
  assert_eq(last_child_position(ps, child1), pos(7, 7))

  let ps = parse_sexpr_stream("(a (b c))")
  let root = ps.position()
  assert_eq(first_child_position(ps, root), pos(3, 3))
  let child2 = last_child_position(ps, root)
  assert_eq(child2, pos(9, 10))
  assert_eq(first_child_position(ps, child2), pos(6, 6))
  assert_eq(last_child_position(ps, child2), pos(8, 8))

  let ps = parse_sexpr_stream("( a (b c))")
  let root = ps.position()
  assert_eq(first_child_position(ps, root), pos(4, 4))
  let child2 = last_child_position(ps, root)
  assert_eq(child2, pos(10, 11))
  assert_eq(first_child_position(ps, child2), pos(7, 7))
  assert_eq(last_child_position(ps, child2), pos(9, 9))

  let ps = parse_sexpr_stream("a (b c)")
  let root = ps.position()
  assert_eq(first_child_position(ps, root), pos(5, 5))
  assert_eq(last_child_position(ps, root), pos(7, 7))

  let ps = parse_sexpr_stream("(a) (b c)")
  let root = ps.position()
  assert_eq(first_child_position(ps, root), pos(7, 8))
  assert_eq(last_child_position(ps, root), pos(9, 10))

  let ps = parse_sexpr_stream("(() ())")
  let root = ps.position()
  assert_eq(first_child_position(ps, root), pos(4, 5))
  assert_eq(last_child_position(ps, root), pos(7, 9))
}
