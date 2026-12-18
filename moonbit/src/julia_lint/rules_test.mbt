///|
test "break and continue outside loops" {
  expect_rule("break\n", "break-outside-loop")
  expect_rule("continue\n", "break-outside-loop")
  expect_rule("function f()\n  break\nend\n", "break-outside-loop")
  expect_rule("module M\n  continue\nend\n", "break-outside-loop")
  expect_no_rule("for i in 1:3\n  break\nend\n", "break-outside-loop")
  expect_no_rule("while true\n  continue\nend\n", "break-outside-loop")
  expect_rule(
    "for i in 1:3\n  f = () -> begin\n    break\n  end\nend\n", "break-outside-loop",
  )
}

///|
test "constant conditions only report reliable forms" {
  expect_rule("if true\nend\n", "constant-condition")
  expect_rule("if c\nelseif true\nend\n", "constant-condition")
  expect_rule("while false\nend\n", "constant-condition")
  expect_rule("x = a && false\n", "constant-condition")
  expect_no_rule("while true\n  break\nend\n", "constant-condition")
  expect_no_rule("if x\nend\n", "constant-condition")
  expect_no_rule("x = a && b\n", "constant-condition")
}

///|
test "assignment in parenthesized condition and safe fix" {
  let finding = expect_single("if (x = 5)\nend\n", "assignment-in-condition")
  assert_eq(finding.start, 4)
  assert_eq(finding.end, 9)
  match finding.fix {
    Some(edit) => {
      assert_eq(edit.start, 6)
      assert_eq(edit.end, 7)
      assert_eq(edit.replacement, "==")
      assert_eq(edit.applicability, @julia_lint.FixApplicability::Safe)
    }
    None => fail("expected assignment fix")
  }
  expect_rule("while (x = f())\nend\n", "assignment-in-condition")
  expect_no_rule("if x == 5\nend\n", "assignment-in-condition")
  expect_no_rule("x = 5\n", "assignment-in-condition")
}

///|
test "duplicate positional and keyword arguments" {
  expect_rule("function f(x, x)\nend\n", "duplicate-argument")
  expect_rule("function f(; k = 1, k = 2)\nend\n", "duplicate-argument")
  expect_rule("f(x, x) = x\n", "duplicate-argument")
  expect_no_rule("function f(x, y)\nend\n", "duplicate-argument")
  expect_no_rule("function f(x; y = x)\nend\n", "duplicate-argument")
  expect_no_rule("function f(::Int, ::Int)\nend\n", "duplicate-argument")
  expect_no_rule("function f(x::Int, y::Int)\nend\n", "duplicate-argument")
}

///|
test "duplicate call keyword arguments" {
  expect_rule("f(a = 1, a = 2)\n", "duplicate-keyword-argument")
  expect_rule("f(; a = 1, a = 2)\n", "duplicate-keyword-argument")
  expect_no_rule("f(a = 1, b = 2)\n", "duplicate-keyword-argument")
  expect_no_rule("f(x, x)\n", "duplicate-keyword-argument")
  expect_no_rule(
    "function f(a = 1, a = 2)\nend\n", "duplicate-keyword-argument",
  )
}

///|
test "nothing comparisons and operator edits" {
  let eq = expect_single("x == nothing\n", "nothing-comparison")
  assert_eq(eq.severity, @julia_lint.Severity::Error)
  match eq.fix {
    Some(edit) => {
      assert_eq(edit.replacement, "===")
      assert_eq(edit.applicability, @julia_lint.FixApplicability::Safe)
    }
    None => fail("expected =/== fix")
  }
  let ne = expect_single("nothing != x\n", "nothing-comparison")
  match ne.fix {
    Some(edit) => assert_eq(edit.replacement, "!==")
    None => fail("expected !== fix")
  }
  expect_no_rule("x === nothing\n", "nothing-comparison")
  expect_no_rule("x !== nothing\n", "nothing-comparison")
}

///|
test "missing comparisons preserve non-identity operators" {
  let finding = expect_single("x == missing\n", "missing-comparison")
  match finding.fix {
    Some(edit) => {
      assert_eq(edit.replacement, "ismissing(x)")
      assert_eq(edit.applicability, @julia_lint.FixApplicability::Unsafe)
    }
    None => fail("expected ismissing fix")
  }
  let ne = expect_single("missing != value\n", "missing-comparison")
  match ne.fix {
    Some(edit) => assert_eq(edit.replacement, "!ismissing(value)")
    None => fail("expected negated ismissing fix")
  }
  let lt = expect_single("x < missing\n", "missing-comparison")
  assert_true(lt.fix is None)
  expect_no_rule("x === missing\n", "missing-comparison")
}

///|
test "unreachable statements after definite exits" {
  expect_rule("function f()\n  return 1\n  x = 2\nend\n", "unreachable-code")
  expect_rule(
    "function g()\n  if c\n    return 1\n  else\n    throw(ErrorException(\"x\"))\n  end\n  y = 3\nend\n",
    "unreachable-code",
  )
  expect_no_rule(
    "function h()\n  if c\n    return 1\n  end\n  y = 3\nend\n", "unreachable-code",
  )
  expect_no_rule(
    "function f()\n  if c\n    return 1\n  else\n    return 2\n  end\nend\n", "unreachable-code",
  )
}

///|
test "unused bindings stay conservative around closures and reassignment" {
  let finding = expect_single("function f()\n  x = 1\nend\n", "unused-binding")
  assert_eq(finding.start, 15)
  assert_eq(finding.end, 16)
  expect_no_rule("function f()\n  x = 1\n  return x\nend\n", "unused-binding")
  expect_no_rule(
    "function f()\n  x = 1\n  g = () -> x\nend\n", "unused-binding",
  )
  expect_no_rule("x = 1\n", "unused-binding")
  expect_no_rule("function f()\n  _x = 1\nend\n", "unused-binding")
  expect_no_rule("function f()\n  x = 1\n  x = 2\nend\n", "unused-binding")
}
