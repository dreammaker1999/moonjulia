///|
/// MoonBit 测试执行器的回归测试。
test "julia_test: arithmetic and comparisons" {
  let r = run_source(
    "x = 1 + 2\n@test x == 3\n@test 2 * 4 == 8\n@test 10 - 3 == 7\n",
  )
  assert_eq(r.passed, 3)
  assert_eq(r.failed, 0)
}

///|
test "julia_test: function definitions and testset" {
  let r = run_source(
    "function add(a, b)\n  return a + b\nend\n@testset \"arith\" begin\n  @test add(1, 2) == 3\n  @test add(10, 5) == 15\nend\n@test add(4, 4) == 8\n",
  )
  assert_eq(r.passed, 3)
  assert_eq(r.failed, 0)
}

///|
test "julia_test: if/else and for loop" {
  let r = run_source(
    "function max2(a, b)\n  if a > b\n    return a\n  else\n    return b\n  end\nend\n@test max2(3, 7) == 7\ns = 0\nfor i in 1:5\n  s = s + i\nend\n@test s == 15\n",
  )
  assert_eq(r.passed, 2)
  assert_eq(r.failed, 0)
}

///|
test "julia_test: failure detection" {
  let r = run_source("@test 1 + 1 == 3\n@test 2 == 2\n")
  assert_eq(r.passed, 1)
  assert_eq(r.failed, 1)
}

///|
test "julia_test: operator precedence via parse tree" {
  let r = run_source("@test 2 + 3 * 4 == 14\n")
  assert_eq(r.passed, 1)
  assert_eq(r.failed, 0)
}

///|
test "julia_test: scale 100 asserts" {
  let mut src = "@testset \"s\" begin\n"
  for i in 1..<=100 {
    src += "  @test \{i} + \{i} == \{2 * i}\n"
  }
  src += "end\n"
  let r = run_source(src)
  assert_eq(r.passed, 100)
  assert_eq(r.failed, 0)
}

///|
test "julia_test: unsupported array comparison fails" {
  let r = run_source("@test [1, 2] == [3, 4]\n")
  assert_eq(r.passed, 0)
  assert_eq(r.failed, 1)
  assert_true(r.failures[0].contains("unsupported syntax"))
}

///|
test "julia_test: unknown function fails" {
  let r = run_source("@test missing_fn(1) == 1\n")
  assert_eq(r.passed, 0)
  assert_eq(r.failed, 1)
  assert_true(r.failures[0].contains("unknown function"))
}

///|
test "julia_test: unsupported mixed-type ordering fails" {
  let r = run_source("@test \"a\" >= 1\n")
  assert_eq(r.passed, 0)
  assert_eq(r.failed, 1)
  assert_true(r.failures[0].contains("unsupported operation"))
}
