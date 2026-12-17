///|
test "recorded JuliaSyntax parser smoke cases" {
  let jsonl =
    #|{"production":"parse_toplevel","input":"x + 1","expected":"(toplevel (call-i x + 1))","regex":false}
    #|{"production":"parse_eq","input":"f(x) = x^2 + 1","expected":"(function-= (call f x) (call-i (call-i x ^ 2) + 1))","regex":false}
    #|{"production":"parse_call","input":"f(a, b=2)","expected":"(call f a (= b 2))","regex":false}
  let cases = @julia_syntax.parse_recorded_cases(jsonl)
  assert_eq(cases.length(), 3)
  for case in cases {
    let actual = @julia_syntax.run_recorded_case(case)
    assert_eq(actual, case.expected.unwrap_or(""))
  }
}

///|
test "recorded JuliaSyntax parser corpus" {
  let path = "testdata/parser_cases.jsonl"
  let text = @fs.read_file_to_string(path) catch {
    _ => fail("missing parser corpus: \{path} (run from moonbit module root)")
  }
  let cases = @julia_syntax.parse_recorded_cases(text)
  let mut failures = 0
  for i, case in cases {
    let expected = case.expected.unwrap_or("")
    if expected.is_empty() {
      continue
    }
    let actual = @julia_syntax.run_recorded_case(case)
    if actual != expected {
      failures += 1
      if failures <= 10 {
        eprintln("parser case \{i + 1} \{case.production} input=\{case.input}")
        eprintln("  expected \{expected}")
        eprintln("  actual   \{actual}")
      }
    }
  }
  assert_eq(failures, 0, msg="parser corpus failures")
  assert_true(cases.length() > 900)
}

///|
/// Julia test/parser.jl "Unicode normalization in tree conversion".
test "unicode normalization in tree conversion" {
  let cases = [
    ("parse_eq", "\u{025B}\u{00B5}()", "(call \u{03B5}\u{03BC})"),
    (
      "parse_eq", "@\u{025B}\u{00B5}", "(macrocall (macro_name \u{03B5}\u{03BC}))",
    ),
    (
      "parse_eq", "\u{025B}\u{00B5}\"\"", "(macrocall @\u{03B5}\u{03BC}_str (string-r \"\"))",
    ),
    (
      "parse_eq", "\u{025B}\u{00B5}``", "(macrocall @\u{03B5}\u{03BC}_cmd (cmdstring-r \"\"))",
    ),
  ]
  for (production, input, expected) in cases {
    let actual = @julia_syntax.parse_production_syntax(input, production).to_sexpr()
    assert_eq(actual, expected, msg=input)
  }
  assert_eq(
    @julia_syntax.parse_production_syntax("a \u{00B7} b", "parse_eq").to_sexpr(),
    "(call-i a \u{22C5} b)",
  )
  assert_eq(
    @julia_syntax.parse_production_syntax("a \u{0387} b", "parse_eq").to_sexpr(),
    "(call-i a \u{22C5} b)",
  )
  assert_eq(
    @julia_syntax.parse_production_syntax("a \u{2212} b", "parse_expr").to_sexpr(),
    "(call-i a - b)",
  )
  assert_eq(
    @julia_syntax.parse_production_syntax("a \u{2212}= b", "parse_eq").to_sexpr(),
    "(op= a - b)",
  )
  assert_eq(
    @julia_syntax.parse_production_syntax("a .\u{2212}= b", "parse_eq").to_sexpr(),
    "(.op= a - b)",
  )
}
