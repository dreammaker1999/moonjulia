///|
/// Structural equality for parsed JSON values (objects are compared by key).
fn json_value_equal(a : @json.Json, b : @json.Json) -> Bool {
  match (a, b) {
    (@json.Json::Null, @json.Json::Null) => true
    (@json.Json::True, @json.Json::True) => true
    (@json.Json::False, @json.Json::False) => true
    (@json.Json::Number(x, ..), @json.Json::Number(y, ..)) => x == y
    (@json.Json::String(x), @json.Json::String(y)) => x == y
    (@json.Json::Array(xs), @json.Json::Array(ys)) => {
      if xs.length() != ys.length() {
        return false
      }
      let mut i = 0
      while i < xs.length() {
        if !json_value_equal(xs[i], ys[i]) {
          return false
        }
        i += 1
      }
      true
    }
    (@json.Json::Object(xs), @json.Json::Object(ys)) => {
      if xs.length() != ys.length() {
        return false
      }
      for k, x in xs {
        match ys.get(k) {
          Some(y) => if !json_value_equal(x, y) { return false }
          None => return false
        }
      }
      true
    }
    _ => false
  }
}

///|
/// Recorded Expr representations from JuliaSyntax test/expr.jl.
test "recorded JuliaSyntax expr corpus" {
  let path = "testdata/expr_cases.jsonl"
  let text = @fs.read_file_to_string(path) catch {
    _ => fail("missing expr corpus: \{path}")
  }
  let mut case_index = 0
  let mut failures = 0
  for line in text.split("\n") {
    if line.trim().is_empty() {
      continue
    }
    case_index += 1
    let parsed = @json.parse(line) catch {
      _ => {
        failures += 1
        continue
      }
    }
    guard parsed is @json.Json::Object(obj) else {
      failures += 1
      continue
    }
    let input = match obj.get("input") {
      Some(@json.Json::String(s)) => s
      _ => {
        failures += 1
        continue
      }
    }
    let rule = match obj.get("rule") {
      Some(@json.Json::String(s)) => s
      _ => "parseall"
    }
    let version = match obj.get("version") {
      Some(@json.Json::Array(a)) if a.length() == 2 =>
        match (a[0], a[1]) {
          (@json.Json::Number(ma, ..), @json.Json::Number(mi, ..)) =>
            (ma.to_int(), mi.to_int())
          _ => (1, 6)
        }
      _ => (1, 6)
    }
    let expected = match obj.get("expr") {
      Some(e) => e
      None => {
        failures += 1
        continue
      }
    }
    let stream = @julia_syntax.ParseStream::new(input, version~)
    let parse_rule = if rule == "parseatom" {
      "atom"
    } else if rule == "parsestmt" {
      "statement"
    } else {
      "all"
    }
    ignore(@julia_syntax.parse_bang(stream, rule=parse_rule))
    let tree = @julia_syntax.build_expr_syntax_tree(stream)
    let actual_json = @julia_syntax.syntax_node_to_expr(
      tree,
      stream.text_bytes(),
    ).to_json()
    let actual = @json.parse(actual_json) catch {
      _ => {
        failures += 1
        if failures <= 10 {
          eprintln(
            "expr case \{case_index}: invalid actual JSON \{actual_json}",
          )
        }
        continue
      }
    }
    if !json_value_equal(actual, expected) {
      failures += 1
      if failures <= 10 {
        eprintln("expr case \{case_index} \{rule} input=\{input}")
        eprintln("  expected \{expected.stringify()}")
        eprintln("  actual   \{actual_json}")
      }
    }
  }
  assert_eq(failures, 0, msg="expr corpus failures")
  assert_eq(case_index, 236)
}
