///|
/// Recorded diagnostics from JuliaSyntax test/diagnostics.jl.
test "recorded JuliaSyntax diagnostics corpus" {
  let path = "testdata/diagnostic_cases.jsonl"
  let text = @fs.read_file_to_string(path) catch {
    _ => fail("missing diagnostic corpus: \{path}")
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
    guard parsed is Json::Object(obj) else {
      failures += 1
      continue
    }
    let input = match obj.get("input") {
      Some(Json::String(s)) => s
      _ => {
        failures += 1
        continue
      }
    }
    let rule = match obj.get("rule") {
      Some(Json::String(s)) => s
      _ => "all"
    }
    let version = match obj.get("version") {
      Some(Json::Array(a)) if a.length() == 2 =>
        match (a[0], a[1]) {
          (Json::Number(ma, ..), Json::Number(mi, ..)) =>
            (ma.to_int(), mi.to_int())
          _ => (1, 6)
        }
      _ => (1, 6)
    }
    let only_first = match obj.get("only_first") {
      Some(Json::True) => true
      _ => false
    }
    let stream = @julia_syntax.ParseStream::new(input, version~)
    ignore(@julia_syntax.parse_bang(stream, rule~))
    let actual = stream.diagnostics()
    let expected = match obj.get("diagnostics") {
      Some(Json::Array(a)) => a
      _ => []
    }
    let expected_count = if only_first && expected.length() > 1 {
      1
    } else {
      expected.length()
    }
    let actual_count = if only_first && actual.length() > 1 {
      1
    } else {
      actual.length()
    }
    if actual_count != expected_count {
      failures += 1
      if failures <= 10 {
        eprintln(
          "diag case \{case_index}: count expected=\{expected_count} actual=\{actual_count} input=\{input}",
        )
      }
      continue
    }
    for di in 0..<expected_count {
      let e = match expected[di] {
        Json::Object(d) => d
        _ => {
          failures += 1
          break
        }
      }
      let a = actual[di]
      let expected_first = match e.get("first") {
        Some(Json::Number(n, ..)) => n.to_int() - 1
        _ => -1
      }
      let expected_last = match e.get("last") {
        Some(Json::Number(n, ..)) => n.to_int() - 1
        _ => -1
      }
      let expected_message = match e.get("message") {
        Some(Json::String(s)) => s
        _ => ""
      }
      let expected_level = match e.get("level") {
        Some(Json::String(s)) => s
        _ => "error"
      }
      let actual_level = if a.is_error() { "error" } else { "warning" }
      if a.first_byte() != expected_first ||
        a.last_byte() != expected_last ||
        a.message() != expected_message ||
        actual_level != expected_level {
        failures += 1
        if failures <= 10 {
          eprintln(
            "diag case \{case_index} #\{di}: expected [\{expected_first},\{expected_last},\{expected_level},\{expected_message}]",
          )
          eprintln(
            "  actual [\{a.first_byte()},\{a.last_byte()},\{actual_level},\{a.message()}]",
          )
        }
        break
      }
    }
  }
  assert_eq(failures, 0, msg="diagnostic corpus failures")
  assert_eq(case_index, 105)
}
