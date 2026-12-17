///|
/// Full raw-token differential corpus recorded from JuliaSyntax's
/// test/tokenize.jl (including the generated operator matrix).  Each JSON
/// record contains the input and Julia's [start, end, kind, precedence]
/// tuples; kind names are mapped through Kind::name.
fn token_case_field(obj : Map[String, Json], key : String) -> Json? {
  obj.get(key)
}

///|
fn json_int(value : Json?) -> Int32 {
  match value {
    Some(Json::Number(n, ..)) => n.to_int()
    _ => -1
  }
}

///|
fn token_kind_by_name(name : String) -> @julia_syntax.Kind? {
  // Generated kinds are dense; scan by name to keep the test independent of
  // numeric id changes.
  for value in 0..<=220 {
    let k = @julia_syntax.Kind::from_int(value)
    if k.name() == name {
      return Some(k)
    }
  }
  None
}

///|
test "prime lexing after generic operators" {
  for input in ["a => '-'", "replace(str, '−'=>'-')", "f('−'=>'-')"] {
    let toks = @julia_syntax.tokenize(input)
    let kinds = toks.map(fn(t) { t.kind.name() }).join(",")
    assert_true(kinds.contains("Char"), msg=kinds)
  }
}

///|
test "recorded JuliaSyntax tokenizer corpus" {
  let path = "testdata/token_cases.jsonl"
  let text = @fs.read_file_to_string(path) catch {
    _ => fail("missing token corpus: \{path} (run from moonbit module root)")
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
    let input = match token_case_field(obj, "input") {
      Some(Json::String(s)) => s
      _ => {
        failures += 1
        continue
      }
    }
    let expected_json = match token_case_field(obj, "tokens") {
      Some(Json::Array(a)) => a
      _ => {
        failures += 1
        continue
      }
    }
    let actual = @julia_syntax.tokenize(input)
    if actual.length() != expected_json.length() {
      failures += 1
      if failures <= 5 {
        eprintln(
          "token case \{case_index}: count expected=\{expected_json.length()} actual=\{actual.length()} input=\{input}",
        )
      }
      continue
    }
    for ti in 0..<actual.length() {
      let expected = match expected_json[ti] {
        Json::Object(t) => t
        _ => {
          failures += 1
          break
        }
      }
      let kind_name = match expected.get("kind") {
        Some(Json::String(s)) => s
        _ => ""
      }
      let expected_kind = token_kind_by_name(kind_name)
      let k = actual[ti].kind
      let mismatch = json_int(expected.get("start")) != actual[ti].start ||
        json_int(expected.get("end")) != actual[ti].end ||
        expected_kind is None ||
        expected_kind.unwrap() != k ||
        json_int(expected.get("prec")) != actual[ti].precedence
      if mismatch {
        failures += 1
        if failures <= 5 {
          eprintln(
            "token case \{case_index} #\{ti}: expected [\{Repr(expected.get("start"))}, \{Repr(expected.get("end"))}, \{kind_name}, \{Repr(expected.get("prec"))}] actual [\{actual[ti].start}, \{actual[ti].end}, \{k.name()}, \{actual[ti].precedence}] input=\{input}",
          )
        }
        break
      }
    }
  }
  assert_eq(failures, 0, msg="token corpus failures")
  assert_true(case_index > 5000)
}
