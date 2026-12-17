///|
pub struct RecordedParserCase {
  production : String
  input : String
  expected : String?
  regex : Bool
  version : (Int32, Int32)?
}

///|
fn json_field_string(obj : Map[String, Json], key : String) -> String? {
  match obj.get(key) {
    Some(Json::String(value)) => Some(value)
    _ => None
  }
}

///|
fn json_field_bool(obj : Map[String, Json], key : String) -> Bool {
  match obj.get(key) {
    Some(Json::True) => true
    Some(Json::False) => false
    _ => false
  }
}

///|
pub fn parse_recorded_cases(jsonl : String) -> Array[RecordedParserCase] {
  let cases : Array[RecordedParserCase] = []
  for line in jsonl.split("\n") {
    if line.trim().is_empty() {
      continue
    }
    let json = @json.parse(line) catch {
      _ => abort("invalid parser test JSONL")
    }
    guard json is Json::Object(obj) else {
      abort("parser test record is not an object")
    }
    let production = json_field_string(obj, "production").unwrap_or("")
    let input = json_field_string(obj, "input").unwrap_or("")
    let expected = json_field_string(obj, "expected")
    let version = match obj.get("version") {
      Some(Json::Array(a)) if a.length() == 2 =>
        match (a[0], a[1]) {
          (Json::Number(major, ..), Json::Number(minor, ..)) =>
            Some((major.to_int(), minor.to_int()))
          _ => None
        }
      _ => None
    }
    cases.push({
      production,
      input,
      expected,
      regex: json_field_bool(obj, "regex"),
      version,
    })
  }
  cases
}

///|
pub fn run_recorded_case(case : RecordedParserCase) -> String {
  let version = case.version.unwrap_or((1, 6))
  parse_production_syntax(case.input, case.production, version~).to_sexpr()
}
