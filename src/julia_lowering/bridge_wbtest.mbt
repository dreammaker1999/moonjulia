///|
fn source_value(source : String) -> @expr.Value raise {
  match parse_source_value(source) {
    Some(value) => last_statement(value)
    None => fail("parse failed: " + source)
  }
}

///|
test "bridge preserves char bytes" {
  match source_value("'a'") {
    @expr.Value::Char(bits) => assert_eq(bits, 0x61000000U)
    other => fail("expected Char, got " + @expr.serialize(other))
  }
  match source_value("'\\xc0\\xa0'") {
    @expr.Value::Char(bits) => assert_eq(bits, 0xC0A00000U)
    other => fail("expected invalid UTF-8 Char, got " + @expr.serialize(other))
  }
}

///|
test "bridge preserves utf8 string bytes" {
  let value = source_value("\"\\xce\\xb1\"")
  match value {
    @expr.Value::Str(text) => assert_eq(text, "α")
    other => fail("expected UTF-8 String, got " + @expr.serialize(other))
  }
}

///|
test "bridge preserves invalid string bytes" {
  let value = source_value("\"\\xc0\"")
  match value {
    @expr.Value::Str(text) =>
      assert_eq(text, (0xF00C0).unsafe_to_char().to_string())
    other => fail("expected raw byte String, got " + @expr.serialize(other))
  }
}

///|
test "bridge preserves numeric values" {
  match source_value("0xff") {
    @expr.Value::UInt8(value) => assert_eq(value.to_int(), 255)
    other => fail("expected UInt8, got " + @expr.serialize(other))
  }
  match source_value("0x1p2") {
    @expr.Value::Float64(value) => assert_eq(value, 4.0)
    other => fail("expected hex Float64, got " + @expr.serialize(other))
  }
  match source_value("1.5f0") {
    @expr.Value::Float32(value) => assert_eq(value.to_double(), 1.5)
    other => fail("expected Float32, got " + @expr.serialize(other))
  }
}
