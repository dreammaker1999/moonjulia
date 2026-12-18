///|
/// Tests converted from JuliaSyntax test/literal_parsing.jl.
fn integer_type(text : String, kind : @julia_syntax.Kind) -> String {
  match @julia_syntax.parse_integer_literal(text, kind) {
    IntegerValue(_, ty) => ty
    _ => "?"
  }
}

///|
fn integer_value(text : String, kind : @julia_syntax.Kind) -> String {
  match @julia_syntax.parse_integer_literal(text, kind) {
    IntegerValue(v, _) => v
    _ => "?"
  }
}

///|
test "integer literal type selection" {
  // Signed integers: Int64, Int128, BigInt thresholds.
  assert_eq(integer_type("1", @julia_syntax.k_integer), "Int64")
  assert_eq(integer_type("2147483647", @julia_syntax.k_integer), "Int64")
  assert_eq(
    integer_type("9223372036854775807", @julia_syntax.k_integer),
    "Int64",
  )
  assert_eq(
    integer_type("9223372036854775808", @julia_syntax.k_integer),
    "Int128",
  )
  assert_eq(
    integer_type(
      "170141183460469231731687303715884105727", @julia_syntax.k_integer,
    ),
    "Int128",
  )
  assert_eq(
    integer_type(
      "170141183460469231731687303715884105728", @julia_syntax.k_integer,
    ),
    "BigInt",
  )

  // HexInt uses digit-count buckets (leading zeros included).
  let hex_cases = [
    ("0xff", "UInt8"),
    ("0x100", "UInt16"),
    ("0xffff", "UInt16"),
    ("0x10000", "UInt32"),
    ("0xffffffff", "UInt32"),
    ("0x100000000", "UInt64"),
    ("0xffffffffffffffff", "UInt64"),
    ("0x10000000000000000", "UInt128"),
    ("0xffffffffffffffffffffffffffffffff", "UInt128"),
    ("0x100000000000000000000000000000000", "BigInt"),
    ("0x00", "UInt8"),
    ("0x000", "UInt16"),
    ("0x0000", "UInt16"),
    ("0x00000", "UInt32"),
    ("0x00000000", "UInt32"),
    ("0x000000000", "UInt64"),
    ("0x0000000000000000", "UInt64"),
    ("0x00000000000000000", "UInt128"),
    ("0x00000000000000000000000000000000", "UInt128"),
    ("0x000000000000000000000000000000000", "BigInt"),
  ]
  for (text, ty) in hex_cases {
    assert_eq(integer_type(text, @julia_syntax.k_hex_int), ty, msg=text)
  }

  let bin_cases = [
    ("0b11111111", "UInt8"),
    ("0b100000000", "UInt16"),
    ("0b1111111111111111", "UInt16"),
    ("0b10000000000000000", "UInt32"),
    ("0b11111111111111111111111111111111", "UInt32"),
    ("0b100000000000000000000000000000000", "UInt64"),
  ]
  for (text, ty) in bin_cases {
    assert_eq(integer_type(text, @julia_syntax.k_bin_int), ty, msg=text)
  }

  let oct_cases = [
    ("0o377", "UInt8"),
    ("0o400", "UInt16"),
    ("0o177777", "UInt16"),
    ("0o200000", "UInt32"),
    ("0o37777777777", "UInt32"),
    ("0o40000000000", "UInt64"),
    ("0o1777777777777777777777", "UInt64"),
    ("0o2000000000000000000000", "UInt128"),
    ("0o3777777777777777777777777777777777777777777", "UInt128"),
    ("0o4000000000000000000000000000000000000000000", "BigInt"),
    ("0o000", "UInt8"),
    ("0o0000", "UInt16"),
  ]
  for (text, ty) in oct_cases {
    assert_eq(integer_type(text, @julia_syntax.k_oct_int), ty, msg=text)
  }

  // Underscore separators and Unicode minus.
  assert_eq(integer_value("10_000", @julia_syntax.k_integer), "10000")
  assert_eq(integer_value("−10", @julia_syntax.k_integer), "-10")
  assert_eq(integer_value("0xff_ff", @julia_syntax.k_hex_int), "65535")
  assert_eq(integer_value("0b1111_1111", @julia_syntax.k_bin_int), "255")
  assert_eq(integer_value("0o177_777", @julia_syntax.k_oct_int), "65535")
}

///|
test "julia string unescaping" {
  // Newline normalization and ordinary escapes.
  assert_eq(@julia_syntax.decode_julia_escapes("a\nb\rc\r\nd"), "a\nb\nc\nd")
  assert_eq(
    @julia_syntax.decode_julia_escapes("\\n\\t\\r\\e\\b\\f\\v\\a"),
    "\n\t\r\u001b\b\u000c\u000b\u0007",
  )
  assert_eq(@julia_syntax.decode_julia_escapes("x\\x61x"), "xax")
  assert_eq(@julia_syntax.decode_julia_escapes("x\\u03b1x"), "xαx")
  assert_eq(@julia_syntax.decode_julia_escapes("x\\U001F604x"), "x😄x")
  assert_eq(@julia_syntax.decode_julia_escapes("x\\7x"), "x\u0007x")
  assert_eq(@julia_syntax.decode_julia_escapes("x\\141x"), "xax")
}

///|
test "raw string unescaping" {
  assert_eq(@julia_syntax.decode_julia_escapes("x\\\"x", raw=true), "x\"x")
  assert_eq(@julia_syntax.decode_julia_escapes("x\\`x", raw=true), "x\\`x")
  assert_eq(
    @julia_syntax.decode_julia_escapes("x\\\\\\\"x", raw=true),
    "x\\\"x",
  )
  assert_eq(@julia_syntax.decode_julia_escapes("\\\\ ", raw=true), "\\\\ ")
  assert_eq(@julia_syntax.decode_julia_escapes("\\\\", raw=true), "\\")
  assert_eq(@julia_syntax.decode_julia_escapes("\\\\\\\\", raw=true), "\\\\")

  // Command strings use the backtick as their escape delimiter.
  assert_eq(
    @julia_syntax.decode_julia_escapes("x\\\"x", raw=true, cmd=true),
    "x\\\"x",
  )
  assert_eq(
    @julia_syntax.decode_julia_escapes("x\\`x", raw=true, cmd=true),
    "x`x",
  )
  assert_eq(
    @julia_syntax.decode_julia_escapes("x\\\\\\\"x", raw=true, cmd=true),
    "x\\\\\\\"x",
  )
  assert_eq(
    @julia_syntax.decode_julia_escapes("x\\\\\\`x", raw=true, cmd=true),
    "x\\`x",
  )
}

///|
test "julia identifier normalization" {
  assert_eq(@julia_syntax.normalize_identifier("\u{0069}\u{0302}"), "\u{00EE}")
  assert_eq(
    @julia_syntax.normalize_identifier(
      "julia\u{025B}\u{00B5}\u{00B7}\u{0387}\u{2212}",
    ),
    "julia\u{03B5}\u{03BC}\u{22C5}\u{22C5}\u{002D}",
  )
  assert_eq(@julia_syntax.normalize_identifier("\u{210F}"), "\u{0127}")
  // Canonical ordering and composition of multiple combining marks.
  assert_eq(@julia_syntax.normalize_identifier("a\u{0323}\u{0302}"), "\u{1EAD}")
  assert_eq(@julia_syntax.normalize_identifier("a\u{0302}\u{0323}"), "\u{1EAD}")
  assert_eq(
    @julia_syntax.normalize_identifier("x\u{0301}\u{0327}"),
    "x\u{0327}\u{0301}",
  )
  // Hangul composition.
  assert_eq(@julia_syntax.normalize_identifier("\u{1100}\u{1161}"), "\u{AC00}")
  assert_eq(
    @julia_syntax.normalize_identifier("\u{1100}\u{1161}\u{11A8}"),
    "\u{AC01}",
  )
}

///|
test "float literal normalization" {
  assert_eq(@julia_syntax.normalize_float_literal("123", false), "123")
  assert_eq(@julia_syntax.normalize_float_literal("1.3e2", false), "1.3e2")
  assert_eq(@julia_syntax.normalize_float_literal("1.3f2", true), "1.3e2")
  assert_eq(
    @julia_syntax.normalize_float_literal("10_000.0_0", false),
    "10000.00",
  )
  assert_eq(
    @julia_syntax.normalize_float_literal("\u{2212}10.0", false),
    "-10.0",
  )
  assert_eq(
    @julia_syntax.normalize_float_literal("10e\u{2212}1", false),
    "10e-1",
  )

  // Overflow / underflow classification mirrors the diagnostic validation.
  let (over64_value, over64_status) = @julia_syntax.parse_float_literal(
    "1.0e+1000", false,
  )
  assert_eq(over64_status, FloatOverflow)
  assert_true(over64_value.is_inf())
  let (under64_value, under64_status) = @julia_syntax.parse_float_literal(
    "1.0e-1000", false,
  )
  assert_eq(under64_status, FloatUnderflow)
  assert_eq(under64_value, 0.0)
  let (over32_value, over32_status) = @julia_syntax.parse_float_literal(
    "1.0f+50", true,
  )
  assert_eq(over32_status, FloatOverflow)
  assert_true(over32_value.is_inf())
  let (under32_value, under32_status) = @julia_syntax.parse_float_literal(
    "1.0f-50", true,
  )
  assert_eq(under32_status, FloatUnderflow)
  assert_eq(under32_value, 0.0)
  // 2e-324 rounds to zero while 5e-324 is representable as a subnormal.
  let (tiny, tiny_status) = @julia_syntax.parse_float_literal("2e-324", false)
  assert_eq(tiny_status, FloatUnderflow)
  assert_eq(tiny, 0.0)
  let (subnormal, subnormal_status) = @julia_syntax.parse_float_literal(
    "5e-324", false,
  )
  assert_eq(subnormal_status, FloatOk)
  assert_true(subnormal > 0.0)
  let (v123, s123) = @julia_syntax.parse_float_literal("123", false)
  assert_eq(s123, FloatOk)
  assert_eq(v123, 123.0)
  let (v13, s13) = @julia_syntax.parse_float_literal("1.3f2", true)
  assert_eq(s13, FloatOk)
  assert_eq(v13, 130.0)
}

///|
test "float literal offsets, slow path and hexfloat" {
  // parse_float_literal(str, first, last) slices byte offsets 0-based in
  // MoonBit (Julia's firstind/endind are 1-based inclusive/exclusive).
  let (v23, s23) = @julia_syntax.parse_float_literal(
    "123"[1:3].to_owned(),
    false,
  )
  assert_eq(s23, FloatOk)
  assert_eq(v23, 23.0)
  let (v2, s2) = @julia_syntax.parse_float_literal("123"[1:2].to_owned(), false)
  assert_eq(s2, FloatOk)
  assert_eq(v2, 2.0)
  let (v13, s13) = @julia_syntax.parse_float_literal("1.3", false)
  assert_eq(v13, 1.3)
  assert_eq(s13, FloatOk)
  let (v13e, _) = @julia_syntax.parse_float_literal("1.3E2", false)
  assert_eq(v13e, 130.0)

  // Exceeds the 50-byte static buffer used by the Julia implementation.
  let slow = "0.000000000000000000000000000000000000000000000000000000000001"
  let (vslow, sslow) = @julia_syntax.parse_float_literal(slow, false)
  assert_eq(sslow, FloatOk)
  assert_true(vslow > 0.0 && vslow < 1.0e-59)

  let (vh1, sh1) = @julia_syntax.parse_float_literal("0x0ap-0", false)
  assert_eq(sh1, FloatOk)
  assert_eq(vh1, 10.0)
  let (vh2, _) = @julia_syntax.parse_float_literal("0xffp-0", false)
  assert_eq(vh2, 255.0)

  let (v32, s32) = @julia_syntax.parse_float_literal("123", true)
  assert_eq(s32, FloatOk)
  assert_eq(v32, 123.0)
  let (over32, st32) = @julia_syntax.parse_float_literal("3.5f38", true)
  assert_eq(st32, FloatOverflow)
  assert_true(over32.is_inf())
  let (over64, st64) = @julia_syntax.parse_float_literal("1.8e308", false)
  assert_eq(st64, FloatOverflow)
  assert_true(over64.is_inf())
}

///|
test "string unescape byte offsets and numeric escapes" {
  let ab = @julia_syntax.SourceBytes::new("abcd")
  assert_eq(@julia_syntax.unescape_julia_bytes(ab, 0, 2).text, "ab")
  assert_eq(@julia_syntax.unescape_julia_bytes(ab, 1, 3).text, "bc")
  assert_eq(@julia_syntax.unescape_julia_bytes(ab, 2, 4).text, "cd")

  assert_eq(@julia_syntax.decode_julia_escapes("\\\\"), "\\")
  assert_eq(@julia_syntax.decode_julia_escapes("\\\""), "\"")
  assert_eq(@julia_syntax.decode_julia_escapes("\\$"), "$")
  assert_eq(@julia_syntax.decode_julia_escapes("\\'"), "'")
  assert_eq(@julia_syntax.decode_julia_escapes("\\`"), "`")
  assert_eq(@julia_syntax.decode_julia_escapes("x\\77x"), "x?x")
  let ff = @julia_syntax.unescape_julia_bytes(
    @julia_syntax.SourceBytes::new("x\\377x"),
    0,
    6,
  )
  assert_eq(ff.text.to_array()[1].to_int(), 0xFFFD)
  assert_true(
    @julia_syntax.unescape_julia_bytes(
      @julia_syntax.SourceBytes::new("\\."),
      0,
      2,
    ).errors.length() >
    0,
  )
}

///|
test "literal unescape diagnostics" {
  let src = @julia_syntax.SourceBytes::new("\\z")
  let bad = @julia_syntax.unescape_julia_bytes(src, 0, src.length())
  assert_true(bad.error_kind is Some(_))
  assert_eq(bad.errors.length(), 1)

  let hex_bad = @julia_syntax.SourceBytes::new("x\\U110000x")
  let bad_hex = @julia_syntax.unescape_julia_bytes(hex_bad, 0, hex_bad.length())
  assert_true(bad_hex.error_kind is Some(_))

  let oct_bad = @julia_syntax.SourceBytes::new("x\\400x")
  let bad_oct = @julia_syntax.unescape_julia_bytes(oct_bad, 0, oct_bad.length())
  assert_true(bad_oct.error_kind is Some(_))

  let ok = @julia_syntax.SourceBytes::new("x\\U10ffffx")
  let good = @julia_syntax.unescape_julia_bytes(ok, 0, ok.length())
  assert_true(good.error_kind is None)
  assert_eq(good.text, "x\u{10FFFF}x")
}
