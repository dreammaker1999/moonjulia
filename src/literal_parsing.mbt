///|
/// JuliaSyntax's eager literal values. The first implementation preserves
/// arbitrary-size integers via BigInt and normalizes numeric spelling;
/// fixed-width selection is handled by `julia_integer_width`.
#derive(Debug)
pub enum JuliaLiteralValue {
  SymbolValue(String)
  IntegerValue(String, String) // normalized decimal, Julia type suffix
  FloatValue(String, Bool) // normalized source, is_float32
  CharValue(String)
  StringValue(String)
  BoolValue(Bool)
  ErrorValue
}

///|
pub fn normalize_number_text(text : String) -> String {
  let mut out = ""
  for c in text {
    if c != '_' {
      if c == '−' {
        out += "-"
      } else {
        out += c.to_string()
      }
    }
  }
  out
}

///|
fn parse_radix_magnitude(digits : String, radix : Int32) -> BigInt {
  let mut value = BigInt::from_int(0)
  for c in digits {
    let d = if c >= '0' && c <= '9' {
      c.to_int() - '0'.to_int()
    } else if c >= 'a' && c <= 'f' {
      c.to_int() - 'a'.to_int() + 10
    } else if c >= 'A' && c <= 'F' {
      c.to_int() - 'A'.to_int() + 10
    } else {
      0
    }
    value = value.mul(BigInt::from_int(radix)).add(BigInt::from_int(d))
  }
  value
}

///|
fn parse_bigint_quiet(text : String, fallback : BigInt) -> BigInt {
  @bigint.parse_bigint(text) catch {
    _ => fallback
  }
}

///|
pub fn julia_integer_width(
  value : BigInt,
  kind : Kind,
  digit_count : Int32,
) -> String {
  if kind == k_integer {
    let int64_min = BigInt::from_int64(-9223372036854775808L)
    let int64_max = BigInt::from_int64(9223372036854775807L)
    let int128_min = @bigint.parse_bigint(
      "-170141183460469231731687303715884105728",
    ) catch {
      _ => value
    }
    let int128_max = @bigint.parse_bigint(
      "170141183460469231731687303715884105727",
    ) catch {
      _ => value
    }
    if value.compare(int64_min) >= 0 && value.compare(int64_max) <= 0 {
      "Int64"
    } else if value.compare(int128_min) >= 0 && value.compare(int128_max) <= 0 {
      "Int128"
    } else {
      "BigInt"
    }
  } else if kind == k_hex_int {
    if digit_count <= 2 {
      "UInt8"
    } else if digit_count <= 4 {
      "UInt16"
    } else if digit_count <= 8 {
      "UInt32"
    } else if digit_count <= 16 {
      "UInt64"
    } else if digit_count <= 32 {
      "UInt128"
    } else {
      "BigInt"
    }
  } else if kind == k_bin_int {
    if digit_count <= 8 {
      "UInt8"
    } else if digit_count <= 16 {
      "UInt16"
    } else if digit_count <= 32 {
      "UInt32"
    } else if digit_count <= 64 {
      "UInt64"
    } else if digit_count <= 128 {
      "UInt128"
    } else {
      "BigInt"
    }
  } else if kind == k_oct_int {
    let u64_max = parse_bigint_quiet("18446744073709551615", value)
    let u128_max = parse_bigint_quiet(
      "340282366920938463463374607431768211455", value,
    )
    let fits_u64 = value.compare(u64_max) <= 0
    let fits_u128 = value.compare(u128_max) <= 0
    if !fits_u64 {
      if digit_count <= 43 && fits_u128 {
        "UInt128"
      } else {
        "BigInt"
      }
    } else if digit_count <= 3 && value.compare(BigInt::from_int(255)) <= 0 {
      "UInt8"
    } else if digit_count <= 6 && value.compare(BigInt::from_int(65535)) <= 0 {
      "UInt16"
    } else if digit_count <= 11 &&
      value.compare(BigInt::from_int64(4294967295L)) <= 0 {
      "UInt32"
    } else if digit_count <= 22 {
      "UInt64"
    } else if digit_count <= 43 {
      "UInt128"
    } else {
      "BigInt"
    }
  } else {
    "BigInt"
  }
}

///|
/// Julia `parse_uint_literal(val_str, k)`: unsigned radix-prefixed literal.
pub fn parse_uint_literal(text : String, kind : Kind) -> JuliaLiteralValue {
  parse_integer_literal(text, kind)
}

///|
/// Julia `_copy_normalize_number!`: strip `_` separators and map the Unicode
/// minus sign `−` (U+2212) to ASCII `-`.
pub fn copy_normalize_number(text : String) -> String {
  normalize_number_text(text)
}

///|
/// Julia `parse_int_literal(val_str)`: signed integer literal with Julia's
/// Int64/Int128/BigInt width selection.
pub fn parse_int_literal(text : String) -> JuliaLiteralValue {
  parse_integer_literal(text, k_integer)
}

///|
pub fn parse_integer_literal(text : String, kind : Kind) -> JuliaLiteralValue {
  let normalized = normalize_number_text(text)
  let negative = normalized.has_prefix("-")
  let unsigned = if negative {
    normalized.substring(start=1, end=normalized.length())
  } else if normalized.has_prefix("+") {
    normalized.substring(start=1, end=normalized.length())
  } else {
    normalized
  }
  let radix = if kind == k_hex_int {
    16
  } else if kind == k_bin_int {
    2
  } else if kind == k_oct_int {
    8
  } else {
    10
  }
  let digits = if radix == 10 {
    unsigned
  } else if unsigned.length() >= 2 {
    unsigned.substring(start=2, end=unsigned.length())
  } else {
    unsigned
  }
  let mut value = parse_radix_magnitude(digits, radix)
  if negative {
    value = value.neg()
  }
  let type_name = julia_integer_width(value.abs(), kind, digits.length())
  IntegerValue(value.to_string(), type_name)
}

///|
pub fn normalize_float_literal(text : String, float32 : Bool) -> String {
  let mut s = normalize_number_text(text)
  if float32 {
    s = s.replace(old="f", new="e")
    s = s.replace(old="F", new="E")
  }
  s
}

///|
pub fn decode_julia_escapes(
  text : String,
  raw~ : Bool = false,
  cmd~ : Bool = false,
) -> String {
  if raw {
    // Julia: unescape_raw_string. Runs of backslashes before the delimiter
    // (`"` for strings, backtick for commands) or at end of chunk are halved;
    // other runs are preserved.
    let chars = text.to_array()
    let mut out = ""
    let mut i = 0
    while i < chars.length() {
      let c = chars[i]
      if c == '\r' {
        out += "\n"
        if i + 1 < chars.length() && chars[i + 1] == '\n' {
          i += 1
        }
        i += 1
        continue
      }
      if c != '\\' {
        out += c.to_string()
        i += 1
        continue
      }
      let mut j = i
      while j < chars.length() && chars[j] == '\\' {
        j += 1
      }
      let mut n = j - i
      let delim = if cmd { '`' } else { '"' }
      if (j < chars.length() && chars[j] == delim) || j >= chars.length() {
        n = n / 2
      }
      for _ in 0..<n {
        out += "\\"
      }
      i = j
      if i < chars.length() {
        out += chars[i].to_string()
        i += 1
      }
    }
    return out
  }
  let source = SourceBytes::new(text)
  return unescape_julia_bytes(source, 0, source.length()).text
}

///|
/// Decoded literal plus the validation error kind computed by
/// `validate_tokens` (`None` when valid).  `bytes` holds the raw decoded
/// byte sequence; `text` is the lossy UTF-8 rendering.
pub struct LiteralEscapeError {
  first : Int32
  last : Int32
  message : String
}

///|
pub struct DecodedLiteral {
  text : String
  bytes : Bytes
  error_kind : Kind?
  errors : Array[LiteralEscapeError]
}

///|
fn hex_digit(b : Int32) -> Int32 {
  if b >= 48 && b <= 57 {
    b - 48
  } else if b >= 97 && b <= 102 {
    b - 97 + 10
  } else if b >= 65 && b <= 70 {
    b - 65 + 10
  } else {
    -1
  }
}

///|
/// Julia: unescape_julia_string over source bytes [first,end).  In
/// `char_mode` (character literals) `\xNN` and octal escapes produce
/// codepoints; otherwise they produce raw bytes as in Julia strings.
pub fn unescape_julia_bytes(
  source : SourceBytes,
  first : Int32,
  end : Int32,
  char_mode~ : Bool = false,
) -> DecodedLiteral {
  // Julia writes raw bytes for \xNN and octal escapes, so accumulate bytes and
  // decode as UTF-8 at the end (lossy for invalid sequences).
  let out : Array[Int32] = []
  let errors : Array[LiteralEscapeError] = []
  let mut had_error = false
  let mut i = first
  while i < end {
    let c = source.byte(i)
    if c != 92 {
      if c == 13 {
        if i + 1 < end && source.byte(i + 1) == 10 {
          i += 1
        }
        out.push(10)
      } else {
        let (_, width) = source.decode_at(i)
        let w = if width > 0 { width } else { 1 }
        for j in 0..<w {
          out.push(source.byte(i + j))
        }
        i += w
        continue
      }
      i += 1
      continue
    }
    let escstart = i
    i += 1
    if i >= end {
      had_error = true
      errors.push({
        first: escstart,
        last: end - 1,
        message: "invalid escape sequence",
      })
      break
    }
    let e = source.byte(i)
    if e == 120 || e == 117 || e == 85 {
      let max_digits = if e == 120 { 2 } else if e == 117 { 4 } else { 8 }
      let mut n = 0
      let mut k = 0
      let mut hex_done = false
      while !hex_done {
        if k >= max_digits || i + 1 >= end {
          hex_done = true
          continue
        }
        let d = hex_digit(source.byte(i + 1))
        if d < 0 {
          hex_done = true
          continue
        }
        n = (n << 4) + d
        i += 1
        k += 1
      }
      if k == 0 || n > 0x10FFFF {
        had_error = true
        let msg = if max_digits == 2 {
          "invalid hex escape sequence"
        } else {
          "invalid unicode escape sequence"
        }
        errors.push({ first: escstart, last: i, message: msg, })
      } else if max_digits == 2 {
        if char_mode {
          let buf : Array[Byte] = []
          let encoded = encode_utf8_codepoint(n, buf)
          for j in 0..<encoded {
            out.push(buf[j].to_int())
          }
        } else {
          out.push(n)
        }
      } else {
        let buf : Array[Byte] = []
        let encoded = encode_utf8_codepoint(n, buf)
        for j in 0..<encoded {
          out.push(buf[j].to_int())
        }
      }
    } else if e >= 48 && e <= 55 {
      let mut k = 1
      let mut n = e - 48
      while k < 3 && i + 1 < end {
        let c2 = source.byte(i + 1)
        if c2 < 48 || c2 > 55 {
          break
        }
        n = (n << 3) + (c2 - 48)
        i += 1
        k += 1
      }
      if n > 255 {
        had_error = true
        errors.push({
          first: escstart,
          last: i,
          message: "invalid octal escape sequence",
        })
      } else if char_mode {
        let buf : Array[Byte] = []
        let encoded = encode_utf8_codepoint(n, buf)
        for j in 0..<encoded {
          out.push(buf[j].to_int())
        }
      } else {
        out.push(n)
      }
    } else {
      let decoded = if e == 110 {
        10
      } else if e == 116 {
        9
      } else if e == 114 {
        13
      } else if e == 101 {
        27
      } else if e == 98 {
        8
      } else if e == 102 {
        12
      } else if e == 118 {
        11
      } else if e == 97 {
        7
      } else if e == 92 {
        92
      } else if e == 39 {
        39
      } else if e == 34 {
        34
      } else if e == 36 {
        36
      } else if e == 96 {
        96
      } else if e == 39 {
        // `\'` is valid inside character literals (the tokenizer validates
        // strings and character interiors with the same routine).
        39
      } else {
        -1
      }
      if decoded < 0 {
        had_error = true
        errors.push({
          first: escstart,
          last: i,
          message: "invalid escape sequence",
        })
      } else {
        out.push(decoded)
      }
    }
    i += 1
  }
  let out_bytes : Array[Byte] = out.map(fn(x) { x.to_byte() })
  let bytes = Bytes::from_array(out_bytes)
  let text = @utf8.decode_lossy(bytes.unsafe_view(start=0, end=bytes.length()))
  {
    text,
    bytes,
    error_kind: if had_error {
      Some(k_error_invalid_escape_sequence)
    } else {
      None
    },
    errors,
  }
}

///|
fn encode_utf8_codepoint(cp : Int32, buf : Array[Byte]) -> Int32 {
  if cp < 0x80 {
    buf.push(cp.to_byte())
    1
  } else if cp < 0x800 {
    buf.push((0xC0 | (cp >> 6)).to_byte())
    buf.push((0x80 | (cp & 0x3F)).to_byte())
    2
  } else if cp < 0x10000 {
    buf.push((0xE0 | (cp >> 12)).to_byte())
    buf.push((0x80 | ((cp >> 6) & 0x3F)).to_byte())
    buf.push((0x80 | (cp & 0x3F)).to_byte())
    3
  } else {
    buf.push((0xF0 | (cp >> 18)).to_byte())
    buf.push((0x80 | ((cp >> 12) & 0x3F)).to_byte())
    buf.push((0x80 | ((cp >> 6) & 0x3F)).to_byte())
    buf.push((0x80 | (cp & 0x3F)).to_byte())
    4
  }
}

///|
/// Validate a literal token the way `validate_tokens` does, returning the
/// replacement error kind when malformed. `start,end` cover the token text.
pub fn validate_literal_token(
  source : SourceBytes,
  kind : Kind,
  flags : Int32,
  start : Int32,
  end : Int32,
) -> Kind? {
  if kind == k_char || kind == k_string || kind == k_cmd_string {
    // Malformed literal tokens are replaced by a non-generic Error* kind in
    // validate_tokens; the sexpr printer shows them as `(ErrorX)` rather than
    // decoding their source text.
    if kind == k_char {
      // K"Char" covers only the interior token; quotes are separate tokens.
      let decoded = unescape_julia_bytes(source, start, end)
      match decoded.error_kind {
        Some(k) => return Some(k)
        None => {
          // Julia reads one (leniently decoded) Char and errors when bytes
          // remain (julia_parse_stream.jl validate_tokens).
          let b = decoded.bytes
          if b.length() > 0 {
            let (_, next) = julia_iterate_char_bits(b, 0)
            if next < b.length() {
              return Some(k_error_over_long_character)
            }
          }
        }
      }
    } else if kind == k_string && !has_flags(flags, RAW_STRING_FLAG) {
      let decoded = unescape_julia_bytes(source, start, end)
      if decoded.error_kind is Some(k) {
        return Some(k)
      }
    }
    return None
  }
  if kind == k_float || kind == k_float32 {
    let text = source.slice(start, end)
    let normalized = normalize_float_literal(text, kind == k_float32)
    if float_overflows(normalized, kind == k_float32) {
      return Some(k_error_numeric_overflow)
    }
  }
  None
}

///|
/// Status of Julia's `parse_float_literal`: `ok`, `underflow` (rounded to
/// zero) or `overflow` (infinity).
#derive(Eq, Debug)
pub(all) enum FloatParseStatus {
  FloatOk
  FloatUnderflow
  FloatOverflow
}

///|
/// Parse a normalized Float64/Float32 source literal.  The MoonBit standard
/// library handles correctly-rounded conversion; overflow and underflow are
/// classified using the same exponent rules as token validation.
pub fn parse_float_literal(
  text : String,
  float32 : Bool,
) -> (Double, FloatParseStatus) {
  let normalized = normalize_float_literal(text, float32)
  // MoonBit's decimal parser does not accept hexadecimal floats; evaluate the
  // exact significand/exponent path shared with literal display.
  if normalized.has_prefix("0x") ||
    normalized.has_prefix("-0x") ||
    normalized.has_prefix("+0x") {
    let parsed = eval_hex_float_value(normalized)
    let value = if float32 {
      Float::from_double(parsed).to_double()
    } else {
      parsed
    }
    return (value, FloatOk)
  }
  let mut status = if float_overflows(normalized, float32) {
    FloatOverflow
  } else if float_underflows_zero(normalized, float32) {
    FloatUnderflow
  } else {
    FloatOk
  }
  if status == FloatOverflow {
    return (
      if normalized.has_prefix("-") {
        @double.neg_infinity
      } else {
        @double.infinity
      },
      status,
    )
  }
  let mut parsed_ok = true
  let parsed = @string.parse_double(normalized) catch {
    _ => {
      parsed_ok = false
      0.0
    }
  }
  let mut value = if float32 {
    Float::from_double(parsed).to_double()
  } else {
    parsed
  }
  // Boundary values such as 1.8e308 or 3.5e38 have an exponent within the
  // coarse limit but round to infinity; conversely a nonzero significand may
  // underflow to zero even without an explicit exponent.
  if status == FloatOk && (!parsed_ok || value.is_inf()) {
    status = FloatOverflow
    if !parsed_ok {
      value = if normalized.has_prefix("-") {
        @double.neg_infinity
      } else {
        @double.infinity
      }
    }
  } else if status == FloatOk &&
    parsed_ok &&
    value == 0.0 &&
    float_first_digit(normalized) > 0 {
    status = FloatUnderflow
  }
  (value, status)
}

///|
fn float_exponent(text : String) -> (Int32, Bool)? {
  let chars = text.to_array()
  let mut e = -1
  for i in 0..<chars.length() {
    if chars[i] == 'e' || chars[i] == 'E' || chars[i] == 'p' || chars[i] == 'P' {
      e = i
    }
  }
  if e < 0 {
    return None
  }
  let mut exp_text = text.substring(start=e + 1, end=text.length())
  let mut negative = false
  if exp_text.has_prefix("+") || exp_text.has_prefix("-") {
    negative = exp_text.has_prefix("-")
    exp_text = exp_text.substring(start=1, end=exp_text.length())
  }
  let mut exp = 0
  for c in exp_text {
    if c < '0' || c > '9' {
      return None
    }
    exp = exp * 10 + (c.to_int() - 48)
    if exp > 10000 {
      return Some((exp, negative))
    }
  }
  Some((exp, negative))
}

///|
fn float_underflows_zero(text : String, float32 : Bool) -> Bool {
  if text.has_prefix("0x") || text.has_prefix("-0x") || text.has_prefix("+0x") {
    // Hex floats: underflow when the evaluated value rounds to zero while
    // the significand is nonzero.
    let v = eval_hex_float_value(text)
    let v = if float32 { Float::from_double(v).to_double() } else { v }
    return v == 0.0 && hex_mantissa_nonzero(text)
  }
  match float_exponent(text) {
    Some((exp, true)) =>
      // The smallest subnormal is ~4.94e-324 (Float64) / ~1.4e-45
      // (Float32).  `2e-324` rounds to zero while `5e-324` does not, so
      // compare the leading significand digit at the boundary exponent.
      if float32 {
        exp > 45 || (exp == 45 && float_first_digit(text) < 1)
      } else {
        exp > 324 || (exp == 324 && float_first_digit(text) < 5)
      }
    _ => false
  }
}

///|
fn hex_mantissa_nonzero(text : String) -> Bool {
  for c in text {
    let cl = c.to_int()
    if cl == 'p' || cl == 'P' {
      break
    }
    let is_hexdigit = (cl >= '0'.to_int() && cl <= '9'.to_int()) ||
      (cl >= 'a'.to_int() && cl <= 'f'.to_int()) ||
      (cl >= 'A'.to_int() && cl <= 'F'.to_int())
    if is_hexdigit && cl != '0'.to_int() {
      return true
    }
  }
  false
}

///|
fn float_first_digit(text : String) -> Int32 {
  for c in text {
    if c >= '1' && c <= '9' {
      return c.to_int() - 48
    }
    if c == 'e' || c == 'E' || c == 'p' || c == 'P' {
      break
    }
  }
  0
}

///|
fn float_overflows(text : String, float32 : Bool) -> Bool {
  if text.has_prefix("0x") || text.has_prefix("-0x") || text.has_prefix("+0x") {
    // Hex floats: overflow when the evaluated value is not finite.
    let v = eval_hex_float_value(text)
    return if float32 {
      !Float::from_double(v).is_finite()
    } else {
      !v.is_finite()
    }
  }
  // Julia: parse via strtod then narrow; error only when the resulting value
  // is infinite (underflow to zero/subnormal is fine).
  let v = @string.parse_double(normalize_float_literal(text, float32)) catch {
    _ => return true
  }
  if float32 {
    !Float::from_double(v).is_finite()
  } else {
    !v.is_finite()
  }
}

///|
pub fn literal_sexpr_value(text : String, kind : Kind, flags : Int32) -> String {
  if kind == k_integer ||
    kind == k_bin_int ||
    kind == k_hex_int ||
    kind == k_oct_int {
    let v = parse_integer_literal(text, kind)
    match v {
      IntegerValue(value, type_name) =>
        if kind == k_integer {
          value
        } else {
          format_radix_magnitude(value, type_name)
        }
      _ => text
    }
  } else if kind == k_float || kind == k_float32 {
    format_float_sexpr(text, kind == k_float32)
  } else if kind == k_bool {
    if text == "true" {
      "true"
    } else {
      "false"
    }
  } else if kind == k_string || kind == k_cmd_string {
    let raw = has_flags(flags, RAW_STRING_FLAG)
    if raw {
      let decoded = decode_julia_escapes(text, raw~, cmd=kind == k_cmd_string)
      repr_moon_string(decoded)
    } else {
      // Re-decode through the full escape machinery; display works on the
      // raw decoded bytes so invalid UTF-8 renders as \xNN like Julia.
      let source = SourceBytes::new(text)
      let decoded = unescape_julia_bytes(source, 0, source.length())
      julia_repr_string_from_bytes(decoded.bytes)
    }
  } else if kind == k_char {
    // Julia: escapes produce raw bytes; one leniently decoded Char is the
    // value (possibly an overlong/malformed encoding shown as '\xNN').
    let source = SourceBytes::new(text)
    let decoded = unescape_julia_bytes(source, 0, source.length())
    let b = decoded.bytes
    if b.length() > 0 {
      let (u, next) = julia_iterate_char_bits(b, 0)
      if next < b.length() {
        // Multiple characters: validate replaces this leaf with
        // K"ErrorOverLongCharacter", so this branch is unreachable in trees.
        "✘"
      } else if julia_bits_isoverlong(u) || julia_bits_ismalformed(u) {
        // Base.show_invalid: raw bytes escaped top byte first.
        let mut s = "'"
        let mut v = u
        while true {
          s = s + "\\x" + hex2(((v >> 24) & 0xFFL).to_int())
          v = (v << 8) & 0xFFFFFFFFL
          if v == 0L {
            break
          }
        }
        s + "'"
      } else {
        repr_moon_char(Char::from_int(julia_bits_codepoint(u)).to_string())
      }
    } else {
      "''"
    }
  } else if kind == k_placeholder {
    "□" + text
  } else {
    text
  }
}

///|
fn format_radix_magnitude(value : String, type_name : String) -> String {
  if type_name == "BigInt" || type_name.is_empty() {
    // BigInt-range literals display as plain decimal in Julia's sexpr
    // (repr(BigInt) has no fixed-width `0x` form).
    return value
  }
  let big = @bigint.BigInt::from_string(value) catch { _ => return value }
  let hex = big.to_string(radix=16)
  // Julia `repr` of unsigned integers pads to the width of their type.
  let width = if type_name == "UInt8" {
    2
  } else if type_name == "UInt16" {
    4
  } else if type_name == "UInt32" {
    8
  } else if type_name == "UInt64" {
    16
  } else if type_name == "UInt128" {
    32
  } else {
    0
  }
  let mut digits = hex
  if width > 0 {
    while digits.length() < width {
      digits = "0" + digits
    }
  }
  "0x" + digits
}

///|
fn format_float_sexpr(text : String, float32 : Bool) -> String {
  let normalized = normalize_float_literal(text, float32)
  // Hex floats are evaluated by Julia to their decimal value.
  if normalized.has_prefix("0x") ||
    normalized.has_prefix("-0x") ||
    normalized.has_prefix("+0x") {
    let value = eval_hex_float_value(normalized)
    return format_float_value(value, float32, false)
  }
  let parsed = @string.parse_double(normalized) catch { _ => return normalized }
  if parsed == 0.0 {
    return format_float_value(0.0, float32, normalized.has_prefix("-"))
  }
  let value = if float32 {
    Float::from_double(parsed).to_double()
  } else {
    parsed
  }
  format_float_value(value, float32, false)
}

///|
/// Julia `Base.show(::IO, x::Float64)` / `show(::IO, x::Float32)` via
/// `Core.Ryu.writeshortest` (shortest, hash=true): fixed notation iff the
/// decimal point position `pt` satisfies `-4 < pt <= 6`, otherwise scientific
/// notation with no exponent padding.  Float32 uses `f` as the exponent
/// character and appends `f0` in fixed/zero form.
fn format_float_value(
  value : Double,
  float32 : Bool,
  negative_zero : Bool,
) -> String {
  if value.is_nan() {
    return if float32 { "NaN32" } else { "NaN" }
  }
  if !value.is_finite() {
    let base = if float32 { "Inf32" } else { "Inf" }
    return if value < 0.0 { "-" + base } else { base }
  }
  if value == 0.0 {
    let zero = if negative_zero { "-0.0" } else { "0.0" }
    return if float32 { zero + "f0" } else { zero }
  }
  let negative = value < 0.0
  let (digits, nexp) = if float32 {
    float32_shortest_digits(value.abs())
  } else {
    double_shortest_digits(value.abs())
  }
  render_shortest_digits(digits, nexp, negative, float32)
}

///|
/// Shortest decimal digits of a finite positive double: value equals
/// `digits * 10^nexp` with `digits` free of leading/trailing zeros.
fn double_shortest_digits(value : Double) -> (String, Int32) {
  let s = value.to_string()
  let mut mant = s
  let mut exp = 0
  match s.find("e") {
    Some(i) => {
      exp = @string.parse_int(s.substring(start=i + 1, end=s.length())) catch {
        _ => 0
      }
      mant = s.substring(start=0, end=i)
    }
    None => ()
  }
  match mant.find(".") {
    Some(i) => {
      exp -= mant.length() - i - 1
      mant = mant.substring(start=0, end=i) +
        mant.substring(start=i + 1, end=mant.length())
    }
    None => ()
  }
  let mut start = 0
  let mchars = mant.to_array()
  while start < mchars.length() - 1 && mchars[start] == '0' {
    start += 1
  }
  let mut digits = mant.substring(start~, end=mant.length())
  while digits.length() > 1 && digits.has_suffix("0") {
    digits = digits.substring(start=0, end=digits.length() - 1)
    exp += 1
  }
  (digits, exp)
}

///|
/// Exact shortest round-tripping decimal digits of a positive finite Float32
/// given as its widened double (Julia `Base.Ryu.reduce_shortest` for Float32).
/// For each digit count p the exact binary value is rounded half-even to p
/// digits with BigInt arithmetic; the first candidate inside the
/// round-to-nearest interval (midpoints count as ties, which round back to
/// this value when the significand is even) is the answer. This matches
/// Ryu exactly, unlike round-tripping through a Double parse which suffers
/// from double rounding.
fn float32_shortest_digits(value : Double) -> (String, Int32) {
  let bits = Float::reinterpret_as_uint(Float::from_double(value))
  let mant = (bits & 0x7FFFFFU).to_int()
  let biased = ((bits >> 23) & 0xFFU).to_int()
  let mf : Int32 = if biased == 0 { mant } else { mant.lor(0x800000) }
  let ef : Int32 = if biased == 0 { -149 } else { biased - 150 }
  let ush : Int32 = if mant == 0 && biased > 1 { 1 } else { 0 }
  let low_num : Int32 = 4 * mf - 2 + ush
  let high_num : Int32 = 4 * mf + 2
  let mf_even : Bool = mf % 2 == 0
  fn pow10(n : Int32) -> @bigint.BigInt {
    @bigint.BigInt::from_int(10).pow(@bigint.BigInt::from_int(n))
  }
  // sign(digits * 10^q - bnum * 2^(ef-2)) with all-integer comparison
  fn cmp_cand(
    digits : @bigint.BigInt,
    q : Int32,
    bnum : @bigint.BigInt,
  ) -> Int32 {
    if q >= 0 {
      let lhs = digits.mul(pow10(q))
      if ef >= 2 {
        lhs.compare(bnum.shl(ef - 2))
      } else {
        lhs.shl(2 - ef).compare(bnum)
      }
    } else {
      let rhs = bnum.mul(pow10(-q))
      if ef >= 2 {
        digits.compare(rhs.shl(ef - 2))
      } else {
        digits.shl(2 - ef).compare(rhs)
      }
    }
  }
  // decimal magnitude: 10^(k-1) <= v < 10^k, via estimate then correction
  let est = (@bigint.BigInt::from_int(mf).bit_length().to_double() +
    ef.to_double() * 0.3010299956639812)
    .floor()
    .to_int()
  let b_4mf = @bigint.BigInt::from_int(4 * mf)
  let one = @bigint.BigInt::from_int(1)
  let mut k = est + 1
  while cmp_cand(one, k, b_4mf) <= 0 {
    k += 1
  }
  while cmp_cand(one, k - 1, b_4mf) > 0 {
    k -= 1
  }
  let b_mf = @bigint.BigInt::from_int(mf)
  let b_low = @bigint.BigInt::from_int(low_num)
  let b_high = @bigint.BigInt::from_int(high_num)
  let two = @bigint.BigInt::from_int(2)
  fn floor_frac(q : Int32) -> (@bigint.BigInt, @bigint.BigInt) {
    // floor(v * 10^q) = num / den with integer remainder semantics
    if q >= 0 {
      if ef >= 0 {
        (b_mf.shl(ef), pow10(q))
      } else {
        (b_mf, pow10(q).mul(@bigint.BigInt::from_int(1).shl(-ef)))
      }
    } else {
      let m = -q
      if ef >= 0 {
        (b_mf.shl(ef).mul(pow10(m)), @bigint.BigInt::from_int(1))
      } else {
        (b_mf.mul(pow10(m)), @bigint.BigInt::from_int(1).shl(-ef))
      }
    }
  }
  for p in 1..<=9 {
    let q = k - p
    let (num, den) = floor_frac(q)
    let d0 = num.div(den)
    let c = num.mod(den).shl(1).compare(den)
    let mut up = c > 0
    if c == 0 {
      up = d0.mod(two).equal_int(1)
    }
    let d = if up { d0.add(one) } else { d0 }
    let mut kk = k
    let dd = if d.compare(pow10(p)) >= 0 {
      kk = k + 1
      one
    } else {
      d
    }
    let cl = cmp_cand(dd, kk - p, b_low)
    let ch = cmp_cand(dd, kk - p, b_high)
    let ok = (cl > 0 || (cl == 0 && mf_even)) &&
      (ch < 0 || (ch == 0 && mf_even))
    if ok {
      return (dd.to_string(), kk - p)
    }
  }
  double_shortest_digits(value)
}

///|
/// Round a digit string to `p` digits using round-half-even (the Ryu
/// tie-breaking rule).  The result carries one extra digit when rounding
/// overflows (e.g. "999" at p=2 -> "100").
fn round_half_even_digits(digits : String, p : Int32) -> String {
  if p >= digits.length() {
    return digits
  }
  let dchars = digits.to_array()
  let next = dchars[p]
  let prefix = digits.substring(start=0, end=p)
  if next < '5' {
    return prefix
  }
  let mut round_up = next > '5'
  if next == '5' {
    // Exact half only when every following digit is zero.
    let mut rest_nonzero = false
    for i in (p + 1)..<dchars.length() {
      if dchars[i] != '0' {
        rest_nonzero = true
        break
      }
    }
    if rest_nonzero {
      round_up = true
    } else {
      // Round-half-even: round up only when the last kept digit is odd.
      round_up = (dchars[p - 1].to_int() - '0'.to_int()) % 2 == 1
    }
  }
  if !round_up {
    return prefix
  }
  let buf = prefix.to_array()
  let mut i = buf.length() - 1
  while i >= 0 {
    if buf[i] == '9' {
      buf[i] = '0'
      i -= 1
    } else {
      buf[i] = Char::from_int(buf[i].to_int() + 1)
      return String::from_array(buf)
    }
  }
  let mut carried = "1"
  for _ in 0..<prefix.length() {
    carried = carried + "0"
  }
  carried
}

///|
fn render_shortest_digits(
  digits : String,
  nexp : Int32,
  negative : Bool,
  float32 : Bool,
) -> String {
  let olength = digits.length()
  let pt = nexp + olength
  let sign = if negative { "-" } else { "" }
  let suffix = if float32 { "f0" } else { "" }
  if -4 < pt && pt <= 6 {
    let body = if pt <= 0 {
      let mut b = "0."
      for _ in 0..<-pt {
        b = b + "0"
      }
      b + digits
    } else if pt >= olength {
      let mut b = digits
      for _ in 0..<nexp {
        b = b + "0"
      }
      b + ".0"
    } else {
      digits.substring(start=0, end=pt) +
      "." +
      digits.substring(start=pt, end=olength)
    }
    sign + body + suffix
  } else {
    let exp2 = pt - 1
    let exp_char = if float32 { "f" } else { "e" }
    let exp_text = if exp2 < 0 {
      "-" + (-exp2).to_string()
    } else {
      exp2.to_string()
    }
    let mantissa = if olength > 1 {
      digits.substring(start=0, end=1) +
      "." +
      digits.substring(start=1, end=olength)
    } else {
      digits + ".0"
    }
    sign + mantissa + exp_char + exp_text
  }
}

///|
fn eval_hex_float_value(text : String) -> Double {
  // Evaluate the hexadecimal significand/exponent into a Double; the display
  // layer formats it exactly like Julia's `repr`.
  let mut s = text
  let mut sign = 1.0
  if s.has_prefix("-") {
    sign = -1.0
    s = s.substring(start=1, end=s.length())
  } else if s.has_prefix("+") {
    s = s.substring(start=1, end=s.length())
  }
  if !s.has_prefix("0x") {
    return @double.not_a_number
  }
  s = s.substring(start=2, end=s.length())
  let mut exp = 0
  let mut pidx = -1
  let chars = s.to_array()
  for i in 0..<chars.length() {
    if chars[i] == 'p' || chars[i] == 'P' {
      pidx = i
    }
  }
  let mantissa = if pidx >= 0 {
    let exp_text = s.substring(start=pidx + 1, end=s.length())
    exp = @string.parse_int(exp_text) catch { _ => 0 }
    s.substring(start=0, end=pidx)
  } else {
    s
  }
  let mut int_part = mantissa
  let mut frac_part = ""
  let dot = mantissa.find(".")
  match dot {
    Some(i) => {
      int_part = mantissa.substring(start=0, end=i)
      frac_part = mantissa.substring(start=i + 1, end=mantissa.length())
    }
    None => ()
  }
  let mut value = 0.0
  for c in int_part {
    let d = hex_digit(c.to_int())
    if d < 0 {
      return @double.not_a_number
    }
    value = value * 16.0 + d.to_double()
  }
  let mut scale = 1.0 / 16.0
  for c in frac_part {
    let d = hex_digit(c.to_int())
    if d < 0 {
      return @double.not_a_number
    }
    value += d.to_double() * scale
    scale /= 16.0
  }
  value = value * sign
  // ldexp by exp via repeated multiplication (sufficient for test ranges).
  let mut n = exp
  if n > 0 {
    while n > 0 {
      value *= 2.0
      n -= 1
    }
  } else {
    while n < 0 {
      value /= 2.0
      n += 1
    }
  }
  value
}
