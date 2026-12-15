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
/// `validate_tokens` (`None` when valid).
pub struct LiteralEscapeError {
  first : Int32
  last : Int32
  message : String
}

///|
pub struct DecodedLiteral {
  text : String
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
/// Julia: unescape_julia_string over source bytes [first,end).
pub fn unescape_julia_bytes(
  source : SourceBytes,
  first : Int32,
  end : Int32,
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
        out.push(n)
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
        None =>
          if decoded.text.to_array().length() != 1 {
            return Some(k_error_over_long_character)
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
    let rendered = eval_hex_float(normalized)
    let parsed = @string.parse_double(rendered) catch { _ => 0.0 }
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
  match float_exponent(text) {
    Some((exp, negative)) =>
      if negative {
        false
      } else if exp > 10000 {
        true
      } else if float32 {
        exp > 38
      } else {
        exp > 308
      }
    None => false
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
    let decoded = if raw {
      decode_julia_escapes(text, raw~, cmd=kind == k_cmd_string)
    } else {
      // Re-decode through the full escape machinery using UTF-8 bytes.
      let source = SourceBytes::new(text)
      unescape_julia_bytes(source, 0, source.length()).text
    }
    repr_moon_string(decoded)
  } else if kind == k_char {
    // `text` is the interior of the character token (without delimiters for
    // valid trees).  Decode the two delimiter escapes specially because the
    // generic string unescaper treats `\'` as invalid.
    let decoded = if text == "\\'" {
      "'"
    } else if text == "\\\\" {
      "\\"
    } else {
      let source = SourceBytes::new(text)
      unescape_julia_bytes(source, 0, source.length()).text
    }
    repr_moon_char(decoded)
  } else if kind == k_placeholder {
    "□" + text
  } else {
    text
  }
}

///|
fn format_radix_magnitude(value : String, type_name : String) -> String {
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
    return eval_hex_float(normalized)
  }
  let parsed = @string.parse_double(normalized) catch { _ => return normalized }
  // MoonBit's float parsing/stringifying may drop the sign of -0.0, while
  // Julia preserves the sign bit in the literal value.
  let negative_literal = normalized.has_prefix("-")
  if parsed == 0.0 && normalized.contains("e-") {
    let zero = if negative_literal { "-0.0" } else { "0.0" }
    return if float32 { zero + "f0" } else { zero }
  }
  let value = if float32 {
    Float::from_double(parsed).to_double()
  } else {
    parsed
  }
  let mut s = if float32 {
    Float::from_double(parsed).to_string()
  } else {
    value.to_string()
  }
  if negative_literal && value == 0.0 && !s.has_prefix("-") {
    s = "-" + s
  }
  if !s.contains(".") &&
    !s.contains("e") &&
    !s.contains("E") &&
    s != "NaN" &&
    s != "inf" &&
    s != "-inf" {
    s += ".0"
  }
  // Julia prints a leading digit before the decimal point in exponents.
  s = s.replace(old="e+", new="e")
  // Julia switches to scientific notation for |x| >= 1e6 (when the integer
  // part would have more than six digits) and |x| < 1e-4.
  if value != 0.0 && value.is_finite() {
    let a = value.abs()
    if a >= 1_000_000.0 || a < 0.0001 {
      s = julia_scientific(value)
    }
  }
  if float32 {
    // Float32 values are shown with an `f0` suffix in Julia's sexpr.
    // Scientific notation uses `f` in place of `e`; plain `1.0` becomes
    // `1.0f0` while an integral mantissa such as `1f0` keeps its `.0`.
    if s.contains("e") {
      s = s.replace(old="e", new="f")
      s += "0"
    } else if !s.contains(".") {
      s += ".0f0"
    } else {
      s += "f0"
    }
  }
  s
}

///|
/// Reformat a finite double as Julia's shortest round-trip scientific form
/// using the digits produced by Ryu.
fn julia_scientific(value : Double) -> String {
  let negative = value < 0.0
  let mut s = value.abs().to_string().replace(old="e+", new="e")
  let mut exp = 0
  let epos = s.find("e")
  match epos {
    Some(i) => {
      exp = @string.parse_int(s.substring(start=i + 1, end=s.length())) catch {
        _ => 0
      }
      s = s.substring(start=0, end=i)
    }
    None => ()
  }
  let dot = s.find(".")
  let mut exp_adjust = 0
  if epos is None {
    let int_len = match dot {
      Some(i) => i
      None => s.length()
    }
    exp_adjust = int_len - 1
  }
  let digits = s.replace(old=".", new="").replace(old="-", new="")
  let chars = digits.to_array()
  let mut first = 0
  while first < chars.length() - 1 && chars[first] == '0' {
    first += 1
  }
  exp += exp_adjust - first
  let mut mantissa = digits.substring(start=first, end=digits.length())
  let mchars = mantissa.to_array()
  let mut last = mchars.length()
  while last > 1 && mchars[last - 1] == '0' {
    last -= 1
  }
  mantissa = mantissa.substring(start=0, end=last)
  let out_mantissa = if mantissa.length() == 1 {
    mantissa + ".0"
  } else {
    mantissa.substring(start=0, end=1) +
    "." +
    mantissa.substring(start=1, end=mantissa.length())
  }
  (if negative { "-" } else { "" }) + out_mantissa + "e" + exp.to_string()
}

///|
fn eval_hex_float(text : String) -> String {
  // TODO: exact IEEE evaluation; common p+0 cases are handled by parsing the
  // hexadecimal significand into a Double.
  let mut s = text
  let mut sign = 1.0
  if s.has_prefix("-") {
    sign = -1.0
    s = s.substring(start=1, end=s.length())
  } else if s.has_prefix("+") {
    s = s.substring(start=1, end=s.length())
  }
  if !s.has_prefix("0x") {
    return text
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
      return text
    }
    value = value * 16.0 + d.to_double()
  }
  let mut scale = 1.0 / 16.0
  for c in frac_part {
    let d = hex_digit(c.to_int())
    if d < 0 {
      return text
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
  let mut out = value.to_string()
  if sign < 0.0 && value == 0.0 && !out.has_prefix("-") {
    out = "-" + out
  }
  if !out.contains(".") && !out.contains("e") {
    out += ".0"
  }
  out = out.replace(old="e+", new="e")
  // Julia's `repr` uses scientific notation for large magnitudes. Convert the
  // fixed-point rendering while trimming insignificant trailing zeroes.
  let absv = if value < 0.0 { -value } else { value }
  if absv >= 1.0e15 && !out.contains("e") {
    let neg = out.has_prefix("-")
    let unsigned = if neg {
      out.substring(start=1, end=out.length())
    } else {
      out
    }
    let dot = unsigned.find(".")
    let int_part = match dot {
      Some(i) => unsigned.substring(start=0, end=i)
      None => unsigned
    }
    let mut digits = int_part
    while digits.length() > 1 && digits.has_suffix("0") {
      digits = digits.substring(start=0, end=digits.length() - 1)
    }
    if digits.length() > 1 {
      let mant = digits.substring(start=0, end=1) +
        "." +
        digits.substring(start=1, end=digits.length())
      let ex = int_part.length() - 1
      out = (if neg { "-" } else { "" }) + mant + "e" + ex.to_string()
    }
  }
  out
}
