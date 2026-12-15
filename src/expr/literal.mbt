///|
/// 字面量到 Julia 值的转换。
///
/// Julia 的整数字面量类型由有效数字位数决定（与 `Base.parse` 的规则一致），
/// 例如 `0xff` 是 UInt8、`0x0001` 是 UInt16。解析器保留原始拼写，因此这里按
/// 位数恢复具体类型，确保规范化序列化与参考 Julia 一致。
pub fn parse_int_literal(raw0 : String) -> Value {
  let raw = raw0.replace_all(old="_", new="")
  let lower = raw.to_lower()
  let is_hex = lower.has_prefix("0x")
  let is_bin = lower.has_prefix("0b")
  let is_oct = lower.has_prefix("0o")
  let radix = if is_hex {
    16
  } else if is_bin {
    2
  } else if is_oct {
    8
  } else {
    10
  }
  let digits = if radix == 10 {
    raw
  } else {
    raw.exact_view(start=2, end=raw.length()).to_owned()
  }
  // 去掉可能的类型后缀；目前词法器可能把 `2L` 整体作为 INT。
  let digits = strip_int_suffix(digits)
  if radix == 10 {
    match parse_int64(digits) {
      Some(i) => Value::Int64(i)
      None =>
        if within_int128(digits) {
          sized_int_macro(digits, uint=false, big=false)
        } else {
          sized_int_macro(digits, uint=false, big=true)
        }
    }
  } else {
    // Julia 的无符号字面量按有效位宽选类型；八进制在没有前导 `0o0`
    // 时按数值大小选类型（`0o777` 是 UInt16，而不是 UInt8）。
    let bit_len = if is_hex {
      (digits.length() - 1) * 4 + 1
    } else if is_bin {
      digits.length()
    } else if is_oct && digits.has_prefix("0") {
      // `0o0...` 走按字面宽度选类型的分支，前导零也计入位数。
      (digits.length() - 1) * 3 + 1
    } else {
      octal_bit_length(digits)
    }
    let oct_sized_by_width = is_oct && digits.has_prefix("0")
    match parse_uint64(digits, radix~) {
      Some(u) =>
        if (!is_oct || oct_sized_by_width) && bit_len > 64 {
          if bit_len <= 128 {
            sized_int_macro(raw, uint=true, big=false)
          } else {
            sized_int_macro(raw, uint=false, big=true)
          }
        } else if is_oct && !oct_sized_by_width {
          if u < 256UL {
            Value::UInt8(u.to_byte())
          } else if u < 65536UL {
            Value::UInt16(u.to_uint16())
          } else if u < 4294967296UL {
            Value::UInt32(u.to_uint())
          } else {
            Value::UInt64(u)
          }
        } else if is_oct {
          // `0o0...` 即使数值很小也按字面位数选类型；超过 UInt64
          // 解析范围时仍由下方的 None 分支处理。
          if u <= 0xffUL && digits.length() <= 3 {
            Value::UInt8(u.to_byte())
          } else if u <= 0xffffUL && digits.length() <= 6 {
            Value::UInt16(u.to_uint16())
          } else if u <= 0xffffffffUL && digits.length() <= 11 {
            Value::UInt32(u.to_uint())
          } else {
            Value::UInt64(u)
          }
        } else if bit_len <= 8 {
          Value::UInt8(u.to_byte())
        } else if bit_len <= 16 {
          Value::UInt16(u.to_uint16())
        } else if bit_len <= 32 {
          Value::UInt32(u.to_uint())
        } else {
          Value::UInt64(u)
        }
      None =>
        if !is_oct && bit_len <= 128 {
          sized_int_macro(raw, uint=true, big=false)
        } else if is_oct && oct_within_uint128(digits) {
          sized_int_macro(raw, uint=true, big=false)
        } else {
          sized_int_macro(raw, uint=false, big=true)
        }
    }
  }
}

///|
/// 八进制数字的有效位数（忽略前导零）。
fn octal_bit_length(digits : String) -> Int32 {
  let mut first = 0
  while first < digits.length() && digits.get_char(first).unwrap_or('0') == '0' {
    first += 1
  }
  if first == digits.length() {
    return 1
  }
  let rest = digits.length() - first
  let top = digits.get_char(first).unwrap_or('0').to_int() - '0'.to_int()
  let top_bits = if top >= 4 { 3 } else if top >= 2 { 2 } else { 1 }
  (rest - 1) * 3 + top_bits
}

///|
/// 去掉前导零，便于用十进制字符串比较大小。
fn strip_leading_zeros(s : String) -> String {
  let mut i = 0
  while i + 1 < s.length() && s.get_char(i).unwrap_or('0') == '0' {
    i += 1
  }
  s.exact_view(start=i, end=s.length()).to_owned()
}

///|
fn decimal_leq(a : String, b : String) -> Bool {
  let a = strip_leading_zeros(a)
  let b = strip_leading_zeros(b)
  if a.length() != b.length() {
    return a.length() < b.length()
  }
  a <= b
}

///|
/// 十进制整数是否落在 signed Int128 范围内（含负号）。
fn within_int128(s : String) -> Bool {
  let neg = s.has_prefix("-")
  let body = if neg {
    s.exact_view(start=1, end=s.length()).to_owned()
  } else {
    s
  }
  decimal_leq(
    body,
    if neg {
      "170141183460469231731687303715884105728"
    } else {
      "170141183460469231731687303715884105727"
    },
  )
}

///|
/// 八进制字面量是否落在 UInt128 范围内。
fn oct_within_uint128(digits : String) -> Bool {
  // 0o377...（40 个 7）是 UInt128 上界；按有效位长快速排除，
  // 边界情况再按字符串比较。
  let significant = strip_leading_zeros(digits)
  if significant.length() < 43 {
    return true
  }
  if significant.length() > 43 {
    return false
  }
  // UInt128 上界为 43 位八进制 3777...（1 个 3 + 42 个 7）。
  significant <= "3777777777777777777777777777777777777777777"
}

///|
fn sized_int_macro(text : String, uint~ : Bool, big~ : Bool) -> Value {
  let name = if big {
    "@big_str"
  } else if uint {
    "@uint128_str"
  } else {
    "@int128_str"
  }
  Value::Expr(head="macrocall", args=[
    Value::Global(mod="Core", name~),
    Value::Nothing,
    Value::Str(text),
  ])
}

///|
fn strip_int_suffix(s : String) -> String {
  if s.has_suffix("UL") || s.has_suffix("ul") {
    s.exact_view(start=0, end=s.length() - 2).to_owned()
  } else if s.has_suffix("U") || s.has_suffix("L") || s.has_suffix("N") {
    s.exact_view(start=0, end=s.length() - 1).to_owned()
  } else {
    s
  }
}

///|
fn parse_int64(s : String) -> Int64? {
  Some(@string.parse_int64(s, radix=10)) catch {
    _ => None
  }
}

///|
fn parse_uint64(s : String, radix~ : Int32) -> UInt64? {
  Some(@string.parse_uint64(s, radix~)) catch {
    _ => None
  }
}

///|
fn parse_double(s : String) -> Double? {
  Some(@string.parse_double(s)) catch {
    _ => None
  }
}

///|
/// 浮点字面量是否溢出为 Inf。`parse_double` 对 `1e309` 已返回 Inf；
/// 同时保守检查指数文本，避免不同运行时把超大指数解析成失败。
pub fn float_literal_overflows(raw0 : String, float32~ : Bool) -> Bool {
  let raw = raw0.replace_all(old="_", new="")
  let normalized = if float32 {
    raw.replace_all(old="f", new="e").replace_all(old="F", new="e")
  } else {
    raw
  }
  match parse_double(normalized) {
    Some(d) =>
      if d == 1.0 / 0.0 || d == -1.0 / 0.0 {
        true
      } else if float32 {
        // JuliaSyntax 在 Windows 上先用 strtod 得到 Double，再转成
        // Float32；只有转换结果为 Inf 才算溢出。`3.4028235f38` 的
        // Double 值略大于最大有限 Float32，但按最近邻舍入后仍是最
        // 大有限 Float32（0x7f7fffff），不能报 overflow。
        let f = Float::from_double(d)
        let bits = f.reinterpret_as_uint()
        (bits & 0x7FFFFFFFU) == 0x7F800000U
      } else {
        false
      }
    None => {
      // 解析失败时只对明显超出范围的十进制指数报溢出；畸形数字仍由
      // 词法器按 invalid numeric constant 处理。
      let lower = normalized.to_lower()
      match lower.find("e") {
        Some(idx) => {
          let exp_text = lower.exact_view(start=idx + 1, end=lower.length())
          let exp = @string.parse_int(exp_text.to_owned()) catch {
            _ => -999999
          }
          if float32 {
            exp > 38
          } else {
            exp > 308
          }
        }
        None => false
      }
    }
  }
}

///|
/// A nonzero literal which rounds to zero in its target floating-point type.
pub fn float_literal_underflows(raw0 : String, float32~ : Bool) -> Bool {
  let raw = raw0.replace_all(old="_", new="")
  let lower = raw.to_lower()
  let is_hex = lower.has_prefix("0x")
  let mantissa_end = if is_hex {
    match lower.find("p") {
      Some(index) => index
      None => lower.length()
    }
  } else {
    match lower.find("e") {
      Some(index) => index
      None =>
        match lower.find("f") {
          Some(index) => index
          None => lower.length()
        }
    }
  }
  let mantissa = lower.exact_view(start=0, end=mantissa_end).to_string()
  if !mantissa.contains("1") &&
    !mantissa.contains("2") &&
    !mantissa.contains("3") &&
    !mantissa.contains("4") &&
    !mantissa.contains("5") &&
    !mantissa.contains("6") &&
    !mantissa.contains("7") &&
    !mantissa.contains("8") &&
    !mantissa.contains("9") &&
    !(is_hex && mantissa.contains("a")) &&
    !(is_hex && mantissa.contains("b")) &&
    !(is_hex && mantissa.contains("c")) &&
    !(is_hex && mantissa.contains("d")) &&
    !(is_hex && mantissa.contains("e")) &&
    !(is_hex && mantissa.contains("f")) {
    return false
  }
  if is_hex {
    match lower.find("p") {
      Some(index) => {
        let exponent = @string.parse_int(
          lower.exact_view(start=index + 1, end=lower.length()).to_string(),
        ) catch {
          _ => 0
        }
        exponent < (if float32 { -149 } else { -1074 })
      }
      None => false
    }
  } else if float32 {
    // JuliaSyntax does not warn for `1.5f-50`, even when the Float32
    // conversion underflows to zero.
    false
  } else {
    match parse_double(raw) {
      Some(value) => value == 0.0
      None => false
    }
  }
}

///|
pub fn parse_float_literal(raw0 : String, float32~ : Bool) -> Value {
  let raw = raw0.replace_all(old="_", new="")
  if float32 {
    // Julia 的 `f` 指数记号与 `e` 等价，但结果是 Float32。
    let normalized = raw
      .replace_all(old="f", new="e")
      .replace_all(old="F", new="e")
    match parse_double(normalized) {
      Some(d) => Value::Float32(Float::from_double(d))
      None => Value::Str(raw0)
    }
  } else {
    match parse_double(raw) {
      Some(d) => Value::Float64(d)
      None => Value::Str(raw0)
    }
  }
}

///|
/// 把词法器的字符内容解码为 Julia Char 的 32 位表示。
/// 词法器对普通字符直接给出字符本身，对转义给出 `\n`、`\xNN`、`\uNNNN` 等文本。
pub fn parse_char_literal(raw : String) -> Value {
  // 词法器已把合法的简单转义解码成真实字符；单个反斜杠本身也是
  // 一个字符，不能再次当作空的转义序列。
  if raw.length() == 1 {
    let c = raw.get_char(0).unwrap_or('\u{FFFD}')
    return Value::Char(char_to_julia_bits(c))
  }
  // 转义形式：\n \t \r \\ \' \" \xNN \oNNN \uNNNN \u{...}
  if raw.has_prefix("\\") {
    let body = raw.exact_view(start=1, end=raw.length()).to_owned()
    let simple = match body {
      "n" => Some('\n')
      "t" => Some('\t')
      "r" => Some('\r')
      "e" => Some('\u{001b}')
      "b" => Some('\u{0008}')
      "f" => Some('\u{000C}')
      "a" => Some('\u{0007}')
      "v" => Some('\u{000B}')
      "\\" => Some('\\')
      "'" => Some('\'')
      "\"" => Some('"')
      _ => None
    }
    match simple {
      Some(c) => return Value::Char(char_to_julia_bits(c))
      None => ()
    }
    // `\xNN` 转义：Julia 把连续的 `\xNN` 字节按 UTF-8 解码为码点当且仅当
    // 它们构成合法（非 overlong、非 malformed）的 UTF-8 序列；否则把每个
    // 字节直接放进 Char 的连续高位字节。如 `'\xc0'` -> 0xc0000000、
    // `'\xc0\xa0'`（overlong）-> 0xc0a00000、`'\xce\xb1'` -> α。
    let hex_body = body.has_prefix("x")
    if hex_body {
      return char_from_hex_byte_escapes("\\" + body)
    }
    let code : Int32? = if body.has_prefix("u{") && body.has_suffix("}") {
      parse_code(body.exact_view(start=2, end=body.length() - 1), radix=16)
    } else if body.has_prefix("u") || body.has_prefix("U") {
      parse_code(body.exact_view(start=1, end=body.length()), radix=16)
    } else if body.has_prefix("o") {
      parse_code(body.exact_view(start=1, end=body.length()), radix=8)
    } else if body.get_char(0) is Some(c) && c >= '0' && c <= '7' {
      parse_code(body, radix=8)
    } else {
      None
    }
    match code {
      Some(cp) =>
        match cp.to_char() {
          Some(c) => Value::Char(char_to_julia_bits(c))
          None => Value::Char(0xffffffff)
        }
      None => Value::Char(0xffffffff)
    }
  } else {
    // 多字节 Unicode 字符（可能是 UTF-16 长度 2）。
    for c in raw {
      return Value::Char(char_to_julia_bits(c))
    }
    Value::Char(0xffffffff)
  }
}

///|
/// 处理字符字面量中的 `\xNN` 序列。`body` 形如 `\xc0`、`\xc0\xa0`、
/// `\xce\xb1`。连续字节构成合法 UTF-8 时解码为码点；否则（单字节、
/// overlong、malformed）把每个字节依次放入 Char 的连续高位字节。
fn char_from_hex_byte_escapes(body : String) -> Value {
  let chars = body.to_array()
  let bytes : Array[Int32] = []
  let mut i = 0
  // Julia 允许 `\x` 后跟 1~2 位十六进制数字（`'\x3'` 即 0x03）。
  while i + 2 < chars.length() &&
        chars[i] == '\\' &&
        chars[i + 1] == 'x' &&
        chars[i + 2].is_ascii_hexdigit() {
    let mut digits = chars[i + 2].to_string()
    let mut step = 3
    if i + 3 < chars.length() && chars[i + 3].is_ascii_hexdigit() {
      digits = digits + chars[i + 3].to_string()
      step = 4
    }
    match parse_code(digits, radix=16) {
      Some(b) => bytes.push(b)
      None => break
    }
    i += step
  }
  if bytes.is_empty() {
    return Value::Char(0xffffffff)
  }
  // 严格 UTF-8 判定：合法且恰好覆盖所有字节才解码为码点。
  match utf8_escape_group(chars, 0) {
    Some((n, cp)) if n == bytes.length() =>
      match cp.to_char() {
        Some(c) => return Value::Char(char_to_julia_bits(c))
        None => ()
      }
    _ => ()
  }
  // 非法序列：字节依次放入高位（最多 4 个）。
  let mut bits : UInt32 = 0
  let mut shift = 24
  for b in bytes {
    if shift < 0 {
      break
    }
    bits = bits | (b << shift).reinterpret_as_uint()
    shift -= 8
  }
  Value::Char(bits)
}

///|
/// 将连续的 `\xNN\xNN` UTF-8 字节转义解码为单个码点。
fn decode_utf8_escaped_bytes(body : String) -> Int32? {
  let chars = body.to_array()
  let bytes : Array[Int32] = []
  let mut i = 0
  while i + 3 < chars.length() {
    if chars[i] != '\\' || chars[i + 1] != 'x' {
      return None
    }
    let hex = chars[i + 2].to_string() + chars[i + 3].to_string()
    match parse_code(hex, radix=16) {
      Some(b) => bytes.push(b)
      None => return None
    }
    i += 4
  }
  if i != chars.length() {
    return None
  }
  if bytes.length() == 2 && bytes[0] >= 0xc0 && bytes[1] >= 0x80 {
    return Some(((bytes[0] & 0x1f) << 6) | (bytes[1] & 0x3f))
  }
  if bytes.length() == 3 && bytes[0] >= 0xe0 {
    return Some(
      ((bytes[0] & 0x0f) << 12) | ((bytes[1] & 0x3f) << 6) | (bytes[2] & 0x3f),
    )
  }
  if bytes.length() == 4 && bytes[0] >= 0xf0 {
    return Some(
      ((bytes[0] & 7) << 18) |
      ((bytes[1] & 0x3f) << 12) |
      ((bytes[2] & 0x3f) << 6) |
      (bytes[3] & 0x3f),
    )
  }
  None
}

///|
/// 从 `chars[start]` 起读取 2~4 个连续 `\xNN`，若它们构成合法的
/// UTF-8 编码则返回（字节数, 码点）；否则返回 None，由调用方按
/// 单字节转义处理。
fn utf8_escape_group(chars : Array[Char], start : Int32) -> (Int32, Int32)? {
  let bytes : Array[Int32] = []
  let mut i = start
  while i + 3 < chars.length() &&
        chars[i] == '\\' &&
        chars[i + 1] == 'x' &&
        chars[i + 2].is_ascii_hexdigit() &&
        chars[i + 3].is_ascii_hexdigit() {
    let hex = chars[i + 2].to_string() + chars[i + 3].to_string()
    match parse_code(hex, radix=16) {
      Some(b) => bytes.push(b)
      None => break
    }
    i += 4
    if bytes.length() == 4 {
      break
    }
  }
  let n = bytes.length()
  if n < 2 {
    return None
  }
  let b0 = bytes[0]
  // 首字节决定该 UTF-8 序列的长度；后续额外的 `\xNN` 属于下一个字符。
  let need = if b0 >= 0xc2 && b0 <= 0xdf {
    2
  } else if b0 >= 0xe0 && b0 <= 0xef {
    3
  } else if b0 >= 0xf0 && b0 <= 0xf4 {
    4
  } else {
    0
  }
  if need == 0 || n < need {
    return None
  }
  let valid = if need == 2 {
    let b1 = bytes[1]
    if b1 >= 0x80 && b1 <= 0xbf {
      Some(((b0 & 0x1f) << 6) | (b1 & 0x3f))
    } else {
      None
    }
  } else if need == 3 {
    let b1 = bytes[1]
    let b2 = bytes[2]
    let b1_ok = if b0 == 0xe0 {
      b1 >= 0xa0 && b1 <= 0xbf
    } else if b0 == 0xed {
      b1 >= 0x80 && b1 <= 0x9f
    } else {
      b1 >= 0x80 && b1 <= 0xbf
    }
    if b1_ok && b2 >= 0x80 && b2 <= 0xbf {
      Some(((b0 & 0x0f) << 12) | ((b1 & 0x3f) << 6) | (b2 & 0x3f))
    } else {
      None
    }
  } else {
    let b1 = bytes[1]
    let b2 = bytes[2]
    let b3 = bytes[3]
    let b1_ok = if b0 == 0xf0 {
      b1 >= 0x90 && b1 <= 0xbf
    } else if b0 == 0xf4 {
      b1 >= 0x80 && b1 <= 0x8f
    } else {
      b1 >= 0x80 && b1 <= 0xbf
    }
    if b1_ok && b2 >= 0x80 && b2 <= 0xbf && b3 >= 0x80 && b3 <= 0xbf {
      Some(
        ((b0 & 7) << 18) |
        ((b1 & 0x3f) << 12) |
        ((b2 & 0x3f) << 6) |
        (b3 & 0x3f),
      )
    } else {
      None
    }
  }
  match valid {
    Some(cp) => Some((need, cp))
    None => None
  }
}

///|
fn parse_code(s : StringView, radix~ : Int32) -> Int32? {
  Some(@string.parse_int(s, radix~)) catch {
    _ => None
  }
}

///|
fn char_to_julia_bits(c : Char) -> UInt32 {
  let cp = c.to_int()
  if cp < 0x80 {
    (cp << 24).reinterpret_as_uint()
  } else if cp < 0x800 {
    (((0xc0 | (cp >> 6)) << 24) | ((0x80 | (cp & 0x3f)) << 16)).reinterpret_as_uint()
  } else if cp < 0x10000 {
    (((0xe0 | (cp >> 12)) << 24) |
    ((0x80 | ((cp >> 6) & 0x3f)) << 16) |
    ((0x80 | (cp & 0x3f)) << 8)).reinterpret_as_uint()
  } else {
    (((0xf0 | ((cp >> 18) & 7)) << 24) |
    ((0x80 | ((cp >> 12) & 0x3f)) << 16) |
    ((0x80 | ((cp >> 6) & 0x3f)) << 8) |
    (0x80 | (cp & 0x3f))).reinterpret_as_uint()
  }
}

///|
/// `var"..."` 的标识符内容：只有紧邻引号（含结尾引号）的连续反斜杠
/// 成对折半，`\"` 同时产生一个引号；其余位置的反斜杠按原样保留。
/// quote 路径的 LIDENT token 已经是 raw 名字，必须与普通 custom string
/// 的无条件折半规则分开处理。
pub fn unescape_var_string(s : String) -> String {
  if !s.contains("\\") {
    return s
  }
  let out = StringBuilder()
  let chars = s.to_array()
  let mut i = 0
  while i < chars.length() {
    if chars[i] != '\\' {
      out.write_char(chars[i])
      i += 1
      continue
    }
    let mut j = i
    while j < chars.length() && chars[j] == '\\' {
      j += 1
    }
    let count = j - i
    let at_delimiter = j >= chars.length() || chars[j] == '"'
    let write_count = if at_delimiter { count / 2 } else { count }
    let mut k = 0
    while k < write_count {
      out.write_char('\\')
      k += 1
    }
    i = j
    if i < chars.length() && chars[i] == '"' {
      out.write_char('"')
      i += 1
    }
  }
  out.to_string()
}

///|
/// 自定义字符串宏（`r"..."`、`x"..."`）使用 raw string 规则：
/// 普通转义不解释，只有位于分隔符前的连续反斜杠数量减半。
pub fn unescape_custom_string(s : String) -> String {
  if !s.contains("\\") {
    return s
  }
  let out = StringBuilder()
  let chars = s.to_array()
  let mut i = 0
  while i < chars.length() {
    if chars[i] != '\\' {
      out.write_char(chars[i])
      i += 1
      continue
    }
    let mut j = i
    while j < chars.length() && chars[j] == '\\' {
      j += 1
    }
    let before_delim = j >= chars.length() || chars[j] == '"'
    let count = j - i
    let write_count = if before_delim { count / 2 } else { count }
    let mut k = 0
    while k < write_count {
      out.write_char('\\')
      k += 1
    }
    i = j
    if i < chars.length() {
      out.write_char(chars[i])
      i += 1
    }
  }
  out.to_string()
}

///|
/// 解析字符串字面量中的转义；词法器保留了原始转义文本。
pub fn unescape_julia_string(s : String) -> String {
  if !s.contains("\\") {
    return s
  }
  let out = StringBuilder()
  let chars = s.to_array()
  let mut i = 0
  while i < chars.length() {
    let c = chars[i]
    if c != '\\' || i + 1 >= chars.length() {
      out.write_char(c)
      i += 1
      continue
    }
    let n = chars[i + 1]
    match n {
      'n' => {
        out.write_char('\n')
        i += 2
      }
      't' => {
        out.write_char('\t')
        i += 2
      }
      'r' => {
        out.write_char('\r')
        i += 2
      }
      'e' => {
        out.write_char('\u{001b}')
        i += 2
      }
      'b' => {
        out.write_char('\u{0008}')
        i += 2
      }
      'f' => {
        out.write_char('\u{000C}')
        i += 2
      }
      'a' => {
        out.write_char('\u{0007}')
        i += 2
      }
      'v' => {
        out.write_char('\u{000B}')
        i += 2
      }
      '\\' => {
        out.write_char('\\')
        i += 2
      }
      '"' => {
        out.write_char('"')
        i += 2
      }
      '\'' => {
        out.write_char('\'')
        i += 2
      }
      '$' => {
        out.write_char('$')
        i += 2
      }
      '`' => {
        out.write_char('`')
        i += 2
      }
      '\n' => {
        // 行尾反斜杠续行：Julia 同时吞掉 LF、CR 与 CRLF。
        i += 2
        if chars[i - 1] == '\r' && i < chars.length() && chars[i] == '\n' {
          i += 1
        }
      }
      '\r' => {
        i += 2
        if i < chars.length() && chars[i] == '\n' {
          i += 1
        }
      }
      'x' =>
        // 连续的 `\xNN` 若组成合法 UTF-8 序列，Julia 字符串保存的是
        // 解码后的字符；只有孤立/非法字节才保留为 `\xNN` 转义。
        match utf8_escape_group(chars, i) {
          Some((byte_count, cp)) => {
            out.write_char(cp.unsafe_to_char())
            i += byte_count * 4
          }
          None => {
            let mut j = i + 2
            let mut digits = ""
            while j < chars.length() &&
                  j < i + 4 &&
                  chars[j].is_ascii_hexdigit() {
              digits = digits + chars[j].to_string()
              j += 1
            }
            match parse_code(digits, radix=16) {
              Some(cp) =>
                if cp >= 0x80 && cp <= 0xFF {
                  // Julia 字符串是字节串；保留 \xNN 与字面 Unicode 的区别，
                  // 序列化时还原为单个 \xNN 字节。
                  out.write_char((0xF0000 + cp).unsafe_to_char())
                } else {
                  out.write_char(cp.unsafe_to_char())
                }
              None => ()
            }
            i = j
          }
        }
      '0'..<='7' => {
        // 八进制转义最多三位；不足三位时按实际读取的位数解码，后续
        // 数字（如 `"\18"` 中的 8）作为普通字符保留。
        let mut j = i + 2
        let mut digits = n.to_string()
        while j < chars.length() &&
              j < i + 4 &&
              chars[j] >= '0' &&
              chars[j] <= '7' {
          digits = digits + chars[j].to_string()
          j += 1
        }
        match parse_code(digits, radix=8) {
          Some(cp) => out.write_char(cp.unsafe_to_char())
          None => ()
        }
        i = j
      }
      'u' | 'U' => {
        let mut j = i + 2
        let mut digits = ""
        if j < chars.length() && chars[j] == '{' {
          j += 1
          while j < chars.length() && chars[j] != '}' {
            digits = digits + chars[j].to_string()
            j += 1
          }
          if j < chars.length() {
            j += 1
          }
        } else {
          let limit = if n == 'U' { 8 } else { 4 }
          while j < chars.length() &&
                j < i + 2 + limit &&
                chars[j].is_ascii_hexdigit() {
            digits = digits + chars[j].to_string()
            j += 1
          }
        }
        match parse_code(digits, radix=16) {
          Some(cp) => out.write_char(cp.unsafe_to_char())
          None => ()
        }
        i = j
      }
      _ => {
        // Julia 对未知转义保留反斜杠。
        out.write_char('\\')
        out.write_char(n)
        i += 2
      }
    }
  }
  out.to_string()
}
