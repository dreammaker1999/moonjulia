///|
/// Julia 前端值的图像（image）读取：把 `serialize` 产出的规范化文本
/// 还原为 `Value` 树。与 `serialize` 互逆，二者构成 image writer/reader。
/// 格式与 `internal/oracle/oracle.jl` 的 `ser` 一致。
///
/// 注意：此工具链中 `String[i]` 返回 UTF-16 码元（UInt16），
/// 全部按 Int 码元处理，仅在与非 ASCII 无关的转义范围内使用。

///|
/// 反序列化 `serialize` 的输出，还原 `Value` 树。
/// 文本必须是完整的单值序列；多余内容或非法转义返回 `Err`。
pub fn deserialize(text : String) -> Result[Value, String] {
  let st : DeserState = { text, pos: 0, }
  match st.parse_value() {
    Ok(v) => {
      st.skip_ws()
      if st.pos < st.text.length() {
        Err("deserialize: unexpected trailing characters at offset \{st.pos}")
      } else {
        Ok(v)
      }
    }
    Err(msg) => Err(msg)
  }
}

///|
/// 结构符、空白与字符串引号集合。
fn is_delim(c : Int32) -> Bool {
  c == 32 ||
  c == 10 ||
  c == 9 ||
  c == 13 ||
  c == 40 ||
  c == 41 ||
  c == 123 ||
  c == 125 ||
  c == 91 ||
  c == 93 ||
  c == 34
}

///|
/// 反序列化游标状态。
priv struct DeserState {
  text : String
  mut pos : Int32
}

///|
fn DeserState::eof(self : DeserState) -> Bool {
  self.pos >= self.text.length()
}

///|
/// 当前码元（仅在非 eof 时调用）。
fn DeserState::cur(self : DeserState) -> Int32 {
  self.text[self.pos].to_int()
}

///|
fn DeserState::skip_ws(self : DeserState) -> Unit {
  while !self.eof() {
    let c = self.cur()
    if c == 32 || c == 10 || c == 9 || c == 13 {
      self.pos += 1
    } else {
      break
    }
  }
}

///|
fn DeserState::err(self : DeserState, what : String) -> String {
  "deserialize: \{what} at offset \{self.pos}"
}

///|
/// 读取一个裸词（到分隔符为止）。
fn DeserState::read_word(self : DeserState) -> String {
  let b = StringBuilder()
  while !self.eof() {
    let c = self.cur()
    if is_delim(c) {
      break
    }
    b.write_char(c.unsafe_to_char())
    self.pos += 1
  }
  b.to_string()
}

///|
/// 读取带引号的字符串（`serialize` 的 `ser_bytes` 格式）。
/// 支持 `\"`、`\\` 与 `\xHH` 转义；调用时当前码元为 '"'。
fn DeserState::read_quoted(self : DeserState) -> Result[String, String] {
  self.pos += 1
  let b = StringBuilder()
  while true {
    if self.eof() {
      return Err(self.err("unterminated string"))
    }
    let c = self.cur()
    self.pos += 1
    if c == 34 {
      return Ok(b.to_string())
    }
    if c == 92 {
      if self.eof() {
        return Err(self.err("unterminated escape"))
      }
      let e = self.cur()
      self.pos += 1
      if e == 34 {
        b.write_char('"')
      } else if e == 92 {
        b.write_char('\\')
      } else if e == 120 {
        // \xHH
        if self.pos + 2 > self.text.length() {
          return Err(self.err("truncated \\x escape"))
        }
        let hi = hex_val(self.cur())
        self.pos += 1
        let lo = hex_val(self.cur())
        self.pos += 1
        match (hi, lo) {
          (Some(h), Some(l)) => b.write_char((h * 16 + l).unsafe_to_char())
          _ => return Err(self.err("invalid \\x escape"))
        }
      } else {
        return Err(self.err("unknown escape"))
      }
    } else {
      b.write_char(c.unsafe_to_char())
    }
  }
  Err(self.err("unreachable"))
}

///|
/// 读取一个 symbol 序列化形式：`:name` 或 `:"quoted"`；调用时当前码元为 ':'。
fn DeserState::read_sym(self : DeserState) -> Result[String, String] {
  self.skip_ws()
  self.pos += 1
  if !self.eof() && self.cur() == 34 {
    self.read_quoted()
  } else {
    let w = self.read_word()
    if w.length() == 0 {
      Err(self.err("empty symbol"))
    } else {
      Ok(w)
    }
  }
}

///|
/// 读取一个裸十进制整数词并转为 Int64。
fn DeserState::read_int64(self : DeserState) -> Result[Int64, String] {
  self.skip_ws()
  let w = self.read_word()
  match parse_dec_int64(w) {
    Some(i) => Ok(i)
    None => Err(self.err("expected integer, got \"\{w}\""))
  }
}

///|
fn parse_dec_int64(w : String) -> Int64? {
  if w.length() == 0 {
    return None
  }
  let mut i = 0
  let mut neg = false
  if w[0].to_int() == 45 {
    neg = true
    i = 1
  } else if w[0].to_int() == 43 {
    i = 1
  }
  if i >= w.length() {
    return None
  }
  let mut acc : Int64 = 0L
  while i < w.length() {
    let c = w[i].to_int()
    if c < 48 || c > 57 {
      return None
    }
    acc = acc * 10L + (c - 48).to_int64()
    i += 1
  }
  Some(if neg { -acc } else { acc })
}

///|
/// 解析无符号十进制词为 UInt64（UInt64 序列化为十进制）。
fn parse_dec_u64(w : String) -> UInt64? {
  if w.length() == 0 {
    return None
  }
  let mut acc : UInt64 = 0UL
  for i = 0; i < w.length(); i = i + 1 {
    let c = w[i].to_int()
    if c < 48 || c > 57 {
      return None
    }
    acc = acc * 10UL + (c - 48).to_uint64()
  }
  Some(acc)
}

///|
fn DeserState::read_dec_u64(self : DeserState) -> Result[UInt64, String] {
  self.skip_ws()
  let w = self.read_word()
  match parse_dec_u64(w) {
    Some(v) => Ok(v)
    None => Err(self.err("expected decimal scalar, got \"\{w}\""))
  }
}

///|
fn hex_val(v : Int32) -> Int32? {
  if v >= 48 && v <= 57 {
    Some(v - 48)
  } else if v >= 97 && v <= 102 {
    Some(v - 87)
  } else if v >= 65 && v <= 70 {
    Some(v - 55)
  } else {
    None
  }
}

///|
/// 解析 "0x…" 形式的无符号十六进制词；宽度不校验前导零，
/// 但总长度必须为 width+2。
fn parse_hex_u64(w : String, width : Int32) -> UInt64? {
  if w.length() != width + 2 || w[0].to_int() != 48 || w[1].to_int() != 120 {
    return None
  }
  let mut acc : UInt64 = 0UL
  for i = 2; i < w.length(); i = i + 1 {
    match hex_val(w[i].to_int()) {
      Some(d) => acc = acc * 16UL + d.to_uint64()
      None => return None
    }
  }
  Some(acc)
}

///|
fn parse_hex_u32(w : String, width : Int32) -> UInt32? {
  if w.length() != width + 2 || w[0].to_int() != 48 || w[1].to_int() != 120 {
    return None
  }
  let mut acc : UInt32 = 0U
  for i = 2; i < w.length(); i = i + 1 {
    match hex_val(w[i].to_int()) {
      Some(d) => acc = acc * 16U + d.reinterpret_as_uint()
      None => return None
    }
  }
  Some(acc)
}

///|
/// 解析一个值（假定已跳过前导空白）。
fn DeserState::parse_value(self : DeserState) -> Result[Value, String] {
  self.skip_ws()
  if self.eof() {
    return Err(self.err("unexpected end of input"))
  }
  let c = self.cur()
  if c == 40 {
    // '('：Expr，head 是 symbol，随后是参数列表
    self.pos += 1
    self.skip_ws()
    if self.eof() || self.cur() != 58 {
      return Err(self.err("expected Expr head symbol"))
    }
    match self.read_sym() {
      Err(e) => Err(e)
      Ok(head) => {
        let args : Array[Value] = []
        while true {
          self.skip_ws()
          if self.eof() {
            return Err(self.err("unterminated Expr"))
          }
          if self.cur() == 41 {
            self.pos += 1
            break
          }
          match self.parse_value() {
            Ok(v) => args.push(v)
            Err(e) => return Err(e)
          }
        }
        Ok(Value::Expr(head~, args~))
      }
    }
  } else if c == 58 {
    // ':'：symbol
    match self.read_sym() {
      Ok(name) => Ok(Value::Sym(name))
      Err(e) => Err(e)
    }
  } else if c == 34 {
    // '"'：字符串
    match self.read_quoted() {
      Ok(s) => Ok(Value::Str(s))
      Err(e) => Err(e)
    }
  } else if c == 91 {
    // '['：Vector
    self.pos += 1
    let xs : Array[Value] = []
    while true {
      self.skip_ws()
      if self.eof() {
        return Err(self.err("unterminated vector"))
      }
      if self.cur() == 93 {
        self.pos += 1
        break
      }
      match self.parse_value() {
        Ok(v) => xs.push(v)
        Err(e) => return Err(e)
      }
    }
    Ok(Value::Vector(xs))
  } else if c == 123 {
    // '{'：带标签值
    self.parse_tagged()
  } else {
    let w = self.read_word()
    if w == "true" {
      Ok(Value::Bool(true))
    } else if w == "false" {
      Ok(Value::Bool(false))
    } else if w == "nothing" {
      Ok(Value::Nothing)
    } else {
      match parse_dec_int64(w) {
        Some(i) => Ok(Value::Int64(i))
        None => Err(self.err("invalid bare token \"\{w}\""))
      }
    }
  }
}

///|
/// 解析 `{…}` 形式的带标签值；调用时当前码元为 '{'。
fn DeserState::parse_tagged(self : DeserState) -> Result[Value, String] {
  self.pos += 1
  self.skip_ws()
  let tag = self.read_word()
  if tag == "L" {
    match self.read_int64() {
      Err(e) => Err(e)
      Ok(line) =>
        match self.parse_value() {
          Err(e) => Err(e)
          Ok(file) =>
            match self.expect_close() {
              Err(e) => Err(e)
              Ok(_) => Ok(Value::Line(line=line.to_int(), file~))
            }
        }
    }
  } else if tag == "Q" {
    match self.parse_value() {
      Err(e) => Err(e)
      Ok(v) =>
        match self.expect_close() {
          Err(e) => Err(e)
          Ok(_) => Ok(Value::Quote(v))
        }
    }
  } else if tag == "G" {
    match self.read_sym() {
      Err(e) => Err(e)
      Ok(m) =>
        match self.read_sym() {
          Err(e) => Err(e)
          Ok(n) =>
            match self.expect_close() {
              Err(e) => Err(e)
              Ok(_) => Ok(Value::Global(mod=m, name=n))
            }
        }
    }
  } else if tag == "ParseError" {
    match self.parse_value() {
      Err(e) => Err(e)
      Ok(Value::Str(msg)) =>
        match self.expect_close() {
          Err(e) => Err(e)
          Ok(_) => Ok(Value::ParseError(msg))
        }
      Ok(_) => Err(self.err("ParseError expects string"))
    }
  } else if tag == "GotoIfNot" {
    match self.parse_value() {
      Err(e) => Err(e)
      Ok(cond) =>
        match self.read_int64() {
          Err(e) => Err(e)
          Ok(dest) =>
            match self.expect_close() {
              Err(e) => Err(e)
              Ok(_) => Ok(Value::GotoIfNot(cond~, dest=dest.to_int()))
            }
        }
    }
  } else if tag == "Return" {
    match self.parse_value() {
      Err(e) => Err(e)
      Ok(v) =>
        match self.expect_close() {
          Err(e) => Err(e)
          Ok(_) => Ok(Value::Return(v))
        }
    }
  } else if tag == "Unreachable" {
    match self.expect_close() {
      Err(e) => Err(e)
      Ok(_) => Ok(Value::Unreachable)
    }
  } else if tag == "Newvar" {
    match self.parse_value() {
      Err(e) => Err(e)
      Ok(v) =>
        match self.expect_close() {
          Err(e) => Err(e)
          Ok(_) => Ok(Value::Newvar(v))
        }
    }
  } else if tag == "Enter" {
    match self.read_int64() {
      Err(e) => Err(e)
      Ok(dest) => {
        self.skip_ws()
        if !self.eof() && self.cur() == 125 {
          self.pos += 1
          Ok(Value::Enter(catch_dest=dest.to_int(), scope=None))
        } else {
          match self.parse_value() {
            Err(e) => Err(e)
            Ok(scope) =>
              match self.expect_close() {
                Err(e) => Err(e)
                Ok(_) =>
                  Ok(Value::Enter(catch_dest=dest.to_int(), scope=Some(scope)))
              }
          }
        }
      }
    }
  } else if tag == "M" {
    let parts : Array[String] = []
    while true {
      self.skip_ws()
      if self.eof() {
        return Err(self.err("unterminated module"))
      }
      if self.cur() == 125 {
        self.pos += 1
        break
      }
      match self.read_sym() {
        Ok(p) => parts.push(p)
        Err(e) => return Err(e)
      }
    }
    Ok(Value::Module(parts))
  } else if tag == "CodeInfo" {
    let fields : Array[Value] = []
    while true {
      self.skip_ws()
      if self.eof() {
        return Err(self.err("unterminated CodeInfo"))
      }
      if self.cur() == 125 {
        self.pos += 1
        break
      }
      match self.parse_value() {
        Ok(v) => fields.push(v)
        Err(e) => return Err(e)
      }
    }
    Ok(Value::CodeInfo({ fields, }))
  } else if tag == "DI" {
    match self.parse_value() {
      Err(e) => Err(e)
      Ok(def) =>
        match self.parse_value() {
          Err(e) => Err(e)
          Ok(linetable) =>
            match self.parse_value() {
              Err(e) => Err(e)
              Ok(Value::Vector(edges)) =>
                match self.parse_value() {
                  Err(e) => Err(e)
                  Ok(Value::Str(codelocs)) =>
                    match self.expect_close() {
                      Err(e) => Err(e)
                      Ok(_) =>
                        Ok(
                          Value::DebugInfo({ def, linetable, edges, codelocs, }),
                        )
                    }
                  Ok(_) => Err(self.err("DI expects string codelocs"))
                }
              Ok(_) => Err(self.err("DI expects vector edges"))
            }
        }
    }
  } else if tag == "?" {
    match self.parse_value() {
      Err(e) => Err(e)
      Ok(Value::Str(ty)) =>
        match self.parse_value() {
          Err(e) => Err(e)
          Ok(Value::Str(repr)) =>
            match self.expect_close() {
              Err(e) => Err(e)
              Ok(_) => Ok(Value::Opaque(ty~, repr~))
            }
          Ok(_) => Err(self.err("? expects two strings"))
        }
      Ok(_) => Err(self.err("? expects two strings"))
    }
  } else if tag == "Int8" {
    match self.read_int64() {
      Err(e) => Err(e)
      Ok(w) =>
        match self.expect_close() {
          Err(e) => Err(e)
          Ok(_) => Ok(Value::Int8(w.to_int()))
        }
    }
  } else if tag == "Int16" {
    match self.read_int64() {
      Err(e) => Err(e)
      Ok(w) =>
        match self.expect_close() {
          Err(e) => Err(e)
          Ok(_) => Ok(Value::Int16(Int16::from_int(w.to_int())))
        }
    }
  } else if tag == "Int32" {
    match self.read_int64() {
      Err(e) => Err(e)
      Ok(w) =>
        match self.expect_close() {
          Err(e) => Err(e)
          Ok(_) => Ok(Value::Int32(w.to_int()))
        }
    }
  } else if tag == "UInt8" {
    match self.read_int64() {
      Err(e) => Err(e)
      Ok(w) =>
        match self.expect_close() {
          Err(e) => Err(e)
          Ok(_) => Ok(Value::UInt8(w.to_byte()))
        }
    }
  } else if tag == "UInt16" {
    match self.read_int64() {
      Err(e) => Err(e)
      Ok(w) =>
        match self.expect_close() {
          Err(e) => Err(e)
          Ok(_) => Ok(Value::UInt16(w.to_uint16()))
        }
    }
  } else if tag == "UInt32" {
    match self.read_int64() {
      Err(e) => Err(e)
      Ok(w) =>
        match self.expect_close() {
          Err(e) => Err(e)
          Ok(_) => Ok(Value::UInt32(w.to_uint()))
        }
    }
  } else if tag == "UInt64" {
    // 序列化为十进制（可能超出 Int64 范围）
    match self.read_dec_u64() {
      Err(e) => Err(e)
      Ok(w) =>
        match self.expect_close() {
          Err(e) => Err(e)
          Ok(_) => Ok(Value::UInt64(w))
        }
    }
  } else if tag == "Float64" {
    match self.read_hex64() {
      Err(e) => Err(e)
      Ok(bits) =>
        match self.expect_close() {
          Err(e) => Err(e)
          Ok(_) => Ok(Value::Float64(bits.reinterpret_as_double()))
        }
    }
  } else if tag == "Float32" {
    match self.read_hex32() {
      Err(e) => Err(e)
      Ok(bits) =>
        match self.expect_close() {
          Err(e) => Err(e)
          Ok(_) => Ok(Value::Float32(float32_of_bits(bits)))
        }
    }
  } else if tag == "Char" {
    match self.read_hex32() {
      Err(e) => Err(e)
      Ok(cp) =>
        match self.expect_close() {
          Err(e) => Err(e)
          Ok(_) => Ok(Value::Char(cp))
        }
    }
  } else if tag == "SSA" {
    match self.read_int64() {
      Err(e) => Err(e)
      Ok(w) =>
        match self.expect_close() {
          Err(e) => Err(e)
          Ok(_) => Ok(Value::SSA(w.to_int()))
        }
    }
  } else if tag == "Slot" {
    match self.read_int64() {
      Err(e) => Err(e)
      Ok(w) =>
        match self.expect_close() {
          Err(e) => Err(e)
          Ok(_) => Ok(Value::Slot(w.to_int()))
        }
    }
  } else if tag == "Arg" {
    match self.read_int64() {
      Err(e) => Err(e)
      Ok(w) =>
        match self.expect_close() {
          Err(e) => Err(e)
          Ok(_) => Ok(Value::Arg(w.to_int()))
        }
    }
  } else if tag == "Goto" {
    match self.read_int64() {
      Err(e) => Err(e)
      Ok(w) =>
        match self.expect_close() {
          Err(e) => Err(e)
          Ok(_) => Ok(Value::Goto(w.to_int()))
        }
    }
  } else {
    // 未知标签 => Tagged（如 Int128/UInt128 的十进制文本）
    self.skip_ws()
    let text = self.read_word()
    match self.expect_close() {
      Err(e) => Err(e)
      Ok(_) => Ok(Value::Tagged(ty=tag, text~))
    }
  }
}

///|
fn DeserState::expect_close(self : DeserState) -> Result[Unit, String] {
  self.skip_ws()
  if !self.eof() && self.cur() == 125 {
    self.pos += 1
    Ok(())
  } else {
    Err(self.err("expected '}'"))
  }
}

///|
/// 读取 "0xHH…" 标量词（宽度由词长决定，最多 16 位十六进制）。
fn DeserState::read_hex64(self : DeserState) -> Result[UInt64, String] {
  self.skip_ws()
  let w = self.read_word()
  match parse_hex_u64(w, w.length() - 2) {
    Some(v) => Ok(v)
    None => Err(self.err("expected hex scalar, got \"\{w}\""))
  }
}

///|
/// 读取 "0xHH…" 标量词（8 位十六进制）。
fn DeserState::read_hex32(self : DeserState) -> Result[UInt32, String] {
  self.skip_ws()
  let w = self.read_word()
  match parse_hex_u32(w, w.length() - 2) {
    Some(v) => Ok(v)
    None => Err(self.err("expected hex scalar, got \"\{w}\""))
  }
}

///|
/// 按 IEEE-754 二进制32 位模式还原 Float。
/// 先在 Double 中精确计算出与位模式对应的值（Float32 的每个值都可被
/// Double 精确表示），再经 `Float::from_double` 取最近邻（此处精确）。
fn float32_of_bits(bits : UInt32) -> Float {
  let sign = (bits >> 31).reinterpret_as_int()
  let exp = ((bits >> 23) & 0xFFU).reinterpret_as_int()
  let mant = (bits & 0x7FFFFFU).reinterpret_as_int()
  if exp == 255 {
    // Inf / NaN
    let nan_or_inf = if mant == 0 { 1.0 / 0.0 } else { 0.0 / 0.0 }
    return Float::from_double(if sign == 1 { -nan_or_inf } else { nan_or_inf })
  }
  let v = if exp == 0 && mant == 0 {
    0.0
  } else if exp == 0 {
    // 非规格化：mant * 2^-149
    mant.to_double() * pow2_double(-149)
  } else {
    (1.0 + mant.to_double() / 8388608.0) * pow2_double(exp - 127)
  }
  Float::from_double(if sign == 1 { -v } else { v })
}

///|
/// 2 的整数次幂（n 可为负）。
fn pow2_double(n : Int32) -> Double {
  let mut r = 1.0
  if n >= 0 {
    for _i = 0; _i < n; _i = _i + 1 {
      r = r * 2.0
    }
  } else {
    for _i = 0; _i < -n; _i = _i + 1 {
      r = r * 0.5
    }
  }
  r
}
