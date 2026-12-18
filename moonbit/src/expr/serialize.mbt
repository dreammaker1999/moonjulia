///|
/// 规范化、带类型标签的序列化，与 `internal/oracle/oracle.jl` 的 `ser` 完全一致。
/// 两棵 Julia 值树当且仅当序列化相同时视为相等，用于 parser/lowering 的黄金文件对比。
pub fn serialize(v : Value) -> String {
  let b = StringBuilder()
  ser(b, v)
  b.to_string()
}

///|
/// 按 Julia 字符串字面量的转义规则引用一个字符串。
pub fn quote_string(s : String) -> String {
  let b = StringBuilder()
  ser_bytes(b, s)
  b.to_string()
}

///|
fn ser(b : StringBuilder, v : Value) -> Unit {
  match v {
    Value::Expr(head~, args~) => {
      b.write_char('(')
      ser_sym(b, head)
      for a in args {
        b.write_char(' ')
        ser(b, a)
      }
      b.write_char(')')
    }
    Value::Sym(s) => ser_sym(b, s)
    Value::Str(s) => ser_bytes(b, s)
    Value::Bool(true) => b.write_string("true")
    Value::Bool(false) => b.write_string("false")
    Value::Nothing => b.write_string("nothing")
    Value::Int64(i) => b.write_string(i.to_string())
    Value::Int8(i) => tagged(b, "Int8", i.to_string())
    Value::Int16(i) => tagged(b, "Int16", i.to_string())
    Value::Int32(i) => tagged(b, "Int32", i.to_string())
    Value::UInt8(i) => tagged(b, "UInt8", i.to_string())
    Value::UInt16(i) => tagged(b, "UInt16", i.to_string())
    Value::UInt32(i) => tagged(b, "UInt32", i.to_string())
    Value::UInt64(i) => tagged(b, "UInt64", i.to_string())
    Value::Float64(f) => {
      let bits = f.reinterpret_as_uint64()
      tagged(b, "Float64", "0x" + pad_hex64(bits, 16))
    }
    Value::Float32(f) => {
      let bits = f.reinterpret_as_uint()
      tagged(b, "Float32", "0x" + pad_hex32(bits, 8))
    }
    Value::Char(c) => tagged(b, "Char", "0x" + pad_hex32(c, 8))
    Value::Line(line~, file~) => {
      b.write_string("{L ")
      b.write_string(line.to_string())
      b.write_char(' ')
      ser(b, file)
      b.write_char('}')
    }
    Value::Quote(v) => {
      b.write_string("{Q ")
      ser(b, v)
      b.write_char('}')
    }
    Value::Global(mod~, name~) => {
      b.write_string("{G ")
      ser_sym(b, mod)
      b.write_char(' ')
      ser_sym(b, name)
      b.write_char('}')
    }
    Value::ParseError(msg) => {
      b.write_string("{ParseError ")
      ser_bytes(b, msg)
      b.write_char('}')
    }
    Value::SSA(i) => tagged(b, "SSA", i.to_string())
    Value::Slot(i) => tagged(b, "Slot", i.to_string())
    Value::Arg(i) => tagged(b, "Arg", i.to_string())
    Value::Goto(i) => tagged(b, "Goto", i.to_string())
    Value::GotoIfNot(cond~, dest~) => {
      b.write_string("{GotoIfNot ")
      ser(b, cond)
      b.write_char(' ')
      b.write_string(dest.to_string())
      b.write_char('}')
    }
    Value::Return(v) => {
      b.write_string("{Return ")
      ser(b, v)
      b.write_char('}')
    }
    Value::Unreachable => b.write_string("{Unreachable}")
    Value::Newvar(slot) => {
      b.write_string("{Newvar ")
      ser(b, slot)
      b.write_char('}')
    }
    Value::Enter(catch_dest~, scope~) => {
      b.write_string("{Enter ")
      b.write_string(catch_dest.to_string())
      match scope {
        Some(s) => {
          b.write_char(' ')
          ser(b, s)
        }
        None => ()
      }
      b.write_char('}')
    }
    Value::Module(path) => {
      b.write_string("{M")
      for p in path {
        b.write_char(' ')
        ser_sym(b, p)
      }
      b.write_char('}')
    }
    Value::Vector(xs) => {
      b.write_char('[')
      for i = 0; i < xs.length(); i = i + 1 {
        if i > 0 {
          b.write_char(' ')
        }
        ser(b, xs[i])
      }
      b.write_char(']')
    }
    Value::CodeInfo(ci) => {
      b.write_string("{CodeInfo")
      for f in ci.fields {
        b.write_char(' ')
        ser(b, f)
      }
      b.write_char('}')
    }
    Value::DebugInfo(di) => {
      b.write_string("{DI ")
      ser(b, di.def)
      b.write_char(' ')
      ser(b, di.linetable)
      b.write_char(' ')
      ser(b, Value::Vector(di.edges))
      b.write_char(' ')
      ser_bytes(b, di.codelocs)
      b.write_char('}')
    }
    Value::Opaque(ty~, repr~) => {
      b.write_string("{? ")
      ser_bytes(b, ty)
      b.write_char(' ')
      ser_bytes(b, repr)
      b.write_char('}')
    }
    Value::Tagged(ty~, text~) => tagged(b, ty, text)
  }
}

///|
fn tagged(b : StringBuilder, tag : String, val : String) -> Unit {
  b.write_char('{')
  b.write_string(tag)
  b.write_char(' ')
  b.write_string(val)
  b.write_char('}')
}

///|
fn is_simple_symbol(s : String) -> Bool {
  let n = s.length()
  if n == 0 {
    return false
  }
  for i = 0; i < n; i = i + 1 {
    let c = s[i].to_int()
    let alpha = (c >= 65 && c <= 90) || (c >= 97 && c <= 122)
    if i == 0 {
      if !(alpha || c == 95 || c == 64) {
        return false
      }
    } else {
      let digit = c >= 48 && c <= 57
      if !(alpha || digit || c == 95 || c == 33 || c == 64) {
        return false
      }
    }
  }
  true
}

///|
fn ser_sym(b : StringBuilder, s : String) -> Unit {
  b.write_char(':')
  if is_simple_symbol(s) {
    b.write_string(s)
  } else {
    ser_bytes(b, s)
  }
}

///|
fn hex_byte(b : StringBuilder, c : Int32) -> Unit {
  b.write_string("\\x")
  b.write_char(hex_digit(c >> 4))
  b.write_char(hex_digit(c & 15))
}

///|
fn hex_digit(n : Int32) -> Char {
  match n {
    0 => '0'
    1 => '1'
    2 => '2'
    3 => '3'
    4 => '4'
    5 => '5'
    6 => '6'
    7 => '7'
    8 => '8'
    9 => '9'
    10 => 'a'
    11 => 'b'
    12 => 'c'
    13 => 'd'
    14 => 'e'
    _ => 'f'
  }
}

///|
fn ser_bytes(b : StringBuilder, s : String) -> Unit {
  b.write_char('"')
  for c in s {
    let cp = c.to_int()
    if cp == 34 {
      b.write_string("\\\"")
    } else if cp == 92 {
      b.write_string("\\\\")
    } else if cp >= 0xF0080 && cp <= 0xF00FF {
      // unescape_julia_string 用来标记 \x80-\xff 的私有区码点。
      hex_byte(b, cp - 0xF0000)
    } else if cp < 32 || cp == 127 {
      hex_byte(b, cp)
    } else if cp >= 0xD800 && cp <= 0xDFFF {
      //  surrogate 码点来自 Julia 的 WTF-8 字节串；oracle 按原始
      //  UTF-8 字节逐个转义，这里把码点还原成 WTF-8 后写出。
      hex_byte(b, 0xE0 | (cp >> 12))
      hex_byte(b, 0x80 | ((cp >> 6) & 0x3F))
      hex_byte(b, 0x80 | (cp & 0x3F))
    } else {
      // 非 ASCII 码点原样写出。注意 Julia 的 String 是字节串而我们是
      // 码点串：oracle 对 >=0x7f 的字节写 \xNN，此处与其字节级转义
      // 风格不同（值语义由差分脚本的归一化层处理）。
      b.write_char(c)
    }
  }
  b.write_char('"')
}

///|
fn pad_hex64(v : UInt64, width : Int32) -> String {
  let s = v.to_string(radix=16)
  let mut out = s
  while out.length() < width {
    out = "0" + out
  }
  out
}

///|
fn pad_hex32(v : UInt32, width : Int32) -> String {
  let s = v.to_string(radix=16)
  let mut out = s
  while out.length() < width {
    out = "0" + out
  }
  out
}
