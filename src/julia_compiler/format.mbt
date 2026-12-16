///|
/// 稳定的字段级文本格式，供 Julia oracle 与 MoonBit 差分。
/// 每个 CodeInfo 独立成段；嵌套节点由调用方按遍历顺序输出一次。
pub fn format_code_info(
  ci : CodeInfo,
  cfg~ : Bool = true,
  defuse~ : Bool = true,
) -> String {
  let out = StringBuilder::new()
  format_ci(out, ci)
  if cfg {
    out.write_string("CFG\n")
    format_cfg(out, compute_cfg(ci))
  }
  if defuse {
    out.write_string("DEFUSE\n")
    for slot in scan_slot_def_use(ci) {
      out.write_string("slot ")
      out.write_string(slot.slot.to_string())
      out.write_string(" defs=[")
      out.write_string(slot.defs.map(fn(i) { i.to_string() }).join(","))
      out.write_string("] uses=[")
      out.write_string(slot.uses.map(fn(i) { i.to_string() }).join(","))
      out.write_string("]\n")
    }
  }
  out.write_string("VALIDATION skipped\n")
  out.to_string()
}

///|
pub fn format_inference_result(
  ci : CodeInfo,
  result : InferenceResult,
) -> String {
  let out = StringBuilder::new()
  out.write_string("INFER ret=")
  out.write_string(ir_type_name(result.return_type()))
  out.write_char('\n')
  for i in 1..<=ci.code.length() {
    out.write_string("ssa ")
    out.write_string(i.to_string())
    out.write_char(' ')
    out.write_string(ir_type_name(result.ssa_type(i)))
    out.write_char('\n')
  }
  out.to_string()
}

///|
fn format_ci(out : StringBuilder, ci : CodeInfo) -> Unit {
  out.write_string("CODEINFO id=0 module=")
  out.write_string(ci.module_name)
  out.write_char('\n')
  field(out, "debuginfo", ci.debuginfo)
  field(out, "ssavaluetypes", ci.ssavaluetypes.to_string())
  field(
    out,
    "ssaflags",
    "[" + ci.ssaflags.map(fn(f) { f.to_string() }).join(",") + "]",
  )
  field(out, "slotnames", "[" + ci.slotnames.map(julia_quote).join(",") + "]")
  field(
    out,
    "slotflags",
    "[" + ci.slotflags.map(fn(f) { f.to_string() }).join(",") + "]",
  )
  field(out, "slottypes", ci.slottypes)
  field(out, "rettype", ci.rettype)
  field(out, "parent", ci.parent)
  field(out, "edges", ci.edges)
  field(out, "min_world", ci.min_world.to_string())
  field(out, "max_world", ci.max_world.to_string())
  field(
    out,
    "method_for_inference_limit_heuristics",
    ci.method_for_inference_limit_heuristics,
  )
  field(out, "nargs", ci.nargs.to_string())
  field(out, "propagate_inbounds", ci.propagate_inbounds.to_string())
  field(out, "has_fcall", ci.has_fcall.to_string())
  field(out, "has_image_globalref", ci.has_image_globalref.to_string())
  field(out, "nospecializeinfer", ci.nospecializeinfer.to_string())
  field(out, "isva", ci.isva.to_string())
  field(out, "inlining", ci.inlining.to_string())
  field(out, "constprop", ci.constprop.to_string())
  field(out, "purity", ci.purity.to_string())
  field(out, "inlining_cost", ci.inlining_cost.to_string())
  field(out, "statements", ci.code.length().to_string())
  for i, statement in ci.code {
    out.write_string("  ")
    out.write_string((i + 1).to_string())
    out.write_char(' ')
    format_statement(out, statement)
    out.write_char('\n')
  }
}

///|
fn field(out : StringBuilder, name : String, value : String) -> Unit {
  out.write_string("  ")
  out.write_string(name)
  out.write_char('=')
  out.write_string(value)
  out.write_char('\n')
}

///|
fn format_statement(out : StringBuilder, statement : IRStatement) -> Unit {
  match statement {
    IRStatement::Expr(expr) => format_expr(out, expr)
    IRStatement::Return(value) => {
      out.write_string("return(")
      match value {
        Some(value) => format_value(out, value)
        None => out.write_string("undef")
      }
      out.write_char(')')
    }
    IRStatement::Goto(label~) => {
      out.write_string("goto ")
      out.write_string(label.to_string())
    }
    IRStatement::GotoIfNot(cond~, dest~) => {
      out.write_string("gotoifnot ")
      format_value(out, cond)
      out.write_string(" dest=")
      out.write_string(dest.to_string())
    }
    IRStatement::Enter(catch_dest~, scope~) => {
      out.write_string("enter dest=")
      out.write_string(catch_dest.to_string())
      out.write_string(" scope=")
      match scope {
        Some(value) => format_value(out, value)
        None => out.write_string("nothing")
      }
    }
    IRStatement::Newvar(slot) => {
      out.write_string("newvar ")
      format_value(out, IRValue::Slot(slot))
    }
    IRStatement::Phi(edges~, values~) => {
      out.write_string("PhiNode(edges=[")
      out.write_string(edges.map(fn(e) { e.to_string() }).join(","))
      out.write_string("],values=[")
      for i, value in values {
        if i > 0 {
          out.write_char(',')
        }
        format_value(out, value)
      }
      out.write_string("])")
    }
    IRStatement::PhiC(values~) => {
      out.write_string("PhiCNode(values=[")
      for i, value in values {
        if i > 0 {
          out.write_char(',')
        }
        format_value(out, value)
      }
      out.write_string("])")
    }
    IRStatement::Upsilon(value) => {
      out.write_string("UpsilonNode(")
      match value {
        Some(value) => format_value(out, value)
        None => ()
      }
      out.write_char(')')
    }
    IRStatement::Pi(value~, refinement~) => {
      out.write_string("PiNode(")
      format_value(out, value)
      out.write_char(',')
      out.write_string(refinement)
      out.write_char(')')
    }
    IRStatement::Nothing => out.write_string("Literal(Nothing)")
    IRStatement::Other(value) => format_value(out, value)
  }
}

///|
fn format_value(out : StringBuilder, value : IRValue) -> Unit {
  match value {
    IRValue::Slot(slot) => {
      out.write_string("Slot(")
      out.write_string(slot.id.to_string())
      out.write_char(')')
    }
    IRValue::Argument(id) => {
      out.write_string("Argument(")
      out.write_string(id.to_string())
      out.write_char(')')
    }
    IRValue::SSA(value) => {
      out.write_string("SSA(")
      out.write_string(value.id.to_string())
      out.write_char(')')
    }
    IRValue::Global(global) => {
      out.write_string("Global(")
      out.write_string(normalize_module(global.module_name))
      out.write_char('.')
      out.write_string(global.name)
      out.write_char(')')
    }
    IRValue::Quote(inner) => {
      out.write_string("Quote(")
      format_value(out, inner)
      out.write_char(')')
    }
    IRValue::Literal(literal) => format_literal(out, literal)
    IRValue::StaticParameter(id) => {
      out.write_string("StaticParameter(")
      out.write_string(id.to_string())
      out.write_char(')')
    }
    IRValue::Expr(expr) => format_expr(out, expr)
    IRValue::Symbol(name) => {
      out.write_string("Symbol(")
      out.write_string(julia_quote(name))
      out.write_char(')')
    }
    IRValue::Module(name) => {
      out.write_string("Module(")
      out.write_string(normalize_module(name))
      out.write_char(')')
    }
    IRValue::NestedCodeInfo(_) => out.write_string("CodeInfo(nested)")
    IRValue::OpaqueValue(ty~, text~) => {
      out.write_string("Opaque(")
      out.write_string(ty)
      out.write_char(',')
      out.write_string(julia_quote(text))
      out.write_char(')')
    }
    IRValue::Undef => out.write_string("#undef")
  }
}

///|
fn normalize_module(name : String) -> String {
  if name.has_prefix("Main.") {
    name[5:].to_string()
  } else {
    name
  }
}

///|
fn format_expr(out : StringBuilder, expr : IRExpr) -> Unit {
  out.write_string("Expr(")
  out.write_string(julia_quote(expr.head))
  for arg in expr.args {
    out.write_char(',')
    format_value(out, arg)
  }
  out.write_char(')')
}

///|
fn format_literal(out : StringBuilder, literal : IRLiteral) -> Unit {
  match literal {
    IRLiteral::Nothing => out.write_string("Literal(Nothing)")
    IRLiteral::Bool(value) => {
      out.write_string("Literal(Bool,")
      out.write_string(value.to_string())
      out.write_char(')')
    }
    IRLiteral::Int64(value) => {
      out.write_string("Literal(Int64,")
      out.write_string(value.to_string())
      out.write_char(')')
    }
    IRLiteral::Int32(value) => {
      out.write_string("Literal(Int32,")
      out.write_string(value.to_string())
      out.write_char(')')
    }
    IRLiteral::Int16(value) => {
      out.write_string("Literal(Int16,")
      out.write_string(value.to_string())
      out.write_char(')')
    }
    IRLiteral::Int8(value) => {
      out.write_string("Literal(Int8,")
      out.write_string(value.to_string())
      out.write_char(')')
    }
    IRLiteral::UInt64(value) => {
      out.write_string("Literal(UInt64,")
      out.write_string(value.to_string())
      out.write_char(')')
    }
    IRLiteral::UInt32(value) => {
      out.write_string("Literal(UInt32,")
      out.write_string(value.to_string())
      out.write_char(')')
    }
    IRLiteral::UInt16(value) => {
      out.write_string("Literal(UInt16,")
      out.write_string(value.to_string())
      out.write_char(')')
    }
    IRLiteral::UInt8(value) => {
      out.write_string("Literal(UInt8,")
      out.write_string(value.to_int().to_string())
      out.write_char(')')
    }
    IRLiteral::Float64(value) => {
      out.write_string("Literal(Float64,bits=")
      out.write_string(value.reinterpret_as_int64().to_string())
      out.write_char(')')
    }
    IRLiteral::Float32(value) => {
      out.write_string("Literal(Float32,bits=")
      out.write_string(value.reinterpret_as_int().to_string())
      out.write_char(')')
    }
    IRLiteral::Char(value) => {
      out.write_string("Literal(Char,")
      // expr.Char 保存 Julia Char 的 UTF-8 高位字节表示；UInt32(::Char)
      // 则是 Unicode 码点。合法 UTF-8 字节序列在这里还原为码点。
      out.write_string(char_bits_codepoint(value).to_string())
      out.write_char(')')
    }
    IRLiteral::String(value) => {
      out.write_string("Literal(String,")
      out.write_string(julia_quote(value))
      out.write_char(')')
    }
    IRLiteral::Opaque(ty~, text~) => {
      out.write_string("Literal(Opaque,")
      out.write_string(ty)
      out.write_char(',')
      out.write_string(julia_quote(text))
      out.write_char(')')
    }
  }
}

///|
fn format_cfg(out : StringBuilder, cfg : CFG) -> Unit {
  out.write_string("index=[")
  out.write_string(cfg.index.map(fn(i) { i.to_string() }).join(","))
  out.write_string("]\n")
  for b, block in cfg.blocks {
    out.write_string("block ")
    out.write_string((b + 1).to_string())
    out.write_string(" range=")
    out.write_string(block.range.first.to_string())
    out.write_char(':')
    out.write_string(block.range.last.to_string())
    out.write_string(" preds=[")
    out.write_string(block.preds.map(fn(i) { i.to_string() }).join(","))
    out.write_string("] succs=[")
    out.write_string(block.succs.map(fn(i) { i.to_string() }).join(","))
    out.write_string("]\n")
  }
}

///|
fn char_bits_codepoint(bits : UInt32) -> UInt32 {
  let b0 = (bits >> 24) & 0xffU
  if b0 < 0x80U {
    b0
  } else if b0 >= 0xc2U && b0 < 0xe0U && (bits & 0x40000000U) != 0 {
    ((b0 & 0x1fU) << 6) | ((bits >> 16) & 0x3fU)
  } else if b0 >= 0xe0U && b0 < 0xf0U {
    ((b0 & 0x0fU) << 12) | (((bits >> 16) & 0x3fU) << 6) | ((bits >> 8) & 0x3fU)
  } else if b0 >= 0xf0U && b0 < 0xf5U {
    ((b0 & 7U) << 18) |
    (((bits >> 16) & 0x3fU) << 12) |
    (((bits >> 8) & 0x3fU) << 6) |
    (bits & 0x3fU)
  } else {
    bits
  }
}

///|
fn julia_quote(text : String) -> String {
  let out = StringBuilder::new()
  out.write_char('"')
  for c in text {
    match c {
      '"' => out.write_string("\\\"")
      '$' => out.write_string("\\$")
      '\\' => out.write_string("\\\\")
      '\n' => out.write_string("\\n")
      '\r' => out.write_string("\\r")
      '\t' => out.write_string("\\t")
      '\u{1b}' => out.write_string("\\e")
      _ if c.to_int() < 0x20 => {
        out.write_string("\\x")
        out.write_string(c.to_int().to_string())
      }
      _ => out.write_char(c)
    }
  }
  out.write_char('"')
  out.to_string()
}
