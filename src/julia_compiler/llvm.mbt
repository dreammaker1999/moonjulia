///|
/// 最小、可验证的 LLVM IR 文本后端。
///
/// 当前 ABI 只覆盖 `#self#` 之外的整数参数与 i64 返回值；比较结果是 i1。
/// 动态调用、Phi/Upsilon、异常、字符串和浮点运算会返回明确错误，而不是
/// 生成语义不完整的模块。后续接入 Julia runtime 时应在此处增加 ABI 与
/// GC/异常状态映射，而不是让 LLVM 后端直接理解 Julia AST。
priv struct LLVMGenerator {
  out : StringBuilder
  ir : IRCode
  mut terminated : Bool
  mut error : String?
}

///|
pub fn ircode_to_llvm(
  ir : IRCode,
  function_name~ : String,
) -> Result[String, String] {
  if ir.arg_count < 1 {
    return Err("LLVM: function must include #self# argument")
  }
  if !ir.new_nodes.is_empty() {
    return Err("LLVM: Phi/Pi/Upsilon nodes are not supported yet")
  }
  let parameter_count = ir.arg_count - 1
  let params : Array[String] = []
  for i in 0..<parameter_count {
    params.push("i64 %arg\{i}")
  }
  let g = LLVMGenerator::{
    out: StringBuilder::new(),
    ir,
    terminated: false,
    error: None,
  }
  g.out.write_string("define i64 @")
  g.out.write_string(llvm_symbol(function_name))
  g.out.write_char('(')
  g.out.write_string(params.join(", "))
  g.out.write_string(") {\n")
  let blocks = ir.block_ranges
  if blocks.is_empty() {
    if ir.statements.is_empty() {
      return Err("LLVM: empty function has no entry block")
    }
    g.emit_block(
      1,
      { first: 1, last: ir.statements.length(), },
      logical_block=1,
    )
  } else {
    for logical, output in ir.block_map {
      if logical == 0 || output == 0 {
        continue
      }
      if g.error is Some(_) {
        break
      }
      if logical >= 1 && logical < ir.block_map.length() {
        g.emit_block(output, blocks[output - 1], logical_block=logical)
      }
    }
  }
  match g.error {
    Some(message) => Err("LLVM: " + message)
    None => {
      g.out.write_string("}\n")
      Ok(g.out.to_string())
    }
  }
}

///|
fn LLVMGenerator::emit_block(
  self : LLVMGenerator,
  block : Int32,
  range : StmtRange,
  logical_block~ : Int32,
) -> Unit {
  self.terminated = false
  self.out.write_string("bb\{block}:\n")
  let last = Int32::min(range.last, self.ir.statements.length())
  for inst in range.first..<=last {
    if inst < 1 {
      continue
    }
    self.emit_statement(
      inst,
      self.ir.statements[inst - 1],
      block,
      logical_block~,
    )
    if self.error is Some(_) {
      break
    }
    if self.terminated {
      // 死代码仍可能在 ReturnNode 后作为 Nothing 保留；LLVM 不允许在
      // terminator 后继续追加指令，因此停止输出此块。
      break
    }
  }
  if !self.terminated && self.error is None {
    let next = self.map_block(logical_block + 1)
    if next > 0 {
      self.out.write_string("  br label %bb\{next}\n")
    } else {
      self.out.write_string("  unreachable\n")
    }
  }
}

///|
fn LLVMGenerator::emit_statement(
  self : LLVMGenerator,
  inst : Int32,
  statement : IRStatement,
  block : Int32,
  logical_block~ : Int32,
) -> Unit {
  match statement {
    IRStatement::Other(value) => self.emit_value(inst, value)
    IRStatement::Expr(expr) => self.emit_expr(inst, expr)
    IRStatement::Return(value) => {
      match value {
        Some(IRValue::Literal(IRLiteral::Nothing)) =>
          self.fail("nothing return is not supported")
        Some(value) => {
          let operand = self.operand(value)
          if self.value_is_i1(value) {
            self.fail("i1 return is not supported by the i64 ABI")
          } else {
            self.out.write_string("  ret i64 ")
            self.out.write_string(operand)
            self.out.write_char('\n')
          }
        }
        None => self.out.write_string("  unreachable\n")
      }
      self.terminated = true
    }
    IRStatement::Goto(label~) => {
      let target = self.map_block(label)
      self.require_block(target)
      if target > 0 {
        self.out.write_string("  br label %bb\{target}\n")
      }
      self.terminated = true
    }
    IRStatement::GotoIfNot(cond~, dest~) => {
      let target = self.map_block(dest)
      let next = self.map_block(logical_block + 1)
      self.require_block(target)
      self.require_block(next)
      let condition = self.operand(cond)
      if target > 0 && next > 0 {
        self.out.write_string("  br i1 ")
        self.out.write_string(condition)
        self.out.write_string(", label %bb\{target}, label %bb\{next}\n")
      }
      self.terminated = true
    }
    IRStatement::Nothing => ()
    _ => self.fail("unsupported statement at SSA \{inst}")
  }
}

///|
fn LLVMGenerator::emit_value(
  self : LLVMGenerator,
  inst : Int32,
  value : IRValue,
) -> Unit {
  match value {
    IRValue::Expr(expr) => self.emit_expr(inst, expr)
    IRValue::Literal(_) | IRValue::Global(_) => ()
    IRValue::SSA(source) => {
      let operand = self.operand(IRValue::SSA(source))
      self.out.write_string("  %s\{inst} = add i64 ")
      self.out.write_string(operand)
      self.out.write_string(", 0\n")
    }
    _ => self.fail("unsupported value at SSA \{inst}")
  }
}

///|
fn LLVMGenerator::emit_expr(
  self : LLVMGenerator,
  inst : Int32,
  expr : IRExpr,
) -> Unit {
  if expr.head != "call" || expr.args.is_empty() {
    self.fail("only simple calls are supported at SSA \{inst}")
  }
  let callee = self.callee_name(expr.args[0])
  let args = expr.args[1:]
  match callee {
    Some("+" | "-" | "*" | "/" | "%" | "div" | "rem") => {
      self.require_arity(callee.unwrap(), args.length(), 2)
      let opcode = match callee.unwrap() {
        "+" => "add"
        "-" => "sub"
        "*" => "mul"
        "/" | "div" => "sdiv"
        "%" | "rem" => "srem"
        _ => "add"
      }
      self.out.write_string("  %s\{inst} = \{opcode} i64 ")
      self.out.write_string(self.operand(args[0]))
      self.out.write_string(", ")
      self.out.write_string(self.operand(args[1]))
      self.out.write_char('\n')
    }
    Some("<" | "<=" | ">" | ">=" | "==" | "===" | "!=" | "!==") => {
      self.require_arity(callee.unwrap(), args.length(), 2)
      let predicate = match callee.unwrap() {
        "<" => "slt"
        "<=" => "sle"
        ">" => "sgt"
        ">=" => "sge"
        "==" | "===" => "eq"
        "!=" | "!==" => "ne"
        _ => "eq"
      }
      self.out.write_string("  %s\{inst} = icmp \{predicate} i64 ")
      self.out.write_string(self.operand(args[0]))
      self.out.write_string(", ")
      self.out.write_string(self.operand(args[1]))
      self.out.write_char('\n')
    }
    Some("!" | "not_int") if args.length() == 1 => {
      self.out.write_string("  %s\{inst} = xor i1 ")
      self.out.write_string(self.operand(args[0]))
      self.out.write_string(", true\n")
    }
    Some(name) => self.fail("unsupported runtime call \{name} at SSA \{inst}")
    None => self.fail("indirect call at SSA \{inst}")
  }
}

///|
fn LLVMGenerator::operand(self : LLVMGenerator, value : IRValue) -> String {
  match value {
    IRValue::Argument(id) if id >= 2 => "%arg\{id - 2}"
    IRValue::SSA(ssa) => "%s\{ssa.id}"
    IRValue::Literal(IRLiteral::Int64(value)) => value.to_string()
    IRValue::Literal(IRLiteral::Int32(value)) => value.to_string()
    IRValue::Literal(IRLiteral::Int16(value)) => value.to_string()
    IRValue::Literal(IRLiteral::Int8(value)) => value.to_string()
    IRValue::Literal(IRLiteral::UInt64(value)) => value.to_string()
    IRValue::Literal(IRLiteral::UInt32(value)) => value.to_string()
    IRValue::Literal(IRLiteral::UInt16(value)) => value.to_string()
    IRValue::Literal(IRLiteral::UInt8(value)) => value.to_int().to_string()
    IRValue::Literal(IRLiteral::Bool(value)) =>
      if value {
        "true"
      } else {
        "false"
      }
    _ => {
      self.fail("unsupported operand")
      "0"
    }
  }
}

///|
fn LLVMGenerator::value_is_i1(self : LLVMGenerator, value : IRValue) -> Bool {
  match value {
    IRValue::Literal(IRLiteral::Bool(_)) => true
    IRValue::SSA(ssa) =>
      if ssa.id >= 1 && ssa.id <= self.ir.statements.length() {
        match self.ir.statements[ssa.id - 1] {
          IRStatement::Other(IRValue::Expr(expr)) | IRStatement::Expr(expr) =>
            if expr.head == "call" && !expr.args.is_empty() {
              match self.callee_name(expr.args[0]) {
                Some(
                  "<"
                  | "<="
                  | ">"
                  | ">="
                  | "=="
                  | "==="
                  | "!="
                  | "!=="
                  | "!"
                  | "not_int",
                ) => true
                _ => false
              }
            } else {
              false
            }
          _ => false
        }
      } else {
        false
      }
    _ => false
  }
}

///|
fn LLVMGenerator::callee_name(
  self : LLVMGenerator,
  callee : IRValue,
) -> String? {
  match callee {
    IRValue::Global(global) => Some(global.name)
    IRValue::SSA(ssa) =>
      if ssa.id >= 1 && ssa.id <= self.ir.statements.length() {
        match self.ir.statements[ssa.id - 1] {
          IRStatement::Other(IRValue::Global(global)) => Some(global.name)
          _ => None
        }
      } else {
        None
      }
    _ => None
  }
}

///|
fn LLVMGenerator::require_arity(
  self : LLVMGenerator,
  name : String,
  actual : Int32,
  expected : Int32,
) -> Unit {
  if actual != expected {
    self.fail("\{name} expects \{expected} arguments, got \{actual}")
  }
}

///|
fn LLVMGenerator::map_block(self : LLVMGenerator, block : Int32) -> Int32 {
  if self.ir.block_map.is_empty() {
    let count = self.ir.block_ranges.length()
    if block >= 1 && (count == 0 || block <= count) {
      return block
    }
    return 0
  }
  if block >= 1 && block < self.ir.block_map.length() {
    self.ir.block_map[block]
  } else {
    0
  }
}

///|
fn LLVMGenerator::require_block(self : LLVMGenerator, block : Int32) -> Unit {
  if block <= 0 {
    self.fail("branch targets an unreachable or missing block")
  }
  let count = self.ir.block_ranges.length()
  if count > 0 && block > count {
    self.fail("invalid LLVM block target bb\{block}")
  }
}

///|
fn LLVMGenerator::fail(self : LLVMGenerator, message : String) -> Unit {
  if self.error is None {
    self.error = Some(message)
  }
}

///|
fn llvm_symbol(name : String) -> String {
  let out = StringBuilder::new()
  for c in name {
    let code = c.to_int()
    let ascii_alnum = (code >= '0'.to_int() && code <= '9'.to_int()) ||
      (code >= 'A'.to_int() && code <= 'Z'.to_int()) ||
      (code >= 'a'.to_int() && code <= 'z'.to_int())
    if ascii_alnum || c == '_' || c == '.' {
      out.write_char(c)
    } else {
      out.write_char('_')
    }
  }
  let text = out.to_string()
  if text.is_empty() {
    "julia_method"
  } else {
    text
  }
}
