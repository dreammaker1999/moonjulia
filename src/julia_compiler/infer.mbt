///|
/// 最小类型格。这里只描述可确定的内置字面量类别；未建模的 Julia
/// 类型统一为 Any，Bottom 表示尚无定义/不可达，不代表 Julia Union{}
/// 的完整抽象解释语义。
#derive(Debug, Eq)
pub(all) enum IRType {
  Bottom
  Any
  Nothing
  Bool
  Int64
  Int32
  Int16
  Int8
  UInt64
  UInt32
  UInt16
  UInt8
  Float64
  Float32
  String
  Char
  Module
}

///|
pub fn IRType::join(a : IRType, b : IRType) -> IRType {
  match (a, b) {
    (IRType::Bottom, other) => other
    (other, IRType::Bottom) => other
    (IRType::Any, _) | (_, IRType::Any) => IRType::Any
    (a, b) if types_equal(a, b) => a
    // 数值提升需要完整 Number 格；当前没有该层，保守回到 Any。
    _ => IRType::Any
  }
}

///|
fn types_equal(a : IRType, b : IRType) -> Bool {
  match (a, b) {
    (IRType::Bottom, IRType::Bottom) => true
    (IRType::Any, IRType::Any) => true
    (IRType::Nothing, IRType::Nothing) => true
    (IRType::Bool, IRType::Bool) => true
    (IRType::Int64, IRType::Int64) => true
    (IRType::Int32, IRType::Int32) => true
    (IRType::Int16, IRType::Int16) => true
    (IRType::Int8, IRType::Int8) => true
    (IRType::UInt64, IRType::UInt64) => true
    (IRType::UInt32, IRType::UInt32) => true
    (IRType::UInt16, IRType::UInt16) => true
    (IRType::UInt8, IRType::UInt8) => true
    (IRType::Float64, IRType::Float64) => true
    (IRType::Float32, IRType::Float32) => true
    (IRType::String, IRType::String) => true
    (IRType::Char, IRType::Char) => true
    (IRType::Module, IRType::Module) => true
    _ => false
  }
}

///|
pub(all) struct InferenceResult {
  ssa_types : Array[IRType]
  slot_types : Array[IRType]
  return_type : IRType
  iterations : Int32
}

///|
pub fn InferenceResult::ssa_type(self : InferenceResult, id : Int32) -> IRType {
  if id < 1 || id >= self.ssa_types.length() {
    IRType::Any
  } else {
    self.ssa_types[id]
  }
}

///|
pub fn InferenceResult::slot_type(self : InferenceResult, id : Int32) -> IRType {
  if id < 1 || id >= self.slot_types.length() {
    IRType::Any
  } else {
    self.slot_types[id]
  }
}

///|
pub fn InferenceResult::return_type(self : InferenceResult) -> IRType {
  self.return_type
}

///|
pub fn InferenceResult::iterations(self : InferenceResult) -> Int32 {
  self.iterations
}

///|
pub fn infer_code_info(ci : CodeInfo, cfg : CFG) -> InferenceResult {
  let slot_count = ci.slotnames.length()
  let entry_slots = Array::make(slot_count + 1, IRType::Bottom)
  for id in 1..<=ci.nargs {
    if id < entry_slots.length() {
      entry_slots[id] = IRType::Any
    }
  }
  let ssa_types = Array::make(ci.code.length() + 1, IRType::Any)
  let block_inputs : Array[Array[IRType]?] = Array::make(
    cfg.blocks.length() + 1,
    None,
  )
  let block_outputs : Array[Array[IRType]?] = Array::make(
    cfg.blocks.length() + 1,
    None,
  )
  let mut return_type = IRType::Bottom
  let mut changed = true
  let mut iterations = 0
  while changed && iterations <= cfg.blocks.length() + 2 {
    changed = false
    iterations += 1
    for b in 1..<=cfg.blocks.length() {
      let mut merged : Array[IRType]? = None
      for pred in cfg.blocks[b - 1].preds {
        if pred == 0 {
          if b == 1 {
            merged = Some(entry_slots.copy())
          }
          continue
        }
        match block_outputs[pred] {
          Some(out) =>
            match merged {
              None => merged = Some(out.copy())
              Some(current) => {
                for slot in 1..<=slot_count {
                  current[slot] = current[slot].join(out[slot])
                }
                merged = Some(current)
              }
            }
          None => ()
        }
      }
      let input_slots = match merged {
        Some(slots) => slots
        None => if b == 1 { entry_slots.copy() } else { continue }
      }
      match block_inputs[b] {
        Some(old) if slot_states_equal(old, input_slots) => continue
        _ => {
          block_inputs[b] = Some(input_slots.copy())
          changed = true
        }
      }
      let slots = input_slots
      let range = cfg.blocks[b - 1].range
      for inst in range.first..<=range.last {
        if inst < 1 || inst > ci.code.length() {
          continue
        }
        let statement = ci.code[inst - 1]
        let stmt_type = infer_statement(statement, slots, ssa_types, inst)
        ssa_types[inst] = stmt_type
        match statement {
          IRStatement::Return(Some(_)) | IRStatement::Return(None) =>
            return_type = return_type.join(stmt_type)
          _ => ()
        }
      }
      block_outputs[b] = Some(slots)
    }
  }
  let final_slots : Array[IRType] = Array::make(slot_count + 1, IRType::Bottom)
  for b in 1..<=cfg.blocks.length() {
    match block_outputs[b] {
      Some(out) =>
        for slot in 1..<=slot_count {
          final_slots[slot] = final_slots[slot].join(out[slot])
        }
      None => ()
    }
  }
  { ssa_types, slot_types: final_slots, return_type, iterations, }
}

///|
fn infer_statement(
  statement : IRStatement,
  slots : Array[IRType],
  ssa_types : Array[IRType],
  inst : Int32,
) -> IRType {
  match statement {
    IRStatement::Other(value) => infer_value(value, slots, ssa_types, inst)
    IRStatement::Expr(expr) => infer_expr(expr, slots, ssa_types, inst)
    IRStatement::Return(value) =>
      match value {
        Some(value) => infer_value(value, slots, ssa_types, inst)
        None => IRType::Nothing
      }
    IRStatement::GotoIfNot(cond=value, ..) => {
      ignore(infer_value(value, slots, ssa_types, inst))
      IRType::Nothing
    }
    IRStatement::Enter(scope=Some(value), ..) => {
      ignore(infer_value(value, slots, ssa_types, inst))
      IRType::Nothing
    }
    _ => IRType::Nothing
  }
}

///|
fn infer_value(
  value : IRValue,
  slots : Array[IRType],
  ssa_types : Array[IRType],
  inst : Int32,
) -> IRType {
  match value {
    IRValue::Literal(literal) => literal_type(literal)
    IRValue::Slot(slot) =>
      if slot.id >= 1 && slot.id < slots.length() {
        slots[slot.id]
      } else {
        IRType::Any
      }
    IRValue::SSA(ssa) =>
      if ssa.id >= 1 && ssa.id < inst && ssa.id < ssa_types.length() {
        ssa_types[ssa.id]
      } else {
        IRType::Any
      }
    IRValue::Module(_) => IRType::Module
    IRValue::Expr(expr) => infer_expr(expr, slots, ssa_types, inst)
    _ => IRType::Any
  }
}

///|
fn infer_expr(
  expr : IRExpr,
  slots : Array[IRType],
  ssa_types : Array[IRType],
  inst : Int32,
) -> IRType {
  match expr.head {
    "=" if expr.args.length() >= 2 => {
      let ty = infer_value(expr.args[1], slots, ssa_types, inst)
      match expr.args[0] {
        IRValue::Slot(slot) if slot.id >= 1 && slot.id < slots.length() =>
          slots[slot.id] = ty
        _ => ()
      }
      ty
    }
    "call" if expr.args.length() >= 2 => {
      for arg in expr.args {
        ignore(infer_value(arg, slots, ssa_types, inst))
      }
      match expr.args[0] {
        IRValue::Global(global) if global.name == "typeassert" =>
          if expr.args.length() >= 3 {
            type_ref(expr.args[2]).unwrap_or(IRType::Any)
          } else {
            IRType::Any
          }
        IRValue::Global(global) if global.name == "isa" => IRType::Bool
        IRValue::Global(global) if global.name == "isdefined" => IRType::Bool
        _ => IRType::Any
      }
    }
    "syntaxinert" | "inert" | "quote" | "meta" => IRType::Any
    _ => {
      for arg in expr.args {
        ignore(infer_value(arg, slots, ssa_types, inst))
      }
      IRType::Any
    }
  }
}

///|
fn literal_type(literal : IRLiteral) -> IRType {
  match literal {
    IRLiteral::Nothing => IRType::Nothing
    IRLiteral::Bool(_) => IRType::Bool
    IRLiteral::Int64(_) => IRType::Int64
    IRLiteral::Int32(_) => IRType::Int32
    IRLiteral::Int16(_) => IRType::Int16
    IRLiteral::Int8(_) => IRType::Int8
    IRLiteral::UInt64(_) => IRType::UInt64
    IRLiteral::UInt32(_) => IRType::UInt32
    IRLiteral::UInt16(_) => IRType::UInt16
    IRLiteral::UInt8(_) => IRType::UInt8
    IRLiteral::Float64(_) => IRType::Float64
    IRLiteral::Float32(_) => IRType::Float32
    IRLiteral::Char(_) => IRType::Char
    IRLiteral::String(_) => IRType::String
    IRLiteral::Opaque(..) => IRType::Any
  }
}

///|
fn type_ref(value : IRValue) -> IRType? {
  match value {
    IRValue::Global(global) =>
      match global.name {
        "Any" => Some(IRType::Any)
        "Nothing" => Some(IRType::Nothing)
        "Bool" => Some(IRType::Bool)
        "Int64" => Some(IRType::Int64)
        "Int32" => Some(IRType::Int32)
        "Int16" => Some(IRType::Int16)
        "Int8" => Some(IRType::Int8)
        "UInt64" => Some(IRType::UInt64)
        "UInt32" => Some(IRType::UInt32)
        "UInt16" => Some(IRType::UInt16)
        "UInt8" => Some(IRType::UInt8)
        "Float64" => Some(IRType::Float64)
        "Float32" => Some(IRType::Float32)
        "String" => Some(IRType::String)
        "Char" => Some(IRType::Char)
        "Module" => Some(IRType::Module)
        _ => None
      }
    _ => None
  }
}

///|
fn slot_states_equal(a : Array[IRType], b : Array[IRType]) -> Bool {
  if a.length() != b.length() {
    return false
  }
  for i in 1..<a.length() {
    if !types_equal(a[i], b[i]) {
      return false
    }
  }
  true
}
