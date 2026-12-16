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
  /// 已知常量；第二个字段是底层类型名，算术与 join 时宽化使用。
  Const(String, String)
  Symbol
  /// 尚未展开为内置枚举的具名 Julia 类型；显示保留原始名称。
  Named(String)
  /// 规范化后的非 Bottom 类型并集，按名称排序去重。
  Union(Array[IRType])
  Tuple(Array[IRType])
  /// 未完全初始化的 tuple 部分结构；返回类型使用 Tuple 上界。
  PartialTuple(Array[IRType])
  Vector(IRType)
  UnitRange(IRType)
}

///|
pub fn IRType::join(a : IRType, b : IRType) -> IRType {
  match (a, b) {
    (IRType::Bottom, other) => other
    (other, IRType::Bottom) => other
    (IRType::Any, _) | (_, IRType::Any) => IRType::Any
    (a, b) if types_equal(a, b) => a
    (IRType::Const(_, an), IRType::Const(_, bn)) if an == bn =>
      ir_type_from_name(an)
    (IRType::Const(_, name), other) | (other, IRType::Const(_, name)) =>
      ir_type_from_name(name).join(other)
    (IRType::Union(parts), other) | (other, IRType::Union(parts)) => {
      let mut joined = other
      for part in parts {
        joined = joined.join(part)
      }
      joined
    }
    (a, b) => typejoin_different(a, b)
  }
}

///|
fn typejoin_different(a : IRType, b : IRType) -> IRType {
  if is_integer_type(a) && is_integer_type(b) {
    if is_signed_integer(a) && is_signed_integer(b) {
      return IRType::Named("Signed")
    }
    if is_unsigned_integer(a) && is_unsigned_integer(b) {
      return IRType::Named("Unsigned")
    }
    return IRType::Named("Integer")
  }
  if is_numeric_type(a) && is_numeric_type(b) {
    return IRType::Named("Real")
  }
  IRType::Any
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
    (IRType::Const(a, _), IRType::Const(b, _)) => a == b
    (IRType::Symbol, IRType::Symbol) => true
    (IRType::Named(a), IRType::Named(b)) => a == b
    (IRType::Union(a), IRType::Union(b)) =>
      a.length() == b.length() &&
      a.iter().zip(b.iter()).all(fn(pair) { types_equal(pair.0, pair.1) })
    (IRType::Tuple(a), IRType::Tuple(b)) =>
      a.length() == b.length() &&
      a.iter().zip(b.iter()).all(fn(pair) { types_equal(pair.0, pair.1) })
    (IRType::Vector(a), IRType::Vector(b)) => types_equal(a, b)
    (IRType::UnitRange(a), IRType::UnitRange(b)) => types_equal(a, b)
    (IRType::PartialTuple(a), IRType::PartialTuple(b)) =>
      a.length() == b.length() &&
      a.iter().zip(b.iter()).all(fn(pair) { types_equal(pair.0, pair.1) })
    _ => false
  }
}

///|
pub(all) struct InferenceResult {
  ssa_types : Array[IRType]
  slot_types : Array[IRType]
  /// `record_slot_assign!` 之后的 slot 存储类型，对应 `sv.slottypes`。
  storage_types : Array[IRType]
  /// 每个基本块入口经条件边 refine 后的 `bbstate.vartable`。
  block_inputs : Array[Array[IRType]?]
  /// `VarState.undef == false` 的位置为 true；汇合时取所有可达入边的 AND。
  block_input_defined : Array[Array[Bool]?]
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
pub fn InferenceResult::storage_type(
  self : InferenceResult,
  id : Int32,
) -> IRType {
  if id < 1 || id >= self.storage_types.length() {
    IRType::Any
  } else {
    self.storage_types[id]
  }
}

///|
pub fn InferenceResult::block_input_type(
  self : InferenceResult,
  block : Int32,
  slot : Int32,
) -> IRType? {
  if block < 1 || block >= self.block_inputs.length() {
    return None
  }
  match self.block_inputs[block] {
    Some(slots) if slot >= 1 && slot < slots.length() => Some(slots[slot])
    _ => None
  }
}

///|
pub fn InferenceResult::block_input_defined(
  self : InferenceResult,
  block : Int32,
  slot : Int32,
) -> Bool? {
  if block < 1 || block >= self.block_input_defined.length() {
    return None
  }
  match self.block_input_defined[block] {
    Some(values) if slot >= 1 && slot < values.length() => Some(values[slot])
    _ => None
  }
}

///|
pub fn InferenceResult::block_is_reachable(
  self : InferenceResult,
  block : Int32,
) -> Bool {
  block >= 1 &&
  block < self.block_inputs.length() &&
  self.block_inputs[block] is Some(_)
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
pub struct MethodEnvironment {
  methods : Map[String, Array[CodeInfo]]
}

///|
pub fn MethodEnvironment::new() -> MethodEnvironment {
  { methods: Map([]), }
}

///|
pub fn MethodEnvironment::register(
  self : MethodEnvironment,
  name : String,
  ci : CodeInfo,
) -> Unit {
  let entries = self.methods.get(name).unwrap_or([])
  entries.push(ci)
  self.methods.set(name, entries)
}

///|
pub fn infer_code_info(ci : CodeInfo, cfg : CFG) -> InferenceResult {
  infer_code_info_with_arguments(ci, cfg, [])
}

///|
pub fn infer_code_info_with_environment(
  ci : CodeInfo,
  cfg : CFG,
  argument_types : Array[IRType],
  environment : MethodEnvironment,
) -> InferenceResult {
  infer_code_info_state(ci, cfg, argument_types, environment, Map([]), [])
}

///|
/// `argument_types` 不含 #self#，第 i 项对应 Slot(i + 2)。
pub fn infer_code_info_with_arguments(
  ci : CodeInfo,
  cfg : CFG,
  argument_types : Array[IRType],
) -> InferenceResult {
  infer_code_info_state(
    ci,
    cfg,
    argument_types,
    MethodEnvironment::new(),
    Map([]),
    [],
  )
}

///|
fn infer_code_info_state(
  ci : CodeInfo,
  cfg : CFG,
  argument_types : Array[IRType],
  environment : MethodEnvironment,
  return_cache : Map[String, Ref[IRType]],
  call_stack : Array[String],
) -> InferenceResult {
  let slot_count = ci.slotnames.length()
  let entry_slots = Array::make(slot_count + 1, IRType::Bottom)
  let entry_defined = Array::make(slot_count + 1, false)
  // 对应 InferenceState 初始化：只有实际传入的参数 `i <= nargtypes`
  // 的 `VarState.undef` 为 false，而非所有声明的 nargs。
  let nargtypes = if argument_types.is_empty() {
    ci.nargs
  } else {
    Int32::min(ci.nargs, argument_types.length() + 1)
  }
  for id in 1..<=ci.nargs {
    if id < entry_slots.length() {
      entry_slots[id] = if id >= 2 && id - 2 < argument_types.length() {
        argument_types[id - 2]
      } else {
        IRType::Any
      }
    }
  }
  for id in 1..<=nargtypes {
    if id < entry_defined.length() {
      entry_defined[id] = true
    }
  }
  let ssa_types = Array::make(ci.code.length() + 1, IRType::Any)
  let block_inputs : Array[Array[IRType]?] = Array::make(
    cfg.blocks.length() + 1,
    None,
  )
  let block_input_defined : Array[Array[Bool]?] = Array::make(
    cfg.blocks.length() + 1,
    None,
  )
  let block_outputs : Array[Array[IRType]?] = Array::make(
    cfg.blocks.length() + 1,
    None,
  )
  let block_output_defined : Array[Array[Bool]?] = Array::make(
    cfg.blocks.length() + 1,
    None,
  )
  let exception_inputs : Array[Array[IRType]?] = Array::make(
    cfg.blocks.length() + 1,
    None,
  )
  let exception_input_defined : Array[Array[Bool]?] = Array::make(
    cfg.blocks.length() + 1,
    None,
  )
  let return_types = Array::make(ci.code.length() + 1, IRType::Bottom)
  let mut changed = true
  let mut iterations = 0
  while changed && iterations <= cfg.blocks.length() + 2 {
    changed = false
    iterations += 1
    for b in 1..<=cfg.blocks.length() {
      let mut merged : Array[IRType]? = exception_inputs[b]
      let mut merged_defined : Array[Bool]? = exception_input_defined[b]
      for pred in cfg.blocks[b - 1].preds {
        if pred == 0 {
          // catch 块也有虚拟 0 前驱，但它不是函数入口数据流；
          // 其状态只由异常传播提供。
          if b == 1 {
            merged = Some(entry_slots.copy())
            merged_defined = Some(entry_defined.copy())
          }
          continue
        }
        if is_exception_cfg_edge(ci, cfg, pred, b) ||
          !branch_edge_is_feasible(ci, cfg, pred, b, ssa_types) {
          continue
        }
        match (block_outputs[pred], block_output_defined[pred]) {
          (Some(out), Some(out_defined)) => {
            let edge_slots = out.copy()
            refine_edge_slots(ci, cfg, pred, b, edge_slots, ssa_types)
            match merged {
              None => merged = Some(edge_slots)
              Some(current) => {
                for slot in 1..<=slot_count {
                  current[slot] = current[slot].join(edge_slots[slot])
                }
                merged = Some(current)
              }
            }
            match merged_defined {
              None => merged_defined = Some(out_defined.copy())
              Some(current) => {
                for slot in 1..<=slot_count {
                  current[slot] = current[slot] && out_defined[slot]
                }
                merged_defined = Some(current)
              }
            }
          }
          _ => ()
        }
      }
      let (input_slots, input_defined) = match (merged, merged_defined) {
        (Some(slots), Some(defined)) => (slots, defined)
        _ =>
          if b == 1 {
            (entry_slots.copy(), entry_defined.copy())
          } else {
            if block_inputs[b] is Some(_) || block_input_defined[b] is Some(_) {
              block_inputs[b] = None
              block_input_defined[b] = None
              changed = true
            }
            block_outputs[b] = None
            block_output_defined[b] = None
            continue
          }
      }
      let same_types = match block_inputs[b] {
        Some(old) => slot_states_equal(old, input_slots)
        None => false
      }
      let same_defined = match block_input_defined[b] {
        Some(old) => old == input_defined
        None => false
      }
      if same_types && same_defined {
        continue
      }
      block_inputs[b] = Some(input_slots.copy())
      block_input_defined[b] = Some(input_defined.copy())
      changed = true
      let slots = input_slots
      let defined = input_defined
      let range = cfg.blocks[b - 1].range
      let mut terminated_bottom = false
      for inst in range.first..<=range.last {
        if inst < 1 || inst > ci.code.length() {
          continue
        }
        let statement = ci.code[inst - 1]
        let stmt_type = infer_statement(
          statement, slots, defined, ssa_types, inst, environment, return_cache,
          call_stack,
        )
        ssa_types[inst] = stmt_type
        update_defined_after_statement(statement, stmt_type, defined)
        match statement {
          IRStatement::Return(value) => {
            let returned = match value {
              Some(returned_value) =>
                inferred_return_type(
                  infer_value(
                    returned_value, slots, defined, ssa_types, inst, environment,
                    return_cache, call_stack,
                  ),
                )
              None => IRType::Nothing
            }
            return_types[inst] = returned
          }
          _ => ()
        }
        if types_equal(stmt_type, IRType::Bottom) {
          if propagate_exception_input(
              ci, cfg, b, slots, defined, exception_inputs, exception_input_defined,
            ) {
            changed = true
          }
          terminated_bottom = true
          break
        }
      }
      if terminated_bottom {
        block_outputs[b] = None
        block_output_defined[b] = None
      } else {
        block_outputs[b] = Some(slots)
        block_output_defined[b] = Some(defined)
      }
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
  let returned_types : Array[IRType] = []
  for inst in 1..<=ci.code.length() {
    if !types_equal(return_types[inst], IRType::Bottom) {
      returned_types.push(return_types[inst])
    }
  }
  // `record_slot_assign!` 从参数类型开始，并只汇合可达赋值表达式的
  // widenconst；它不是所有路径结束时的常量状态合并。
  let storage_types = entry_slots.copy()
  for inst in 1..<=ci.code.length() {
    if !statement_was_reached(cfg, block_outputs, inst) {
      continue
    }
    let expr = match ci.code[inst - 1] {
      IRStatement::Other(IRValue::Expr(expr)) => Some(expr)
      IRStatement::Expr(expr) => Some(expr)
      _ => None
    }
    match expr {
      Some(expr) if expr.head == "=" && expr.args.length() >= 2 =>
        match expr.args[0] {
          IRValue::Slot(slot) if slot.id >= 1 &&
            slot.id < storage_types.length() => {
            let assigned = widen_const(ssa_types[inst])
            if !types_equal(assigned, IRType::Bottom) {
              storage_types[slot.id] = storage_types[slot.id].join(assigned)
            }
          }
          _ => ()
        }
      _ => ()
    }
  }
  let return_type = union_type(returned_types)
  {
    ssa_types,
    slot_types: final_slots,
    storage_types,
    block_inputs,
    block_input_defined,
    return_type,
    iterations,
  }
}

///|
fn branch_edge_is_feasible(
  ci : CodeInfo,
  cfg : CFG,
  pred : Int32,
  target : Int32,
  ssa_types : Array[IRType],
) -> Bool {
  if pred < 1 || pred > cfg.blocks.length() {
    return true
  }
  let last = cfg.blocks[pred - 1].range.last
  if last < 1 || last > ci.code.length() {
    return true
  }
  match ci.code[last - 1] {
    IRStatement::GotoIfNot(cond~, dest~) => {
      let false_block = block_for_instruction(cfg, dest)
      let target_is_false = false_block == target && target != pred + 1
      let target_is_fallthrough = target == pred + 1 && false_block != target
      let truth = match cond {
        IRValue::SSA(ssa) if ssa.id >= 1 && ssa.id < ssa_types.length() =>
          match ssa_types[ssa.id] {
            IRType::Const(value, "Bool") if value == "false" => Some(false)
            IRType::Const(value, "Bool") if value == "true" => Some(true)
            _ => None
          }
        IRValue::Literal(IRLiteral::Bool(value)) => Some(value)
        _ => None
      }
      match truth {
        Some(value) if value && target_is_false => false
        Some(value) if !value && target_is_fallthrough => false
        _ => true
      }
    }
    _ => true
  }
}

///|
fn is_exception_cfg_edge(
  ci : CodeInfo,
  cfg : CFG,
  pred : Int32,
  target : Int32,
) -> Bool {
  if pred < 1 || pred > cfg.blocks.length() {
    return false
  }
  let first = cfg.blocks[pred - 1].range.first
  if first < 1 || first > ci.code.length() {
    return false
  }
  match ci.code[first - 1] {
    IRStatement::Enter(catch_dest~, ..) =>
      catch_dest != 0 && block_for_instruction(cfg, catch_dest) == target
    _ => false
  }
}

///|
/// 对应 `abstract_eval_basic_statement` 中 `NewvarNode` 与赋值产生的
/// `StateUpdate`。RHS 为 Bottom 的赋值不会把 LHS 标记为已定义。
fn update_defined_after_statement(
  statement : IRStatement,
  stmt_type : IRType,
  defined : Array[Bool],
) -> Unit {
  match statement {
    IRStatement::Newvar(slot) =>
      if slot.id >= 1 && slot.id < defined.length() {
        defined[slot.id] = false
      }
    IRStatement::Other(IRValue::Expr(expr)) | IRStatement::Expr(expr) =>
      if expr.head == "=" &&
        expr.args.length() >= 2 &&
        !types_equal(stmt_type, IRType::Bottom) {
        match expr.args[0] {
          IRValue::Slot(slot) if slot.id >= 1 && slot.id < defined.length() =>
            defined[slot.id] = true
          _ => ()
        }
      }
    _ => ()
  }
}

///|
/// `propagate_to_error_handler!` 的最小结构化版本：从抛出点沿包含
/// 该指令的 Enter 区域找到 catch 块，并汇合当前 slot 状态。
fn propagate_exception_input(
  ci : CodeInfo,
  cfg : CFG,
  throw_block : Int32,
  slots : Array[IRType],
  defined : Array[Bool],
  exception_inputs : Array[Array[IRType]?],
  exception_input_defined : Array[Array[Bool]?],
) -> Bool {
  let throw_inst = cfg.blocks[throw_block - 1].range.last
  let mut innermost_enter = 0
  let mut innermost_catch = 0
  for inst in 1..<=ci.code.length() {
    match ci.code[inst - 1] {
      IRStatement::Enter(catch_dest~, ..) =>
        if catch_dest > inst &&
          inst < throw_inst &&
          throw_inst < catch_dest &&
          inst > innermost_enter {
          innermost_enter = inst
          innermost_catch = catch_dest
        }
      _ => ()
    }
  }
  if innermost_enter == 0 {
    return false
  }
  let catch_block = block_for_instruction(cfg, innermost_catch)
  if catch_block < 1 || catch_block >= exception_inputs.length() {
    return false
  }
  let mut updated = false
  match exception_inputs[catch_block] {
    None => {
      exception_inputs[catch_block] = Some(slots.copy())
      exception_input_defined[catch_block] = Some(defined.copy())
      updated = true
    }
    Some(old) => {
      for slot in 1..<old.length() {
        let joined = old[slot].join(slots[slot])
        if !types_equal(joined, old[slot]) {
          old[slot] = joined
          updated = true
        }
      }
      exception_inputs[catch_block] = Some(old)
    }
  }
  match exception_input_defined[catch_block] {
    None if exception_inputs[catch_block] is Some(_) => {
      exception_input_defined[catch_block] = Some(defined.copy())
      updated = true
    }
    Some(old) => {
      for slot in 1..<old.length() {
        let merged = old[slot] && defined[slot]
        if old[slot] != merged {
          old[slot] = merged
          updated = true
        }
      }
      exception_input_defined[catch_block] = Some(old)
    }
    None => ()
  }
  updated
}

///|
fn statement_was_reached(
  cfg : CFG,
  block_outputs : Array[Array[IRType]?],
  inst : Int32,
) -> Bool {
  if inst < 1 || inst > cfg.inst_blocks.length() {
    return false
  }
  let b = cfg.inst_blocks[inst - 1]
  b >= 1 && b < block_outputs.length() && block_outputs[b] is Some(_)
}

///|
fn infer_statement(
  statement : IRStatement,
  slots : Array[IRType],
  defined : Array[Bool],
  ssa_types : Array[IRType],
  inst : Int32,
  environment : MethodEnvironment,
  return_cache : Map[String, Ref[IRType]],
  call_stack : Array[String],
) -> IRType {
  match statement {
    IRStatement::Other(value) =>
      infer_value(
        value, slots, defined, ssa_types, inst, environment, return_cache, call_stack,
      )
    IRStatement::Expr(expr) =>
      infer_expr(
        expr, slots, defined, ssa_types, inst, environment, return_cache, call_stack,
      )
    IRStatement::Return(value) => {
      match value {
        Some(value) =>
          ignore(
            infer_value(
              value, slots, defined, ssa_types, inst, environment, return_cache,
              call_stack,
            ),
          )
        None => ()
      }
      // 终结符语句本身没有 SSA 值；返回值类型记录在 rettype。
      IRType::Any
    }
    IRStatement::GotoIfNot(cond=value, ..) => {
      ignore(
        infer_value(
          value, slots, defined, ssa_types, inst, environment, return_cache, call_stack,
        ),
      )
      IRType::Any
    }
    IRStatement::Enter(scope=Some(value), ..) => {
      ignore(
        infer_value(
          value, slots, defined, ssa_types, inst, environment, return_cache, call_stack,
        ),
      )
      IRType::Any
    }
    _ => IRType::Any
  }
}

///|
fn infer_value(
  value : IRValue,
  slots : Array[IRType],
  defined : Array[Bool],
  ssa_types : Array[IRType],
  inst : Int32,
  environment : MethodEnvironment,
  return_cache : Map[String, Ref[IRType]],
  call_stack : Array[String],
) -> IRType {
  match value {
    IRValue::Literal(IRLiteral::Nothing) => const_type("nothing", "Nothing")
    IRValue::Literal(literal) => {
      let ty = literal_type(literal)
      let value = match literal {
        IRLiteral::Int64(value) => value.to_string()
        IRLiteral::Int32(value) => value.to_string()
        IRLiteral::Int16(value) => value.to_string()
        IRLiteral::Int8(value) => value.to_string()
        IRLiteral::UInt64(value) => value.to_string()
        IRLiteral::UInt32(value) => value.to_string()
        IRLiteral::UInt16(value) => value.to_string()
        IRLiteral::UInt8(value) => value.to_int().to_string()
        _ => "literal@" + inst.to_string()
      }
      const_type(value, ir_type_name(ty))
    }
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
    IRValue::Module(name) => const_type("Module(" + name + ")", "Module")
    IRValue::Global(global) if global.name == "nothing" =>
      const_type("nothing", "Nothing")
    IRValue::Global(global) =>
      const_type(global.module_name + "." + global.name, "Any")
    IRValue::Quote(inner) =>
      match inner {
        IRValue::Symbol(_) => IRType::Symbol
        _ => IRType::Any
      }
    IRValue::Symbol(_) => IRType::Symbol
    IRValue::Expr(expr) =>
      infer_expr(
        expr, slots, defined, ssa_types, inst, environment, return_cache, call_stack,
      )
    _ => IRType::Any
  }
}

///|
fn infer_expr(
  expr : IRExpr,
  slots : Array[IRType],
  defined : Array[Bool],
  ssa_types : Array[IRType],
  inst : Int32,
  environment : MethodEnvironment,
  return_cache : Map[String, Ref[IRType]],
  call_stack : Array[String],
) -> IRType {
  match expr.head {
    "=" if expr.args.length() >= 2 => {
      let ty = infer_value(
        expr.args[1],
        slots,
        defined,
        ssa_types,
        inst,
        environment,
        return_cache,
        call_stack,
      )
      match expr.args[0] {
        IRValue::Slot(slot) if slot.id >= 1 && slot.id < slots.length() =>
          slots[slot.id] = ty
        _ => ()
      }
      ty
    }
    "call" if expr.args.length() >= 2 => {
      for arg in expr.args {
        ignore(
          infer_value(
            arg, slots, defined, ssa_types, inst, environment, return_cache, call_stack,
          ),
        )
      }
      let callee = callee_name(expr.args[0], ssa_types)
      let argument_types : Array[IRType] = []
      for i in 1..<expr.args.length() {
        let value_type = infer_value(
          expr.args[i],
          slots,
          defined,
          ssa_types,
          inst,
          environment,
          return_cache,
          call_stack,
        )
        if callee == Some("getindex") && i == 2 {
          argument_types.push(value_type)
        } else {
          argument_types.push(widen_const(value_type))
        }
      }
      match callee {
        Some("error" | "throw" | "rethrow") => IRType::Bottom
        Some("isdefined") if expr.args.length() >= 2 => {
          let tested_slot = match expr.args[1] {
            IRValue::Slot(slot) => Some(slot.id)
            _ => None
          }
          match tested_slot {
            Some(id) if id >= 1 && id < slots.length() =>
              if types_equal(slots[id], IRType::Bottom) {
                IRType::Const("false", "Bool")
              } else if defined[id] {
                IRType::Const("true", "Bool")
              } else {
                IRType::Bool
              }
            _ => IRType::Bool
          }
        }
        Some("typeassert") =>
          if expr.args.length() >= 3 {
            type_ref_with_types(expr.args[2], ssa_types).unwrap_or(IRType::Any)
          } else {
            IRType::Any
          }
        Some(
          "isa"
          | "isdefined"
          | "isdefinedglobal"
          | "<"
          | "<="
          | ">"
          | ">="
          | "=="
          | "==="
          | "!="
          | "!==",
        ) => IRType::Bool
        Some("^") if argument_types.length() >= 1 &&
          types_equal(argument_types[0], IRType::String) => IRType::String
        Some("*") if !argument_types.is_empty() &&
          types_equal(argument_types[0], IRType::String) => IRType::String
        Some("+" | "-" | "*" | "^" | "%" | "div" | "rem" | "min" | "max") =>
          arithmetic_type(argument_types)
        Some("/") => IRType::Float64
        Some("!") => IRType::Bool
        Some("string") => IRType::String
        Some("length") if argument_types.length() >= 1 &&
          types_equal(argument_types[0], IRType::String) => IRType::Int64
        Some("tuple") => IRType::PartialTuple(argument_types)
        Some("vect") => {
          let mut element_type = IRType::Bottom
          for ty in argument_types {
            element_type = element_type.join(ty)
          }
          IRType::Vector(element_type)
        }
        Some("getindex") if argument_types.length() >= 2 =>
          index_type(argument_types[0], argument_types[1])
        Some(":") if argument_types.length() >= 2 =>
          IRType::UnitRange(argument_types[1])
        Some("iterate") if argument_types.length() >= 1 =>
          match argument_types[0] {
            IRType::UnitRange(element) =>
              IRType::Union([IRType::Nothing, IRType::Tuple([element, element])])
            _ => IRType::Any
          }
        Some("getfield") if argument_types.length() >= 2 =>
          field_type(argument_types[0], expr.args[2])
        Some(name) =>
          infer_user_call(
            name, argument_types, environment, return_cache, call_stack,
          )
        None => IRType::Any
      }
    }
    "isdefined" if expr.args.length() >= 1 => {
      let tested_slot = match expr.args[0] {
        IRValue::Slot(slot) => Some(slot.id)
        _ => None
      }
      match tested_slot {
        Some(id) if id >= 1 && id < slots.length() =>
          if types_equal(slots[id], IRType::Bottom) {
            IRType::Const("false", "Bool")
          } else if defined[id] {
            IRType::Const("true", "Bool")
          } else {
            IRType::Bool
          }
        _ => IRType::Bool
      }
    }
    "syntaxinert" | "inert" | "quote" | "meta" => IRType::Any
    _ => {
      for arg in expr.args {
        ignore(
          infer_value(
            arg, slots, defined, ssa_types, inst, environment, return_cache, call_stack,
          ),
        )
      }
      IRType::Any
    }
  }
}

///|
fn callee_name(callee : IRValue, ssa_types : Array[IRType]) -> String? {
  fn normalize(name : String) -> String {
    if name.length() > 1 && name.has_prefix(":") {
      name[1:].to_string()
    } else {
      name
    }
  }
  match callee {
    IRValue::Global(global) => Some(normalize(global.name))
    IRValue::SSA(ssa) =>
      if ssa.id >= 1 && ssa.id < ssa_types.length() {
        match ssa_types[ssa.id] {
          IRType::Const(text, _) => {
            let parts = text.split(".").to_array()
            if parts.is_empty() {
              None
            } else {
              Some(normalize(parts[parts.length() - 1].to_string()))
            }
          }
          _ => None
        }
      } else {
        None
      }
    _ => None
  }
}

///|
fn infer_user_call(
  name : String,
  argument_types : Array[IRType],
  environment : MethodEnvironment,
  return_cache : Map[String, Ref[IRType]],
  call_stack : Array[String],
) -> IRType {
  let methods = environment.methods.get(name).unwrap_or([])
  let matching = methods.filter(fn(ci) {
    ci.nargs == argument_types.length() + 1
  })
  if matching.is_empty() {
    return IRType::Any
  }
  if matching.length() > 1 {
    // 多分派需要参数类型与方法签名的子类型匹配；当前只处理唯一 arity。
    return IRType::Any
  }
  let ci = matching[0]
  let key = name + "(" + argument_types.map(ir_type_name).join(",") + ")"
  match return_cache.get(key) {
    Some(summary) => return summary.val
    None => ()
  }
  let summary = Ref(IRType::Bottom)
  return_cache.set(key, summary)
  call_stack.push(name)
  let cfg = compute_cfg(ci)
  let result = infer_code_info_state(
    ci, cfg, argument_types, environment, return_cache, call_stack,
  )
  ignore(call_stack.pop())
  summary.val = result.return_type()
  result.return_type()
}

///|
fn field_type(container : IRType, field : IRValue) -> IRType {
  match container {
    IRType::Tuple(parts) | IRType::PartialTuple(parts) =>
      match field {
        IRValue::Literal(IRLiteral::Int64(index)) =>
          if index >= 1 && index <= parts.length().to_int64() {
            widen_const(parts[index.to_int() - 1])
          } else {
            IRType::Any
          }
        _ => IRType::Any
      }
    _ => IRType::Any
  }
}

///|
fn index_type(container : IRType, index : IRType) -> IRType {
  match (container, index) {
    (IRType::Tuple(parts), IRType::Const(value, _)) => {
      let index = @string.parse_int(value) catch { _ => 0 }
      if index >= 1 && index <= parts.length() {
        widen_const(parts[index - 1])
      } else {
        IRType::Any
      }
    }
    (IRType::Tuple(_), IRType::Int64) => IRType::Any
    (IRType::PartialTuple(parts), index) =>
      index_type(IRType::Tuple(parts), index)
    (IRType::Vector(element), _) => element
    _ => IRType::Any
  }
}

///|
fn arithmetic_type(types : Array[IRType]) -> IRType {
  if types.is_empty() ||
    types.any(fn(ty) {
      !is_numeric_type(ty) && !types_equal(ty, IRType::Bottom)
    }) {
    return IRType::Any
  }
  if types.any(fn(ty) { types_equal(ty, IRType::Any) }) {
    return IRType::Any
  }
  if types.any(fn(ty) { types_equal(ty, IRType::Float64) }) {
    return IRType::Float64
  }
  if types.any(fn(ty) { types_equal(ty, IRType::Float32) }) {
    return IRType::Float32
  }
  if types.all(is_integer_type) {
    if types.any(fn(ty) { types_equal(ty, IRType::Int64) }) {
      return IRType::Int64
    }
    if types.any(fn(ty) { types_equal(ty, IRType::UInt64) }) {
      return IRType::UInt64
    }
    if types.any(fn(ty) { types_equal(ty, IRType::Int32) }) {
      return IRType::Int32
    }
    if types.any(fn(ty) { types_equal(ty, IRType::UInt32) }) {
      return IRType::UInt32
    }
    if types.any(fn(ty) { types_equal(ty, IRType::Int16) }) {
      return IRType::Int16
    }
    if types.any(fn(ty) { types_equal(ty, IRType::UInt16) }) {
      return IRType::UInt16
    }
    if types.any(fn(ty) { types_equal(ty, IRType::Int8) }) {
      return IRType::Int8
    }
    if types.any(fn(ty) { types_equal(ty, IRType::UInt8) }) {
      return IRType::UInt8
    }
    return IRType::Int64
  }
  let first = types[0]
  if types.all(fn(ty) { types_equal(ty, first) }) {
    return first
  }
  // 有符号/无符号混合及宽整数提升尚未建模。
  IRType::Any
}

///|
fn is_numeric_type(ty : IRType) -> Bool {
  if is_integer_type(ty) {
    true
  } else {
    match ty {
      IRType::Float64 | IRType::Float32 => true
      _ => false
    }
  }
}

///|
fn is_integer_type(ty : IRType) -> Bool {
  is_signed_integer(ty) ||
  is_unsigned_integer(ty) ||
  types_equal(ty, IRType::Bool)
}

///|
fn is_signed_integer(ty : IRType) -> Bool {
  match ty {
    IRType::Int64 | IRType::Int32 | IRType::Int16 | IRType::Int8 => true
    _ => false
  }
}

///|
fn is_unsigned_integer(ty : IRType) -> Bool {
  match ty {
    IRType::UInt64 | IRType::UInt32 | IRType::UInt16 | IRType::UInt8 => true
    _ => false
  }
}

///|
pub fn ir_type_name(ty : IRType) -> String {
  match ty {
    IRType::Bottom => "Bottom"
    IRType::Any => "Any"
    IRType::Nothing => "Nothing"
    IRType::Bool => "Bool"
    IRType::Int64 => "Int64"
    IRType::Int32 => "Int32"
    IRType::Int16 => "Int16"
    IRType::Int8 => "Int8"
    IRType::UInt64 => "UInt64"
    IRType::UInt32 => "UInt32"
    IRType::UInt16 => "UInt16"
    IRType::UInt8 => "UInt8"
    IRType::Float64 => "Float64"
    IRType::Float32 => "Float32"
    IRType::String => "String"
    IRType::Char => "Char"
    IRType::Module => "Module"
    IRType::Const(_, _) => "Const"
    IRType::Symbol => "Symbol"
    IRType::Named(name) => name
    IRType::Union(parts) => "Union{" + parts.map(ir_type_name).join(", ") + "}"
    IRType::Tuple(parts) =>
      "Tuple{" + parts.map(widen_const).map(ir_type_name).join(", ") + "}"
    IRType::PartialTuple(parts) =>
      "Core.PartialStruct(Tuple{" +
      parts.map(widen_const).map(ir_type_name).join(", ") +
      "})"
    IRType::Vector(element) => "Vector{" + ir_type_name(element) + "}"
    IRType::UnitRange(element) =>
      "Core.PartialStruct(UnitRange{" + ir_type_name(element) + "})"
  }
}

///|
pub fn ir_type_from_name(name : String) -> IRType {
  match name {
    "Any" => IRType::Any
    "Nothing" => IRType::Nothing
    "Bool" => IRType::Bool
    "Int64" => IRType::Int64
    "Int32" => IRType::Int32
    "Int16" => IRType::Int16
    "Int8" => IRType::Int8
    "UInt64" => IRType::UInt64
    "UInt32" => IRType::UInt32
    "UInt16" => IRType::UInt16
    "UInt8" => IRType::UInt8
    "Float64" => IRType::Float64
    "Float32" => IRType::Float32
    "String" => IRType::String
    "Char" => IRType::Char
    "Module" => IRType::Module
    _ => IRType::Named(name)
  }
}

///|
fn union_type(types : Array[IRType]) -> IRType {
  let parts : Array[IRType] = []
  for ty in types {
    match ty {
      IRType::Bottom => ()
      IRType::Any => return IRType::Any
      IRType::Union(inner) =>
        for part in inner {
          if !parts.any(fn(existing) { types_equal(existing, part) }) {
            parts.push(part)
          }
        }
      _ =>
        if !parts.any(fn(existing) { types_equal(existing, ty) }) {
          parts.push(ty)
        }
    }
  }
  if parts.is_empty() {
    IRType::Bottom
  } else if parts.length() == 1 {
    parts[0]
  } else {
    parts.sort_by(fn(a, b) { ir_type_name(a).compare(ir_type_name(b)) })
    IRType::Union(parts)
  }
}

///|
fn widen_const(ty : IRType) -> IRType {
  match ty {
    IRType::Const(_, name) => ir_type_from_name(name)
    IRType::Union(parts) => union_type(parts.map(widen_const))
    other => other
  }
}

///|
fn const_type(value : String, widened : String) -> IRType {
  IRType::Const(value, widened)
}

///|
fn inferred_return_type(ty : IRType) -> IRType {
  match ty {
    IRType::Const(_, name) if name == "Nothing" => IRType::Nothing
    IRType::Const(_, name) => ir_type_from_name(name)
    IRType::PartialTuple(parts) => IRType::Tuple(parts.map(widen_const))
    other => other
  }
}

///|
/// 将 GotoIfNot 的条件事实应用到目标边（dest 为 false 分支）。
fn refine_edge_slots(
  ci : CodeInfo,
  cfg : CFG,
  pred : Int32,
  target : Int32,
  slots : Array[IRType],
  ssa_types : Array[IRType],
) -> Unit {
  if pred < 1 || pred > cfg.blocks.length() {
    return
  }
  let range = cfg.blocks[pred - 1].range
  let last = range.last
  if last < 1 || last > ci.code.length() {
    return
  }
  match ci.code[last - 1] {
    IRStatement::GotoIfNot(cond=value, dest~) => {
      let false_branch = block_for_instruction(cfg, dest) == target
      let fallthrough = pred < cfg.blocks.length() && target == pred + 1
      if false_branch && !fallthrough {
        refine_condition_slots(value, slots, ssa_types, ci, last, false)
      } else if fallthrough && !false_branch {
        refine_condition_slots(value, slots, ssa_types, ci, last, true)
      }
    }
    _ => ()
  }
}

///|
fn block_for_instruction(cfg : CFG, inst : Int32) -> Int32 {
  if inst < 1 || inst > cfg.inst_blocks.length() {
    0
  } else {
    cfg.inst_blocks[inst - 1]
  }
}

///|
fn refine_condition_slots(
  value : IRValue,
  slots : Array[IRType],
  ssa_types : Array[IRType],
  ci : CodeInfo,
  inst : Int32,
  condition : Bool,
) -> Unit {
  let condition_value = unwrap_condition_ssa(value, ci, inst)
  match condition_value {
    IRValue::Expr(expr) if expr.head == "call" && expr.args.length() >= 2 =>
      match callee_name(expr.args[0], ssa_types) {
        Some("!") | Some("not_int") if expr.args.length() >= 2 =>
          refine_condition_slots(
            expr.args[1],
            slots,
            ssa_types,
            ci,
            inst,
            !condition,
          )
        Some("===") if expr.args.length() >= 3 => {
          let pair = if is_nothing_value(expr.args[2]) {
            Some(expr.args[1])
          } else if is_nothing_value(expr.args[1]) {
            Some(expr.args[2])
          } else {
            None
          }
          match pair {
            Some(tested) =>
              match unassigned_slot(tested, ci, inst) {
                Some(slot) if slot >= 1 && slot < slots.length() =>
                  if condition {
                    slots[slot] = narrow_type(slots[slot], IRType::Nothing)
                  } else {
                    slots[slot] = without_nothing(slots[slot])
                  }
                _ => ()
              }
            None => ()
          }
        }
        Some("isa") if condition && expr.args.length() >= 3 =>
          match unassigned_slot(expr.args[1], ci, inst) {
            Some(slot) =>
              match type_ref_with_types(expr.args[2], ssa_types) {
                Some(ty) if slot >= 1 && slot < slots.length() =>
                  slots[slot] = narrow_type(slots[slot], ty)
                _ => ()
              }
            None => ()
          }
        _ => ()
      }
    _ => ()
  }
}

///|
fn unwrap_condition_ssa(
  value : IRValue,
  ci : CodeInfo,
  inst : Int32,
) -> IRValue {
  match value {
    IRValue::SSA(ssa) if ssa.id >= 1 &&
      ssa.id < inst &&
      ssa.id <= ci.code.length() =>
      match statement_value(ci.code[ssa.id - 1]) {
        Some(inner) => unwrap_condition_ssa(inner, ci, ssa.id)
        None => value
      }
    _ => value
  }
}

///|
fn is_nothing_value(value : IRValue) -> Bool {
  match value {
    IRValue::Literal(IRLiteral::Nothing) => true
    IRValue::Global(global) => global.name == "nothing"
    _ => false
  }
}

///|
fn without_nothing(ty : IRType) -> IRType {
  match ty {
    IRType::Nothing => IRType::Bottom
    IRType::Union(parts) => {
      let remaining = parts.filter(fn(part) {
        !types_equal(widen_const(part), IRType::Nothing)
      })
      if remaining.is_empty() {
        IRType::Bottom
      } else if remaining.length() == 1 {
        remaining[0]
      } else {
        IRType::Union(remaining)
      }
    }
    other => other
  }
}

///|
fn statement_value(statement : IRStatement) -> IRValue? {
  match statement {
    IRStatement::Other(value) => Some(value)
    IRStatement::Expr(expr) => Some(IRValue::Expr(expr))
    _ => None
  }
}

///|
fn narrow_type(current : IRType, tested : IRType) -> IRType {
  match (current, tested) {
    (IRType::Any, ty) => ty
    (current, tested) if types_equal(current, tested) => current
    (IRType::Bottom, _) => IRType::Bottom
    // 完整类型格的 meet 尚未建模；无法证明互斥时保留 tested 的上界
    // 仅适用于当前槽为 Any 的常见参数收窄，其他情况不做激进改写。
    (current, _) => current
  }
}

///|
/// 仅当条件直接测试槽，或测试由该槽最近一次赋值得到的 SSA 时收窄。
fn unassigned_slot(value : IRValue, ci : CodeInfo, inst : Int32) -> Int32? {
  match value {
    IRValue::Slot(slot) => Some(slot.id)
    IRValue::SSA(ssa) if ssa.id >= 1 &&
      ssa.id < inst &&
      ssa.id <= ci.code.length() =>
      match statement_value(ci.code[ssa.id - 1]) {
        Some(IRValue::Expr(expr)) if expr.head == "=" && expr.args.length() >= 2 =>
          match expr.args[0] {
            IRValue::Slot(slot) => Some(slot.id)
            _ => None
          }
        // 例如 `%5 = Slot(iter)` 后用 `%5 === nothing` 做条件判断。
        Some(IRValue::Slot(slot)) => Some(slot.id)
        _ => None
      }
    _ => None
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
    IRValue::Global(global) => type_name_ref(global.name)
    _ => None
  }
}

///|
/// 类型参数常先物化成 `%t = GlobalRef(TestMod, :Int64)`。
fn type_ref_with_types(value : IRValue, ssa_types : Array[IRType]) -> IRType? {
  match value {
    IRValue::SSA(ssa) if ssa.id >= 1 && ssa.id < ssa_types.length() =>
      match ssa_types[ssa.id] {
        IRType::Const(text, _) => {
          let parts = text.split(".").to_array()
          if parts.is_empty() {
            None
          } else {
            type_name_ref(parts[parts.length() - 1].to_string())
          }
        }
        _ => None
      }
    _ => type_ref(value)
  }
}

///|
fn type_name_ref(name : String) -> IRType? {
  match name {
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
    _ => Some(IRType::Named(name))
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
