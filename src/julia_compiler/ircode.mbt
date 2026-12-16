///|
/// `CC: SLOT2REG` 之后的最小 IRCode 模型。首版只支持单基本块、无异常
/// 控制流的函数；多块 PhiNode 与 undef 检查在后续阶段加入。
pub(all) struct IRCode {
  statements : Array[IRStatement]
  new_nodes : Array[IRStatement]
  types : Array[IRType]
  arg_count : Int32
}

///|
pub fn IRCode::statements(self : IRCode) -> Array[IRStatement] {
  self.statements
}

///|
pub fn IRCode::arg_count(self : IRCode) -> Int32 {
  self.arg_count
}

///|
pub fn slot_to_ssa_supported(ci : CodeInfo, cfg : CFG) -> Bool {
  if cfg.blocks.is_empty() || ci.nargs < 1 {
    return false
  }
  if ci.code.any(fn(statement) { statement is IRStatement::Enter(..) }) {
    return false
  }
  for b, block in cfg.blocks {
    let preds = block.preds.filter(fn(p) { p > 0 })
    if b == 0 {
      if preds.length() != 0 {
        return false
      }
    } else if preds.length() != 1 {
      // 多前驱汇合需要 PhiNode；循环也会在这里被拒绝。
      return false
    }
  }
  true
}

///|
/// 单块 slot 提升。每个 `slot = value` 在原指令位置产生 SSA(idx)，
/// 后续读取替换为该 SSA；参数槽替换为 Argument(slot_id)。
pub fn convert_slot_to_ssa(ci : CodeInfo, cfg : CFG) -> IRCode? {
  if cfg.blocks.is_empty() ||
    ci.nargs < 1 ||
    ci.code.any(fn(statement) { statement is IRStatement::Enter(..) }) {
    return None
  }
  let has_join = cfg.blocks.any(fn(block) {
    block.preds.any(fn(p) { p > 0 }) &&
    block.preds.filter(fn(p) { p > 0 }).length() > 1
  })
  if has_join {
    return convert_join_slots(ci, cfg)
  }
  if !slot_to_ssa_supported(ci, cfg) {
    return None
  }
  let definitions : Array[IRValue?] = Array::make(
    ci.slotnames.length() + 1,
    None,
  )
  for id in 1..<=ci.nargs {
    if id < definitions.length() {
      definitions[id] = Some(IRValue::Argument(id))
    }
  }
  let statements : Array[IRStatement] = []
  for index, statement in ci.code {
    let inst = index + 1
    let transformed = rename_statement_slots(statement, definitions, inst, cfg)
    let assignment = match transformed {
      IRStatement::Other(IRValue::Expr(expr)) => Some(expr)
      IRStatement::Expr(expr) => Some(expr)
      _ => None
    }
    match assignment {
      Some(expr) if expr.head == "=" && expr.args.length() >= 2 =>
        match expr.args[0] {
          IRValue::Slot(slot) => {
            let value = expr.args[1]
            if slot.id >= 1 && slot.id < definitions.length() {
              definitions[slot.id] = Some(IRValue::SSA({ id: inst, }))
            }
            statements.push(IRStatement::Other(value))
          }
          _ => statements.push(IRStatement::Expr(expr))
        }
      _ =>
        match transformed {
          IRStatement::Newvar(slot) => {
            if slot.id >= 1 &&
              slot.id < definitions.length() &&
              slot.id > ci.nargs {
              definitions[slot.id] = None
            }
            statements.push(IRStatement::Nothing)
          }
          other => statements.push(other)
        }
    }
  }
  Some({ statements, new_nodes: [], types: [], arg_count: ci.nargs, })
}

///|
/// 无环 CFG 的 join 提升。每个块保存自己的出口 slot 状态；汇合时仅对
/// live-in 且到达值不同的 slot 插入 PhiNode。循环回边不在此版本支持。
fn convert_join_slots(ci : CodeInfo, cfg : CFG) -> IRCode? {
  let nblocks = cfg.blocks.length()
  for b in 2..<=nblocks {
    for pred in cfg.blocks[b - 1].preds {
      if pred >= b {
        return None
      }
    }
  }
  let liveness = compute_slot_liveness(ci, cfg)
  let slot_count = ci.slotnames.length()
  let entry = Array::make(slot_count + 1, None)
  for id in 1..<=ci.nargs {
    if id < entry.length() {
      entry[id] = Some(IRValue::Argument(id))
    }
  }
  let exits : Array[Array[IRValue?]?] = Array::make(nblocks + 1, None)
  let ssa_map = Array::make(ci.code.length() + 1, 0)
  let statements : Array[IRStatement] = []
  let new_nodes : Array[IRStatement] = []
  let original_count = ci.code.length()
  for b in 1..<=nblocks {
    let block = cfg.blocks[b - 1]
    let preds = block.preds.filter(fn(p) { p > 0 })
    let state = if b == 1 {
      entry.copy()
    } else if preds.is_empty() {
      return None
    } else {
      match exits[preds[0]] {
        Some(first) => first.copy()
        None => return None
      }
    }
    let phi_slots : Array[Int32] = []
    if preds.length() > 1 {
      for slot in liveness.live_in[b - 1] {
        let mut differs = false
        for pred in preds {
          match exits[pred] {
            Some(other) =>
              if !optional_value_same(state[slot], other[slot]) {
                differs = true
              }
            None => return None
          }
        }
        if differs {
          phi_slots.push(slot)
        }
      }
      phi_slots.sort()
      for slot in phi_slots {
        let edges : Array[Int32] = []
        let values : Array[IRValue] = []
        for pred in preds {
          match exits[pred] {
            Some(other) =>
              match other[slot] {
                Some(value) => {
                  edges.push(pred)
                  values.push(value)
                }
                None => return None
              }
            None => return None
          }
        }
        let phi_id = original_count + new_nodes.length() + 1
        state[slot] = Some(IRValue::SSA({ id: phi_id, }))
        new_nodes.push(IRStatement::Phi(edges~, values~))
      }
    }
    for inst in block.range.first..<=block.range.last {
      if inst < 1 || inst > ci.code.length() {
        return None
      }
      let new_id = statements.length() + 1
      ssa_map[inst] = new_id
      let statement = lower_cfg_statement(
        ci.code[inst - 1],
        state,
        ssa_map,
        cfg,
      )
      let assignment = match statement {
        IRStatement::Other(IRValue::Expr(expr)) => Some(expr)
        IRStatement::Expr(expr) => Some(expr)
        _ => None
      }
      match assignment {
        Some(expr) if expr.head == "=" && expr.args.length() >= 2 =>
          match expr.args[0] {
            IRValue::Slot(slot) => {
              if slot.id < 1 || slot.id >= state.length() {
                return None
              }
              state[slot.id] = Some(IRValue::SSA({ id: new_id, }))
              statements.push(IRStatement::Other(expr.args[1]))
            }
            _ => statements.push(IRStatement::Expr(expr))
          }
        _ =>
          match statement {
            IRStatement::Newvar(slot) => {
              if slot.id > ci.nargs && slot.id < state.length() {
                state[slot.id] = None
              }
              statements.push(IRStatement::Nothing)
            }
            IRStatement::Other(IRValue::Slot(slot)) =>
              match state[slot.id] {
                Some(value) => statements.push(IRStatement::Other(value))
                None => return None
              }
            other => statements.push(other)
          }
      }
    }
    exits[b] = Some(state)
  }
  Some({ statements, new_nodes, types: [], arg_count: ci.nargs, })
}

///|
fn optional_value_same(a : IRValue?, b : IRValue?) -> Bool {
  match (a, b) {
    (None, None) => true
    (Some(a), Some(b)) => ir_value_same(a, b)
    _ => false
  }
}

///|
fn ir_value_same(a : IRValue, b : IRValue) -> Bool {
  match (a, b) {
    (IRValue::Argument(a), IRValue::Argument(b)) => a == b
    (IRValue::SSA(a), IRValue::SSA(b)) => a.id == b.id
    (IRValue::Slot(a), IRValue::Slot(b)) => a.id == b.id
    _ => false
  }
}

///|
fn lower_cfg_statement(
  statement : IRStatement,
  state : Array[IRValue?],
  ssa_map : Array[Int32],
  cfg : CFG,
) -> IRStatement {
  match statement {
    IRStatement::Other(value) =>
      IRStatement::Other(lower_cfg_value(value, state, ssa_map))
    IRStatement::Expr(expr) =>
      IRStatement::Expr(lower_cfg_expr(expr, state, ssa_map))
    IRStatement::Return(value) =>
      IRStatement::Return(
        value.map(fn(v) { lower_cfg_value(v, state, ssa_map) }),
      )
    IRStatement::Goto(label~) =>
      IRStatement::Goto(label=block_for_ircode(cfg, label))
    IRStatement::GotoIfNot(cond=value, dest~) =>
      IRStatement::GotoIfNot(
        cond=lower_cfg_value(value, state, ssa_map),
        dest=block_for_ircode(cfg, dest),
      )
    other => other
  }
}

///|
fn lower_cfg_expr(
  expr : IRExpr,
  state : Array[IRValue?],
  ssa_map : Array[Int32],
) -> IRExpr {
  if expr.head == "=" && expr.args.length() >= 2 {
    let args = expr.args.copy()
    args[1] = lower_cfg_value(args[1], state, ssa_map)
    return { head: expr.head, args, }
  }
  {
    head: expr.head,
    args: expr.args.map(fn(arg) { lower_cfg_value(arg, state, ssa_map) }),
  }
}

///|
fn lower_cfg_value(
  value : IRValue,
  state : Array[IRValue?],
  ssa_map : Array[Int32],
) -> IRValue {
  match value {
    IRValue::Slot(slot) =>
      if slot.id >= 1 && slot.id < state.length() {
        match state[slot.id] {
          Some(replacement) => replacement
          None => value
        }
      } else {
        value
      }
    IRValue::SSA(ssa) =>
      if ssa.id >= 1 && ssa.id < ssa_map.length() && ssa_map[ssa.id] > 0 {
        IRValue::SSA({ id: ssa_map[ssa.id], })
      } else {
        value
      }
    IRValue::Expr(expr) => IRValue::Expr(lower_cfg_expr(expr, state, ssa_map))
    other => other
  }
}

///|
fn rename_statement_slots(
  statement : IRStatement,
  definitions : Array[IRValue?],
  inst : Int32,
  cfg : CFG,
) -> IRStatement {
  match statement {
    IRStatement::Other(value) =>
      IRStatement::Other(rename_value_slots(value, definitions, inst))
    IRStatement::Expr(expr) =>
      IRStatement::Expr(rename_expr_slots(expr, definitions, inst))
    IRStatement::Return(value) =>
      IRStatement::Return(
        value.map(fn(v) { rename_value_slots(v, definitions, inst) }),
      )
    IRStatement::Goto(label~) =>
      IRStatement::Goto(label=block_for_ircode(cfg, label))
    IRStatement::GotoIfNot(cond=value, dest~) =>
      IRStatement::GotoIfNot(
        cond=rename_value_slots(value, definitions, inst),
        dest=block_for_ircode(cfg, dest),
      )
    IRStatement::Enter(catch_dest~, scope~) =>
      IRStatement::Enter(
        catch_dest~,
        scope=scope.map(fn(v) { rename_value_slots(v, definitions, inst) }),
      )
    other => other
  }
}

///|
fn rename_expr_slots(
  expr : IRExpr,
  definitions : Array[IRValue?],
  inst : Int32,
) -> IRExpr {
  if expr.head == "=" && expr.args.length() >= 2 {
    // LHS 是定义点，保留原 slot；只改 RHS。
    let rhs = rename_value_slots(expr.args[1], definitions, inst)
    let args = expr.args.copy()
    args[1] = rhs
    return { head: expr.head, args, }
  }
  {
    head: expr.head,
    args: expr.args.map(fn(arg) { rename_value_slots(arg, definitions, inst) }),
  }
}

///|
fn rename_value_slots(
  value : IRValue,
  definitions : Array[IRValue?],
  inst : Int32,
) -> IRValue {
  match value {
    IRValue::Slot(slot) =>
      if slot.id >= 1 && slot.id < definitions.length() {
        match definitions[slot.id] {
          Some(replacement) => replacement
          None => IRValue::Slot(slot)
        }
      } else {
        IRValue::Slot(slot)
      }
    IRValue::Expr(expr) =>
      IRValue::Expr(rename_expr_slots(expr, definitions, inst))
    // Quote 和嵌套 CodeInfo 是独立作用域/数据，不替换其中的 slot。
    other => other
  }
}

///|
fn block_for_ircode(cfg : CFG, inst : Int32) -> Int32 {
  if inst >= 1 && inst <= cfg.inst_blocks.length() {
    cfg.inst_blocks[inst - 1]
  } else {
    0
  }
}

///|
pub fn format_ircode(ci : CodeInfo, ir : IRCode) -> String {
  let out = StringBuilder::new()
  out.write_string("IRCODE args=")
  out.write_string(ir.arg_count.to_string())
  out.write_char('\n')
  for i, statement in ir.statements {
    out.write_string("ssa ")
    out.write_string((i + 1).to_string())
    out.write_char(' ')
    format_statement(out, statement)
    out.write_char('\n')
  }
  for i, statement in ir.new_nodes {
    out.write_string("new ssa ")
    out.write_string((ci.code.length() + i + 1).to_string())
    out.write_char(' ')
    format_statement(out, statement)
    out.write_char('\n')
  }
  out.to_string()
}
