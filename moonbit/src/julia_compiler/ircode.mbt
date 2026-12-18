///|
/// `CC: SLOT2REG` 之后的最小 IRCode 模型。首版只支持单基本块、无异常
/// 控制流的函数；多块 PhiNode 与 undef 检查在后续阶段加入。
pub(all) struct IRCode {
  statements : Array[IRStatement]
  new_nodes : Array[IRStatement]
  types : Array[IRType]
  arg_count : Int32
  /// domsort 后最终基本块的 1-based 指令范围（不含关键边空槽）。
  block_ranges : Array[StmtRange]
  /// domsort 后逻辑块号到真实 LLVM/IR 块号的映射；0 表示未调度。
  block_map : Array[Int32]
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
  convert_slot_to_ssa_with_inference(ci, cfg, None)
}

///|
/// `inference` 提供 `sv.slottypes` 与各块 `bbstate.vartable` 的等价信息。
/// 未提供时仍完成结构 φ 转换，但不凭语法猜测类型 PiNode。
pub fn convert_slot_to_ssa_with_inference(
  ci : CodeInfo,
  cfg : CFG,
  inference : InferenceResult?,
) -> IRCode? {
  if cfg.blocks.is_empty() || ci.nargs < 1 {
    return None
  }
  let has_exception = ci.code.any(fn(statement) {
    statement is IRStatement::Enter(catch_dest~, ..) && catch_dest != 0
  })
  let has_join = has_exception ||
    cfg.blocks.any(fn(block) {
      block.preds.any(fn(p) { p > 0 }) &&
      block.preds.filter(fn(p) { p > 0 }).length() > 1
    })
  if has_join || cfg.blocks.length() > 1 {
    return convert_join_slots(ci, cfg, inference)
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
  Some({
    statements,
    new_nodes: [],
    types: [],
    arg_count: ci.nargs,
    block_ranges: [],
    block_map: [],
  })
}

///|
priv struct PhiPlacement {
  block : Int32
  slot : Int32
  node_index : Int32
  edges : Array[Int32]
  values : Array[IRValue]
}

///|
priv struct SlotBlockLiveness {
  def_bbs : Array[Int32]
  live_in_bbs : Array[Int32]
}

///|
priv struct RenameWorkItem {
  block : Int32
  pred : Int32
  incoming : Array[IRValue?]
  /// 来源块完成 rename 后的状态；仅用于补目标 φ 的入边值。
  edge_values : Array[IRValue?]?
}

///|
priv struct SlotPin {
  slot : Int32
  original : IRValue
  mut active : Bool
}

///|
priv struct TryCatchRegion {
  enter_block : Int32
  leave_block : Int32
  enter_inst : Int32
  catch_inst : Int32
}

///|
priv struct PhiCPlacement {
  block : Int32
  slot : Int32
  node_index : Int32
  enter_inst : Int32
  values : Array[IRValue]
  undef_node_index : Int32?
  definitely_undefined : Bool
}

///|
priv struct SlotUndefAnalysis {
  block_inputs : Array[Array[Bool]?]
}

///|
/// CFG join/loop-header 的 slot 提升。φ 放入 IRCode.new_nodes；
/// 回边到达时补填对应边。当前要求结构化可归约循环。
fn convert_join_slots(
  ci : CodeInfo,
  cfg : CFG,
  inference : InferenceResult?,
) -> IRCode? {
  let nblocks = cfg.blocks.length()
  let slot_count = ci.slotnames.length()
  let defuses = scan_slot_def_use(ci)
  match inference {
    Some(result) => {
      prune_must_throw_edges(ci, cfg, result)
      prune_unreachable_cfg_edges(cfg, result)
    }
    None => ()
  }
  let domtree = compute_dominators(cfg)
  let phi_slots : Array[Array[Int32]] = []
  let live_slots : Array[Array[Int32]] = []
  for _ in 0..<=nblocks {
    phi_slots.push([])
    live_slots.push([])
  }
  let placements : Array[PhiPlacement] = []
  let phic_placements : Array[PhiCPlacement] = []
  let catch_regions = collect_try_catch_regions(ci, cfg)
  let undef_analysis = compute_slot_undef_analysis(
    ci, cfg, catch_regions, inference,
  )
  let mut next_new_node = 0
  // 对应 construct_ssa! 的外层 slot 循环：φ/φᶜ 按 slot、再按活跃块
  // 与 IDF 的顺序创建，新节点编号不能按基本块重新排序。
  for du in defuses {
    if du.uses.is_empty() {
      continue
    }
    let live = compute_slot_block_liveness(cfg, du)
    for b in live.live_in_bbs {
      if b >= 1 && b <= nblocks && !live_slots[b].contains(du.slot) {
        live_slots[b].push(du.slot)
      }
      for region in catch_regions {
        if region.leave_block != b {
          continue
        }
        // construct_ssa! 在 `sv.bb_states[li] === nothing` 时跳过整个
        // PhiC 放置；不可达 catch 不参与 slot 汇合。
        match inference {
          Some(result) if !result.block_is_reachable(b) => continue
          _ => ()
        }
        let entry_defined = match inference {
          Some(result) => result.block_input_defined(b, du.slot).unwrap_or(true)
          None =>
            match undef_analysis.block_inputs[b] {
              Some(values) if du.slot < values.length() => values[du.slot]
              _ => true
            }
        }
        let entry_type = match inference {
          Some(result) => result.block_input_type(b, du.slot)
          None => None
        }
        let definitely_undefined = !entry_defined &&
          entry_type is Some(IRType::Bottom)
        let needs_undef_node = !entry_defined && !definitely_undefined
        let undef_node_index = if needs_undef_node {
          Some(next_new_node + 1)
        } else {
          None
        }
        phic_placements.push({
          block: b,
          slot: du.slot,
          node_index: next_new_node,
          enter_inst: region.enter_inst,
          values: [],
          undef_node_index,
          definitely_undefined,
        })
        next_new_node += 1
        if needs_undef_node {
          next_new_node += 1
        }
        if !live.def_bbs.contains(b) {
          live.def_bbs.push(b)
        }
      }
    }
    for b in iterated_dominance_frontier(cfg, live, domtree) {
      match inference {
        Some(result) if !result.block_is_reachable(b) => continue
        _ => ()
      }
      if phic_placements.any(fn(p) { p.block == b && p.slot == du.slot }) {
        continue
      }
      phi_slots[b].push(du.slot)
      placements.push({
        block: b,
        slot: du.slot,
        node_index: next_new_node,
        edges: [],
        values: [],
      })
      next_new_node += 1
    }
  }
  // 原 IR 指令保留在 `ir.stmts` 的原始槽位；φ/Pi 位于 new_nodes。
  // 不能按 rename 的 DFS 处理顺序压缩主指令，否则 else 与汇合块会错位。
  let statements : Array[IRStatement] = []
  for _ in 0..<ci.code.length() {
    statements.push(IRStatement::Nothing)
  }
  let new_nodes : Array[IRStatement] = []
  let new_node_blocks : Array[Int32] = []
  for _ in 0..<next_new_node {
    new_nodes.push(IRStatement::Nothing)
    new_node_blocks.push(0)
  }
  for placement in placements {
    new_nodes[placement.node_index] = IRStatement::Phi(edges=[], values=[])
    new_node_blocks[placement.node_index] = placement.block
  }
  for placement in phic_placements {
    new_nodes[placement.node_index] = IRStatement::PhiC(values=[])
    new_node_blocks[placement.node_index] = placement.block
    match placement.undef_node_index {
      Some(index) => {
        new_nodes[index] = IRStatement::PhiC(values=[])
        new_node_blocks[index] = placement.block
      }
      None => ()
    }
  }
  let ssa_map = Array::make(ci.code.length() + 1, 0)
  let inserted_unreachable_returns : Set[Int32] = Set([])
  let initial = Array::make(slot_count + 1, None)
  for id in 1..<=ci.nargs {
    if id < initial.length() {
      initial[id] = Some(IRValue::Argument(id))
    }
  }
  let worklist : Array[RenameWorkItem] = [
    { block: 1, pred: 0, incoming: initial, edge_values: None, },
  ]
  let visited : Set[Int32] = Set([])
  let initial_upsilons : Set[(Int32, Int32)] = Set([])
  while !worklist.is_empty() {
    let item = match worklist.pop() {
      Some(item) => item
      None => break
    }
    let b = item.block
    if b < 1 || b > nblocks {
      continue
    }
    match inference {
      Some(result) if !result.block_is_reachable(b) => continue
      _ => ()
    }
    let incoming = item.incoming
    for slot in phi_slots[b] {
      let placement = match find_phi_placement(placements, b, slot) {
        Some(placement) => placement
        None => continue
      }
      placement.edges.push(item.pred)
      let edge_state = match item.edge_values {
        Some(values) => values
        None => incoming
      }
      match edge_state[slot] {
        Some(value) => placement.values.push(value)
        None => placement.values.push(IRValue::Undef)
      }
      new_nodes[placement.node_index] = IRStatement::Phi(
        edges=placement.edges.copy(),
        values=placement.values.copy(),
      )
      let phi_id = ci.code.length() + placement.node_index + 1
      incoming[slot] = Some(IRValue::SSA({ id: phi_id, }))
    }
    // 已处理块的第二次到达只补上述 φ 边，不重命名块内语句，
    // 也不再次把后继压入工作集；对应 Julia 的 `(item in visited) && continue`。
    if visited.contains(b) {
      continue
    }
    for placement in phic_placements {
      if placement.block == b {
        let phic_id = ci.code.length() + placement.node_index + 1
        incoming[placement.slot] = Some(IRValue::SSA({ id: phic_id, }))
      }
    }
    for region in catch_regions {
      if region.enter_block != b {
        continue
      }
      for placement in phic_placements {
        if placement.enter_inst != region.enter_inst {
          continue
        }
        let key = (region.enter_inst, placement.slot)
        if initial_upsilons.contains(key) {
          continue
        }
        initial_upsilons.insert(key)
        let defined = placement.slot <= ci.nargs
        emit_phic_upsilon(
          placement,
          incoming[placement.slot],
          defined,
          region.enter_block,
          ci.code.length(),
          new_nodes,
          new_node_blocks,
        )
      }
    }
    let pinned : Array[SlotPin] = []
    match inference {
      Some(result) =>
        for slot in live_slots[b] {
          let original = match incoming[slot] {
            Some(value) => value
            None => continue
          }
          let entry_type = match result.block_input_type(b, slot) {
            Some(ty) => ty
            None => continue
          }
          let storage_type = result.storage_type(slot)
          if storage_subtype_of(storage_type, entry_type) {
            continue
          }
          match pi_refinement(entry_type) {
            Some(refinement) => {
              let pi_id = ci.code.length() + new_nodes.length() + 1
              new_nodes.push(IRStatement::Pi(value=original, refinement~))
              incoming[slot] = Some(IRValue::SSA({ id: pi_id, }))
              new_node_blocks.push(b)
              pinned.push({ slot, original, active: true, })
            }
            None => ()
          }
        }
      None => ()
    }
    let block = cfg.blocks[b - 1]
    for inst in block.range.first..<=block.range.last {
      if inst < 1 || inst > ci.code.length() {
        return None
      }
      let new_id = inst
      ssa_map[inst] = new_id
      let inferred_bottom = match inference {
        Some(result) => types_equal(result.ssa_type(inst), IRType::Bottom)
        None => false
      }
      if inferred_bottom {
        let lowered_bottom = lower_cfg_statement(
          ci.code[inst - 1],
          incoming,
          ssa_map,
          cfg,
        )
        let bottom_expr = match lowered_bottom {
          IRStatement::Other(IRValue::Expr(expr)) => Some(expr)
          IRStatement::Expr(expr) => Some(expr)
          _ => None
        }
        statements[inst - 1] = match bottom_expr {
          Some(expr) if expr.head == "=" && expr.args.length() >= 2 =>
            IRStatement::Other(expr.args[1])
          _ => lowered_bottom
        }
        let range = cfg.blocks[b - 1].range
        if range.last > inst {
          // `convert_to_ircode!` 将 must-throw 之后的块内语句保留为
          // `Core.Const(:(...))`，并把原块尾改成 ReturnNode()。
          let mut dead = inst + 1
          while dead < range.last {
            if dead >= 1 && dead <= ci.code.length() {
              statements[dead - 1] = dead_const_statement(ci.code[dead - 1])
            }
            dead += 1
          }
          statements[range.last - 1] = IRStatement::Return(None)
        } else {
          // 抛出调用就是原块尾：Julia 在其后插入 ReturnNode()，
          // 不能覆盖调用或它的 SSA 定义。
          inserted_unreachable_returns.insert(b)
        }
        visited.insert(b)
        break
      }
      let original_statement = ci.code[inst - 1]
      let enter_catch_unreachable = match original_statement {
        IRStatement::Enter(catch_dest~, ..) if catch_dest != 0 =>
          match inference {
            Some(result) =>
              !result.block_is_reachable(block_for_ircode(cfg, catch_dest))
            None => false
          }
        _ => false
      }
      let original_statement = if enter_catch_unreachable {
        match original_statement {
          IRStatement::Enter(scope~, ..) =>
            if scope is Some(_) {
              IRStatement::Enter(catch_dest=0, scope~)
            } else {
              IRStatement::Nothing
            }
          other => other
        }
      } else {
        original_statement
      }
      let undefined_expr = match original_statement {
        IRStatement::Other(IRValue::Expr(expr)) => Some(expr)
        IRStatement::Expr(expr) => Some(expr)
        _ => None
      }
      let undefined_slot = match undefined_expr {
        Some(expr) if expr.head == "isdefined" && expr.args.length() >= 1 =>
          match expr.args[0] {
            IRValue::Slot(slot) => Some(slot.id)
            _ => None
          }
        _ => None
      }
      let undefined_placement = match undefined_slot {
        Some(slot) => find_phic_placement(phic_placements, b, slot)
        None => None
      }
      let isdefined_replacement : IRValue? = match undefined_placement {
        Some(placement) if placement.definitely_undefined =>
          Some(IRValue::Literal(IRLiteral::Bool(false)))
        Some(placement) =>
          match placement.undef_node_index {
            Some(index) =>
              Some(IRValue::SSA({ id: ci.code.length() + index + 1, }))
            None => Some(IRValue::Literal(IRLiteral::Bool(true)))
          }
        None =>
          match undefined_slot {
            Some(slot) =>
              match inference {
                Some(result) =>
                  if types_equal(
                      result.block_input_type(b, slot).unwrap_or(IRType::Any),
                      IRType::Bottom,
                    ) {
                    Some(IRValue::Literal(IRLiteral::Bool(false)))
                  } else {
                    None
                  }
                None => None
              }
            None => None
          }
      }
      let replace_isdefined = isdefined_replacement is Some(_)
      let constant_branch_value : Bool? = match original_statement {
        IRStatement::GotoIfNot(cond~, ..) =>
          match cond {
            IRValue::Literal(IRLiteral::Bool(value)) => Some(value)
            IRValue::SSA(ssa) =>
              match inference {
                Some(result) =>
                  if types_equal(
                      result.ssa_type(ssa.id),
                      IRType::Const("false", "Bool"),
                    ) {
                    Some(false)
                  } else if types_equal(
                      result.ssa_type(ssa.id),
                      IRType::Const("true", "Bool"),
                    ) {
                    Some(true)
                  } else {
                    None
                  }
                None => None
              }
            _ => None
          }
        _ => None
      }
      let constant_false_branch = constant_branch_value == Some(false)
      let constant_true_branch = constant_branch_value == Some(true)
      let statement = match isdefined_replacement {
        Some(value) => IRStatement::Other(value)
        None => lower_cfg_statement(original_statement, incoming, ssa_map, cfg)
      }
      if !replace_isdefined {
        let read_slots = statement_read_slots(original_statement)
        for slot in read_slots {
          match find_phic_placement(phic_placements, b, slot) {
            Some(placement) =>
              match placement.undef_node_index {
                Some(index) => {
                  let undef_ssa = IRValue::SSA({
                    id: ci.code.length() + index + 1,
                  })
                  let name = ci.slotnames[slot - 1]
                  new_nodes.push(
                    IRStatement::Other(
                      IRValue::Expr(IRExpr::{
                        head: "throw_undef_if_not",
                        args: [IRValue::Symbol(name), undef_ssa],
                      }),
                    ),
                  )
                  new_node_blocks.push(b)
                }
                None => ()
              }
            None => ()
          }
        }
      }
      let statement = match statement {
        IRStatement::GotoIfNot(cond=_, dest=_) if constant_true_branch =>
          IRStatement::Nothing
        IRStatement::GotoIfNot(cond~, dest~) if constant_false_branch => {
          let dest_block = block_for_ircode(cfg, dest)
          let fallthrough_unreachable = match inference {
            Some(result) => !result.block_is_reachable(b + 1)
            None => false
          }
          let dest_unreachable = match inference {
            Some(result) =>
              dest_block >= 1 && !result.block_is_reachable(dest_block)
            None => false
          }
          if fallthrough_unreachable && !dest_unreachable {
            IRStatement::Goto(label=dest)
          } else if dest_unreachable {
            IRStatement::Nothing
          } else {
            IRStatement::GotoIfNot(cond~, dest~)
          }
        }
        other => other
      }
      let assignment = match statement {
        IRStatement::Other(IRValue::Expr(expr)) => Some(expr)
        IRStatement::Expr(expr) => Some(expr)
        _ => None
      }
      match assignment {
        Some(expr) if expr.head == "=" && expr.args.length() >= 2 =>
          match expr.args[0] {
            IRValue::Slot(slot) => {
              if slot.id < 1 || slot.id >= incoming.length() {
                return None
              }
              incoming[slot.id] = Some(IRValue::SSA({ id: new_id, }))
              for pin in pinned {
                if pin.slot == slot.id {
                  pin.active = false
                }
              }
              for region in catch_regions {
                if inst > region.enter_inst && inst < region.catch_inst {
                  let placement = phic_placement_for(
                    phic_placements,
                    region.enter_inst,
                    slot.id,
                  )
                  match placement {
                    Some(placement) =>
                      emit_phic_upsilon(
                        placement,
                        Some(IRValue::SSA({ id: new_id, })),
                        true,
                        b,
                        ci.code.length(),
                        new_nodes,
                        new_node_blocks,
                      )
                    None => ()
                  }
                }
              }
              statements[inst - 1] = IRStatement::Other(expr.args[1])
            }
            _ => statements[inst - 1] = IRStatement::Expr(expr)
          }
        _ =>
          match statement {
            IRStatement::Newvar(slot) => {
              if slot.id > ci.nargs && slot.id < incoming.length() {
                incoming[slot.id] = None
              }
              statements[inst - 1] = IRStatement::Nothing
            }
            IRStatement::Other(IRValue::Slot(slot)) =>
              match incoming[slot.id] {
                Some(value) => statements[inst - 1] = IRStatement::Other(value)
                None => return None
              }
            other => statements[inst - 1] = other
          }
      }
    }
    for pin in pinned {
      // 未被重新赋值的 Pi 仅在当前块内有效；一旦 slot 有新定义，
      // Julia 会清除 has_pinode，块末保留新 SSA。
      if pin.active {
        incoming[pin.slot] = Some(pin.original)
      }
    }
    visited.insert(b)
    for successor in block.succs {
      if successor >= 1 && successor <= nblocks {
        worklist.push({
          block: successor,
          pred: b,
          incoming: incoming.copy(),
          edge_values: Some(incoming.copy()),
        })
      }
    }
  }
  domsort_ircode(
    ci, statements, new_nodes, new_node_blocks, cfg, domtree, inference, inserted_unreachable_returns,
  )
}

///|
/// 渲染推断后死语句中的 `Core.Const(:(...))`。这里的编号仍是原始
/// CodeInfo 的 `%n` / slot `_n`，不是 domsort 后的 SSA 编号。
fn dead_const_statement(statement : IRStatement) -> IRStatement {
  IRStatement::Other(
    IRValue::OpaqueValue(
      ty="Core.Const",
      text="Core.Const(:(" + dead_const_quoted_statement(statement) + "))",
    ),
  )
}

///|
fn dead_const_quoted_statement(statement : IRStatement) -> String {
  match statement {
    IRStatement::Other(value) => dead_const_quoted_value(value)
    IRStatement::Expr(expr) => dead_const_quoted_expr(expr)
    IRStatement::Return(value) => {
      let returned = match value {
        Some(value) => dead_const_quoted_value(value)
        None => "nothing"
      }
      "return " + returned
    }
    IRStatement::Goto(label~) => "goto %" + label.to_string()
    IRStatement::GotoIfNot(cond~, dest~) =>
      "gotoifnot " + dead_const_quoted_value(cond) + " %" + dest.to_string()
    IRStatement::Enter(catch_dest~, scope~) => {
      ignore(scope)
      "enter #" + catch_dest.to_string()
    }
    IRStatement::Newvar(slot) => "newvar " + dead_const_slot(slot.id)
    _ => "nothing"
  }
}

///|
fn dead_const_quoted_value(value : IRValue) -> String {
  match value {
    IRValue::Slot(slot) => dead_const_slot(slot.id)
    IRValue::SSA(ssa) => "%" + ssa.id.to_string()
    IRValue::Argument(id) => "%" + id.to_string()
    IRValue::Global(global) => global.module_name + "." + global.name
    IRValue::Symbol(name) => ":" + name
    IRValue::Literal(literal) => dead_const_literal(literal)
    IRValue::Expr(expr) => dead_const_quoted_expr(expr)
    IRValue::Quote(inner) => "quote " + dead_const_quoted_value(inner)
    IRValue::OpaqueValue(ty~, text~) => {
      ignore(ty)
      text
    }
    IRValue::Undef => "#undef"
    _ => "nothing"
  }
}

///|
fn dead_const_quoted_expr(expr : IRExpr) -> String {
  let args = expr.args.map(dead_const_quoted_value)
  match expr.head {
    "=" if args.length() >= 2 => args[0] + " = " + args[1]
    "leave" | "pop_exception" =>
      "$(Expr(:" +
      expr.head +
      ", " +
      expr.args
      .map(fn(arg) {
        match arg {
          IRValue::SSA(ssa) => ":(%" + ssa.id.to_string() + ")"
          _ => dead_const_quoted_value(arg)
        }
      })
      .join(", ") +
      "))"
    "call" if !args.is_empty() => {
      let callee = match expr.args[0] {
        IRValue::SSA(_) => "(" + args[0] + ")"
        _ => args[0]
      }
      callee + "(" + args[1:].to_owned().join(", ") + ")"
    }
    _ => {
      let suffix = if args.is_empty() { "" } else { ", " + args.join(", ") }
      "$(Expr(:" + expr.head + suffix + "))"
    }
  }
}

///|
fn dead_const_slot(id : Int32) -> String {
  "_" + id.to_string()
}

///|
fn dead_const_literal(literal : IRLiteral) -> String {
  match literal {
    IRLiteral::Nothing => "nothing"
    IRLiteral::Bool(value) => value.to_string()
    IRLiteral::Int64(value) => value.to_string()
    IRLiteral::Int32(value) => value.to_string()
    IRLiteral::Int16(value) => value.to_string()
    IRLiteral::Int8(value) => value.to_string()
    IRLiteral::UInt64(value) => value.to_string()
    IRLiteral::UInt32(value) => value.to_string()
    IRLiteral::UInt16(value) => value.to_string()
    IRLiteral::UInt8(value) => value.to_string()
    IRLiteral::String(value) => julia_quote(value)
    IRLiteral::Char(value) => value.to_string()
    IRLiteral::Float64(value) => value.to_string()
    IRLiteral::Float32(value) => value.to_string()
    IRLiteral::Opaque(text~, ..) => text
  }
}

///|
/// 对应 convert_to_ircode! 对 `ssavaluetypes[i] === Union{}` 的处理：
/// 删除 must-throw 基本块的全部后继边，并在块尾放 ReturnNode()。
fn prune_must_throw_edges(
  ci : CodeInfo,
  cfg : CFG,
  inference : InferenceResult,
) -> Unit {
  for b, block in cfg.blocks {
    let range = block.range
    for inst in range.first..<=range.last {
      if inst >= 1 &&
        inst <= ci.code.length() &&
        types_equal(inference.ssa_type(inst), IRType::Bottom) {
        for succ in block.succs.copy() {
          if succ >= 1 && succ <= cfg.blocks.length() {
            let preds = cfg.blocks[succ - 1].preds
            let mut i = 0
            while i < preds.length() {
              if preds[i] == b + 1 {
                ignore(preds.remove(i))
              } else {
                i += 1
              }
            }
          }
        }
        block.succs.clear()
        break
      }
    }
  }
}

///|
fn prune_unreachable_cfg_edges(cfg : CFG, inference : InferenceResult) -> Unit {
  for b, block in cfg.blocks {
    if inference.block_is_reachable(b + 1) {
      let mut i = 0
      while i < block.succs.length() {
        let succ = block.succs[i]
        if !inference.block_is_reachable(succ) {
          ignore(block.succs.remove(i))
        } else {
          i += 1
        }
      }
    }
  }
  for block in cfg.blocks {
    let mut i = 0
    while i < block.preds.length() {
      let pred = block.preds[i]
      if pred > 0 && !inference.block_is_reachable(pred) {
        ignore(block.preds.remove(i))
      } else {
        i += 1
      }
    }
  }
}

///|
fn compute_slot_undef_analysis(
  ci : CodeInfo,
  cfg : CFG,
  regions : Array[TryCatchRegion],
  inference : InferenceResult?,
) -> SlotUndefAnalysis {
  let nblocks = cfg.blocks.length()
  let nslots = ci.slotnames.length()
  let inputs : Array[Array[Bool]?] = Array::make(nblocks + 1, None)
  let exception_inputs : Array[Array[Bool]?] = Array::make(nblocks + 1, None)
  let entry = Array::make(nslots + 1, false)
  for id in 1..<=ci.nargs {
    entry[id] = true
  }
  let mut changed = true
  let mut rounds = 0
  while changed && rounds <= nblocks + 2 {
    changed = false
    rounds += 1
    for b in 1..<=nblocks {
      match inference {
        Some(result) if !result.block_is_reachable(b) => continue
        _ => ()
      }
      let mut merged : Array[Bool]? = exception_inputs[b]
      for pred in cfg.blocks[b - 1].preds {
        if pred == 0 {
          if b == 1 {
            merged = Some(entry.copy())
          }
          continue
        }
        if pred < 1 || pred > nblocks {
          continue
        }
        if is_exception_edge_for_undef(ci, cfg, pred, b) {
          continue
        }
        match inputs[pred] {
          Some(_) => {
            // 使用前驱语句执行后的状态，而非其入口状态。
            let outgoing = inputs[pred].unwrap().copy()
            apply_block_definition_bits(ci, cfg, pred, outgoing)
            merged = Some(
              match merged {
                None => outgoing
                Some(old) =>
                  old
                  .iter()
                  .zip(outgoing.iter())
                  .map(fn(pair) { pair.0 && pair.1 })
                  .collect()
              },
            )
          }
          None => ()
        }
      }
      let state = match merged {
        Some(state) => state
        None => continue
      }
      match inputs[b] {
        Some(old) if old == state => ()
        _ => {
          inputs[b] = Some(state.copy())
          changed = true
        }
      }
      let range = cfg.blocks[b - 1].range
      for inst in range.first..<=range.last {
        if inst < 1 || inst > ci.code.length() {
          continue
        }
        if statement_defines_slot(ci.code[inst - 1]) is Some(slot) {
          if slot < state.length() {
            state[slot] = true
          }
        } else if statement_is_newvar(ci.code[inst - 1]) is Some(slot) {
          if slot < state.length() {
            state[slot] = false
          }
        }
        let bottom = match inference {
          Some(result) => types_equal(result.ssa_type(inst), IRType::Bottom)
          None => false
        }
        if bottom {
          match innermost_region_for_inst(regions, inst) {
            Some(region) => {
              let catch_block = region.leave_block
              match exception_inputs[catch_block] {
                None => {
                  exception_inputs[catch_block] = Some(state.copy())
                  changed = true
                }
                Some(old) =>
                  for slot in 1..<old.length() {
                    let updated = old[slot] && state[slot]
                    if old[slot] != updated {
                      old[slot] = updated
                      changed = true
                    }
                  }
              }
            }
            None => ()
          }
          break
        }
      }
    }
  }
  { block_inputs: inputs, }
}

///|
fn is_exception_edge_for_undef(
  ci : CodeInfo,
  cfg : CFG,
  pred : Int32,
  target : Int32,
) -> Bool {
  let first = cfg.blocks[pred - 1].range.first
  if first < 1 || first > ci.code.length() {
    return false
  }
  match ci.code[first - 1] {
    IRStatement::Enter(catch_dest~, ..) =>
      catch_dest != 0 && block_for_ircode(cfg, catch_dest) == target
    _ => false
  }
}

///|
fn apply_block_definition_bits(
  ci : CodeInfo,
  cfg : CFG,
  b : Int32,
  state : Array[Bool],
) -> Unit {
  let range = cfg.blocks[b - 1].range
  for inst in range.first..<=range.last {
    if inst < 1 || inst > ci.code.length() {
      continue
    }
    match statement_defines_slot(ci.code[inst - 1]) {
      Some(slot) if slot < state.length() => state[slot] = true
      _ =>
        match statement_is_newvar(ci.code[inst - 1]) {
          Some(slot) if slot < state.length() => state[slot] = false
          _ => ()
        }
    }
  }
}

///|
fn statement_read_slots(statement : IRStatement) -> Array[Int32] {
  let result : Array[Int32] = []
  fn collect(value : IRValue) -> Unit {
    match value {
      IRValue::Slot(slot) =>
        if !result.contains(slot.id) {
          result.push(slot.id)
        }
      IRValue::Expr(expr) => {
        let start = if expr.head == "=" && expr.args.length() >= 2 {
          1
        } else {
          0
        }
        for i in start..<expr.args.length() {
          collect(expr.args[i])
        }
      }
      _ => ()
    }
  }
  match statement {
    IRStatement::Other(value) => collect(value)
    IRStatement::Expr(expr) => collect(IRValue::Expr(expr))
    IRStatement::Return(Some(value)) => collect(value)
    IRStatement::GotoIfNot(cond~, ..) => collect(cond)
    _ => ()
  }
  result
}

///|
fn statement_defines_slot(statement : IRStatement) -> Int32? {
  let expr = match statement {
    IRStatement::Other(IRValue::Expr(expr)) => Some(expr)
    IRStatement::Expr(expr) => Some(expr)
    _ => None
  }
  match expr {
    Some(expr) if expr.head == "=" && expr.args.length() >= 2 =>
      match expr.args[0] {
        IRValue::Slot(slot) => Some(slot.id)
        _ => None
      }
    _ => None
  }
}

///|
fn statement_is_newvar(statement : IRStatement) -> Int32? {
  match statement {
    IRStatement::Newvar(slot) => Some(slot.id)
    _ => None
  }
}

///|
fn innermost_region_for_inst(
  regions : Array[TryCatchRegion],
  inst : Int32,
) -> TryCatchRegion? {
  let mut best : TryCatchRegion? = None
  for region in regions {
    if region.enter_inst < inst && inst < region.catch_inst {
      match best {
        Some(current) if current.enter_inst > region.enter_inst => ()
        _ => best = Some(region)
      }
    }
  }
  best
}

///|
fn collect_try_catch_regions(ci : CodeInfo, cfg : CFG) -> Array[TryCatchRegion] {
  let regions : Array[TryCatchRegion] = []
  for inst, statement in ci.code {
    match statement {
      IRStatement::Enter(catch_dest~, ..) if catch_dest != 0 =>
        regions.push({
          enter_block: block_for_ircode(cfg, inst + 1),
          leave_block: block_for_ircode(cfg, catch_dest),
          enter_inst: inst + 1,
          catch_inst: catch_dest,
        })
      _ => ()
    }
  }
  regions
}

///|
fn phic_placement_for(
  placements : Array[PhiCPlacement],
  enter_inst : Int32,
  slot : Int32,
) -> PhiCPlacement? {
  for placement in placements {
    if placement.enter_inst == enter_inst && placement.slot == slot {
      return Some(placement)
    }
  }
  None
}

///|
fn find_phic_placement(
  placements : Array[PhiCPlacement],
  block : Int32,
  slot : Int32,
) -> PhiCPlacement? {
  for placement in placements {
    if placement.block == block && placement.slot == slot {
      return Some(placement)
    }
  }
  None
}

///|
fn emit_phic_upsilon(
  placement : PhiCPlacement,
  value : IRValue?,
  defined : Bool,
  block : Int32,
  original_count : Int32,
  new_nodes : Array[IRStatement],
  new_node_blocks : Array[Int32],
) -> Unit {
  let upsilon_index = new_nodes.length()
  let upsilon_id = original_count + upsilon_index + 1
  new_nodes.push(IRStatement::Upsilon(value))
  new_node_blocks.push(block)
  placement.values.push(IRValue::SSA({ id: upsilon_id, }))
  new_nodes[placement.node_index] = IRStatement::PhiC(
    values=placement.values.copy(),
  )
  match placement.undef_node_index {
    Some(undef_index) => {
      let undef_upsilon_index = new_nodes.length()
      let undef_upsilon_id = original_count + undef_upsilon_index + 1
      let bool_value = IRValue::Literal(IRLiteral::Bool(defined))
      new_nodes.push(IRStatement::Upsilon(Some(bool_value)))
      new_node_blocks.push(block)
      let undef_values = match new_nodes[undef_index] {
        IRStatement::PhiC(values~) => values
        _ => []
      }
      undef_values.push(IRValue::SSA({ id: undef_upsilon_id, }))
      new_nodes[undef_index] = IRStatement::PhiC(values=undef_values)
    }
    None => ()
  }
}

///|
/// 对应 `domsort_ssa!` 的块调度、关键边修复和 SSA 重编号。
/// 输入语句仍按原 CodeInfo 指令编号；输出语句位置即最终 SSA id。
fn domsort_ircode(
  ci : CodeInfo,
  statements : Array[IRStatement],
  new_nodes : Array[IRStatement],
  new_node_blocks : Array[Int32],
  cfg : CFG,
  domtree : DominatorTree,
  inference : InferenceResult?,
  inserted_returns : Set[Int32],
) -> IRCode? {
  let nblocks = cfg.blocks.length()
  if nblocks <= 1 {
    return Some({
      statements,
      new_nodes,
      types: [],
      arg_count: ci.nargs,
      block_ranges: [{ first: 1, last: statements.length().to_int(), }],
      block_map: [0, 1],
    })
  }
  let result_order : Array[Int32] = []
  let bb_rename = Array::make(nblocks + 1, -1)
  let worklist : Array[Int32] = []
  let block_schedulable = fn(b : Int32) -> Bool {
    match inference {
      Some(result) => result.block_is_reachable(b)
      None => true
    }
  }
  let mut node_to_schedule = 1
  let mut nfixupstmts = 0
  while node_to_schedule != -1 {
    if !block_schedulable(node_to_schedule) {
      node_to_schedule = if !worklist.is_empty() {
        worklist.pop().unwrap()
      } else {
        -1
      }
      continue
    }
    let node = node_to_schedule
    if !block_schedulable(node) {
      node_to_schedule = if !worklist.is_empty() {
        worklist.pop().unwrap()
      } else {
        -1
      }
      continue
    }
    result_order.push(node)
    bb_rename[node] = result_order.length()
    let children = domtree.children(node)
    let range = cfg.blocks[node - 1].range
    let terminator = statements[range.last - 1]
    let fallthrough = node + 1
    node_to_schedule = -1
    let mut child_index = children.length() - 1
    while child_index >= 0 {
      let child = children[child_index]
      if child == fallthrough {
        node_to_schedule = child
      } else {
        worklist.push(child)
      }
      child_index -= 1
    }
    if node_to_schedule == -1 && !worklist.is_empty() {
      node_to_schedule = worklist.pop().unwrap()
    }
    if node_to_schedule != fallthrough &&
      !inserted_returns.contains(node) &&
      !is_goto_or_return_statement(terminator) {
      if terminator is IRStatement::GotoIfNot(..) ||
        terminator is IRStatement::Enter(..) ||
        statement_is_leave(terminator) {
        result_order.push(0)
      }
      nfixupstmts += 1
    }
  }
  let mut nstmts = nfixupstmts
  for bb in result_order {
    if bb != 0 {
      let range = cfg.blocks[bb - 1].range
      nstmts += range.last - range.first + 1
      if inserted_returns.contains(bb) {
        nstmts += 1
      }
    }
  }
  let original_count = ci.code.length()
  let inst_rename = Array::make(original_count + new_nodes.length() + 1, -1)
  for i in 0..<new_nodes.length() {
    // 此时尚未重编号，new node 的旧 id 仍是 original_count + i + 1。
    // 其最终 id 位于排序后的主语句之后；先填占位，随后按输出格式修正。
    inst_rename[original_count + i + 1] = nstmts + i + 1
  }
  let result = Array::make(nstmts, IRStatement::Nothing)
  let final_ranges : Array[StmtRange] = []
  let final_block_map = Array::make(result_order.length() + 1, 0)
  let mut bb_start_off = 0
  for new_bb_index, bb in result_order {
    let new_bb = new_bb_index + 1
    if bb == 0 {
      bb_start_off += 1
      continue
    }
    final_block_map[new_bb] = final_ranges.length() + 1
    let old_range = cfg.blocks[bb - 1].range
    let mut old_length = old_range.last - old_range.first + 1
    let inst_first = bb_start_off + 1
    for j in 0..<old_length {
      let old_inst = old_range.first + j
      let new_inst = inst_first + j
      inst_rename[old_inst] = new_inst
      result[new_inst - 1] = statements[old_inst - 1]
    }
    if inserted_returns.contains(bb) {
      let insert_at = inst_first + old_length
      if insert_at >= 1 && insert_at <= nstmts {
        result[insert_at - 1] = IRStatement::Return(None)
      }
      old_length += 1
    }
    let inst_last = inst_first + old_length - 1
    let terminator = result[inst_last - 1]
    match terminator {
      IRStatement::Goto(label~) => {
        let renamed = if label >= 1 && label <= nblocks {
          bb_rename[label]
        } else {
          label
        }
        if renamed == new_bb + 1 {
          result[inst_last - 1] = IRStatement::Nothing
        } else if renamed > 0 {
          result[inst_last - 1] = IRStatement::Goto(label=renamed)
        } else {
          result[inst_last - 1] = IRStatement::Return(None)
        }
      }
      IRStatement::GotoIfNot(cond~, dest~) => {
        if bb + 1 <= nblocks && bb_rename[bb + 1] != new_bb + 1 {
          let nidx = inst_last + 1
          let target = bb_rename[bb + 1]
          if nidx >= 1 && nidx <= nstmts && target > 0 {
            result[nidx - 1] = IRStatement::Goto(label=target)
          }
        }
        let renamed_dest = if dest >= 1 && dest <= nblocks {
          bb_rename[dest]
        } else {
          dest
        }
        result[inst_last - 1] = IRStatement::GotoIfNot(cond~, dest=renamed_dest)
      }
      IRStatement::Enter(catch_dest~, scope~) => {
        if bb + 1 <= nblocks && bb_rename[bb + 1] != new_bb + 1 {
          let nidx = inst_last + 1
          let target = bb_rename[bb + 1]
          if nidx >= 1 && nidx <= nstmts && target > 0 {
            result[nidx - 1] = IRStatement::Goto(label=target)
          }
        }
        let renamed_dest = if catch_dest >= 1 && catch_dest <= nblocks {
          bb_rename[catch_dest]
        } else {
          catch_dest
        }
        result[inst_last - 1] = IRStatement::Enter(
          catch_dest=renamed_dest,
          scope~,
        )
      }
      IRStatement::Return(_) => ()
      _ =>
        if bb + 1 <= nblocks && bb_rename[bb + 1] != new_bb + 1 {
          let nidx = inst_last + 1
          let target = bb_rename[bb + 1]
          if nidx >= 1 && nidx <= nstmts && target > 0 {
            result[nidx - 1] = IRStatement::Goto(label=target)
          }
          old_length += 1
        }
    }
    final_ranges.push({ first: inst_first, last: inst_first + old_length - 1, })
    bb_start_off += old_length
  }
  for i, statement in result {
    result[i] = renumber_ircode_statement(statement, inst_rename)
  }
  for i, statement in new_nodes {
    new_nodes[i] = match statement {
      IRStatement::Phi(edges~, values~) => {
        let renamed_edges : Array[Int32] = []
        let renamed_values : Array[IRValue] = []
        let old_to = new_node_blocks[i]
        for edge_index, edge in edges {
          if edge != 0 && bb_rename[edge] == -1 {
            continue
          }
          renamed_edges.push(
            rename_phi_incoming_edge(edge, old_to, result_order, bb_rename),
          )
          if edge_index < values.length() {
            renamed_values.push(
              renumber_ircode_value(values[edge_index], inst_rename),
            )
          } else {
            renamed_values.push(IRValue::Undef)
          }
        }
        IRStatement::Phi(edges=renamed_edges, values=renamed_values)
      }
      other => renumber_ircode_statement(other, inst_rename)
    }
  }
  Some({
    statements: result,
    new_nodes,
    types: [],
    arg_count: ci.nargs,
    block_ranges: final_ranges,
    block_map: final_block_map,
  })
}

///|
fn is_goto_or_return_statement(statement : IRStatement) -> Bool {
  match statement {
    IRStatement::Goto(..) | IRStatement::Return(_) => true
    _ => false
  }
}

///|
fn statement_is_leave(statement : IRStatement) -> Bool {
  match statement {
    IRStatement::Other(IRValue::Expr(expr)) | IRStatement::Expr(expr) =>
      expr.head == "leave"
    _ => false
  }
}

///|
fn rename_phi_incoming_edge(
  old_edge : Int32,
  old_to : Int32,
  result_order : Array[Int32],
  bb_rename : Array[Int32],
) -> Int32 {
  if old_edge == 0 {
    return 0
  }
  let mut new_edge = bb_rename[old_edge]
  if old_edge == old_to - 1 &&
    new_edge >= 1 &&
    new_edge < result_order.length() &&
    result_order[new_edge] == 0 {
    new_edge += 1
  }
  new_edge
}

///|
fn renumber_ircode_statement(
  statement : IRStatement,
  rename : Array[Int32],
) -> IRStatement {
  match statement {
    IRStatement::Other(value) =>
      IRStatement::Other(renumber_ircode_value(value, rename))
    IRStatement::Expr(expr) =>
      IRStatement::Expr(renumber_ircode_expr(expr, rename))
    IRStatement::Return(value) =>
      IRStatement::Return(value.map(fn(v) { renumber_ircode_value(v, rename) }))
    IRStatement::GotoIfNot(cond~, dest~) =>
      IRStatement::GotoIfNot(cond=renumber_ircode_value(cond, rename), dest~)
    IRStatement::Enter(catch_dest~, scope~) =>
      IRStatement::Enter(
        catch_dest~,
        scope=scope.map(fn(v) { renumber_ircode_value(v, rename) }),
      )
    IRStatement::Pi(value~, refinement~) =>
      IRStatement::Pi(value=renumber_ircode_value(value, rename), refinement~)
    IRStatement::Phi(edges~, values~) =>
      IRStatement::Phi(
        edges~,
        values=values.map(fn(v) { renumber_ircode_value(v, rename) }),
      )
    IRStatement::PhiC(values~) =>
      IRStatement::PhiC(
        values=values.map(fn(v) { renumber_ircode_value(v, rename) }),
      )
    IRStatement::Upsilon(value) =>
      IRStatement::Upsilon(
        value.map(fn(v) { renumber_ircode_value(v, rename) }),
      )
    other => other
  }
}

///|
fn renumber_ircode_expr(expr : IRExpr, rename : Array[Int32]) -> IRExpr {
  {
    head: expr.head,
    args: expr.args.map(fn(arg) { renumber_ircode_value(arg, rename) }),
  }
}

///|
fn renumber_ircode_value(value : IRValue, rename : Array[Int32]) -> IRValue {
  match value {
    IRValue::SSA(ssa) =>
      if ssa.id >= 1 && ssa.id < rename.length() && rename[ssa.id] > 0 {
        IRValue::SSA({ id: rename[ssa.id], })
      } else {
        value
      }
    IRValue::Expr(expr) => IRValue::Expr(renumber_ircode_expr(expr, rename))
    _ => value
  }
}

///|
fn find_phi_placement(
  placements : Array[PhiPlacement],
  block : Int32,
  slot : Int32,
) -> PhiPlacement? {
  for placement in placements {
    if placement.block == block && placement.slot == slot {
      return Some(placement)
    }
  }
  None
}

///|
/// 对应 compute_live_ins 的 bb_defs/bb_uses 构造及前驱传播。
fn compute_slot_block_liveness(cfg : CFG, du : SlotDefUse) -> SlotBlockLiveness {
  let def_bbs : Array[Int32] = []
  let use_bbs : Array[Int32] = []
  let mut last_block = 0
  let mut block_has_def = false
  let mut defs_i = 0
  let mut uses_i = 0
  while defs_i < du.defs.length() || uses_i < du.uses.length() {
    let is_def = uses_i >= du.uses.length() ||
      (defs_i < du.defs.length() && du.defs[defs_i] < du.uses[uses_i])
    let inst = if is_def { du.defs[defs_i] } else { du.uses[uses_i] }
    if is_def {
      defs_i += 1
    } else {
      uses_i += 1
    }
    let b = if inst == 0 { 1 } else { block_for_ircode(cfg, inst) }
    if last_block != b || (is_def && !block_has_def) {
      if is_def {
        if !def_bbs.contains(b) {
          def_bbs.push(b)
        }
      } else if !use_bbs.contains(b) {
        use_bbs.push(b)
      }
      block_has_def = is_def
    }
    last_block = b
  }
  let live_in = use_bbs.copy()
  let extra : Set[Int32] = Set([])
  let worklist : Array[Int32] = []
  for b in use_bbs {
    if b < 1 || b > cfg.blocks.length() {
      continue
    }
    for pred in cfg.blocks[b - 1].preds {
      if pred != 0 && !def_bbs.contains(pred) {
        worklist.push(pred)
      }
    }
  }
  while !worklist.is_empty() {
    let b = worklist.pop().unwrap()
    if use_bbs.contains(b) || extra.contains(b) {
      continue
    }
    extra.insert(b)
    live_in.push(b)
    if b < 1 || b > cfg.blocks.length() {
      continue
    }
    for pred in cfg.blocks[b - 1].preds {
      if pred != 0 && !def_bbs.contains(pred) {
        worklist.push(pred)
      }
    }
  }
  { def_bbs, live_in_bbs: live_in, }
}

///|
/// 对应 iterated_dominance_frontier 的主循环。`level` 是支配树深度；
/// 新发现的 φ 块作为该 slot 的新定义继续传播。
fn iterated_dominance_frontier(
  cfg : CFG,
  live : SlotBlockLiveness,
  domtree : DominatorTree,
) -> Array[Int32] {
  let levels = Array::make(cfg.blocks.length() + 1, 0)
  for b in 1..<=cfg.blocks.length() {
    levels[b] = domtree.dominators[b].length()
  }
  let heap : Array[(Int32, Int32)] = []
  for b in live.def_bbs {
    heap.push((b, levels[b]))
  }
  let phi_blocks : Array[Int32] = []
  let processed : Set[Int32] = Set([])
  let visited : Set[Int32] = Set([])
  while !heap.is_empty() {
    let mut best = 0
    for i in 1..<heap.length() {
      if heap[i].1 > heap[best].1 {
        best = i
      }
    }
    let (node, level) = heap.remove(best)
    let worklist = [node]
    while !worklist.is_empty() {
      let active = worklist.pop().unwrap()
      if active >= 1 && active <= cfg.blocks.length() {
        for succ in cfg.blocks[active - 1].succs {
          if succ < 1 || succ > cfg.blocks.length() || levels[succ] > level {
            continue
          }
          if processed.contains(succ) {
            continue
          }
          processed.insert(succ)
          if live.live_in_bbs.contains(succ) {
            phi_blocks.push(succ)
            if !live.def_bbs.contains(succ) {
              heap.push((succ, levels[succ]))
            }
          }
        }
      }
      for child in domtree.children(active) {
        if !visited.contains(child) {
          visited.insert(child)
          worklist.push(child)
        }
      }
    }
  }
  phi_blocks
}

///|
fn storage_subtype_of(storage : IRType, entry : IRType) -> Bool {
  if types_equal(storage, entry) || types_equal(entry, IRType::Any) {
    return true
  }
  let storage = match storage {
    IRType::Named(name) => ir_type_from_name(name)
    other => other
  }
  let entry = match entry {
    IRType::Named(name) => ir_type_from_name(name)
    other => other
  }
  if types_equal(storage, entry) {
    return true
  }
  match (storage, entry) {
    (IRType::Bottom, _) => true
    (IRType::Const(_, name), _) =>
      storage_subtype_of(ir_type_from_name(name), entry)
    (IRType::Union(parts), _) =>
      parts.all(fn(part) { storage_subtype_of(part, entry) })
    (_, IRType::Union(parts)) =>
      parts.any(fn(part) { storage_subtype_of(storage, part) })
    (IRType::PartialTuple(parts), IRType::Tuple(expected))
    | (IRType::Tuple(parts), IRType::Tuple(expected)) =>
      parts.length() == expected.length() &&
      parts
      .iter()
      .zip(expected.iter())
      .all(fn(pair) { storage_subtype_of(widen_const(pair.0), pair.1) })
    _ => false
  }
}

///|
fn pi_refinement(ty : IRType) -> String? {
  match ty {
    IRType::Const(value, name) =>
      if name == "Nothing" {
        Some("Const(nothing)")
      } else {
        Some("Const(" + value + ")")
      }
    IRType::Bottom | IRType::Any => None
    IRType::PartialTuple(parts) =>
      Some(
        "Type(Tuple{" +
        parts.map(widen_const).map(ir_type_name).join(", ") +
        "})",
      )
    other => Some("Type(" + ir_type_name(widen_const(other)) + ")")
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
    IRStatement::Enter(catch_dest~, scope~) =>
      IRStatement::Enter(
        catch_dest=if catch_dest == 0 {
          0
        } else {
          block_for_ircode(cfg, catch_dest)
        },
        scope=scope.map(fn(v) { lower_cfg_value(v, state, ssa_map) }),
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
pub fn format_ircode(_ci : CodeInfo, ir : IRCode) -> String {
  let out = StringBuilder()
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
    out.write_string((ir.statements.length() + i + 1).to_string())
    out.write_char(' ')
    format_statement(out, statement)
    out.write_char('\n')
  }
  out.to_string()
}
