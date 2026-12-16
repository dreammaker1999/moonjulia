///|
/// 对应 Core.Compiler.DefUseEffect：def/use 是指令位置，NewvarNode
/// 只产生 newvar 定义。参数 slot 的初始定义位置为 0。
#derive(Show)
pub(all) struct SlotDefUse {
  slot : Int32
  defs : Array[Int32]
  uses : Array[Int32]
  newvar_defs : Array[Int32]
}

///|
pub fn SlotDefUse::defs(self : SlotDefUse) -> Array[Int32] {
  self.defs
}

///|
pub fn SlotDefUse::uses(self : SlotDefUse) -> Array[Int32] {
  self.uses
}

///|
pub fn SlotDefUse::newvar_defs(self : SlotDefUse) -> Array[Int32] {
  self.newvar_defs
}

///|
pub fn SlotDefUse::slot(self : SlotDefUse) -> Int32 {
  self.slot
}

///|
pub fn scan_slot_def_use(ci : CodeInfo) -> Array[SlotDefUse] {
  let nslots = ci.slotnames.length()
  let result = Array::new(capacity=nslots)
  for slot in 0..<nslots {
    result.push({ slot: slot + 1, defs: [], uses: [], newvar_defs: [], })
  }
  for slot in 1..<=ci.nargs.to_int() {
    if slot >= 1 && slot <= nslots {
      result[slot - 1].defs.push(0)
    }
  }
  for i, statement in ci.code {
    let inst = i + 1
    match statement {
      IRStatement::Other(value) => scan_value(ci, result, value, inst)
      IRStatement::Return(Some(value)) => scan_value(ci, result, value, inst)
      IRStatement::GotoIfNot(cond=value, ..) =>
        scan_value(ci, result, value, inst)
      IRStatement::Enter(scope=Some(value), ..) =>
        scan_value(ci, result, value, inst)
      IRStatement::Newvar(slot) =>
        if valid_slot(result, slot.id) {
          let entry = result[slot.id - 1]
          entry.defs.push(inst)
          entry.newvar_defs.push(inst)
        }
      _ => ()
    }
  }
  result
}

///|
fn scan_value(
  ci : CodeInfo,
  defuse : Array[SlotDefUse],
  value : IRValue,
  inst : Int32,
) -> Unit {
  match value {
    IRValue::Slot(slot) => add_use(defuse, slot.id, inst)
    IRValue::Expr(expr) => {
      if expr.head == "syntaxinert" || expr.head == "inert" {
        return
      }
      // 对应 Compiler `is_relevant_expr`：meta/latestworld 等元数据
      // 不参与 slot use 扫描。
      let relevant = expr.head == "call" ||
        expr.head == "invoke" ||
        expr.head == "new" ||
        expr.head == "foreigncall" ||
        expr.head == "gc_preserve_begin" ||
        expr.head == "gc_preserve_end" ||
        expr.head == "leave" ||
        expr.head == "foreignglobal" ||
        expr.head == "splatnew" ||
        expr.head == "pop_exception" ||
        expr.head == "isdefined" ||
        expr.head == "invoke_modify" ||
        expr.head == "throw_undef_if_not" ||
        expr.head == "cfunction" ||
        expr.head == "copyast" ||
        expr.head == "=" ||
        expr.head == "&" ||
        expr.head == "new_opaque_closure"
      if !relevant {
        return
      }
      if expr.head == "=" && expr.args.length() >= 2 {
        match expr.args[0] {
          IRValue::Slot(slot) => {
            if valid_slot(defuse, slot.id) {
              defuse[slot.id - 1].defs.push(inst)
            }
            // 与官方 scan_entry! 相同：赋值语句把整体 stmt 替换为 RHS，
            // LHS 与多余的元数据参数都不作为 use 扫描。
            scan_value(ci, defuse, expr.args[1], inst)
            return
          }
          _ => ()
        }
      }
      for arg in expr.args {
        scan_value(ci, defuse, arg, inst)
      }
    }
    // QuoteNode 中的 AST 是数据，不是正在求值的 IR；userefs 不会
    // 进入 QuoteNode，因此其中的 Slot 也不能产生 use。
    IRValue::Quote(_) => ()
    IRValue::NestedCodeInfo(nested) =>
      // 嵌套 CodeInfo 有独立 slot 编号，不能记入外层 def-use。
      ignore(nested)
    _ => ()
  }
}

///|
fn add_use(defuse : Array[SlotDefUse], id : Int32, inst : Int32) -> Unit {
  if valid_slot(defuse, id) {
    defuse[id - 1].uses.push(inst)
  }
}

///|
fn valid_slot(defuse : Array[SlotDefUse], id : Int32) -> Bool {
  id >= 1 && id <= defuse.length()
}

///|
/// 活跃性分析的基础结果。live_in/live_out 使用 1-based 块号；
/// 此处先实现标准 backward dataflow，供 slot2ssa 与校验器使用。
pub(all) struct SlotLiveness {
  live_in : Array[Set[Int32]]
  live_out : Array[Set[Int32]]
}

///|
pub fn SlotLiveness::live_in(self : SlotLiveness) -> Array[Set[Int32]] {
  self.live_in
}

///|
pub fn SlotLiveness::live_out(self : SlotLiveness) -> Array[Set[Int32]] {
  self.live_out
}

///|
pub fn compute_slot_liveness(ci : CodeInfo, cfg : CFG) -> SlotLiveness {
  let nblocks = cfg.blocks.length()
  let live_in = Array::new(capacity=nblocks)
  let live_out = Array::new(capacity=nblocks)
  for _ in 0..<nblocks {
    live_in.push(Set::new())
    live_out.push(Set::new())
  }
  let uses = Array::new(capacity=nblocks)
  let defs = Array::new(capacity=nblocks)
  for _ in 0..<nblocks {
    uses.push(Set::new())
    defs.push(Set::new())
  }
  let du = scan_slot_def_use(ci)
  let uses_at : Array[Array[Int32]] = []
  let defs_at : Array[Array[Int32]] = []
  for _ in 0..<=ci.code.length() {
    uses_at.push([])
    defs_at.push([])
  }
  for slot in du {
    for use_inst in slot.uses {
      if use_inst >= 1 && use_inst <= ci.code.length() {
        uses_at[use_inst].push(slot.slot)
      }
    }
    for def_inst in slot.defs {
      if def_inst >= 1 && def_inst <= ci.code.length() {
        defs_at[def_inst].push(slot.slot)
      }
    }
  }
  for b, block in cfg.blocks {
    // 只有在本块内“先定义、后使用”的 use 才被定义杀死；
    // 不能因为块后面有定义就忽略前面的向上暴露使用。
    let defined_before : Set[Int32] = Set::new()
    for inst in block.range.first..<=block.range.last {
      if inst < 1 || inst > ci.code.length() {
        continue
      }
      for slot in uses_at[inst] {
        if !defined_before.contains(slot) {
          uses[b].add(slot)
        }
      }
      for slot in defs_at[inst] {
        defined_before.add(slot)
        defs[b].add(slot)
      }
    }
  }
  let mut changed = true
  while changed {
    changed = false
    for reverse_b in 0..<nblocks {
      let b = nblocks - 1 - reverse_b
      let out = Set::new()
      for succ in cfg.blocks[b].succs {
        if succ >= 1 && succ <= nblocks {
          for slot in live_in[succ - 1] {
            out.add(slot)
          }
        }
      }
      let incoming = uses[b].copy()
      for slot in out {
        if !defs[b].contains(slot) {
          incoming.add(slot)
        }
      }
      if !sets_equal(out, live_out[b]) || !sets_equal(incoming, live_in[b]) {
        live_out[b] = out
        live_in[b] = incoming
        changed = true
      }
    }
  }
  { live_in, live_out, }
}

///|
fn sets_equal(a : Set[Int32], b : Set[Int32]) -> Bool {
  if a.length() != b.length() {
    return false
  }
  for x in a {
    if !b.contains(x) {
      return false
    }
  }
  true
}
