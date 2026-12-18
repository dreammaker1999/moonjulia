///|
#derive(Debug)
pub(all) struct IRValidationIssue {
  inst : Int32
  code : String
  message : String
}

///|
pub fn IRValidationIssue::inst(self : IRValidationIssue) -> Int32 {
  self.inst
}

///|
pub fn IRValidationIssue::code(self : IRValidationIssue) -> String {
  self.code
}

///|
pub fn IRValidationIssue::message(self : IRValidationIssue) -> String {
  self.message
}

///|
/// 未推断 CodeInfo 的结构验证。返回全部问题而不是在第一个错误处中止，
/// 方便差分测试一次定位多个编号问题。
pub fn validate_code_info(ci : CodeInfo) -> Array[IRValidationIssue] {
  let issues : Array[IRValidationIssue] = []
  if ci.slotnames.length() != ci.slotflags.length() {
    issues.push({
      inst: 0,
      code: "slot-metadata-length",
      message: "slotnames and slotflags must have the same length",
    })
  }
  if ci.ssaflags.length() != ci.code.length() {
    issues.push({
      inst: 0,
      code: "ssaflags-length",
      message: "ssaflags must have one entry per statement",
    })
  }
  if ci.ssavaluetypes != ci.code.length() {
    issues.push({
      inst: 0,
      code: "ssavaluetypes",
      message: "uninferred CodeInfo requires ssavaluetypes == length(code)",
    })
  }
  if ci.nargs < 0 || ci.nargs > ci.slotnames.length() {
    issues.push({
      inst: 0,
      code: "nargs",
      message: "nargs must be in 1:length(slotnames)",
    })
  }
  for i, statement in ci.code {
    let inst = i + 1
    match statement {
      IRStatement::Goto(label~) => validate_label(ci, issues, inst, label)
      IRStatement::GotoIfNot(cond~, dest~) => {
        validate_label(ci, issues, inst, dest)
        validate_value(ci, issues, inst, cond)
      }
      IRStatement::Enter(catch_dest~, scope~) => {
        if catch_dest != 0 {
          validate_label(ci, issues, inst, catch_dest)
        }
        match scope {
          Some(value) => validate_value(ci, issues, inst, value)
          None => ()
        }
      }
      IRStatement::Return(value) =>
        match value {
          Some(value) => validate_value(ci, issues, inst, value)
          None => ()
        }
      IRStatement::Newvar(slot) => validate_slot(ci, issues, inst, slot)
      IRStatement::Other(value) => validate_value(ci, issues, inst, value)
      IRStatement::Expr(expr) =>
        validate_value(ci, issues, inst, IRValue::Expr(expr))
      IRStatement::Phi(values~, ..) =>
        for value in values {
          validate_value(ci, issues, inst, value)
        }
      IRStatement::Pi(value~, ..) => validate_value(ci, issues, inst, value)
      IRStatement::PhiC(values~) =>
        for value in values {
          validate_value(ci, issues, inst, value)
        }
      IRStatement::Upsilon(value) =>
        match value {
          Some(value) => validate_value(ci, issues, inst, value)
          None => ()
        }
      IRStatement::Nothing => ()
    }
  }
  let cfg = compute_cfg(ci)
  // 支配树与 SSA use-def 可用于优化，但当前 CFG 对 enter/catch 与
  // symbolic-label lowering 的边建模尚未完全对齐，因此这里暂不把
  // “定义块支配使用块”作为默认拒绝条件。
  if !ci.code.is_empty() {
    if cfg.blocks.is_empty() {
      issues.push({
        inst: 0,
        code: "cfg-empty",
        message: "nonempty code must produce at least one basic block",
      })
    }
    if cfg.inst_blocks.length() != ci.code.length() {
      issues.push({
        inst: 0,
        code: "cfg-index-length",
        message: "CFG instruction mapping must cover every statement",
      })
    }
  }
  issues
}

///|
/// 额外的 SSA 支配检查。待 CFG 对 enter/catch 与 symbolic-label 的
/// 控制流边完全对齐后，可并入默认 validate_code_info。
pub fn validate_ssa_dominance(
  ci : CodeInfo,
  cfg : CFG,
  dom : DominatorTree,
) -> Array[IRValidationIssue] {
  let issues : Array[IRValidationIssue] = []
  let ssa_uses = scan_ssa_def_use(ci)
  for def_id in 1..<=ci.code.length() {
    let def_block = cfg.inst_blocks[def_id - 1]
    for use_inst in ssa_uses.uses_at(def_id) {
      let use_block = cfg.inst_blocks[use_inst - 1]
      let invalid_use = def_block > 0 &&
        use_block > 0 &&
        dom.is_reachable(use_block) &&
        !dom.dominates(def_block, use_block)
      if invalid_use {
        issues.push({
          inst: use_inst,
          code: "ssa-definition-does-not-dominate-use",
          message: "SSA\{def_id} B\{def_block} !dom B\{use_block}; idom=\{dom.idom(use_block)} preds=\{Repr(cfg.blocks[use_block - 1].preds)} pdoms=\{Repr(cfg.blocks[use_block - 1].preds.map(fn(p) { if p > 0 { Repr(set_sorted(dom.dominators[p])).to_string() } else { "0" } }))} doms=\{Repr(set_sorted(dom.dominators[use_block]))}",
        })
      }
    }
  }
  issues
}

///|
fn validate_label(
  ci : CodeInfo,
  issues : Array[IRValidationIssue],
  inst : Int32,
  label : Int32,
) -> Unit {
  if label < 1 || label > ci.code.length() {
    issues.push({
      inst,
      code: "invalid-label",
      message: "branch target is outside 1:length(code)",
    })
  }
}

///|
fn validate_slot(
  ci : CodeInfo,
  issues : Array[IRValidationIssue],
  inst : Int32,
  slot : SlotNumber,
) -> Unit {
  if slot.id < 1 || slot.id > ci.slotnames.length() {
    issues.push({
      inst,
      code: "invalid-slot",
      message: "slot id is outside 1:length(slotnames)",
    })
  }
}

///|
fn validate_value(
  ci : CodeInfo,
  issues : Array[IRValidationIssue],
  inst : Int32,
  value : IRValue,
) -> Unit {
  match value {
    IRValue::SSA(value) =>
      if value.id < 1 || value.id > ci.code.length() {
        issues.push({
          inst,
          code: "invalid-ssa",
          message: "SSAValue is outside 1:length(code)",
        })
      } else if value.id >= inst {
        issues.push({
          inst,
          code: "invalid-ssa-definition",
          message: "SSAValue must refer to an earlier statement",
        })
      }
    IRValue::Slot(slot) => validate_slot(ci, issues, inst, slot)
    IRValue::Expr(expr) => {
      if expr.head == "syntaxinert" || expr.head == "inert" {
        // 其中的 =、Symbol 和 SSA 文本是待插值/复制的 AST 数据，
        // 不是当前函数正在求值的 IR。
        return
      }
      if expr.head == "=" && !expr.args.is_empty() {
        match expr.args[0] {
          IRValue::Slot(_) | IRValue::Global(_) => ()
          _ =>
            issues.push({
              inst,
              code: "invalid-assignment-lhs",
              message: "assignment lhs must be a SlotNumber or GlobalRef",
            })
        }
      }
      for arg in expr.args {
        validate_value(ci, issues, inst, arg)
      }
    }
    IRValue::Quote(_) => ()
    IRValue::NestedCodeInfo(nested) => {
      let nested_issues = validate_code_info(nested)
      for issue in nested_issues {
        issues.push({
          inst,
          code: "nested-codeinfo",
          message: "nested: inst \{issue.inst}: \{issue.message}",
        })
      }
    }
    _ => ()
  }
}
