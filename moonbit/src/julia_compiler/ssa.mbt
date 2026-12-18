///|
/// SSA use-def 信息。Julia CodeInfo 的第 n 条语句定义 SSA(n)，
/// 因此 definition 就是 id；uses[id] 保存读取该 SSA 值的指令编号。
pub(all) struct SSAUseDef {
  uses : Array[Array[Int32]]
}

///|
pub fn SSAUseDef::uses_at(self : SSAUseDef, id : Int32) -> Array[Int32] {
  if id < 1 || id >= self.uses.length() {
    []
  } else {
    self.uses[id].copy()
  }
}

///|
pub fn SSAUseDef::definition(_self : SSAUseDef, id : Int32) -> Int32 {
  id
}

///|
pub fn scan_ssa_def_use(ci : CodeInfo) -> SSAUseDef {
  let uses : Array[Array[Int32]] = []
  for _ in 0..<=ci.code.length() {
    uses.push([])
  }
  for index, statement in ci.code {
    let inst = index + 1
    collect_statement_ssa_uses(statement, inst, uses)
  }
  { uses, }
}

///|
fn collect_statement_ssa_uses(
  statement : IRStatement,
  inst : Int32,
  uses : Array[Array[Int32]],
) -> Unit {
  match statement {
    IRStatement::Other(value) => collect_value_ssa_uses(value, inst, uses)
    IRStatement::Expr(expr) => collect_expr_ssa_uses(expr, inst, uses)
    IRStatement::Return(value) =>
      match value {
        Some(value) => collect_value_ssa_uses(value, inst, uses)
        None => ()
      }
    IRStatement::GotoIfNot(cond=value, ..) =>
      collect_value_ssa_uses(value, inst, uses)
    IRStatement::Enter(scope=Some(value), ..) =>
      collect_value_ssa_uses(value, inst, uses)
    IRStatement::Phi(values~, ..) =>
      for value in values {
        collect_value_ssa_uses(value, inst, uses)
      }
    IRStatement::Pi(value~, ..) => collect_value_ssa_uses(value, inst, uses)
    IRStatement::PhiC(values~) =>
      for value in values {
        collect_value_ssa_uses(value, inst, uses)
      }
    IRStatement::Upsilon(value) =>
      match value {
        Some(value) => collect_value_ssa_uses(value, inst, uses)
        None => ()
      }
    IRStatement::Enter(scope=None, ..)
    | IRStatement::Goto(..)
    | IRStatement::Newvar(_)
    | IRStatement::Nothing => ()
  }
}

///|
fn collect_expr_ssa_uses(
  expr : IRExpr,
  inst : Int32,
  uses : Array[Array[Int32]],
) -> Unit {
  if expr.head == "syntaxinert" || expr.head == "inert" {
    return
  }
  if expr.head == "=" && expr.args.length() >= 2 {
    // Slot 赋值的 LHS 不是值；与 slot def-use 相同只扫描 RHS。
    collect_value_ssa_uses(expr.args[1], inst, uses)
    return
  }
  for arg in expr.args {
    collect_value_ssa_uses(arg, inst, uses)
  }
}

///|
fn collect_value_ssa_uses(
  value : IRValue,
  inst : Int32,
  uses : Array[Array[Int32]],
) -> Unit {
  match value {
    IRValue::SSA(ssa) =>
      if ssa.id >= 1 && ssa.id < uses.length() {
        uses[ssa.id].push(inst)
      }
    IRValue::Expr(expr) => collect_expr_ssa_uses(expr, inst, uses)
    // Quote 与嵌套 CodeInfo 是数据/独立作用域，不属于当前函数 SSA。
    IRValue::Quote(_) | IRValue::NestedCodeInfo(_) => ()
    _ => ()
  }
}
