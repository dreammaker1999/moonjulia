///|
/// binding_analysis.jl `DefUseState`。集合以 id->true 的 Map 表示，
/// 以便精确复制 Julia 的 Set 并保留相同的 kill/restore 语义。
struct DefUseState {
  unused : Map[Int32, Bool]
  live : Map[Int32, Bool]
  seen : Map[Int32, Bool]
  mut decl : Map[Int32, Bool]
  mut decl_outside_loop : Map[Int32, Bool]
  args : Map[Int32, Bool]
}

///|
fn copy_id_set(source : Map[Int32, Bool]) -> Map[Int32, Bool] {
  let result : Map[Int32, Bool] = Map([])
  for id in source.keys() {
    result.set(id, true)
  }
  result
}

///|
fn union_id_set(dest : Map[Int32, Bool], source : Map[Int32, Bool]) -> Unit {
  for id in source.keys() {
    dest.set(id, true)
  }
}

///|
fn make_defuse_state(
  ctx : LoweringContext,
  candidates : Map[Int32, Bool],
) -> DefUseState {
  let args : Map[Int32, Bool] = Map([])
  let decl : Map[Int32, Bool] = Map([])
  for id in candidates.keys() {
    match ctx.bindings.get(id) {
      Some(binding) if binding.kind == "argument" => {
        args.set(id, true)
        decl.set(id, true)
      }
      _ => ()
    }
  }
  {
    unused: copy_id_set(candidates),
    live: Map([]),
    seen: Map([]),
    decl,
    decl_outside_loop: Map([]),
    args,
  }
}

///|
fn du_kill(state : DefUseState) -> Unit {
  union_id_set(state.unused, state.live)
  state.live.clear()
}

///|
fn du_restore(state : DefUseState, prev : Map[Int32, Bool]) -> Unit {
  for id in state.decl_outside_loop.keys() {
    if prev.contains(id) && !state.unused.contains(id) {
      ignore(prev.remove(id))
    }
  }
  for id in state.live.keys() {
    if !prev.contains(id) {
      state.unused.set(id, true)
    }
  }
  state.live.clear()
  union_id_set(state.live, prev)
}

///|
fn du_enter_loop(state : DefUseState) -> Map[Int32, Bool] {
  let previous = state.decl_outside_loop
  state.decl_outside_loop = state.decl
  state.decl = copy_id_set(state.decl)
  previous
}

///|
fn du_leave_loop(state : DefUseState, previous : Map[Int32, Bool]) -> Unit {
  state.decl = state.decl_outside_loop
  state.decl_outside_loop = previous
}

///|
fn du_mark_used(state : DefUseState, id : Int32) -> Unit {
  if state.unused.contains(id) && !state.args.contains(id) {
    ignore(state.unused.remove(id))
  }
}

///|
fn du_mark_captured(state : DefUseState, id : Int32) -> Unit {
  if state.unused.contains(id) {
    ignore(state.unused.remove(id))
  }
}

///|
/// Julia 的作用域解析在 DefUse 前已拆解 tuple LHS；MoonBit 仍在源码 AST
/// 上分析，因此递归访问 `(= (tuple ...) rhs)` 的每个赋值目标。
fn du_assign_target(
  ctx : LoweringContext,
  state : DefUseState,
  target : @expr.Value,
) -> Unit {
  match target {
    @expr.Value::Expr(head="tuple" | "parameters", args~) =>
      for item in args {
        du_assign_target(ctx, state, item)
      }
    @expr.Value::Expr(head="..." | "::", args=[inner, ..]) =>
      du_assign_target(ctx, state, inner)
    _ =>
      match du_binding_id(ctx, target) {
        Some(id) => du_assign(state, id)
        None => ()
      }
  }
}

///|
fn du_assign(state : DefUseState, id : Int32) -> Unit {
  if state.unused.contains(id) {
    state.live.set(id, true)
    state.seen.set(id, true)
    ignore(state.unused.remove(id))
  }
}

///|
fn du_declare(state : DefUseState, id : Int32) -> Unit {
  if state.unused.contains(id) {
    state.decl.set(id, true)
  }
}

///|
/// 当前源码 AST 的名字通过 ctx.lookup_slot 解析到 BindingId。
fn du_binding_id(ctx : LoweringContext, value : @expr.Value) -> Int32? {
  match canonical_binding_name(value) {
    Some(name) => ctx.binding_id_for_name(name)
    None => None
  }
}

///|
fn du_visit_test(
  ctx : LoweringContext,
  state : DefUseState,
  value : @expr.Value,
) -> Bool {
  match value {
    @expr.Value::Expr(head="&&", args~) => {
      let has_label = Ref::new(false)
      for term in args {
        if du_visit(ctx, state, term) {
          has_label.val = true
        }
      }
      has_label.val
    }
    @expr.Value::Expr(head="block", args~) if !args.is_empty() => {
      let has_label = Ref::new(false)
      for i in 0..<(args.length() - 1) {
        if du_visit(ctx, state, args[i]) {
          has_label.val = true
        }
      }
      if du_visit_test(ctx, state, args[args.length() - 1]) {
        has_label.val = true
      }
      has_label.val
    }
    _ => du_visit(ctx, state, value)
  }
}

///|
/// binding_analysis.jl `du_visit!` 的源码 AST 对应实现。
/// 返回值表示是否遇到 symbolic label。
fn du_visit(
  ctx : LoweringContext,
  state : DefUseState,
  value : @expr.Value,
) -> Bool {
  match value {
    @expr.Value::Sym(name) if name != "_" => {
      match du_binding_id(ctx, value) {
        Some(id) => du_mark_used(state, id)
        None => ()
      }
      false
    }
    @expr.Value::Expr(head="=", args=[lhs, rhs]) => {
      let has_label = du_visit(ctx, state, rhs)
      du_assign_target(ctx, state, lhs)
      has_label
    }
    @expr.Value::Expr(head=h, args=[lhs, rhs]) if is_updating_assignment(h) &&
      !h.has_prefix(".") => {
      let lhs_id = du_binding_id(ctx, lhs)
      let has_label = du_visit(ctx, state, rhs)
      match lhs_id {
        Some(id) => {
          du_mark_used(state, id)
          du_assign(state, id)
        }
        None => ()
      }
      has_label
    }
    @expr.Value::Expr(head="function" | "->", args=[_, body]) => {
      let captured : Array[Int32] = []
      collect_defuse_capture_ids(ctx, body, captured)
      for id in captured {
        du_mark_captured(state, id)
        match ctx.bindings.get(id) {
          Some(binding) => binding.is_captured = true
          None => ()
        }
      }
      false
    }
    @expr.Value::Expr(head="local", args~) => {
      for child in args {
        match du_binding_id(ctx, child) {
          Some(id) => du_declare(state, id)
          None => ()
        }
      }
      false
    }
    @expr.Value::Expr(head="return", args~) => {
      let has_label = if args.is_empty() {
        false
      } else {
        du_visit(ctx, state, args[0])
      }
      du_kill(state)
      has_label
    }
    @expr.Value::Expr(head="&&" | "||", args~) => {
      let previous : Array[Map[Int32, Bool]] = []
      let has_label = Ref::new(false)
      for i in 0..<args.length() {
        if i > 0 {
          previous.push(copy_id_set(state.live))
          du_kill(state)
        }
        if du_visit(ctx, state, args[i]) {
          has_label.val = true
        }
      }
      while !previous.is_empty() {
        du_kill(state)
        match previous.pop() {
          Some(prev) if !has_label.val => du_restore(state, prev)
          _ => ()
        }
      }
      has_label.val
    }
    @expr.Value::Expr(
      head="if"
      | "elseif"
      | "try"
      | "trycatchelse"
      | "tryfinally",
      args~,
    ) => {
      let prev = copy_id_set(state.live)
      let has_label = Ref::new(false)
      for i in 0..<args.length() {
        let child_label = if i == 0 &&
          value is @expr.Value::Expr(head="if" | "elseif", ..) {
          du_visit_test(ctx, state, args[i])
        } else {
          du_visit(ctx, state, args[i])
        }
        if child_label {
          has_label.val = true
        }
        du_kill(state)
      }
      if has_label.val {
        true
      } else {
        du_restore(state, prev)
        false
      }
    }
    @expr.Value::Expr(head="while" | "_while" | "_do_while", args~) => {
      let prev = copy_id_set(state.live)
      let old_decl = du_enter_loop(state)
      let has_label = Ref::new(false)
      for i in 0..<args.length() {
        let child_label = if i == 0 &&
          value is @expr.Value::Expr(head="while" | "_while", ..) {
          du_visit_test(ctx, state, args[i])
        } else {
          du_visit(ctx, state, args[i])
        }
        if child_label {
          has_label.val = true
        }
      }
      du_leave_loop(state, old_decl)
      if has_label.val {
        du_kill(state)
        true
      } else {
        du_restore(state, prev)
        false
      }
    }
    @expr.Value::Expr(head="label" | "symboliclabel", ..) => {
      du_kill(state)
      value is @expr.Value::Expr(head="symboliclabel", ..)
    }
    @expr.Value::Expr(head="break" | "continue" | "symbolicgoto", ..) => {
      du_kill(state)
      false
    }
    @expr.Value::Expr(head="quote", ..) | @expr.Value::Quote(_) => false
    @expr.Value::Expr(
      head="meta"
      | "inbounds"
      | "boundscheck"
      | "noinline"
      | "loopinfo"
      | "global"
      | "globalref"
      | "constdecl"
      | "atomic"
      | "module"
      | "error"
      | "export"
      | "public"
      | "inline",
      ..
    ) => false
    @expr.Value::Expr(args~) => {
      let has_label = Ref::new(false)
      for child in args {
        if du_visit(ctx, state, child) {
          has_label.val = true
        }
      }
      has_label.val
    }
    _ => false
  }
}

///|
/// 收集嵌套函数引用到的外层 BindingId。只用于 du_mark_captured；
/// 完整的 lambda locals_capt 仍由作用域分析维护。
fn collect_defuse_capture_ids(
  ctx : LoweringContext,
  body : @expr.Value,
  ids : Array[Int32],
) -> Unit {
  let names : Array[String] = []
  collect_value_names(body, names)
  let assigned : Array[String] = []
  collect_closure_assigned_names(body, assigned)
  for name in names {
    if ctx.locally_assigned_names.contains(name) || assigned.contains(name) {
      match ctx.lookup_slot(name) {
        Some(slot_id) => {
          let id = ctx.binding_id_for_slot(slot_id)
          if !ids.contains(id) {
            ids.push(id)
          }
        }
        None => ()
      }
    }
  }
}

///|
/// binding_analysis.jl `_analyze_lambda_vars!`。
fn analyze_lambda_vars(ctx : LoweringContext, body : @expr.Value) -> Unit {
  let candidates : Map[Int32, Bool] = Map([])
  for name in ctx.locally_assigned_names {
    let binding_id = match ctx.binding_id_for_name(name) {
      Some(id) => id
      None =>
        if ctx.implicit_assignment_names.contains(name) &&
          !ctx.outer_has_slot(name) {
          ctx.predeclare_binding(name)
        } else {
          continue
        }
    }
    match ctx.bindings.get(binding_id) {
      Some(binding) if binding.is_assigned_once &&
        (binding.kind == "local" || binding.kind == "argument") => {
        candidates.set(binding_id, true)
        ctx.lambda_bindings.locals_capt.set(binding_id, false)
      }
      _ => ()
    }
  }
  for id in ctx.slot_argument_order {
    let binding_id = ctx.binding_id_for_slot(id)
    match ctx.bindings.get(binding_id) {
      Some(binding) if binding.is_assigned_once && binding.kind == "argument" =>
        candidates.set(binding_id, true)
      _ => ()
    }
  }
  if candidates.is_empty() {
    return
  }
  let state = make_defuse_state(ctx, candidates)
  ignore(du_visit(ctx, state, body))
  for id in state.live.keys() {
    if state.seen.contains(id) {
      mark_defuse_always_defined(ctx, id)
    }
  }
  for id in state.unused.keys() {
    if state.seen.contains(id) {
      mark_defuse_always_defined(ctx, id)
    }
  }
  for id in candidates.keys() {
    match ctx.bindings.get(id) {
      Some(binding) if binding.kind == "local" &&
        binding.is_always_defined &&
        binding.is_assigned_once => binding.unboxed = true
      _ => ()
    }
  }
}

///|
fn mark_defuse_always_defined(ctx : LoweringContext, id : Int32) -> Unit {
  // 此阶段只更新 BindingInfo。现有闭包转换仍使用原 slot 定义状态，
  // 待 locals_capt/closure_bindings 完整迁移后再切换 Box 决策。
  match ctx.bindings.get(id) {
    Some(binding) => {
      binding.unboxed = true
      binding.is_always_defined = true
    }
    None => ()
  }
}

///|
/// binding_analysis.jl `analyze_def_and_use!` 的入口。
fn analyze_def_and_use(ctx : LoweringContext, body : @expr.Value) -> Unit {
  analyze_lambda_vars(ctx, body)
}
