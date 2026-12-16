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
fn du_mark_used(ctx : LoweringContext, state : DefUseState, id : Int32) -> Unit {
  match ctx.bindings.get(id) {
    Some(binding) => binding.is_read = true
    None => ()
  }
  if state.unused.contains(id) && !state.args.contains(id) {
    ignore(state.unused.remove(id))
  }
}

///|
fn du_mark_captured(
  ctx : LoweringContext,
  state : DefUseState,
  id : Int32,
) -> Unit {
  // 对应 binding_analysis.jl du_mark_captured!：只影响 unboxed/always-defined
  // 候选状态。`is_read` 属于 analyze_variables!，由实际 BindingId 遍历设置。
  ignore(ctx)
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
    @expr.Value::Expr(head="...", args=[inner]) =>
      du_assign_target(ctx, state, inner)
    @expr.Value::Expr(head="::", args=[inner, ty]) => {
      // 对应 Julia 对 `(:: x T)` 的通用遍历：`x` 与 `T` 都是读取；
      // 实际 assign 由解析后的 decl/assignment 节点另行处理。
      match du_binding_id(ctx, inner) {
        Some(id) => {
          du_mark_used(ctx, state, id)
          du_assign(state, id)
        }
        None => ignore(du_visit(ctx, state, inner))
      }
      ignore(du_visit(ctx, state, ty))
    }
    @expr.Value::Expr(head="curly", args=[base, .. params]) => {
      du_assign_target(ctx, state, base)
      for param in params {
        ignore(du_visit(ctx, state, param))
      }
    }
    @expr.Value::Expr(head="ref", args~) =>
      // a[i] = v 中 a 与 i 都在写操作前求值；ref 的所有子节点都是读取。
      for child in args {
        ignore(du_visit(ctx, state, child))
      }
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
    Some(name) => {
      let outer_id = match ctx.outer_ctx {
        Some(outer) if ctx.closure_capture_fields.contains(name) ||
          ctx.captured_indices.contains(name) =>
          match outer.lookup_slot(name) {
            Some(slot_id) => {
              let source_slot = if outer.slot_is_remapped_argument
                .get(slot_id)
                .unwrap_or(false) {
                outer.slot_remap_origin.get(slot_id).unwrap_or(slot_id)
              } else {
                slot_id
              }
              Some(outer.binding_id_for_slot(source_slot))
            }
            None => outer.binding_id_for_name(name)
          }
        _ => None
      }
      match outer_id {
        Some(id) => Some(id)
        None =>
          match ctx.binding_id_for_name(name) {
            Some(id) => Some(id)
            None =>
              if ctx.in_function_method {
                let mut ancestor = ctx.outer_ctx
                let mut found : Int32? = None
                let visited : Array[Int32] = []
                while ancestor is Some(outer) &&
                      found is None &&
                      !visited.contains(outer.context_id) {
                  visited.push(outer.context_id)
                  found = outer.binding_id_for_name(name)
                  if found is None {
                    ancestor = outer.outer_ctx
                  }
                }
                found
              } else {
                None
              }
          }
      }
    }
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
      // 捕获名可能只存在于外层 lambda 的 slot 表；BindingInfo 由所有
      // 嵌套作用域共享，读取必须记在原始 BindingId 上。
      let traced_id = du_binding_id(ctx, value)
      match traced_id {
        Some(id) => du_mark_used(ctx, state, id)
        None => ()
      }
      false
    }
    @expr.Value::Expr(head="call", args=call_args) => {
      // scope_analysis.jl analyze_variables! 除了遍历 callee 产生 read，
      // 还会对 call 头部的 BindingId 标记 is_called。
      match call_args.get(0) {
        Some(callee) =>
          match du_binding_id(ctx, callee) {
            Some(id) =>
              match ctx.bindings.get(id) {
                Some(binding) => binding.is_called = true
                None => ()
              }
            None => ()
          }
        None => ()
      }
      let has_label = Ref::new(false)
      for child in call_args {
        if du_visit(ctx, state, child) {
          has_label.val = true
        }
      }
      has_label.val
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
          du_mark_used(ctx, state, id)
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
        du_mark_captured(ctx, state, id)
        match ctx.bindings.get(id) {
          Some(binding) => binding.is_captured = true
          None => ()
        }
      }
      false
    }
    @expr.Value::Expr(head="generator", args=[_, .. specs]) => {
      // 映射体与后续 iteration 的 body 属于生成器闭包；外层驱动
      // lambda 只求值第一层 iterable。不能把内层同名变量的读取
      // 沿 outer_ctx 记到外层迭代槽。
      let has_label = Ref::new(false)
      match specs.get(0) {
        Some(spec) => {
          let actual = generator_iteration_specs(spec)
          if !actual.is_empty() {
            match actual[0] {
              @expr.Value::Expr(head="=" | "in", args=[_, iterable]) =>
                if du_visit(ctx, state, iterable) {
                  has_label.val = true
                }
              _ => ()
            }
          }
        }
        None => ()
      }
      has_label.val
    }
    @expr.Value::Expr(head="generated_interpolate", args~) => {
      // 模板中的赋值/局部使用仍参与 unboxed/always-defined 分析，但
      // 参数名只是被拼接的 Syntax 模板，不是生成器运行时读取或调用。
      let saved : Array[(Int32, Bool, Bool)] = []
      for slot_id in ctx.slot_argument_order {
        let binding_id = ctx.binding_id_for_slot(slot_id)
        match ctx.bindings.get(binding_id) {
          Some(binding) =>
            saved.push((binding_id, binding.is_read, binding.is_called))
          None => ()
        }
      }
      let has_label = Ref::new(false)
      for child in args {
        if du_visit(ctx, state, child) {
          has_label.val = true
        }
      }
      for (binding_id, was_read, was_called) in saved {
        match ctx.bindings.get(binding_id) {
          Some(binding) => {
            binding.is_read = was_read
            binding.is_called = was_called
          }
          None => ()
        }
      }
      has_label.val
    }
    @expr.Value::Expr(head="generated_return", args=[value]) =>
      du_visit(ctx, state, value)
    @expr.Value::Expr(head="local", args~) => {
      let has_label = Ref::new(false)
      for child in args {
        match child {
          @expr.Value::Sym(_) =>
            match du_binding_id(ctx, child) {
              Some(id) => du_declare(state, id)
              None => ()
            }
          _ => if du_visit(ctx, state, child) { has_label.val = true }
        }
      }
      has_label.val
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
    @expr.Value::Expr(head="meta" | "function_decl" | "function_type", ..) =>
      false
    @expr.Value::Expr(
      head="macrocall",
      args=[@expr.Value::Sym("@islocal"), _, _],
    ) => false
    @expr.Value::Expr(head="macrocall", args=[@expr.Value::Sym("@islocal"), _]) =>
      false
    @expr.Value::Expr(head="islocal", ..) => false
    @expr.Value::Expr(head="quote" | "inert" | "syntaxinert" | "copyast", ..) =>
      false
    @expr.Value::Quote(_) => false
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
  // is_read 的收集不依赖 newvar 候选集合；即使没有 assigned-once
  // 局部，也要完整遍历函数体。状态只用于后续 always-defined 判定。
  let read_state = make_defuse_state(ctx, Map([]))
  ignore(du_visit(ctx, read_state, body))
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
