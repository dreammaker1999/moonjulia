///|
/// 将 canonical Expr 降低为 toplevel thunk 的线性 IR。
/// 编译模型对应 JuliaLowering `linear_ir.jl`：表达式在需要值时返回节点，
/// 只有临时 SSA 值和副作用语句会真正写入指令流。
pub fn lower_expr(value : @expr.Value) -> LinearIR {
  lower_expr_with_source(value, "")
}

///|
pub fn lower_expr_with_source(value : @expr.Value, source : String) -> LinearIR {
  lower_expr_with_source_info(value, source)
}

///|
/// 同 `lower_expr_with_source`，但可指定语句在原始文件中的起始行与路径。
/// 整文件逐语句 lowering 时，LineNumberNode 已由 parser 按 `first_line`
/// 平移；这里主要供 toplevel 的 struct 默认构造器和 docstring 元数据使用。
pub fn lower_expr_with_source_info(
  value : @expr.Value,
  source : String,
  first_line~ : Int32 = 1,
  filename~ : String = "",
  flisp_compat~ : Bool = false,
) -> LinearIR {
  let ctx = LoweringContext::new()
  ctx.source_text = source
  ctx.source_first_line = first_line
  ctx.source_filename = filename
  ctx.flisp_compat = flisp_compat
  let ir = LinearIR::new()
  ir.module_name = ctx.module_name
  ir.source_location = first_line
  lower_in_context(value, ctx, ir, true)
  // Julia compile_body：先过滤 newvar，再做 label/SSA/slot 重编号。
  filter_unnecessary_newvars(ir, ctx)
  ir.slot_header = ctx.slot_header(ir=Some(ir))
  finalize_labels(ir, ctx=Some(ctx))
  ir.errors = ctx.errors
  ir
}

///|
fn lower_in_context(
  value : @expr.Value,
  ctx : LoweringContext,
  ir : LinearIR,
  toplevel : Bool,
) -> Unit {
  predeclare_locals(value, ctx)
  // 根作用域不做 newvar 的 DefUse 决策，但同一遍历可记录源码读取，
  // 供 CodeInfo 的 Slot.is_read 使用；状态本身随后丢弃。
  let read_state = make_defuse_state(ctx, Map([]))
  ignore(du_visit(ctx, read_state, value))
  emit_newvars(value, ctx, ir)
  match value {
    @expr.Value::Expr(head="toplevel", args~) => {
      let statements : Array[@expr.Value] = []
      for arg in args {
        match arg {
          @expr.Value::Line(..) => ()
          _ => statements.push(arg)
        }
      }
      let nested_toplevel = statements.length() == 1 &&
        statements[0] is @expr.Value::Expr(head="toplevel", ..)
      let hook_statements : Array[@expr.Value] = []
      if nested_toplevel {
        match statements[0] {
          @expr.Value::Expr(head="toplevel", args=nested_args) =>
            for child in nested_args {
              match child {
                @expr.Value::Line(..) => ()
                _ => hook_statements.push(child)
              }
            }
          _ => ()
        }
      }
      if statements.length() > 1 || nested_toplevel {
        let result = emit_tmp(
          ctx,
          ir,
          toplevel_eval_hook(
            if nested_toplevel {
              hook_statements
            } else {
              statements
            },
            ctx,
          ),
        )
        ir.statements.push(SyntaxTree::leaf("latestworld"))
        emit_return_value(ctx, ir, result)
        return
      }
      for i in 0..<statements.length() {
        let last = i == statements.length() - 1
        ignore(compile_value(statements[i], ctx, ir, last, last))
      }
      if statements.is_empty() {
        ir.statements.push(
          SyntaxTree::node("return", [SyntaxTree::leaf("nothing")]),
        )
      }
    }
    @expr.Value::Expr(head="module" | "baremodule", ..) => {
      let result = emit_tmp(ctx, ir, toplevel_eval_hook([value], ctx))
      ir.statements.push(SyntaxTree::leaf("latestworld"))
      emit_return_value(ctx, ir, result)
    }
    @expr.Value::Expr(head="block", args~) if toplevel => {
      let statements = without_line_values(
        @expr.Value::Expr(head="block", args~),
      )
      for i in 0..<statements.length() {
        let last = i == statements.length() - 1
        ignore(compile_value(statements[i], ctx, ir, last, last))
      }
      if statements.is_empty() {
        ir.statements.push(
          SyntaxTree::node("return", [SyntaxTree::leaf("nothing")]),
        )
      }
    }
    _ => ignore(compile_value(value, ctx, ir, true, true))
  }
}

///|
/// 预声明显式 local。普通赋值是否成为 slot 由当前作用域决定：
/// let/function 是硬作用域，toplevel thunk 中的普通赋值仍是 global。
fn predeclare_locals(value : @expr.Value, ctx : LoweringContext) -> Unit {
  match value {
    @expr.Value::Expr(head="local", args~) =>
      for arg in args {
        let target = match arg {
          @expr.Value::Expr(head="=", args=[lhs, _]) => lhs
          _ => arg
        }
        declare_binding(target, ctx, false)
        if ctx.in_function_method {
          let names : Array[String] = []
          collect_assigned_lhs_names(target, names)
          for name in names {
            match ctx.lookup_slot(name) {
              Some(id) => ctx.explicit_local_ids.set(id, true)
              None => ()
            }
          }
        }
      }
    @expr.Value::Expr(head="let", args=[bindings, body]) => {
      // let body 是嵌套硬作用域：其中显式 local 由 compile_let 负责，
      // 不能在外层提前声明，否则同名类型 T 无法正确遮蔽。
      // 但匿名函数的临时绑定属于 desugaring 产生的外层 local，必须先于
      // body 中普通赋值变量进入 slot 表。
      predeclare_anonymous_closure_slots(body, ctx)
      match bindings {
        @expr.Value::Expr(head="block", args~) if args.is_empty() => {
          predeclare_let_function_names(body, ctx)
          predeclare_assigned_locals(body, ctx)
          predeclare_let_capture_boxes(body, ctx)
        }
        _ =>
          if let_binding_has_typed_assignment(body) {
            predeclare_assigned_locals(body, ctx)
          }
      }
    }
    @expr.Value::Expr(head="function", args=[sig, body]) => {
      if ctx.in_hard_scope() {
        match function_name(sig) {
          Some(name) if ctx.lookup_slot(name) is None =>
            ignore(ctx.declare_slot(name, always_defined=true))
          _ => ()
        }
      }
      // 命名函数体是独立 lambda；即使当前是 toplevel thunk，也不能把
      // 其中的 local/赋值递归声明到外层 Slots。函数字面量由自身编译
      // 入口预声明。只访问签名中的默认参数/类型环境，不进入函数体。
      if !ctx.in_function_method {
        predeclare_locals(sig, ctx)
      } else {
        ignore(body)
      }
    }
    @expr.Value::Expr(
      head="for"
      | "for_copied"
      | "typed_comprehension_for_copied",
      ..
    ) => ()
    @expr.Value::Expr(head="block" | "toplevel", args~) => {
      for child in args {
        predeclare_locals(child, ctx)
      }
      // 扫描整个作用域中的嵌套函数：即使 `local x` 出现在函数定义之前，
      // 也要在编译赋值前知道 x 需要 Box。
      let nested_assigned : Array[String] = []
      collect_nested_closure_assigned_names(value, nested_assigned)
      for name in nested_assigned {
        match ctx.lookup_slot(name) {
          Some(id) if !ctx.slot_argument.get(id).unwrap_or(false) =>
            ctx.closure_boxed_ids.set(id, true)
          _ => ()
        }
      }
    }
    @expr.Value::Expr(head="=", args=[lhs, _]) if ctx.ctor_typevar_names.contains(
        canonical_binding_name(lhs).unwrap_or(""),
      ) =>
      match canonical_binding_name(lhs) {
        Some(name) =>
          if ctx.lookup_slot(name) is None {
            let id = ctx.declare_slot(name)
            ctx.set_slot_type(id, @expr.Value::Sym("#ctor_local_value"))
            ctx.ctor_typevar_local_ids.push(id)
            ctx.mark_slot_read(id)
          }
        None => ()
      }
    @expr.Value::Expr(head=_, args~) =>
      for child in args {
        predeclare_locals(child, ctx)
      }
    _ => ()
  }
}

///|
fn collect_typed_assignment_names(
  value : @expr.Value,
  names : Array[String],
) -> Unit {
  match value {
    @expr.Value::Expr(head="=", args=[lhs, _]) =>
      if assignment_lhs_has_type_decl(lhs) {
        collect_assigned_lhs_names(lhs, names)
      }
    @expr.Value::Expr(head="block", args~) =>
      for child in args {
        collect_typed_assignment_names(child, names)
      }
    _ => ()
  }
}

///|
fn let_binding_has_typed_assignment(value : @expr.Value) -> Bool {
  match value {
    @expr.Value::Expr(head="=", args=[lhs, _]) =>
      assignment_lhs_has_type_decl(lhs)
    @expr.Value::Expr(head="block", args~) => {
      let mut found = false
      for child in args {
        if !found && let_binding_has_typed_assignment(child) {
          found = true
        }
      }
      found
    }
    _ => false
  }
}

///|
/// 解构左值中的 `x::T` 会在作用域分析后形成独立的 `decl` 节点。
/// 预声明必须穿透 tuple/parameters，否则 DefUse 遍历到该 BindingId
/// 时仍无法解析名字，从而漏掉类型声明自身的 read 标记。
fn assignment_lhs_has_type_decl(lhs : @expr.Value) -> Bool {
  match lhs {
    @expr.Value::Expr(head="::", ..) => true
    @expr.Value::Expr(head="tuple" | "parameters" | "...", args~) => {
      let mut found = false
      for child in args {
        if !found && assignment_lhs_has_type_decl(child) {
          found = true
        }
      }
      found
    }
    _ => false
  }
}

///|
/// 空绑定列表的 let 仍是硬作用域，函数体中的赋值会引入 local。
fn predeclare_assigned_locals(
  value : @expr.Value,
  ctx : LoweringContext,
) -> Unit {
  match value {
    @expr.Value::Expr(head="=", args=[lhs, rhs]) => {
      match rhs {
        @expr.Value::Expr(head="local", args=local_args) =>
          for local_arg in local_args {
            declare_binding(local_arg, ctx, false)
          }
        _ => ()
      }
      match lhs {
        @expr.Value::Expr(head="tuple", args=lhs_items) =>
          if tuple_contains_nested(lhs_items) {
            predeclare_recursive_destructuring(lhs_items, ctx)
          } else {
            match rhs {
              @expr.Value::Expr(head="tuple", args=rhs_items) if tuple_elimination_supported(
                  lhs_items, rhs_items,
                ) => declare_assigned_lhs_names(lhs, ctx, false)
              _ =>
                if assignment_lhs_has_type_decl(lhs) {
                  declare_assigned_lhs_names(lhs, ctx, false)
                } else {
                  declare_binding(lhs, ctx, false)
                }
            }
          }
        _ =>
          if assignment_lhs_has_type_decl(lhs) {
            declare_assigned_lhs_names(lhs, ctx, false)
          } else {
            declare_binding(lhs, ctx, false)
          }
      }
      predeclare_assigned_locals(rhs, ctx)
    }
    @expr.Value::Expr(head="local", args~) =>
      for arg in args {
        declare_binding(arg, ctx, false)
      }
    @expr.Value::Expr(head="function", ..) => ()
    @expr.Value::Expr(head=_, args~) =>
      for child in args {
        predeclare_assigned_locals(child, ctx)
      }
    _ => ()
  }
}

///|
fn emit_newvars(
  value : @expr.Value,
  ctx : LoweringContext,
  ir : LinearIR,
) -> Unit {
  let names : Array[String] = []
  collect_local_names(value, names)
  for name in ctx.implicit_assignment_names {
    if !names.contains(name) {
      names.push(name)
    }
  }
  let assigned = assigned_before_branch(
    value,
    scan_local_decls=ir.is_toplevel_thunk,
  )
  for name in names {
    let is_closure_name = match value {
      @expr.Value::Expr(head="block", args~) =>
        block_has_local_function_named(args, name)
      _ => false
    }
    if is_closure_name {
      continue
    }
    let is_implicit = ctx.implicit_assignment_names.contains(name)
    if !is_implicit {
      match ctx.lookup_slot(name) {
        Some(id) if !assigned.contains(name) =>
          ir.statements.push(
            SyntaxTree::node("newvar", [ctx.slot_ref(name, id)]),
          )
        _ => ()
      }
      continue
    }
    if ctx.nested_captured_names.contains(name) || ctx.outer_has_slot(name) {
      continue
    }
    let binding_defined = match ctx.binding_id_for_name(name) {
      Some(binding_id) =>
        match ctx.bindings.get(binding_id) {
          Some(binding) => binding.is_always_defined
          None => false
        }
      None => false
    }
    if !binding_defined && ctx.captured_indices.get(name) is None {
      ir.statements.push(
        SyntaxTree::node("newvar", [ctx.newvar_ref_for_binding(name)]),
      )
    }
  }
}

///|
fn block_has_local_function_named(
  args : Array[@expr.Value],
  name : String,
) -> Bool {
  for arg in args {
    match arg {
      @expr.Value::Expr(head="function", args=[@expr.Value::Sym(fn_name)]) if fn_name ==
        name => return true
      _ => ()
    }
  }
  false
}

///|
/// 近似 `linear_ir.unnecessary_newvar_ids`：进入任何分支前已被赋值的
/// 非捕获局部不需要 `newvar`。
fn collect_assigned_lhs_names(
  value : @expr.Value,
  names : Array[String],
) -> Unit {
  match value {
    @expr.Value::Expr(head="tuple" | "parameters", args~) =>
      for item in args {
        collect_assigned_lhs_names(item, names)
      }
    @expr.Value::Expr(head="::" | "...", args=[inner, ..]) =>
      collect_assigned_lhs_names(inner, names)
    _ =>
      match canonical_binding_name(value) {
        Some(name) => if !names.contains(name) { names.push(name) }
        None => ()
      }
  }
}

///|
fn assigned_before_branch(
  value : @expr.Value,
  scan_local_decls~ : Bool = false,
) -> Array[String] {
  let names : Array[String] = []
  let scan_lhs = fn(lhs : @expr.Value) -> Unit {
    collect_assigned_lhs_names(lhs, names)
  }
  let scan = fn(v : @expr.Value) -> Unit {
    match v {
      @expr.Value::Expr(head=h, args=[lhs, _]) if h == "=" ||
        (is_updating_assignment(h) && !h.has_prefix(".")) => scan_lhs(lhs)
      @expr.Value::Expr(head="local", args~) if scan_local_decls =>
        for arg in args {
          match arg {
            @expr.Value::Expr(head="=", args=[lhs, _]) => scan_lhs(lhs)
            _ => ()
          }
        }
      _ => ()
    }
  }
  match value {
    @expr.Value::Expr(head="let", args=[_, body]) => {
      let body_assigned = assigned_before_branch(body)
      for name in body_assigned {
        if !names.contains(name) {
          names.push(name)
        }
      }
    }
    @expr.Value::Expr(head="block" | "toplevel", args~) =>
      for child in args {
        match child {
          @expr.Value::Expr(head="if" | "while" | "for" | "try", ..) => ()
          @expr.Value::Expr(head="function", ..) => ()
          _ => scan(child)
        }
      }
    _ => scan(value)
  }
  names
}

///|
fn collect_local_names(value : @expr.Value, names : Array[String]) -> Unit {
  match value {
    @expr.Value::Expr(head="local", args~) =>
      for arg in args {
        let target = match arg {
          @expr.Value::Expr(head="=", args=[lhs, _]) => lhs
          _ => arg
        }
        match canonical_binding_name(target) {
          Some(name) => names.push(name)
          None => ()
        }
      }
    @expr.Value::Expr(head="function", ..) => ()
    @expr.Value::Expr(head=_, args~) =>
      for child in args {
        collect_local_names(child, names)
      }
    _ => ()
  }
}

///|
/// linear_ir.jl `_remove_vars_with_isdefined_check!`。
fn remove_vars_with_isdefined_check(
  vars : Map[Int32, Bool],
  tree : SyntaxTree,
) -> Unit {
  if tree.head == "isdefined" {
    match tree.children().get(0) {
      Some(child) if child.head == "slot" =>
        ignore(vars.remove(child.binding_id))
      _ => ()
    }
    return
  }
  if tree.value is Some(_) && tree.children is None {
    return
  }
  for child in tree.children() {
    remove_vars_with_isdefined_check(vars, child)
  }
}

///|
/// linear_ir.jl `unnecessary_newvar_ids`：返回在首个分支前已赋值、
/// 且未被捕获的 newvar 绑定集合。
fn unnecessary_newvar_ids(
  ctx : LoweringContext,
  statements : Array[SyntaxTree],
) -> Set[Int32] {
  let vars : Map[Int32, Bool] = Map([])
  let assigned_before_branch : Set[Int32] = Set([])
  for statement in statements {
    remove_vars_with_isdefined_check(vars, statement)
    match statement.head {
      "newvar" =>
        match statement.children().get(0) {
          Some(child) if child.head == "slot" => {
            let id = child.binding_id
            let captured = match ctx.bindings.get(id) {
              Some(binding) => binding.is_captured
              None => ctx.captured_indices.contains(child.value.unwrap_or(""))
            }
            if !captured {
              vars.set(id, true)
            }
          }
          _ => ()
        }
      "goto" | "gotoifnot" => vars.clear()
      "=" => {
        let children = statement.children()
        match children.get(0) {
          Some(lhs) if lhs.head == "slot" => {
            let id = lhs.binding_id
            if vars.contains(id) {
              ignore(vars.remove(id))
              assigned_before_branch.insert(id)
            }
          }
          _ => ()
        }
        match children.get(1) {
          Some(rhs) if rhs.head == "enter" => vars.clear()
          _ => ()
        }
      }
      _ => ()
    }
  }
  assigned_before_branch
}

///|
/// linear_ir.jl `compile_body` 末尾的 newvar 过滤。
fn filter_unnecessary_newvars(ir : LinearIR, ctx : LoweringContext) -> Unit {
  let unnecessary = unnecessary_newvar_ids(ctx, ir.statements)
  if unnecessary.is_empty() {
    return
  }
  let kept : Array[SyntaxTree] = []
  for statement in ir.statements {
    let is_newvar = statement.head == "newvar"
    let is_unnecessary = match statement.children().get(0) {
      Some(child) => unnecessary.contains(child.binding_id)
      None => false
    }
    let remove = is_newvar && is_unnecessary
    if !remove {
      kept.push(statement)
    }
  }
  ir.statements = kept
}

///|
/// `ssa_def` 是最终编号前的内部包装：value 保存编译器分配的 SSA id，
/// child 是实际语句。finalize 时按真实指令行建立 id → %n 映射。
fn emit_tmp(
  ctx : LoweringContext,
  ir : LinearIR,
  value : SyntaxTree,
) -> SyntaxTree {
  if value.head == "ssavalue" {
    return value
  }
  let id = ctx.fresh_ssa()
  ir.statements.push(
    SyntaxTree::labeled_node("ssa_def", id.to_string(), [value]),
  )
  SyntaxTree::leaf("ssavalue", value=id.to_string())
}

///|
fn take_last_ssa_rvalue(ir : LinearIR, value : SyntaxTree) -> SyntaxTree? {
  let id = value.value.unwrap_or("")
  let index = ir.statements.length() - 1
  if index < 0 {
    return None
  }
  let stmt = ir.statements[index]
  if stmt.head != "ssa_def" || stmt.value.unwrap_or("") != id {
    return None
  }
  let children = stmt.children()
  if children.length() == 0 {
    return None
  }
  let rhs = children[0]
  ir.statements.remove(index) |> ignore
  Some(rhs)
}

///|
fn emit_return_value(
  ctx : LoweringContext,
  ir : LinearIR,
  value : SyntaxTree,
) -> Unit {
  let value = match ctx.return_type {
    Some(ty) => convert_return_value(value, ty, ctx, ir)
    None => value
  }
  let simple_atom = match value.head {
    "value" | "nothing" | "inert" | "syntaxinert" | "top" | "core" | "symbol" =>
      true
    _ => false
  }
  if !ctx.finally_frames.is_empty() {
    let frame = ctx.finally_frames[ctx.finally_frames.length() - 1]
    let result = if simple_atom ||
      value.head == "ssavalue" ||
      value.head == "globalref" ||
      value.head == "slot" {
      value
    } else {
      emit_tmp(ctx, ir, value)
    }
    let saved = if simple_atom {
      result
    } else {
      let slot = ctx.new_late_internal_slot()
      ir.statements.push(SyntaxTree::node("=", [slot, result]))
      ctx.mark_slot_defined(slot_id_of(slot))
      slot
    }
    frame.actions.push(FinallyAction::{ on_exit: "return", value: Some(saved), })
    let tag = frame.actions.length()
    ir.statements.push(
      SyntaxTree::node("=", [
        frame.tagvar,
        SyntaxTree::leaf("value", value=tag.to_string()),
      ]),
    )
    emit_pop_exceptions_to(ctx, ir, frame.catch_depth)
    if frame.handler_depth > 0 {
      emit_leave_handlers(ctx, ir, frame.handler_depth - 1)
    }
    ir.statements.push(
      SyntaxTree::labeled_node("goto", frame.end_label.to_string(), []),
    )
    return
  }
  if ctx.handler_tokens.is_empty() {
    let result = if simple_atom { value } else { emit_tmp(ctx, ir, value) }
    emit_pop_exceptions_to(ctx, ir, 0)
    ir.statements.push(SyntaxTree::node("return", [result]))
    return
  }
  let result = if simple_atom { value } else { emit_tmp(ctx, ir, value) }
  let tokens : Array[SyntaxTree] = []
  let mut token_index = ctx.handler_tokens.length() - 1
  while token_index >= 0 {
    tokens.push(ctx.handler_tokens[token_index])
    token_index -= 1
  }
  if !tokens.is_empty() {
    ir.statements.push(SyntaxTree::node("leave", tokens))
  }
  emit_pop_exceptions_to(ctx, ir, 0)
  ir.statements.push(SyntaxTree::node("return", [result]))
}

///|
/// `convert_for_type_decl`（closure_conversion.jl:98）：
/// tmp = value；isa 成功则跳过转换，否则 convert + typeassert。
fn convert_return_value(
  value : SyntaxTree,
  type_node : SyntaxTree,
  ctx : LoweringContext,
  ir : LinearIR,
  slot_name~ : String = "tmp",
  do_typeassert~ : Bool = true,
  preserved_tmp~ : SyntaxTree? = None,
) -> SyntaxTree {
  let tmp = match preserved_tmp {
    Some(node) => node
    None => new_conversion_tmp(ctx, slot_name, global_binding=false)
  }
  ctx.mark_slot_defined(slot_id_of(tmp))
  let initial = if is_valid_local_rvalue(value) {
    value
  } else {
    emit_tmp(ctx, ir, value)
  }
  ir.statements.push(SyntaxTree::node("=", [tmp, initial]))
  let isa = emit_tmp(ctx, ir, core_call("isa", [tmp, type_node]))
  let convert_label = ctx.fresh_label()
  let done_label = ctx.fresh_label()
  ir.statements.push(
    SyntaxTree::labeled_node("gotoifnot", convert_label.to_string(), [isa]),
  )
  ir.statements.push(
    SyntaxTree::labeled_node("goto", done_label.to_string(), []),
  )
  ir.statements.push(
    SyntaxTree::labeled_node("label", convert_label.to_string(), []),
  )
  let converted_value = if do_typeassert {
    let converted = emit_tmp(ctx, ir, top_call("convert", [type_node, tmp]))
    core_call("typeassert", [converted, type_node])
  } else {
    top_call("convert", [type_node, tmp])
  }
  ir.statements.push(SyntaxTree::node("=", [tmp, converted_value]))
  ir.statements.push(
    SyntaxTree::labeled_node("label", done_label.to_string(), []),
  )
  tmp
}

///|
fn new_conversion_tmp(
  ctx : LoweringContext,
  name : String,
  global_binding~ : Bool,
) -> SyntaxTree {
  let tmp = ctx.new_named_internal_slot(name)
  if !global_binding {
    let id = slot_id_of(tmp)
    ctx.set_slot_type(id, @expr.Value::Sym("#convert_tmp"))
  }
  tmp
}

///|
/// 从当前 catch 块返回时，弹出该 catch 的异常栈。
fn emit_pop_exceptions_to(
  ctx : LoweringContext,
  ir : LinearIR,
  depth : Int32,
) -> Unit {
  if ctx.catch_tokens.length() > depth {
    let token = ctx.catch_tokens[depth]
    ir.statements.push(SyntaxTree::node("pop_exception", [token]))
  }
}

///|
fn is_valid_return_argument(value : SyntaxTree) -> Bool {
  match value.head {
    "value"
    | "nothing"
    | "inert"
    | "syntaxinert"
    | "top"
    | "core"
    | "symbol"
    | "ssavalue"
    | "static_parameter" => true
    _ => false
  }
}

///|
fn is_valid_body_argument(ctx : LoweringContext, value : SyntaxTree) -> Bool {
  if is_valid_return_argument(value) {
    true
  } else if value.head == "slot" {
    ctx.slot_always_defined(value)
  } else {
    false
  }
}

///|
fn is_valid_local_rvalue(value : SyntaxTree) -> Bool {
  if is_valid_return_argument(value) {
    true
  } else {
    match value.head {
      "call" | "new" | "splatnew" | "cfunction" | "isdefined" | "foreigncall" =>
        true
      _ => false
    }
  }
}

///|
fn finalize_labels(ir : LinearIR, ctx~ : LoweringContext? = None) -> Unit {
  let labels : Map[String, Int32] = Map([])
  let mut instruction_count = 0
  for statement in ir.statements {
    match statement.head {
      "label" =>
        labels.set(statement.value.unwrap_or(""), instruction_count + 1)
      _ => instruction_count += 1
    }
  }
  let output : Array[SyntaxTree] = []
  let ssa_lines : Map[Int32, Int32] = Map([])
  for statement in ir.statements {
    match statement.head {
      "label" => ()
      "ssa_def" => {
        let old = @string.parse_int(statement.value.unwrap_or("")) catch {
          _ => 0
        }
        ssa_lines.set(old, output.length() + 1)
        let children = statement.children()
        match children.get(0) {
          Some(child) => output.push(child)
          None => ()
        }
      }
      "goto" | "gotoifnot" => {
        let old = statement.value.unwrap_or("")
        let target = match labels.get(old) {
          Some(id) => id.to_string()
          None => old
        }
        output.push(
          SyntaxTree::labeled_node(statement.head, target, statement.children()),
        )
      }
      _ => output.push(statement)
    }
  }
  let remapped : Array[SyntaxTree] = []
  for statement in output {
    remapped.push(remap_ssa_ids(statement, ssa_lines, labels, ctx~))
  }
  ir.statements = remapped
}

///|
fn remap_ssa_ids(
  tree : SyntaxTree,
  mapping : Map[Int32, Int32],
  labels : Map[String, Int32],
  ctx~ : LoweringContext? = None,
) -> SyntaxTree {
  if tree.head == "slot" {
    let text = tree.value.unwrap_or("")
    let parts = text.split("/").to_array()
    let old_id = @string.parse_int(parts[0]) catch { _ => 0 }
    let new_id = match ctx {
      Some(c) =>
        match c.slot_display_ids.get(old_id) {
          Some(id) => id
          None =>
            match c.binding_slot_ids.get(tree.binding_id) {
              Some(slot_id) =>
                match c.slot_display_ids.get(slot_id) {
                  Some(id) => id
                  None => old_id
                }
              None => old_id
            }
        }
      None => old_id
    }
    let name = if parts.length() > 1 { "/" + parts[1].to_owned() } else { "" }
    return SyntaxTree::slot_leaf(new_id.to_string() + name, tree.binding_id)
  }
  if tree.head == "ssavalue" {
    let old = @string.parse_int(tree.value.unwrap_or("")) catch { _ => 0 }
    let new_id = match mapping.get(old) {
      Some(id) => id.to_string()
      None => old.to_string()
    }
    return SyntaxTree::leaf("ssavalue", value=new_id)
  }
  if tree.children().is_empty() && tree.literal is Some(literal) {
    let mapped = SyntaxTree::leaf(tree.head, value=tree.value.unwrap_or(""))
    mapped.literal = Some(literal)
    return mapped
  }
  if tree.head == "enter" {
    let old = tree.value.unwrap_or("")
    let target = match labels.get(old) {
      Some(id) => id.to_string()
      None => old
    }
    return SyntaxTree::labeled_node(tree.head, target, tree.children())
  }
  match tree.children {
    Some(children) => {
      let mapped : Array[SyntaxTree] = []
      for child in children {
        mapped.push(remap_ssa_ids(child, mapping, labels, ctx~))
      }
      let rebuilt = if tree.value is Some(value) {
        SyntaxTree::labeled_node(tree.head, value, mapped)
      } else {
        SyntaxTree::node(tree.head, mapped)
      }
      let rebuilt = match tree.runtime_value() {
        Some((ty, text, quoted)) =>
          rebuilt.with_runtime_value(ty, text, quoted~)
        None => rebuilt
      }
      let rebuilt = match tree.global_module() {
        Some(module_path) => rebuilt.with_global_module(module_path)
        None => rebuilt
      }
      let rebuilt = if tree.is_runtime_symbol() {
        rebuilt.with_runtime_symbol()
      } else {
        rebuilt
      }
      rebuilt.literal = tree.literal
      rebuilt
    }
    None =>
      match tree.code_info {
        Some(nested_ir) =>
          if tree.head == "opaque_code_info" {
            SyntaxTree::opaque_code_info(nested_ir)
          } else {
            {
              head: tree.head,
              value: tree.value,
              children: None,
              code_info: Some(nested_ir),
              binding_id: 0,
              literal: tree.literal,
              runtime_type: tree.runtime_type,
              runtime_text: tree.runtime_text,
              runtime_quoted: tree.runtime_quoted,
              global_module: tree.global_module,
              runtime_symbol: tree.runtime_symbol,
            }
          }
        None => tree
      }
  }
}

///|
fn compile_captured_read(
  name : String,
  box : SyntaxTree,
  ctx : LoweringContext,
  ir : LinearIR,
) -> SyntaxTree {
  let box_tmp = emit_tmp(ctx, ir, box)
  compile_boxed_slot_read(name, box_tmp, ctx, ir)
}

///|
/// 为 Box 读取生成与 `get_box_contents` 相同的 UndefVar 检查。
fn compile_boxed_slot_read(
  name : String,
  box_tmp : SyntaxTree,
  ctx : LoweringContext,
  ir : LinearIR,
) -> SyntaxTree {
  let undefined_label = ctx.fresh_label().to_string()
  let done_label = ctx.fresh_label().to_string()
  let defined = emit_tmp(
    ctx,
    ir,
    core_call("isdefined", [box_tmp, symbol_node("contents")]),
  )
  ir.statements.push(
    SyntaxTree::labeled_node("gotoifnot", undefined_label, [defined]),
  )
  ir.statements.push(SyntaxTree::labeled_node("goto", done_label, []))
  ir.statements.push(SyntaxTree::labeled_node("label", undefined_label, []))
  // 前向函数捕获复用已声明的 undef 槽；普通 Box 读取才新建临时槽。
  let previous_type = match ctx.lookup_slot(name) {
    Some(existing) => ctx.slot_type(existing)
    None => None
  }
  let id = match ctx.lookup_slot(name) {
    Some(existing) if ctx.closure_undef_ids.contains(name) => existing
    _ => ctx.declare_slot(name, always_defined=false, fresh=true)
  }
  match previous_type {
    Some(ty) => ctx.set_slot_type(id, ty)
    None => ()
  }
  ctx.slot_late_internal.set(id, true)
  let undef_slot = ctx.slot_ref(name, id)
  ir.statements.push(SyntaxTree::node("newvar", [undef_slot]))
  ir.statements.push(undef_slot)
  ir.statements.push(SyntaxTree::labeled_node("label", done_label, []))
  let contents = SyntaxTree::node("call", [
    SyntaxTree::leaf("core", value="getfield"),
    box_tmp,
    symbol_node("contents"),
  ])
  let declared_type = match ctx.lookup_slot(name) {
    Some(local_id) => ctx.slot_type(local_id)
    None => None
  }
  let declared_type = match declared_type {
    Some(_) => declared_type
    None => closure_capture_type(name, ctx)
  }
  match declared_type {
    Some(ty) if ty is @expr.Value::Sym("#convert_tmp" | "#ctor_local_value") =>
      contents
    Some(ty) => {
      let contents = emit_tmp(ctx, ir, contents)
      let type_node = compile_type_expression(ty, ctx, ir)
      let type_arg = if type_node.head == "ssavalue" ||
        is_valid_body_argument(ctx, type_node) {
        type_node
      } else {
        emit_tmp(ctx, ir, type_node)
      }
      SyntaxTree::node("call", [
        SyntaxTree::leaf("core", value="typeassert"),
        contents,
        type_arg,
      ])
    }
    None => contents
  }
}

///|
/// 未支持形式所属的源码行：优先取节点内的 LineNumberNode，否则用语句起始行。
fn lowering_error_line(value : @expr.Value) -> Int32? {
  match value {
    @expr.Value::Line(line~, ..) => Some(line)
    @expr.Value::Expr(args~, ..) => {
      for arg in args {
        match lowering_error_line(arg) {
          Some(line) => return Some(line)
          None => ()
        }
      }
      None
    }
    _ => None
  }
}

///|
/// 未支持形式的简短名称，用于可读报错。
fn lowering_error_form(value : @expr.Value) -> String {
  match value {
    @expr.Value::Expr(head~, ..) => "`" + head + "`"
    @expr.Value::Sym(name) => "symbol `" + name + "`"
    @expr.Value::Quote(inner) => "quoted " + lowering_error_form(inner)
    @expr.Value::Global(name~, ..) => "global `" + name + "`"
    _ => "value"
  }
}

///|
fn record_unsupported_lowering(
  value : @expr.Value,
  ctx : LoweringContext,
) -> Unit {
  let line = lowering_error_line(value).unwrap_or(ctx.source_first_line)
  let location = if ctx.source_filename.is_empty() {
    "line " + line.to_string()
  } else {
    ctx.source_filename + ":" + line.to_string()
  }
  let serialized = @expr.serialize(value)
  let excerpt = if serialized.length() > 400 {
    serialized[0:400].to_owned() + "..."
  } else {
    serialized
  }
  ctx.errors.push(
    "unsupported lowering form " +
    lowering_error_form(value) +
    " at " +
    location +
    ": " +
    excerpt,
  )
}

///|
fn compile_value(
  value : @expr.Value,
  ctx : LoweringContext,
  ir : LinearIR,
  needs_value : Bool,
  in_tail_pos : Bool,
) -> SyntaxTree? {
  match value {
    @expr.Value::Sym("begin" | "end") =>
      match ctx.index_array {
        Some(arr) => {
          let index_name = if value is @expr.Value::Sym("begin") {
            "firstindex"
          } else {
            "lastindex"
          }
          let index_args : Array[SyntaxTree] = [arr]
          if ctx.index_count > 1 || ctx.index_position != 1 {
            index_args.push(
              SyntaxTree::leaf("value", value=ctx.index_position.to_string()),
            )
          }
          let call = top_call(index_name, index_args)
          if in_tail_pos {
            let result = emit_tmp(ctx, ir, call)
            emit_return_value(ctx, ir, result)
            None
          } else if needs_value {
            Some(call)
          } else {
            ir.statements.push(call)
            None
          }
        }
        None => {
          let name = match value {
            @expr.Value::Sym(text) => text
            _ => "end"
          }
          compile_value(
            @expr.Value::Global(mod=ctx.module_name, name~),
            ctx,
            ir,
            needs_value,
            in_tail_pos,
          )
        }
      }
    @expr.Value::Sym("#kwbodyref#") =>
      match ctx.keyword_body_ref_name {
        Some(name) =>
          finish_value_expression(
            SyntaxTree::node("call", [
              SyntaxTree::leaf("core", value="getfield"),
              ctx.slot_ref("#self#", ctx.lookup_slot("#self#").unwrap_or(1)),
              symbol_node(name),
            ]),
            ctx,
            ir,
            needs_value,
            in_tail_pos,
          )
        None =>
          finish_value_expression(
            global_node(ctx, "#kwbodyref#"),
            ctx,
            ir,
            needs_value,
            in_tail_pos,
          )
      }
    @expr.Value::Sym(name) if ctx.static_parameters.contains(name) ||
      ctx.closure_capture_sparams.contains(name) => {
      let index = match ctx.static_parameters.get(name) {
        Some(index) => index
        None =>
          match ctx.outer_ctx {
            Some(outer) => outer.static_parameters.get(name).unwrap_or(1)
            None => 1
          }
      }
      let node = SyntaxTree::leaf("static_parameter", value=index.to_string())
      if in_tail_pos {
        let result = emit_tmp(ctx, ir, node)
        emit_return_value(ctx, ir, result)
        None
      } else if needs_value {
        Some(emit_tmp(ctx, ir, node))
      } else {
        ir.statements.push(node)
        None
      }
    }
    @expr.Value::Sym(name) if ctx.closure_capture_fields.contains(name) &&
      !(match ctx.lookup_slot(name) {
        Some(id) => ctx.slot_ssa_binding.get(id).unwrap_or(false)
        None => false
      }) => {
      let node = if ctx.closure_capture_fields.get(name).unwrap_or(0) == 2 &&
        (
          ctx.closure_undef_ids.contains(name) ||
          (
            ctx.lookup_slot(name) is Some(local_id) &&
            !ctx.slot_always_defined.get(local_id).unwrap_or(true)
          )
        ) {
        let field = closure_capture_field_node(name, ctx)
        let box_tmp = emit_tmp(ctx, ir, field)
        compile_boxed_slot_read(name, box_tmp, ctx, ir)
      } else {
        let field = closure_capture_field_node(name, ctx)
        if ctx.closure_capture_fields.get(name).unwrap_or(1) == 2 {
          let contents = SyntaxTree::node("call", [
            SyntaxTree::leaf("core", value="getfield"),
            field,
            symbol_node("contents"),
          ])
          match closure_capture_type(name, ctx) {
            Some(ty) if ty
              is @expr.Value::Sym("#convert_tmp" | "#ctor_local_value") =>
              contents
            Some(ty) => {
              let contents = emit_tmp(ctx, ir, contents)
              let type_node = compile_type_expression(ty, ctx, ir)
              let type_arg = if type_node.head == "ssavalue" ||
                is_valid_body_argument(ctx, type_node) {
                type_node
              } else {
                emit_tmp(ctx, ir, type_node)
              }
              SyntaxTree::node("call", [
                SyntaxTree::leaf("core", value="typeassert"),
                contents,
                type_arg,
              ])
            }
            None => contents
          }
        } else {
          field
        }
      }
      if in_tail_pos {
        emit_return_value(ctx, ir, node)
        None
      } else if needs_value {
        Some(node)
      } else {
        ir.statements.push(node)
        None
      }
    }
    @expr.Value::Global(mod=mod_name, name~) => {
      let display_name = if mod_name == ctx.module_name ||
        mod_name == "Base" ||
        mod_name == "Core" {
        name
      } else {
        mod_name + "." + name
      }
      let tree = SyntaxTree::leaf("globalref", value=display_name)
      Some(
        if mod_name != "Base" &&
          mod_name != "Core" &&
          mod_name != ctx.module_name {
          tree.with_global_module("TestMod." + mod_name)
        } else {
          tree
        },
      )
    }
    @expr.Value::Sym(name) => {
      let known_capture = ctx.captured_indices.get(name)
      let local_id = if known_capture is Some(_) {
        None
      } else {
        ctx.lookup_slot(name)
      }
      let is_ctor_type_name = name == ctx.ctor_struct_name ||
        ctx.ctor_typevar_names.contains(name)
      let outer_id = if local_id is None &&
        known_capture is None &&
        !is_ctor_type_name {
        match ctx.outer_ctx {
          Some(outer) => outer.lookup_slot(name)
          None => None
        }
      } else {
        None
      }
      let captured_index = match known_capture {
        Some(index) => Some(index)
        None =>
          match outer_id {
            Some(_) => Some(ctx.capture_slot(name))
            None => None
          }
      }
      let node = match local_id {
        Some(id) => {
          ctx.mark_slot_read(id)
          ctx.mark_codeinfo_slot_read(id)
          ctx.slot_ref(name, id)
        }
        None =>
          match captured_index {
            Some(index) =>
              SyntaxTree::leaf("captured_local", value=index.to_string())
            None => SyntaxTree::leaf("globalref", value=name)
          }
      }
      let initialized_capture = node.head == "captured_local" &&
        ctx.initialized_captures.get(name).unwrap_or(false)
      let node = if node.head == "captured_local" && !initialized_capture {
        compile_captured_read(name, node, ctx, ir)
      } else if node.head == "slot" &&
        ctx.closure_boxed_ids.get(local_id.unwrap_or(0)).unwrap_or(false) &&
        !initialized_capture {
        let box_tmp = emit_tmp(ctx, ir, node)
        compile_boxed_slot_read(name, box_tmp, ctx, ir)
      } else {
        node
      }
      if in_tail_pos {
        let result = if ctx.finally_frames.is_empty() &&
          (node.head == "globalref" || node.head == "slot") {
          emit_tmp(ctx, ir, node)
        } else {
          node
        }
        emit_return_value(ctx, ir, result)
        None
      } else if needs_value {
        Some(node)
      } else {
        // 保留未赋值 local/global 的读取，供 undefined-var 检查使用。
        ir.statements.push(node)
        None
      }
    }
    _ =>
      match LoweringContext::constant_value(value) {
        Some(atom) =>
          if in_tail_pos {
            emit_return_value(ctx, ir, atom)
            None
          } else if needs_value {
            Some(atom)
          } else {
            None
          }
        None => compile_expr(value, ctx, ir, needs_value, in_tail_pos)
      }
  }
}

///|
fn compile_expr(
  value : @expr.Value,
  ctx : LoweringContext,
  ir : LinearIR,
  needs_value : Bool,
  in_tail_pos : Bool,
) -> SyntaxTree? {
  match value {
    @expr.Value::Sym("#core_namedtuple#") =>
      finish_value_expression(
        SyntaxTree::leaf("core", value="NamedTuple"),
        ctx,
        ir,
        needs_value,
        in_tail_pos,
      )
    @expr.Value::Expr(head="call", args=[@expr.Value::Sym("#top_pairs#"), arg]) => {
      let arg_node = match arg {
        @expr.Value::Sym("#core_namedtuple#") => core_call("NamedTuple", [])
        _ =>
          compile_value(arg, ctx, ir, true, false).unwrap_or(
            SyntaxTree::leaf("nothing"),
          )
      }
      let arg_ssa = emit_tmp(ctx, ir, arg_node)
      finish_value_expression(
        top_call("pairs", [arg_ssa]),
        ctx,
        ir,
        needs_value,
        in_tail_pos,
      )
    }
    @expr.Value::Expr(head="call", args=[@expr.Value::Sym("#core_namedtuple#")]) =>
      finish_value_expression(
        core_call("NamedTuple", []),
        ctx,
        ir,
        needs_value,
        in_tail_pos,
      )
    @expr.Value::Expr(head="call", args=[@expr.Value::Sym("rethrow")]) => {
      // `rethrow()` 永不返回；仍需先发出 call，再由 return 清理异常栈。
      let call = compile_call(
        [@expr.Value::Sym("rethrow")],
        ctx,
        ir,
        true,
        false,
      )
      match call {
        Some(node) =>
          finish_value_expression(node, ctx, ir, needs_value, in_tail_pos)
        None => None
      }
    }
    @expr.Value::Expr(head="call", args~) if args.length() >= 1 &&
      args[0] is @expr.Value::Sym("include") => {
      let result = compile_call(args, ctx, ir, needs_value, false)
      let value = match result {
        Some(node) =>
          if node.head == "ssavalue" {
            node
          } else {
            emit_tmp(ctx, ir, node)
          }
        None => SyntaxTree::leaf("nothing")
      }
      ir.statements.push(SyntaxTree::leaf("latestworld"))
      if in_tail_pos {
        emit_return_value(ctx, ir, value)
        None
      } else {
        Some(value)
      }
    }
    @expr.Value::Expr(head="call", args~) if args.length() >= 1 &&
      new_call_type_args(args[0]) is Some(_) =>
      compile_new_call(args, ctx, ir, needs_value, in_tail_pos)
    @expr.Value::Expr(head="call", args~) if args.length() >= 2 &&
      args[0] is @expr.Value::Sym("ccall") =>
      compile_ccall(args, ctx, ir, needs_value, in_tail_pos)
    @expr.Value::Expr(head="call", args~) if args.length() >= 2 &&
      args[0] is @expr.Value::Sym("cglobal") =>
      compile_cglobal(args, ctx, ir, needs_value, in_tail_pos)
    @expr.Value::Expr(head="call", args~) if is_literal_pow_call(args) => {
      let op = call_operator(args).unwrap_or("^")
      let base = args[1]
      let exponent = args[2]
      let text = match exponent {
        value => literal_pow_exponent(value).unwrap_or("0")
      }
      compile_literal_pow(
        @expr.Value::Sym(op),
        base,
        text,
        ctx,
        ir,
        needs_value,
        in_tail_pos,
      )
    }
    @expr.Value::Expr(head="call", args~) if call_is_broadcast(args) =>
      compile_broadcast_expr(value, ctx, ir, needs_value, in_tail_pos)
    @expr.Value::Expr(head="call", args~) if args.length() >= 1 &&
      call_keyword_parameters(args) is Some(keyword_args) =>
      compile_keyword_call(
        args, keyword_args, ctx, ir, needs_value, in_tail_pos,
      )
    @expr.Value::Expr(head="call", args~) if call_has_splat(args) =>
      compile_splat_call(args, ctx, ir, needs_value, in_tail_pos)
    @expr.Value::Expr(head="call", args~) =>
      compile_call(args, ctx, ir, needs_value, in_tail_pos)
    @expr.Value::Expr(head=h, args=[lhs, rhs]) if is_updating_assignment(h) =>
      compile_updating_assignment(
        h, lhs, rhs, ctx, ir, needs_value, in_tail_pos,
      )
    @expr.Value::Expr(head="tuple", args~) if tuple_is_named(args) =>
      compile_named_tuple(
        tuple_named_fields(args),
        ctx,
        ir,
        needs_value,
        in_tail_pos,
      )
    @expr.Value::Expr(head="tuple", args~) if array_has_splat(args) =>
      compile_tuple_splat(args, ctx, ir, needs_value, in_tail_pos)
    @expr.Value::Expr(head="tuple", args~) =>
      compile_tuple(args, ctx, ir, needs_value, in_tail_pos)
    @expr.Value::Expr(head="string", args~) => {
      // desugaring.jl: `[:string xs...] -> [:call "string"::top xs...]`；
      // 其中 `xs...` 走通用 splat lowering。
      let has_splat = args.any(fn(arg) -> Bool {
        arg is @expr.Value::Expr(head="...", ..)
      })
      if has_splat {
        let splat_args : Array[SplatArg] = []
        for arg in args {
          splat_args.push(SplatArg::Source(arg))
        }
        let result = lower_splat_apply(
          SyntaxTree::leaf("top", value="string"),
          splat_args,
          ctx,
          ir,
        )
        finish_value_expression(result, ctx, ir, needs_value, in_tail_pos)
      } else {
        let compiled = compile_args(args, ctx, ir)
        finish_value_expression(
          top_call("string", compiled),
          ctx,
          ir,
          needs_value,
          in_tail_pos,
        )
      }
    }
    @expr.Value::Expr(head="::", args=[value, ty]) =>
      compile_type_assert(value, ty, ctx, ir, needs_value, in_tail_pos)
    @expr.Value::Expr(head="vcat", args~) if array_is_hvcat(args) =>
      compile_hvcat_expr(value, args, ctx, ir, needs_value, in_tail_pos)
    @expr.Value::Expr(head="typed_vcat", args~) if array_is_hvcat(
        args[1:].to_owned(),
      ) => compile_hvcat_expr(value, args, ctx, ir, needs_value, in_tail_pos)
    @expr.Value::Expr(head="ncat", args~) =>
      compile_ncat_expr(args, false, ctx, ir, needs_value, in_tail_pos)
    @expr.Value::Expr(head="typed_ncat", args~) =>
      compile_ncat_expr(args, true, ctx, ir, needs_value, in_tail_pos)
    @expr.Value::Expr(
      head="vect"
      | "hcat"
      | "vcat"
      | "typed_hcat"
      | "typed_vcat",
      args~,
    ) => compile_array_expr(value, args, ctx, ir, needs_value, in_tail_pos)
    @expr.Value::Expr(head="typed_hvcat" | "hvcat", args~) =>
      compile_hvcat_expr(value, args, ctx, ir, needs_value, in_tail_pos)
    @expr.Value::Expr(head="'", args=[base]) => {
      let call = @expr.Value::Expr(head="call", args=[
        @expr.Value::Sym("'"),
        base,
      ])
      compile_value(call, ctx, ir, needs_value, in_tail_pos)
    }
    @expr.Value::Expr(head="<:" | ">:" | "-->", args=[lhs, rhs]) =>
      compile_operator_call(value, lhs, rhs, ctx, ir, needs_value, in_tail_pos)
    @expr.Value::Expr(head="<:" | ">:" | "-->", args~) => {
      // 前缀形式只有一个操作数；`<:(a,)` 的 tuple 在 parser 中已展开。
      let op = match value {
        @expr.Value::Expr(head=h, ..) => h
        _ => "<:"
      }
      let call_args : Array[@expr.Value] = [@expr.Value::Sym(op)]
      for arg in args {
        call_args.push(arg)
      }
      compile_call(call_args, ctx, ir, needs_value, in_tail_pos)
    }
    @expr.Value::Expr(head="comparison", args~) =>
      compile_comparison(args, ctx, ir, needs_value, in_tail_pos)
    @expr.Value::Expr(head="&&" | "||", ..) =>
      compile_short_circuit(value, ctx, ir, needs_value, in_tail_pos)
    @expr.Value::Expr(head=h, ..) if h == ".&&" || h == ".||" =>
      compile_broadcast_expr(value, ctx, ir, needs_value, in_tail_pos)
    @expr.Value::Expr(head="macro", args=[name]) =>
      match name {
        @expr.Value::Sym(text) =>
          compile_function_declaration(
            "@" + text,
            ctx,
            ir,
            needs_value,
            in_tail_pos,
          )
        _ => None
      }
    @expr.Value::Expr(head="macro", args=[sig, body]) =>
      compile_macro_definition(
        sig, body, value, ctx, ir, needs_value, in_tail_pos,
      )
    @expr.Value::Expr(head="function", args=[@expr.Value::Sym(name)]) =>
      if ctx.lookup_slot(name) is Some(_) {
        compile_local_function_declaration(
          name, ctx, ir, needs_value, in_tail_pos,
        )
      } else {
        compile_function_declaration(name, ctx, ir, needs_value, in_tail_pos)
      }
    @expr.Value::Expr(head="->", args=[param, body]) =>
      compile_arrow_function(
        param, body, value, ctx, ir, needs_value, in_tail_pos,
      )
    @expr.Value::Expr(head="do", args=[call_expr, closure_expr]) =>
      compile_do_block(
        call_expr, closure_expr, ctx, ir, needs_value, in_tail_pos,
      )
    @expr.Value::Expr(head="function", args=[sig, body]) if function_name(sig)
      is None &&
      function_call_signature(sig) is None =>
      compile_anonymous_function(
        sig, body, value, ctx, ir, needs_value, in_tail_pos,
      )
    @expr.Value::Expr(head="function", args=[sig, body]) =>
      if ctx.in_hard_scope() &&
        function_name(sig) is Some(name) &&
        ctx.lookup_slot(name) is Some(_) &&
        keyword_parameters(sig).is_empty() {
        compile_named_local_function(
          sig, body, value, ctx, ir, needs_value, in_tail_pos,
        )
      } else {
        match function_name(sig) {
          Some(binding_name) => ctx.note_codeinfo_function_binding(binding_name)
          None => ()
        }
        compile_function_definition(
          sig,
          body,
          value,
          ctx,
          ir,
          needs_value,
          in_tail_pos,
          outer_ctx=Some(ctx),
          captured_boxes=true,
        )
      }
    @expr.Value::Expr(head="=", args=[sig, body]) if function_call_signature(
        sig,
      )
      is Some(_) =>
      compile_function_definition(
        sig,
        body,
        value,
        ctx,
        ir,
        needs_value,
        in_tail_pos,
        outer_ctx=Some(ctx),
        captured_boxes=true,
      )
    @expr.Value::Expr(head="=", args=[lhs, rhs]) =>
      match rhs {
        @expr.Value::Expr(head="=", ..) if !is_function_definition(rhs) =>
          compile_assignment_chain(lhs, rhs, ctx, ir, needs_value, in_tail_pos)
        _ => compile_assignment(lhs, rhs, ctx, ir, needs_value, in_tail_pos)
      }
    @expr.Value::Expr(head="return", args=[value]) =>
      compile_return(value, ctx, ir)
    @expr.Value::Return(value) => compile_return(value, ctx, ir)
    @expr.Value::Expr(head="let", args=[bindings, body]) =>
      compile_let(bindings, body, ctx, ir, needs_value, in_tail_pos)
    @expr.Value::Expr(head="generator_let", args=[bindings, body]) =>
      compile_let(
        bindings,
        body,
        ctx,
        ir,
        needs_value,
        in_tail_pos,
        box_bindings=false,
      )
    @expr.Value::Expr(head="const", args=[inner]) =>
      compile_const_declaration(inner, ctx, ir, needs_value, in_tail_pos)
    @expr.Value::Expr(head="local", args~) => {
      for arg in args {
        declare_binding(arg, ctx, false)
      }
      // 预扫描已知的嵌套赋值；Box 初始化在下方赋值编译时插入。
      let nested_assigned : Array[String] = []
      collect_nested_closure_assigned_names(value, nested_assigned)
      for name in nested_assigned {
        match ctx.lookup_slot(name) {
          Some(id) if !ctx.slot_argument.get(id).unwrap_or(false) =>
            ctx.closure_boxed_ids.set(id, true)
          _ => ()
        }
      }
      compile_local_declarations(args, ctx, ir, needs_value, in_tail_pos)
    }
    @expr.Value::Expr(head="global", args~) =>
      compile_global_declarations(args, ctx, ir, needs_value, in_tail_pos)
    @expr.Value::Expr(head="import", args~) =>
      compile_import_or_using(false, args, ctx, ir, needs_value, in_tail_pos)
    @expr.Value::Expr(head="using", args~) =>
      compile_import_or_using(true, args, ctx, ir, needs_value, in_tail_pos)
    @expr.Value::Expr(head="export", args~) =>
      compile_public_declaration(true, args, ctx, ir, needs_value, in_tail_pos)
    @expr.Value::Expr(head="public", args~) =>
      compile_public_declaration(false, args, ctx, ir, needs_value, in_tail_pos)
    @expr.Value::Expr(head="macrocall", args=macro_args) if macro_name_is(
        macro_args, "@__dot__",
      ) =>
      match macro_payload(macro_args).get(0) {
        Some(@expr.Value::Sym(_)) =>
          compile_value(
            macro_payload(macro_args)[0],
            ctx,
            ir,
            needs_value,
            in_tail_pos,
          )
        _ => None
      }
    @expr.Value::Expr(head="macrocall", args=macro_args) if macro_name_is(
        macro_args, "@legacy_quote_to_syntax",
      ) &&
      ctx.in_function_method &&
      ctx.function_name.has_prefix("@") =>
      compile_macro_quote(
        macro_payload(macro_args),
        ctx,
        ir,
        needs_value,
        in_tail_pos,
      )
    @expr.Value::Expr(head="macrocall", args=macro_args) if macro_name_is(
        macro_args, "@assert",
      ) => compile_assert_macro(macro_args, ctx, ir, needs_value, in_tail_pos)
    @expr.Value::Expr(head="macrocall", args=macro_args) if macro_name_is(
        macro_args, "@nospecialize",
      ) =>
      compile_nospecialize_macro(macro_args, ctx, ir, needs_value, in_tail_pos)
    @expr.Value::Expr(head="macrocall", args=macro_args) if macro_name_is(
        macro_args, "@overlay",
      ) &&
      macro_payload(macro_args).length() == 2 =>
      compile_overlay_macro(
        macro_payload(macro_args),
        ctx,
        ir,
        needs_value,
        in_tail_pos,
      )
    @expr.Value::Expr(head="macrocall", args=macro_args) if macro_name_is(
        macro_args, "@cmd",
      ) => compile_cmd_macro(macro_args, ctx, ir, needs_value, in_tail_pos)
    @expr.Value::Expr(head="macrocall", args=macro_args) if macro_name_is(
        macro_args, "@generated",
      ) &&
      macro_payload(macro_args).length() == 1 =>
      compile_generated_macro(
        macro_args,
        ctx,
        ir,
        needs_value,
        in_tail_pos,
        outer_ctx=Some(ctx),
        captured_boxes=true,
      )
    @expr.Value::Expr(head="meta", args=[@expr.Value::Sym(name)]) => {
      ir.statements.push(
        SyntaxTree::node("meta", [SyntaxTree::leaf("symbol", value=name)]),
      )
      None
    }
    @expr.Value::Expr(head="generated_return", args=[value]) => {
      compile_generated_return(value, ctx, ir)
      None
    }
    @expr.Value::Expr(
      head="generated_interpolate",
      args=[prefix, gen_value, suffix],
    ) => {
      compile_generated_interpolate(prefix, gen_value, suffix, ctx, ir)
      None
    }
    @expr.Value::Expr(
      head="macrocall",
      args=[@expr.Value::Sym("@islocal"), _, target],
    ) => compile_islocal(target, ctx, ir, needs_value, in_tail_pos)
    @expr.Value::Expr(
      head="macrocall",
      args=[@expr.Value::Sym("@islocal"), target],
    ) => compile_islocal(target, ctx, ir, needs_value, in_tail_pos)
    @expr.Value::Expr(head="macrocall", args=macro_args) if (
        macro_name_is(macro_args, "@isdefined") ||
        macro_name_is(macro_args, "Base.@isdefined")
      ) &&
      macro_payload(macro_args).length() == 1 =>
      compile_isdefined(
        macro_payload(macro_args)[0],
        ctx,
        ir,
        needs_value,
        in_tail_pos,
      )
    @expr.Value::Expr(head="isdefined", args=[target]) =>
      compile_isdefined(target, ctx, ir, needs_value, in_tail_pos)
    @expr.Value::Expr(head="macrocall", args=macro_args) if macro_name_is(
        macro_args, "@opaque",
      ) =>
      compile_opaque_closure(
        macro_payload(macro_args),
        ctx,
        ir,
        needs_value,
        in_tail_pos,
      )
    @expr.Value::Expr(head="macrocall", args=macro_args) if macro_is_symbolic_goto(
        macro_args,
      ) => compile_symbolic_goto(macro_args, ctx, ir)
    @expr.Value::Expr(head="macrocall", args=macro_args) if macro_is_symbolic_label(
        macro_args,
      ) => compile_symbolic_label(macro_args, ctx, ir, needs_value, in_tail_pos)
    @expr.Value::Expr(head="macrocall", args=macro_args) if macro_name_is(
        macro_args, "@show",
      ) => compile_show_macro(macro_args, ctx, ir, needs_value, in_tail_pos)
    @expr.Value::Expr(head="macrocall", args=macro_args) if macro_name_is(
        macro_args, "@doc",
      ) => compile_doc_macro(macro_args, ctx, ir, needs_value, in_tail_pos)
    @expr.Value::Expr(head="macrocall", args=macro_args) if macro_name_is(
        macro_args, "@enum",
      ) => compile_enum_macro(macro_args, ctx, ir, needs_value, in_tail_pos)
    @expr.Value::Expr(head="macrocall", args=macro_args) if macro_name_is(
        macro_args, "@eval",
      ) => compile_at_eval(macro_args, ctx, ir, needs_value, in_tail_pos)
    @expr.Value::Expr(head="macrocall", args=macro_args) if macro_name_is(
        macro_args, "@cfunction",
      ) => compile_cfunction(macro_args, ctx, ir, needs_value, in_tail_pos)
    @expr.Value::Expr(head="macrocall", args=macro_args) if macro_name_is(
        macro_args, "@ccall",
      ) => compile_at_ccall(macro_args, ctx, ir, needs_value, in_tail_pos)
    @expr.Value::Expr(head="macrocall", args=macro_args) if macro_name_is(
        macro_args, "@preserve",
      ) => compile_gc_preserve(macro_args, ctx, ir, needs_value, in_tail_pos)
    @expr.Value::Expr(head="macrocall", args=macro_args) if macro_is_aliasscope(
        macro_args,
      ) => compile_aliasscope(macro_args, ctx, ir, needs_value, in_tail_pos)
    @expr.Value::Expr(head="macrocall", args=[@expr.Value::Sym("@locals"), _]) =>
      compile_locals(ctx, ir, needs_value, in_tail_pos)
    @expr.Value::Expr(head="macrocall", args=[@expr.Value::Sym("@locals")]) =>
      compile_locals(ctx, ir, needs_value, in_tail_pos)
    @expr.Value::Expr(head=".", args~) if dot_is_broadcast_function(args) => {
      let op = match args[0] {
        @expr.Value::Sym(name) => "." + name
        _ => "."
      }
      compile_broadcast_function(op, ctx, ir, needs_value, in_tail_pos)
    }
    @expr.Value::Expr(head=".", args=[_, @expr.Value::Expr(head="tuple", ..)]) =>
      compile_broadcast_expr(value, ctx, ir, needs_value, in_tail_pos)
    @expr.Value::Expr(head="where", ..) | @expr.Value::Expr(head="curly", ..) => {
      let result = compile_type_expression(value, ctx, ir)
      finish_value_expression(result, ctx, ir, needs_value, in_tail_pos)
    }
    @expr.Value::Expr(head="abstract", args=[spec]) =>
      compile_abstract_type(spec, ctx, ir, needs_value, in_tail_pos)
    @expr.Value::Expr(head="primitive", args=[spec, size]) =>
      compile_primitive_type(spec, size, ctx, ir, needs_value, in_tail_pos)
    @expr.Value::Expr(head="struct", args~) =>
      compile_struct_definition(args, ctx, ir, needs_value, in_tail_pos)
    @expr.Value::Expr(head="typegroup", args=[body]) =>
      compile_typegroup_definition(body, ctx, ir, needs_value, in_tail_pos)
    @expr.Value::Expr(head="generator", args=[body, .. specs]) =>
      compile_generator(body, specs, ctx, ir, needs_value, in_tail_pos)
    @expr.Value::Expr(head="flatten", args=[inner]) => {
      let value = compile_value(inner, ctx, ir, true, false).unwrap_or(
        SyntaxTree::leaf("nothing"),
      )
      let value = emit_tmp(ctx, ir, value)
      finish_value_expression(
        top_call("Flatten", [value]),
        ctx,
        ir,
        needs_value,
        in_tail_pos,
      )
    }
    @expr.Value::Expr(head="comprehension", args=[generator]) => {
      let value = compile_value(generator, ctx, ir, true, false).unwrap_or(
        SyntaxTree::leaf("nothing"),
      )
      let value = emit_tmp(ctx, ir, value)
      finish_value_expression(
        top_call("collect", [value]),
        ctx,
        ir,
        needs_value,
        in_tail_pos,
      )
    }
    @expr.Value::Expr(head="typed_comprehension", args=[ty, generator]) =>
      compile_typed_comprehension(
        ty, generator, ctx, ir, needs_value, in_tail_pos,
      )
    @expr.Value::Sym(name) if name == "new" =>
      finish_value_expression(
        SyntaxTree::leaf("core", value="new"),
        ctx,
        ir,
        needs_value,
        in_tail_pos,
      )
    @expr.Value::Expr(head="new", args~) =>
      finish_value_expression(
        SyntaxTree::node("new", compile_args(args, ctx, ir)),
        ctx,
        ir,
        needs_value,
        in_tail_pos,
      )
    @expr.Value::Expr(head="copyast_inert", args=[quoted]) => {
      let text = legacy_quote_repr(quoted)
      let inert = SyntaxTree::leaf("inert", value=text)
      inert.literal = Some(quoted)
      finish_value_expression(
        SyntaxTree::node("copyast", [inert]),
        ctx,
        ir,
        needs_value,
        in_tail_pos,
      )
    }
    @expr.Value::Expr(head="quote", args=quote_children) =>
      if quote_children.length() == 1 {
        compile_quote(quote_children[0], ctx, ir, needs_value, in_tail_pos)
      } else {
        compile_value(
          @expr.Value::Expr(head="block", args=quote_children),
          ctx,
          ir,
          needs_value,
          in_tail_pos,
        )
      }
    @expr.Value::Quote(child) =>
      compile_quote(child, ctx, ir, needs_value, in_tail_pos)
    @expr.Value::Expr(head=".", args=[base, name]) =>
      compile_getproperty(base, name, ctx, ir, needs_value, in_tail_pos)
    @expr.Value::Expr(head=".=", args=[lhs, rhs]) =>
      compile_broadcast_assignment(lhs, rhs, ctx, ir, needs_value, in_tail_pos)
    @expr.Value::Expr(head="ref", args~) =>
      compile_ref(args, ctx, ir, needs_value, in_tail_pos)
    @expr.Value::Expr(head="if", args=[cond, then_body, else_body]) =>
      compile_if(
        cond,
        then_body,
        Some(else_body),
        ctx,
        ir,
        needs_value,
        in_tail_pos,
      )
    @expr.Value::Expr(head="if", args=[cond, then_body]) =>
      compile_if(cond, then_body, None, ctx, ir, needs_value, in_tail_pos)
    @expr.Value::Expr(head="elseif", args~) if args.length() >= 2 => {
      let cond = args[0]
      let then_body = args[1]
      let else_body : @expr.Value? = if args.length() == 2 {
        None
      } else if args.length() == 3 {
        Some(args[2])
      } else {
        Some(@expr.Value::Expr(head="elseif", args=args[2:].to_owned()))
      }
      compile_if(cond, then_body, else_body, ctx, ir, needs_value, in_tail_pos)
    }
    @expr.Value::Expr(head="try", args~) if args.length() >= 3 =>
      compile_try(args, ctx, ir, needs_value, in_tail_pos)
    @expr.Value::Expr(head="while", args=[cond, body]) =>
      compile_while(cond, body, ctx, ir, needs_value, in_tail_pos)
    @expr.Value::Expr(head="for", args=[iterspec, body]) =>
      compile_for(
        iterspec,
        body,
        ctx,
        ir,
        needs_value,
        in_tail_pos,
        emit_result=needs_value || in_tail_pos,
      )
    @expr.Value::Expr(
      head="for_copied"
      | "typed_comprehension_for_copied",
      args=[iterspec, body, @expr.Value::Vector(names)],
    ) =>
      compile_for(
        iterspec,
        body,
        ctx,
        ir,
        needs_value,
        in_tail_pos,
        copied_vars=names,
        emit_result=needs_value || in_tail_pos,
        typed_comprehension_body=value
          is @expr.Value::Expr(head="typed_comprehension_for_copied", ..),
      )
    @expr.Value::Sym("break") => compile_break(ctx, ir)
    @expr.Value::Sym("continue") => compile_continue(ctx, ir)
    @expr.Value::Expr(head="break", args~) => compile_break_value(args, ctx, ir)
    @expr.Value::Expr(head="continue", ..) => compile_continue(ctx, ir)
    @expr.Value::Expr(head="block", args~) =>
      compile_block(args, ctx, ir, needs_value, in_tail_pos)
    @expr.Value::Expr(head="required_keyword", args=[@expr.Value::Sym(name)]) => {
      let err = emit_tmp(
        ctx,
        ir,
        core_call("UndefKeywordError", [symbol_node(name)]),
      )
      let thrown = SyntaxTree::node("call", [
        SyntaxTree::leaf("core", value="throw"),
        err,
      ])
      finish_value_expression(thrown, ctx, ir, needs_value, in_tail_pos)
    }
    @expr.Value::Expr(head="lowered_atom", args=[@expr.Value::Sym(text)]) =>
      finish_value_expression(
        SyntaxTree::leaf("value", value=text),
        ctx,
        ir,
        needs_value,
        in_tail_pos,
      )
    _ => {
      record_unsupported_lowering(value, ctx)
      None
    }
  }
}

///|
fn compile_type_assert(
  value : @expr.Value,
  ty : @expr.Value,
  ctx : LoweringContext,
  ir : LinearIR,
  needs_value : Bool,
  in_tail_pos : Bool,
) -> SyntaxTree? {
  let value_node = compile_value(value, ctx, ir, true, false).unwrap_or(
    SyntaxTree::leaf("nothing"),
  )
  let value_arg = if value_node.head == "slot" {
    value_node
  } else if is_valid_body_argument(ctx, value_node) {
    value_node
  } else {
    emit_tmp(ctx, ir, value_node)
  }
  let type_node = compile_type_expression(ty, ctx, ir)
  let type_arg = match ty {
    @expr.Value::Expr(head="if", ..) | @expr.Value::Expr(head="elseif", ..) if type_node.head ==
      "slot" => emit_tmp(ctx, ir, type_node)
    _ =>
      if type_node.head == "ssavalue" || is_valid_body_argument(ctx, type_node) {
        type_node
      } else {
        emit_tmp(ctx, ir, type_node)
      }
  }
  finish_value_expression(
    core_call("typeassert", [value_arg, type_arg]),
    ctx,
    ir,
    needs_value,
    in_tail_pos,
  )
}

///|
fn compile_args(
  args : Array[@expr.Value],
  ctx : LoweringContext,
  ir : LinearIR,
  first_positional_override~ : SyntaxTree? = None,
  argument_overrides~ : Map[Int32, SyntaxTree]? = None,
) -> Array[SyntaxTree] {
  let compiled : Array[SyntaxTree] = []
  let mut inserted_override = false
  let mut saw_keyword = false
  // 对应 JuliaLowering `compile_args`：只有全部参数都是简单参数时，
  // 多次赋值的 slot 才能直接作为 call 参数；否则先复制到 SSA，保证
  // 从左到右的求值语义。
  let mut all_simple = true
  for arg in args {
    let simple = match arg {
      @expr.Value::Expr(head="parameters", ..) => true
      _ => expression_is_simple_arg(arg)
    }
    if !simple {
      all_simple = false
    }
  }
  for arg_index in 0..<args.length() {
    let arg = args[arg_index]
    let is_positional = match arg {
      @expr.Value::Expr(head="parameters", args=params) => {
        if params.length() > 0 {
          saw_keyword = true
        }
        false
      }
      @expr.Value::Expr(head="kw", ..) => {
        saw_keyword = true
        true
      }
      _ => true
    }
    if arg_index > 0 && is_positional && !inserted_override {
      match first_positional_override {
        Some(node) => {
          if node.head == "ssavalue" || is_valid_body_argument(ctx, node) {
            compiled.push(node)
          } else {
            compiled.push(emit_tmp(ctx, ir, node))
          }
          inserted_override = true
        }
        None => ()
      }
    }
    if !is_positional && !saw_keyword {
      continue
    }
    let value = match argument_overrides {
      Some(overrides) =>
        match overrides.get(arg_index) {
          Some(node) => node
          None =>
            compile_value(arg, ctx, ir, true, false).unwrap_or(
              SyntaxTree::leaf("nothing"),
            )
        }
      None =>
        compile_value(arg, ctx, ir, true, false).unwrap_or(
          SyntaxTree::leaf("nothing"),
        )
    }
    if is_valid_body_argument(ctx, value) &&
      call_arg_is_const_read(ctx, value, all_simple~) {
      compiled.push(value)
    } else if value.head == "ssavalue" {
      compiled.push(value)
    } else {
      compiled.push(emit_tmp(ctx, ir, value))
    }
  }
  compiled
}

///|
/// JuliaLowering `is_const_read_arg`：参数 slot 恒视为单次赋值；普通
/// local 只有在本语句之前恰好赋值一次时，才可跨越可能有副作用的调用
/// 直接读取。`all_simple` 时所有参数都无副作用，可放宽。
fn call_arg_is_const_read(
  ctx : LoweringContext,
  value : SyntaxTree,
  all_simple~ : Bool,
) -> Bool {
  if value.head != "slot" {
    return true
  }
  let name = match value.value.unwrap_or("").split("/").to_array().last() {
    Some(name) => name.to_owned()
    None => ""
  }
  let id = ctx.slot_ids.get(name).unwrap_or(slot_id_of(value))
  let assignments = match ctx.binding_info_for_node(value) {
    Some(binding) if binding.is_assigned =>
      if binding.is_assigned_once {
        1
      } else {
        2
      }
    _ => ctx.slot_assignment_count.get(id).unwrap_or(0)
  }
  let is_remapped = ctx.slot_is_remapped_argument.get(id).unwrap_or(false)
  let is_parameter = ctx.slot_argument.get(id).unwrap_or(false) && !is_remapped
  if is_remapped || (!is_parameter && assignments > 1) {
    return false
  }
  all_simple || is_parameter || assignments <= 1
}

///|
fn expression_is_simple_arg(value : @expr.Value) -> Bool {
  match value {
    @expr.Value::Sym(_)
    | @expr.Value::Global(..)
    | @expr.Value::Int64(_)
    | @expr.Value::Int32(_)
    | @expr.Value::Int16(_)
    | @expr.Value::Int8(_)
    | @expr.Value::UInt64(_)
    | @expr.Value::UInt32(_)
    | @expr.Value::UInt16(_)
    | @expr.Value::UInt8(_)
    | @expr.Value::Float64(_)
    | @expr.Value::Float32(_)
    | @expr.Value::Bool(_)
    | @expr.Value::Char(_)
    | @expr.Value::Str(_)
    | @expr.Value::Nothing
    | @expr.Value::Quote(_) => true
    _ => false
  }
}

///|
fn finish_value_expression(
  node : SyntaxTree,
  ctx : LoweringContext,
  ir : LinearIR,
  needs_value : Bool,
  in_tail_pos : Bool,
) -> SyntaxTree? {
  if in_tail_pos {
    emit_return_value(ctx, ir, node)
    None
  } else if needs_value {
    Some(node)
  } else {
    ir.statements.push(node)
    None
  }
}

///|
fn new_call_type_args(callee : @expr.Value) -> Array[@expr.Value]?? {
  match callee {
    @expr.Value::Sym("new") => Some(None)
    @expr.Value::Expr(head="curly", args=all_args) if all_args.length() >= 1 &&
      all_args[0] is @expr.Value::Sym("new") =>
      Some(Some(all_args[1:].to_owned()))
    _ => None
  }
}

///|
/// 对应 JuliaLowering `rewrite_ctor`/`_new_call_convert_arg`：
/// `new` 的第一个 IR 参数是完整 struct 类型，逐字段转换在构造前完成；
/// 带 splat 时先打包 tuple，全 Any 字段走 `splatnew`，否则检查长度并
/// 按 fieldtype 转换。
fn compile_new_call(
  args : Array[@expr.Value],
  ctx : LoweringContext,
  ir : LinearIR,
  needs_value : Bool,
  in_tail_pos : Bool,
) -> SyntaxTree? {
  let curly_args = match new_call_type_args(args[0]) {
    Some(value) => value
    None => None
  }
  let call_args = args[1:].to_owned()
  let has_splat = call_args.any(fn(arg) -> Bool {
    arg is @expr.Value::Expr(head="...", ..)
  })
  let global_type = global_node(ctx, ctx.ctor_struct_name)
  let struct_type = if curly_args is Some(type_args) {
    let base = emit_tmp(ctx, ir, global_type)
    let type_nodes : Array[SyntaxTree] = [base]
    for arg in type_args {
      let node = compile_type_expression(arg, ctx, ir)
      type_nodes.push(
        if node.head == "ssavalue" || is_valid_body_argument(ctx, node) {
          node
        } else {
          emit_tmp(ctx, ir, node)
        },
      )
    }
    emit_tmp(ctx, ir, core_call("apply_type", type_nodes))
  } else if ctx.ctor_self_available {
    match ctx.lookup_slot("#ctor-self#") {
      Some(id) => ctx.slot_ref("#ctor-self#", id)
      None => SyntaxTree::leaf("nothing")
    }
  } else {
    global_type
  }
  let fields_all_any = ctx.ctor_field_types.all(fn(ty) -> Bool {
    ty is @expr.Value::Sym("Any")
  })
  if struct_type.head == "slot" {
    ctx.mark_slot_read(slot_id_of(struct_type))
  }
  // 非 splat 与全 Any 的 splatnew 先求值完整类型；typed splat 在
  // 参数个数检查后才求值类型。
  let struct_type_arg = if struct_type.head == "ssavalue" ||
    (has_splat && !fields_all_any) {
    struct_type
  } else {
    emit_tmp(ctx, ir, struct_type)
  }
  let result = if has_splat {
    compile_new_splat_call(call_args, struct_type_arg, ctx, ir)
  } else {
    let converted_args : Array[SyntaxTree] = [struct_type_arg]
    for i in 0..<call_args.length() {
      let field_type = ctx.ctor_field_types
        .get(i)
        .unwrap_or(@expr.Value::Sym("Any"))
      let actual_type = if field_type is @expr.Value::Sym("Any") {
        None
      } else {
        Some(
          emit_tmp(
            ctx,
            ir,
            core_call("fieldtype", [
              struct_type_arg,
              SyntaxTree::leaf("value", value=(i + 1).to_string()),
            ]),
          ),
        )
      }
      let value = compile_value(call_args[i], ctx, ir, true, false).unwrap_or(
        SyntaxTree::leaf("nothing"),
      )
      let value_arg = if is_valid_body_argument(ctx, value) ||
        (actual_type is Some(_) && value.head == "call") {
        value
      } else {
        emit_tmp(ctx, ir, value)
      }
      converted_args.push(
        convert_new_field_arg(actual_type, value_arg, ctx, ir),
      )
    }
    SyntaxTree::node("new", converted_args)
  }
  finish_value_expression(result, ctx, ir, needs_value, in_tail_pos)
}

///|
fn convert_new_field_arg(
  actual_type : SyntaxTree?,
  value : SyntaxTree,
  ctx : LoweringContext,
  ir : LinearIR,
) -> SyntaxTree {
  match actual_type {
    None => value
    Some(type_arg) => convert_new_value(type_arg, value, ctx, ir)
  }
}

///|
fn convert_new_value(
  type_arg : SyntaxTree,
  value : SyntaxTree,
  ctx : LoweringContext,
  ir : LinearIR,
) -> SyntaxTree {
  let tmp = ctx.new_named_internal_slot("")
  let id = slot_id_of(tmp)
  // 标记为构造器字段转换槽，供 slot header 排在普通局部之前。
  ctx.set_slot_type(id, @expr.Value::Sym("#convert_tmp"))
  if !ctx.ctor_convert_temp_ids.contains(id) {
    ctx.ctor_convert_temp_ids.push(id)
  }
  if !ctx.new_splat_conversion {
    ctx.ctor_new_temps.push(tmp)
  }
  ctx.mark_slot_read(id)
  let initial = if is_valid_local_rvalue(value) {
    value
  } else {
    emit_tmp(ctx, ir, value)
  }
  ir.statements.push(SyntaxTree::node("=", [tmp, initial]))
  ctx.mark_slot_defined(id)
  let isa = emit_tmp(ctx, ir, core_call("isa", [tmp, type_arg]))
  let convert_label = ctx.fresh_label()
  let done_label = ctx.fresh_label()
  ir.statements.push(
    SyntaxTree::labeled_node("gotoifnot", convert_label.to_string(), [isa]),
  )
  ir.statements.push(
    SyntaxTree::labeled_node("goto", done_label.to_string(), []),
  )
  ir.statements.push(
    SyntaxTree::labeled_node("label", convert_label.to_string(), []),
  )
  let converted = top_call("convert", [type_arg, tmp])
  ir.statements.push(SyntaxTree::node("=", [tmp, converted]))
  ir.statements.push(
    SyntaxTree::labeled_node("label", done_label.to_string(), []),
  )
  if ctx.new_splat_conversion {
    tmp
  } else {
    emit_tmp(ctx, ir, tmp)
  }
}

///|
fn compile_new_splat_call(
  call_args : Array[@expr.Value],
  struct_type : SyntaxTree,
  ctx : LoweringContext,
  ir : LinearIR,
) -> SyntaxTree {
  let splat_args : Array[SplatArg] = []
  for arg in call_args {
    splat_args.push(SplatArg::Source(arg))
  }
  let tuple_value = lower_splat_apply(
    SyntaxTree::leaf("core", value="tuple"),
    splat_args,
    ctx,
    ir,
    emit_result=false,
  )
  let tuple_arg = if tuple_value.head == "ssavalue" {
    tuple_value
  } else {
    emit_tmp(ctx, ir, tuple_value)
  }
  let all_any = ctx.ctor_field_types.all(fn(ty) -> Bool {
    ty is @expr.Value::Sym("Any")
  })
  if all_any {
    return SyntaxTree::node("splatnew", [struct_type, tuple_arg])
  }
  let n_fields = ctx.ctor_field_types.length()
  let n_args = emit_tmp(ctx, ir, core_call("nfields", [tuple_arg]))
  emit_new_arity_check(n_args, n_fields, true, ctx, ir)
  emit_new_arity_check(n_args, n_fields, false, ctx, ir)
  let struct_type = emit_tmp(ctx, ir, struct_type)
  let converted_args : Array[SyntaxTree] = [struct_type]
  ctx.new_splat_conversion = true
  for i in 0..<n_fields {
    let field_type = ctx.ctor_field_types
      .get(i)
      .unwrap_or(@expr.Value::Sym("Any"))
    let actual_type = emit_tmp(
      ctx,
      ir,
      core_call("fieldtype", [
        struct_type,
        SyntaxTree::leaf("value", value=(i + 1).to_string()),
      ]),
    )
    let value = core_call("getfield", [
      tuple_arg,
      SyntaxTree::leaf("value", value=(i + 1).to_string()),
    ])
    let converted = convert_new_value(actual_type, value, ctx, ir)
    converted_args.push(emit_tmp(ctx, ir, converted))
    ignore(field_type)
  }
  SyntaxTree::node("new", converted_args)
}

///|
fn emit_new_arity_check(
  n_args : SyntaxTree,
  n_fields : Int32,
  too_few : Bool,
  ctx : LoweringContext,
  ir : LinearIR,
) -> Unit {
  let comparison = if too_few {
    top_call("ult_int", [
      n_args,
      SyntaxTree::leaf("value", value=n_fields.to_string()),
    ])
  } else {
    top_call("ult_int", [
      SyntaxTree::leaf("value", value=n_fields.to_string()),
      n_args,
    ])
  }
  let condition = emit_tmp(ctx, ir, comparison)
  let done = ctx.fresh_label()
  ir.statements.push(
    SyntaxTree::labeled_node("gotoifnot", done.to_string(), [condition]),
  )
  let desc = if too_few { "few" } else { "many" }
  let message = "too " +
    desc +
    " arguments in `new` (expected " +
    n_fields.to_string() +
    ")"
  let error = emit_tmp(
    ctx,
    ir,
    top_call("ArgumentError", [
      SyntaxTree::leaf("value", value=json_quote(message)),
    ]),
  )
  ir.statements.push(core_call("throw", [error]))
  ir.statements.push(SyntaxTree::labeled_node("label", done.to_string(), []))
}

///|
fn compile_call(
  args : Array[@expr.Value],
  ctx : LoweringContext,
  ir : LinearIR,
  needs_value : Bool,
  in_tail_pos : Bool,
) -> SyntaxTree? {
  match args.get(0) {
    Some(@expr.Value::Sym(name)) if !ctx.closure_capture_fields.contains(name) =>
      ctx.mark_slot_called(name)
    _ => ()
  }
  let compiled = compile_args(args, ctx, ir)
  finish_value_expression(
    SyntaxTree::node("call", compiled),
    ctx,
    ir,
    needs_value,
    in_tail_pos,
  )
}

///|
fn compile_tuple(
  args : Array[@expr.Value],
  ctx : LoweringContext,
  ir : LinearIR,
  needs_value : Bool,
  in_tail_pos : Bool,
) -> SyntaxTree? {
  let compiled = compile_args(args, ctx, ir)
  finish_value_expression(
    core_call("tuple", compiled),
    ctx,
    ir,
    needs_value,
    in_tail_pos,
  )
}

///|
fn compile_getproperty(
  base : @expr.Value,
  name : @expr.Value,
  ctx : LoweringContext,
  ir : LinearIR,
  needs_value : Bool,
  in_tail_pos : Bool,
) -> SyntaxTree? {
  match name {
    @expr.Value::Expr(head="$", ..)
    | @expr.Value::Quote(@expr.Value::Expr(head="$", ..)) =>
      return compile_getproperty_interpolated(
        base, name, ctx, ir, needs_value, in_tail_pos,
      )
    _ => ()
  }
  let (name_node, name_text) = match name {
    @expr.Value::Sym(s) => (symbol_node(s), s)
    @expr.Value::Quote(@expr.Value::Sym(s)) => (symbol_node(s), s)
    @expr.Value::Quote(@expr.Value::Str(s)) =>
      (SyntaxTree::leaf("inert", value=json_quote(s)), s)
    @expr.Value::Str(s) => (SyntaxTree::leaf("inert", value=json_quote(s)), s)
    _ => {
      let text = @expr.serialize(name)
      (SyntaxTree::leaf("inert", value=text), text)
    }
  }
  ignore(name_text)
  let base_value = compile_value(base, ctx, ir, true, false)
  let base_node = match base_value {
    Some(node) =>
      if is_valid_body_argument(ctx, node) {
        node
      } else {
        emit_tmp(ctx, ir, node)
      }
    None => SyntaxTree::leaf("nothing")
  }
  let getproperty = SyntaxTree::leaf("top", value="getproperty")
  finish_value_expression(
    SyntaxTree::node("call", [getproperty, base_node, name_node]),
    ctx,
    ir,
    needs_value,
    in_tail_pos,
  )
}

///|
fn compile_getproperty_interpolated(
  base : @expr.Value,
  name : @expr.Value,
  ctx : LoweringContext,
  ir : LinearIR,
  needs_value : Bool,
  in_tail_pos : Bool,
) -> SyntaxTree? {
  let base_value = compile_value(base, ctx, ir, true, false).unwrap_or(
    SyntaxTree::leaf("nothing"),
  )
  let base_node = if is_valid_body_argument(ctx, base_value) {
    base_value
  } else {
    emit_tmp(ctx, ir, base_value)
  }
  let inert_name = match name {
    @expr.Value::Quote(inner) =>
      SyntaxTree::node("inert", [source_ast_template(inner)])
    _ => SyntaxTree::node("inert", [source_ast_template(name)])
  }
  let getproperty = SyntaxTree::node("call", [
    SyntaxTree::leaf("top", value="getproperty"),
    base_node,
    inert_name,
  ])
  finish_value_expression(getproperty, ctx, ir, needs_value, in_tail_pos)
}

///|
fn without_line_values(value : @expr.Value) -> Array[@expr.Value] {
  let out : Array[@expr.Value] = []
  match value {
    @expr.Value::Expr(head="block", args~) =>
      for arg in args {
        match arg {
          @expr.Value::Line(..) => ()
          _ => out.push(arg)
        }
      }
    @expr.Value::Line(..) => ()
    _ => out.push(value)
  }
  out
}

///|
fn compile_condition(
  cond : @expr.Value,
  ctx : LoweringContext,
  ir : LinearIR,
) -> SyntaxTree {
  let value = match compile_value(cond, ctx, ir, true, false) {
    Some(node) => node
    None => SyntaxTree::leaf("nothing")
  }
  if is_valid_body_argument(ctx, value) {
    value
  } else {
    emit_tmp(ctx, ir, value)
  }
}

///|
fn compile_condition_branches(
  cond : @expr.Value,
  false_label : Int32,
  ctx : LoweringContext,
  ir : LinearIR,
) -> Unit {
  match cond {
    @expr.Value::Expr(head="block", args~) => {
      let stmts = without_line_values(@expr.Value::Expr(head="block", args~))
      for i in 0..<stmts.length() {
        if i + 1 == stmts.length() {
          compile_condition_branches(stmts[i], false_label, ctx, ir)
        } else {
          ignore(compile_value(stmts[i], ctx, ir, false, false))
        }
      }
    }
    @expr.Value::Expr(head="&&", args=[left, right]) => {
      compile_condition_branches(left, false_label, ctx, ir)
      compile_condition_branches(right, false_label, ctx, ir)
    }
    @expr.Value::Expr(head="||", args=[left, right]) => {
      let right_label = ctx.fresh_label()
      let done_label = ctx.fresh_label()
      compile_condition_branches(left, right_label, ctx, ir)
      ir.statements.push(
        SyntaxTree::labeled_node("goto", done_label.to_string(), []),
      )
      ir.statements.push(
        SyntaxTree::labeled_node("label", right_label.to_string(), []),
      )
      compile_condition_branches(right, false_label, ctx, ir)
      ir.statements.push(
        SyntaxTree::labeled_node("label", done_label.to_string(), []),
      )
    }
    _ => {
      let node = compile_condition(cond, ctx, ir)
      ir.statements.push(
        SyntaxTree::labeled_node("gotoifnot", false_label.to_string(), [node]),
      )
    }
  }
}

///|
fn compile_if(
  cond : @expr.Value,
  then_body : @expr.Value,
  else_body : @expr.Value?,
  ctx : LoweringContext,
  ir : LinearIR,
  needs_value : Bool,
  in_tail_pos : Bool,
) -> SyntaxTree? {
  let else_label = ctx.fresh_label()
  compile_condition_branches(cond, else_label, ctx, ir)
  if in_tail_pos {
    let then_stmts = without_line_values(then_body)
    if then_stmts.is_empty() {
      ir.statements.push(
        SyntaxTree::node("return", [SyntaxTree::leaf("nothing")]),
      )
    }
    for i in 0..<then_stmts.length() {
      let last = i == then_stmts.length() - 1
      ignore(compile_value(then_stmts[i], ctx, ir, last, last))
    }
    ir.statements.push(
      SyntaxTree::labeled_node("label", else_label.to_string(), []),
    )
    match else_body {
      Some(else_value) => {
        let else_stmts = without_line_values(else_value)
        for i in 0..<else_stmts.length() {
          let last = i == else_stmts.length() - 1
          ignore(compile_value(else_stmts[i], ctx, ir, last, last))
        }
      }
      None =>
        ir.statements.push(
          SyntaxTree::node("return", [SyntaxTree::leaf("nothing")]),
        )
    }
    return None
  }
  let result_slot = if needs_value {
    let slot = ctx.new_internal_slot()
    ctx.mark_slot_tail_temp(slot_id_of(slot))
    Some(slot)
  } else {
    None
  }
  compile_branch_body(then_body, ctx, ir, needs_value, result_slot)
  let end_label = ctx.fresh_label()
  if else_body is Some(_) || needs_value {
    ir.statements.push(
      SyntaxTree::labeled_node("goto", end_label.to_string(), []),
    )
  }
  ir.statements.push(
    SyntaxTree::labeled_node("label", else_label.to_string(), []),
  )
  match else_body {
    Some(else_value) =>
      compile_branch_body(else_value, ctx, ir, needs_value, result_slot)
    None =>
      if needs_value {
        store_branch_result(SyntaxTree::leaf("nothing"), result_slot, ctx, ir)
      }
  }
  if else_body is Some(_) || needs_value {
    ir.statements.push(
      SyntaxTree::labeled_node("label", end_label.to_string(), []),
    )
  }
  match result_slot {
    Some(slot) => Some(slot)
    None => None
  }
}

///|
fn compile_branch_body(
  body : @expr.Value,
  ctx : LoweringContext,
  ir : LinearIR,
  needs_value : Bool,
  result_slot : SyntaxTree?,
) -> Unit {
  let stmts = without_line_values(body)
  let mut last : SyntaxTree? = None
  for i in 0..<stmts.length() {
    let is_last = i == stmts.length() - 1
    last = compile_value(stmts[i], ctx, ir, needs_value && is_last, false)
  }
  if needs_value {
    let value = match last {
      Some(node) => node
      None => SyntaxTree::leaf("nothing")
    }
    store_branch_result(value, result_slot, ctx, ir)
  }
}

///|
fn store_branch_result(
  value : SyntaxTree,
  result_slot : SyntaxTree?,
  ctx : LoweringContext,
  ir : LinearIR,
) -> Unit {
  match result_slot {
    Some(slot) => {
      let rhs = if is_valid_local_rvalue(value) {
        value
      } else {
        emit_tmp(ctx, ir, value)
      }
      ir.statements.push(SyntaxTree::node("=", [slot, rhs]))
      match slot.value {
        Some(text) => ctx.mark_slot_defined_text(text)
        None => ()
      }
    }
    None => ()
  }
}

///|
fn compile_return(
  value : @expr.Value,
  ctx : LoweringContext,
  ir : LinearIR,
) -> SyntaxTree? {
  ignore(compile_value(value, ctx, ir, true, true))
  None
}

///|
fn canonical_binding_name(value : @expr.Value) -> String? {
  match value {
    @expr.Value::Sym(name) => if name == "_" { None } else { Some(name) }
    @expr.Value::Expr(head="::", args=[inner, _]) =>
      canonical_binding_name(inner)
    @expr.Value::Expr(head="...", args=[inner]) => canonical_binding_name(inner)
    @expr.Value::Expr(head="curly", args=[base, ..]) =>
      canonical_binding_name(base)
    @expr.Value::Expr(
      head="macrocall",
      args=[@expr.Value::Sym("@isdefined" | "@islocal"), _, target],
    ) => canonical_binding_name(target)
    @expr.Value::Expr(
      head="macrocall",
      args=[@expr.Value::Sym("@isdefined" | "@islocal"), target],
    ) => canonical_binding_name(target)
    _ => None
  }
}

///|
fn declare_binding(
  value : @expr.Value,
  ctx : LoweringContext,
  always_defined : Bool,
) -> Unit {
  match value {
    @expr.Value::Expr(head="=", args=[lhs, rhs]) => {
      declare_binding(lhs, ctx, always_defined)
      declare_binding(rhs, ctx, always_defined)
    }
    _ =>
      match value {
        @expr.Value::Expr(head="::", args=[inner, ty]) =>
          match canonical_binding_name(inner) {
            Some(name) => {
              let id = ctx.declare_slot(name, always_defined~)
              ctx.set_slot_type(id, ty)
            }
            None => ()
          }
        _ =>
          match canonical_binding_name(value) {
            Some(name) => ignore(ctx.declare_slot(name, always_defined~))
            None => ()
          }
      }
  }
}

///|
fn tuple_contains_nested(items : Array[@expr.Value]) -> Bool {
  for item in items {
    match item {
      @expr.Value::Expr(head="tuple", ..) => return true
      @expr.Value::Expr(head="...", args=[@expr.Value::Expr(head="tuple", ..)]) =>
        return true
      _ => ()
    }
  }
  false
}

///|
fn collect_destructuring_leaf_names(
  value : @expr.Value,
  names : Array[String],
) -> Unit {
  match value {
    @expr.Value::Expr(head="tuple", args~) =>
      for item in args {
        collect_destructuring_leaf_names(item, names)
      }
    @expr.Value::Expr(head="..." | "::", args=[inner, ..]) =>
      collect_destructuring_leaf_names(inner, names)
    @expr.Value::Sym(name) if name != "_" => names.push(name)
    _ => ()
  }
}

///|
fn count_destructuring_states(items : Array[@expr.Value]) -> Int32 {
  let mut count = if items.length() > 1 { 1 } else { 0 }
  for item in items {
    match item {
      @expr.Value::Expr(head="tuple", args=nested) =>
        count += count_destructuring_states(nested)
      @expr.Value::Expr(
        head="...",
        args=[@expr.Value::Expr(head="tuple", args=nested)],
      ) => count += count_destructuring_states(nested)
      _ => ()
    }
  }
  count
}

///|
fn string_lex_less(left : String, right : String) -> Bool {
  let common = if left.length() < right.length() {
    left.length()
  } else {
    right.length()
  }
  for i in 0..<common {
    let a = left.get_char(i).unwrap_or(' ').to_int()
    let b = right.get_char(i).unwrap_or(' ').to_int()
    if a != b {
      return a < b
    }
  }
  left.length() < right.length()
}

///|
fn sort_destructuring_names(names : Array[String]) -> Unit {
  for i in 1..<names.length() {
    let mut j = i
    while j > 0 && string_lex_less(names[j], names[j - 1]) {
      let tmp = names[j - 1]
      names[j - 1] = names[j]
      names[j] = tmp
      j -= 1
    }
  }
}

///|
fn predeclare_recursive_destructuring(
  items : Array[@expr.Value],
  ctx : LoweringContext,
) -> Unit {
  let state_count = count_destructuring_states(items)
  let names : Array[String] = []
  for _ in 0..<state_count {
    names.push("")
  }
  for item in items {
    collect_destructuring_leaf_names(item, names)
  }
  sort_destructuring_names(names)
  for name in names {
    let id = if name.is_empty() {
      ctx.declare_slot(name, always_defined=true, fresh=true)
    } else {
      ctx.declare_slot(name)
    }
    if name.is_empty() {
      ctx.destructuring_state_slots.push(ctx.slot_ref(name, id))
    }
  }
}

///|
fn declare_assigned_lhs_names(
  lhs : @expr.Value,
  ctx : LoweringContext,
  always_defined : Bool,
) -> Unit {
  match lhs {
    @expr.Value::Expr(head="tuple" | "parameters", args~) =>
      for item in args {
        declare_assigned_lhs_names(item, ctx, always_defined)
      }
    @expr.Value::Expr(head="..." | "::", args=[inner, ..]) =>
      declare_assigned_lhs_names(inner, ctx, always_defined)
    _ => declare_binding(lhs, ctx, always_defined)
  }
}

///|
fn tuple_elimination_supported(
  lhs_items : Array[@expr.Value],
  rhs_items : Array[@expr.Value],
) -> Bool {
  if tuple_has_parameters(lhs_items) ||
    tuple_has_parameters(rhs_items) ||
    tuple_has_assignment(rhs_items) ||
    !tuple_sides_match(lhs_items, rhs_items) {
    return false
  }
  let mut lhs_slurp = 0
  for item in lhs_items {
    match item {
      @expr.Value::Expr(head="...", ..) => lhs_slurp += 1
      _ => ()
    }
  }
  let mut rhs_splat = 0
  for item in rhs_items {
    match item {
      @expr.Value::Expr(head="...", ..) => rhs_splat += 1
      _ => ()
    }
  }
  rhs_splat == 0 || (lhs_slurp == 0 && rhs_splat == 1)
}

///|
fn tuple_sides_match(
  lhs_items : Array[@expr.Value],
  rhs_items : Array[@expr.Value],
) -> Bool {
  let n = if lhs_items.length() > rhs_items.length() {
    lhs_items.length()
  } else {
    rhs_items.length()
  }
  let limit = n + 1
  for i in 0..<limit {
    if i >= lhs_items.length() {
      return i >= rhs_items.length()
    }
    match lhs_items[i] {
      @expr.Value::Expr(head="...", ..) => return true
      _ => ()
    }
    if i >= rhs_items.length() {
      return false
    }
    match rhs_items[i] {
      @expr.Value::Expr(head="...", ..) => return i + 1 == rhs_items.length()
      _ => ()
    }
  }
  true
}

///|
fn tuple_has_assignment(items : Array[@expr.Value]) -> Bool {
  for item in items {
    match item {
      @expr.Value::Expr(head="=" | "+=" | "-=" | "*=" | "/=" | "//=" | "^=", ..) =>
        return true
      _ => ()
    }
  }
  false
}

///|
fn compile_assignment(
  lhs : @expr.Value,
  rhs : @expr.Value,
  ctx : LoweringContext,
  ir : LinearIR,
  needs_value : Bool,
  in_tail_pos : Bool,
) -> SyntaxTree? {
  match lhs {
    @expr.Value::Expr(head="curly", args=lhs_items) =>
      return compile_unionall_assignment(
        lhs_items, rhs, ctx, ir, needs_value, in_tail_pos,
      )
    _ => ()
  }
  let rhs_is_return = match rhs {
    @expr.Value::Return(_) => true
    @expr.Value::Expr(head="return", ..) => true
    _ => false
  }
  if rhs_is_return {
    match lhs {
      @expr.Value::Sym(name) =>
        match ctx.lookup_slot(name) {
          Some(id) => {
            ignore(compile_value(rhs, ctx, ir, true, false))
            ir.statements.push(
              SyntaxTree::node("=", [
                ctx.slot_ref(name, id),
                SyntaxTree::leaf("nothing"),
              ]),
            )
            ctx.mark_slot_defined(id)
            return None
          }
          None if ctx.in_hard_scope() => {
            let id = ctx.declare_slot(name)
            ignore(compile_value(rhs, ctx, ir, true, false))
            ir.statements.push(
              SyntaxTree::node("=", [
                ctx.slot_ref(name, id),
                SyntaxTree::leaf("nothing"),
              ]),
            )
            ctx.mark_slot_defined(id)
            return None
          }
          None => ()
        }
      _ => ()
    }
  }
  match lhs {
    @expr.Value::Expr(head=".", args=[base, name]) =>
      compile_property_assignment(
        base, name, rhs, ctx, ir, needs_value, in_tail_pos,
      )
    @expr.Value::Expr(head="ref", args~) =>
      compile_ref_assignment(args, rhs, ctx, ir, needs_value, in_tail_pos)
    @expr.Value::Expr(head="tuple", args=lhs_items) =>
      compile_tuple_assignment(
        lhs_items, rhs, ctx, ir, needs_value, in_tail_pos,
      )
    @expr.Value::Expr(head="::", args=[@expr.Value::Sym(name), ty]) =>
      match ctx.lookup_slot(name) {
        Some(id) => {
          let assignment_id = if ctx.slot_is_argument(id) &&
            !ctx.slot_is_remapped_argument.get(id).unwrap_or(false) &&
            ctx.slot_type(id) is None {
            let new_id = ctx.declare_slot(name, always_defined=true, fresh=true)
            ctx.slot_argument.set(new_id, true)
            ctx.slot_is_remapped_argument.set(new_id, true)
            ctx.slot_remap_origin.set(new_id, id)
            ir.statements.push(
              SyntaxTree::node("=", [
                ctx.slot_ref(name, new_id),
                ctx.slot_ref(name, id),
              ]),
            )
            new_id
          } else {
            id
          }
          ctx.set_slot_type(assignment_id, ty)
          compile_local_assignment(
            name, assignment_id, rhs, ctx, ir, needs_value, in_tail_pos,
          )
        }
        None if ctx.in_hard_scope() => {
          let id = ctx.declare_slot(name)
          ctx.set_slot_type(id, ty)
          compile_local_assignment(
            name, id, rhs, ctx, ir, needs_value, in_tail_pos,
          )
        }
        None =>
          compile_global_assignment(
            name,
            rhs,
            ctx,
            ir,
            needs_value,
            in_tail_pos,
            declared_type=Some(ty),
          )
      }
    @expr.Value::Expr(head="::", args=[lhs, ty]) => {
      // 非标识符左值的 `a.b::T = rhs` 是类型断言，不是局部声明：
      // 先读取旧值并断言，再计算 RHS 和回写。
      let old_value = match lhs {
        @expr.Value::Expr(head="ref", args=ref_args) =>
          compile_ref(ref_args, ctx, ir, true, false)
        _ => compile_value(lhs, ctx, ir, true, false)
      }
      match old_value {
        Some(node) => {
          let old_arg = if node.head == "ssavalue" ||
            is_valid_body_argument(ctx, node) {
            node
          } else {
            emit_tmp(ctx, ir, node)
          }
          let type_node = compile_type_expression(ty, ctx, ir)
          let type_arg = if type_node.head == "ssavalue" ||
            is_valid_body_argument(ctx, type_node) {
            type_node
          } else {
            emit_tmp(ctx, ir, type_node)
          }
          let asserted = core_call("typeassert", [old_arg, type_arg])
          ir.statements.push(asserted)
        }
        None => ()
      }
      compile_asserted_lhs_assignment(
        lhs, rhs, ctx, ir, needs_value, in_tail_pos,
      )
    }
    @expr.Value::Sym(name) if ctx.closure_capture_fields.contains(name) => {
      ctx.note_codeinfo_assignment_for_name(name)
      let rhs_value = compile_value(rhs, ctx, ir, true, false).unwrap_or(
        SyntaxTree::leaf("nothing"),
      )
      let field_kind = ctx.closure_capture_fields.get(name).unwrap_or(1)
      let field = closure_capture_field_node(name, ctx)
      let rhs_value = if rhs_value.head == "ssavalue" {
        rhs_value
      } else {
        emit_tmp(ctx, ir, rhs_value)
      }
      if field_kind == 2 {
        let box = emit_tmp(ctx, ir, field)
        let assigned = match closure_capture_type(name, ctx) {
          Some(ty) => {
            let type_node = compile_type_expression(ty, ctx, ir)
            let type_arg = if type_node.head == "ssavalue" ||
              is_valid_body_argument(ctx, type_node) {
              type_node
            } else {
              emit_tmp(ctx, ir, type_node)
            }
            convert_typed_rhs_with_type(rhs_value, type_arg, ctx, ir)
          }
          None => rhs_value
        }
        let assigned = if assigned.head == "ssavalue" {
          assigned
        } else {
          emit_tmp(ctx, ir, assigned)
        }
        ir.statements.push(
          core_call("setfield!", [box, symbol_node("contents"), assigned]),
        )
      } else {
        // 非 Box 的类型/静态参数捕获不能被赋值；保留普通字段读取即可。
        ir.statements.push(field)
      }
      if in_tail_pos {
        emit_return_value(ctx, ir, rhs_value)
        None
      } else if needs_value {
        Some(rhs_value)
      } else {
        None
      }
    }
    @expr.Value::Sym(name) if ctx.slot_is_remapped_argument
      .get(ctx.lookup_slot(name).unwrap_or(0))
      .unwrap_or(false) =>
      match ctx.lookup_slot(name) {
        Some(id) =>
          compile_local_assignment(
            name, id, rhs, ctx, ir, needs_value, in_tail_pos,
          )
        None =>
          compile_global_assignment(
            name, rhs, ctx, ir, needs_value, in_tail_pos,
          )
      }
    @expr.Value::Sym(name) =>
      match ctx.captured_indices.get(name) {
        Some(_) =>
          compile_captured_assignment(
            name, rhs, ctx, ir, needs_value, in_tail_pos,
          )
        None =>
          match ctx.lookup_slot(name) {
            Some(id) =>
              compile_local_assignment(
                name, id, rhs, ctx, ir, needs_value, in_tail_pos,
              )
            None if ctx.ctor_typevar_names.contains(name) => {
              // predeclare_locals 通常已建立 slot；这里仅兜底。
              let new_id = ctx.declare_slot(name)
              if !ctx.ctor_typevar_local_ids.contains(new_id) {
                ctx.set_slot_type(new_id, @expr.Value::Sym("#ctor_local_value"))
                ctx.ctor_typevar_local_ids.push(new_id)
                ctx.mark_slot_read(new_id)
              }
              compile_local_assignment(
                name, new_id, rhs, ctx, ir, needs_value, in_tail_pos,
              )
            }
            None if ctx.outer_has_slot(name) =>
              compile_captured_assignment(
                name, rhs, ctx, ir, needs_value, in_tail_pos,
              )
            None if ctx.in_hard_scope() => {
              let new_id = ctx.declare_slot(name)
              compile_local_assignment(
                name, new_id, rhs, ctx, ir, needs_value, in_tail_pos,
              )
            }
            None =>
              compile_global_assignment(
                name, rhs, ctx, ir, needs_value, in_tail_pos,
              )
          }
      }
    _ => {
      // 属性/索引赋值稍后按 setproperty!/setindex! 展开；先保证 RHS 被求值。
      let rhs_value = compile_value(rhs, ctx, ir, true, false)
      let rhs_node = match rhs_value {
        Some(node) => node
        None => SyntaxTree::leaf("nothing")
      }
      if needs_value {
        let result = emit_tmp(ctx, ir, rhs_node)
        if in_tail_pos {
          emit_return_value(ctx, ir, result)
          None
        } else {
          Some(result)
        }
      } else {
        ir.statements.push(rhs_node)
        None
      }
    }
  }
}

///|
fn compile_unionall_assignment(
  lhs_items : Array[@expr.Value],
  rhs : @expr.Value,
  ctx : LoweringContext,
  ir : LinearIR,
  needs_value : Bool,
  in_tail_pos : Bool,
) -> SyntaxTree? {
  let name = match lhs_items.get(0) {
    Some(@expr.Value::Sym(text)) => text
    _ => ""
  }
  let parameter_nodes : Array[SyntaxTree] = []
  for i in 1..<lhs_items.length() {
    match lhs_items[i] {
      @expr.Value::Sym(param_name) => {
        let id = ctx.declare_slot(param_name, always_defined=true, fresh=true)
        let typevar = emit_tmp(
          ctx,
          ir,
          core_call("TypeVar", [symbol_node(param_name)]),
        )
        let slot = ctx.slot_ref(param_name, id)
        ir.statements.push(SyntaxTree::node("=", [slot, typevar]))
        ctx.mark_slot_defined(id)
        ctx.bindings.add_assign(ctx.binding_id_for_slot(id))
        // 该 TypeVar 槽随后会进入 apply_type/UnionAll；只补 BindingInfo
        // 的 CodeInfo read 证据，不改变黄金 IR 打印使用的 slot_read。
        ctx.mark_binding_read_for_slot(id)
        ctx.set_typevar_value(param_name, slot)
        parameter_nodes.push(slot)
      }
      _ => ()
    }
  }
  let rhs_node = compile_type_expression(rhs, ctx, ir)
  let mut result = if rhs_node.head == "ssavalue" {
    rhs_node
  } else {
    emit_tmp(ctx, ir, rhs_node)
  }
  for param in parameter_nodes {
    result = emit_tmp(ctx, ir, core_call("UnionAll", [param, result]))
  }
  match ctx.lookup_slot(name) {
    Some(id) if ctx.in_hard_scope() => {
      let slot = ctx.slot_ref(name, id)
      ir.statements.push(SyntaxTree::node("=", [slot, result]))
      ctx.mark_slot_defined(id)
    }
    _ => {
      ignore(
        emit_tmp(
          ctx,
          ir,
          core_call("declare_const", [
            SyntaxTree::leaf("value", value=ctx.module_name),
            symbol_node(name),
            result,
          ]),
        ),
      )
      ir.statements.push(SyntaxTree::leaf("latestworld"))
    }
  }
  if in_tail_pos {
    emit_return_value(ctx, ir, result)
    None
  } else if needs_value {
    Some(result)
  } else {
    None
  }
}

///|
/// 复杂左值带 `::T` 的赋值：断言旧值后，按“RHS、base、回写”顺序执行。
fn compile_asserted_lhs_assignment(
  lhs : @expr.Value,
  rhs : @expr.Value,
  ctx : LoweringContext,
  ir : LinearIR,
  needs_value : Bool,
  in_tail_pos : Bool,
) -> SyntaxTree? {
  match lhs {
    @expr.Value::Expr(head=".", args=[base, field]) => {
      let rhs_value = compile_value(rhs, ctx, ir, true, false).unwrap_or(
        SyntaxTree::leaf("nothing"),
      )
      let rhs_node = if is_valid_body_argument(ctx, rhs_value) {
        rhs_value
      } else {
        emit_tmp(ctx, ir, rhs_value)
      }
      let base_value = compile_value(base, ctx, ir, true, false).unwrap_or(
        SyntaxTree::leaf("nothing"),
      )
      let base_node = if is_valid_body_argument(ctx, base_value) {
        base_value
      } else {
        emit_tmp(ctx, ir, base_value)
      }
      ir.statements.push(
        top_call("setproperty!", [
          base_node,
          property_name_node(field),
          rhs_node,
        ]),
      )
      if in_tail_pos {
        emit_return_value(ctx, ir, rhs_node)
        None
      } else if needs_value {
        Some(rhs_node)
      } else {
        None
      }
    }
    _ => compile_assignment(lhs, rhs, ctx, ir, needs_value, in_tail_pos)
  }
}

///|
fn compile_assignment_chain(
  outer_lhs : @expr.Value,
  outer_rhs : @expr.Value,
  ctx : LoweringContext,
  ir : LinearIR,
  needs_value : Bool,
  in_tail_pos : Bool,
) -> SyntaxTree? {
  let lhs_values = [outer_lhs]
  let mut tail_rhs = outer_rhs
  let mut chain = true
  while chain {
    match tail_rhs {
      @expr.Value::Expr(head="=", args=[lhs, rhs]) => {
        lhs_values.push(lhs)
        tail_rhs = rhs
      }
      _ => chain = false
    }
  }
  let count = lhs_values.length()
  let global_tmps : Array[SyntaxTree?] = []
  for i in 0..<count {
    let lhs = lhs_values[count - 1 - i]
    match lhs {
      @expr.Value::Sym(name) if ctx.lookup_slot(name) is None &&
        !ctx.in_hard_scope() =>
        global_tmps.push(
          Some(new_conversion_tmp(ctx, "tmp", global_binding=true)),
        )
      _ => global_tmps.push(None)
    }
  }
  let rhs_value = match compile_value(tail_rhs, ctx, ir, true, false) {
    Some(node) => node
    None => SyntaxTree::leaf("nothing")
  }
  let preserved = emit_tmp(ctx, ir, rhs_value)
  for i in 0..<count {
    compile_preserved_assignment(
      lhs_values[count - 1 - i],
      preserved,
      ctx,
      ir,
      global_tmp=global_tmps[i],
    )
  }
  if in_tail_pos {
    emit_return_value(ctx, ir, preserved)
    None
  } else if needs_value {
    Some(preserved)
  } else {
    None
  }
}

///|
fn compile_preserved_assignment(
  lhs : @expr.Value,
  rhs : SyntaxTree,
  ctx : LoweringContext,
  ir : LinearIR,
  global_tmp~ : SyntaxTree? = None,
) -> Unit {
  match lhs {
    @expr.Value::Sym("_") => ir.statements.push(rhs)
    @expr.Value::Sym(name) => {
      let id = match ctx.lookup_slot(name) {
        Some(existing) => Some(existing)
        None if ctx.in_hard_scope() => Some(ctx.declare_slot(name))
        None => None
      }
      match id {
        Some(slot_id) => {
          ir.statements.push(
            SyntaxTree::node("=", [ctx.slot_ref(name, slot_id), rhs]),
          )
          ctx.mark_slot_defined(slot_id)
        }
        None => {
          emit_global_declaration(name, true, ctx, ir)
          let rhs_arg = if rhs.head == "ssavalue" ||
            is_valid_body_argument(ctx, rhs) {
            rhs
          } else {
            emit_tmp(ctx, ir, rhs)
          }
          emit_global_store_typed(
            name,
            rhs_arg,
            ctx,
            ir,
            preserved_tmp=global_tmp,
          )
        }
      }
    }
    @expr.Value::Expr(head="ref", args=ref_args) => {
      let rhs_arg = emit_tmp(ctx, ir, rhs)
      emit_ref_set_with_value(ref_args, rhs_arg, ctx, ir)
    }
    _ => ()
  }
}

///|
fn compile_captured_assignment(
  name : String,
  rhs : @expr.Value,
  ctx : LoweringContext,
  ir : LinearIR,
  needs_value : Bool,
  in_tail_pos : Bool,
  preserved_value~ : SyntaxTree? = None,
) -> SyntaxTree? {
  ctx.note_codeinfo_assignment_for_name(name)
  let index = ctx.capture_slot(name)
  let box = SyntaxTree::leaf("captured_local", value=index.to_string())
  let rhs_arg = match preserved_value {
    Some(node) => node
    None => {
      let compiled_rhs = compile_value(rhs, ctx, ir, true, false).unwrap_or(
        SyntaxTree::leaf("nothing"),
      )
      if needs_value {
        emit_tmp(ctx, ir, compiled_rhs)
      } else if compiled_rhs.head == "slot" &&
        ctx.slot_always_defined(compiled_rhs) {
        compiled_rhs
      } else if is_valid_body_argument(ctx, compiled_rhs) {
        compiled_rhs
      } else {
        emit_tmp(ctx, ir, compiled_rhs)
      }
    }
  }
  let box_arg = emit_tmp(ctx, ir, box)
  ir.statements.push(
    core_call("setfield!", [box_arg, symbol_node("contents"), rhs_arg]),
  )
  if in_tail_pos {
    emit_return_value(ctx, ir, rhs_arg)
    None
  } else if needs_value {
    Some(rhs_arg)
  } else {
    None
  }
}

///|
fn compile_local_assignment(
  name : String,
  id : Int32,
  rhs : @expr.Value,
  ctx : LoweringContext,
  ir : LinearIR,
  needs_value : Bool,
  in_tail_pos : Bool,
) -> SyntaxTree? {
  ctx.note_codeinfo_source_assignment(id)
  let compiled_rhs = match compile_value(rhs, ctx, ir, true, false) {
    Some(node) => node
    None => SyntaxTree::leaf("nothing")
  }
  let typed = match ctx.slot_type(id) {
    Some(@expr.Value::Sym("#ctor_local_value")) => None
    Some(ty) => Some(ty)
    None =>
      if ctx.closure_capture_fields.contains(name) &&
        ctx.closure_capture_fields.get(name).unwrap_or(1) == 2 {
        closure_capture_type(name, ctx)
      } else {
        None
      }
  }
  match typed {
    Some(ty) => {
      let rhs_arg = emit_tmp(ctx, ir, compiled_rhs)
      let type_node = compile_type_expression(ty, ctx, ir)
      let type_arg = if type_node.head == "ssavalue" ||
        is_valid_body_argument(ctx, type_node) {
        type_node
      } else {
        emit_tmp(ctx, ir, type_node)
      }
      compile_local_assignment_with_type(
        name, id, rhs_arg, type_arg, ctx, ir, needs_value, in_tail_pos,
      )
    }
    None =>
      compile_local_assignment_untyped(
        name, id, compiled_rhs, ctx, ir, needs_value, in_tail_pos,
      )
  }
}

///|
fn compile_local_assignment_with_type(
  name : String,
  id : Int32,
  compiled_rhs : SyntaxTree,
  type_arg : SyntaxTree,
  ctx : LoweringContext,
  ir : LinearIR,
  needs_value : Bool,
  in_tail_pos : Bool,
) -> SyntaxTree? {
  let slot = ctx.slot_ref(name, id)
  if needs_value {
    let preserved = emit_tmp(ctx, ir, compiled_rhs)
    let assigned = convert_typed_rhs_with_type(preserved, type_arg, ctx, ir)
    ir.statements.push(SyntaxTree::node("=", [slot, assigned]))
    ctx.mark_slot_defined(id)
    if in_tail_pos {
      emit_return_value(ctx, ir, preserved)
      None
    } else {
      Some(preserved)
    }
  } else {
    let rhs_node = emit_tmp(ctx, ir, compiled_rhs)
    let captured_field = ctx.closure_capture_fields.contains(name) &&
      ctx.closure_capture_fields.get(name).unwrap_or(1) == 2
    let boxed_local = ctx.closure_boxed_ids.get(id).unwrap_or(false)
    let box = if captured_field {
      Some(emit_tmp(ctx, ir, closure_capture_field_node(name, ctx)))
    } else if boxed_local {
      Some(emit_tmp(ctx, ir, slot))
    } else {
      None
    }
    let type_arg = if box is Some(_) && type_arg.head != "ssavalue" {
      emit_tmp(ctx, ir, type_arg)
    } else {
      type_arg
    }
    let assigned = convert_typed_rhs_with_type(rhs_node, type_arg, ctx, ir)
    match box {
      Some(box_tmp) =>
        ir.statements.push(
          core_call("setfield!", [box_tmp, symbol_node("contents"), assigned]),
        )
      None => ir.statements.push(SyntaxTree::node("=", [slot, assigned]))
    }
    ctx.mark_slot_defined(id)
    None
  }
}

///|
fn compile_local_assignment_untyped(
  name : String,
  id : Int32,
  compiled_rhs : SyntaxTree,
  ctx : LoweringContext,
  ir : LinearIR,
  needs_value : Bool,
  in_tail_pos : Bool,
) -> SyntaxTree? {
  let slot = ctx.slot_ref(name, id)
  if needs_value {
    let preserved = emit_tmp(ctx, ir, compiled_rhs)
    ir.statements.push(SyntaxTree::node("=", [slot, preserved]))
    ctx.mark_slot_defined(id)
    if in_tail_pos {
      emit_return_value(ctx, ir, preserved)
      None
    } else {
      Some(preserved)
    }
  } else {
    let direct_atom = compiled_rhs.head == "value" ||
      compiled_rhs.head == "nothing"
    let ssa_binding = ctx.slot_ssa_binding.get(id).unwrap_or(false)
    if ctx.closure_boxed_ids.get(id).unwrap_or(false) {
      if ctx.slot_assignment_count.get(id).unwrap_or(0) == 0 &&
        !ctx.slot_always_defined.get(id).unwrap_or(false) {
        let box = core_call("Box", [])
        ir.statements.push(SyntaxTree::node("=", [slot, box]))
        ctx.mark_slot_defined(id)
      }
      let rhs_arg = if compiled_rhs.head == "ssavalue" {
        compiled_rhs
      } else {
        emit_tmp(ctx, ir, compiled_rhs)
      }
      let box_read = emit_tmp(ctx, ir, slot)
      ir.statements.push(
        core_call("setfield!", [box_read, symbol_node("contents"), rhs_arg]),
      )
      ctx.mark_slot_defined(id)
      return None
    }
    let rhs_node = if ctx.slot_type_is_local_value(name) &&
      compiled_rhs.head == "ssavalue" {
      compiled_rhs
    } else if ctx.new_splat_conversion && compiled_rhs.head == "call" {
      compiled_rhs
    } else if ctx.slot_type_is_local_value(name) && compiled_rhs.head == "call" {
      compiled_rhs
    } else if direct_atom && !ctx.in_function_method {
      compiled_rhs
    } else if direct_atom &&
      !ssa_binding &&
      (
        !ctx.slot_argument.get(id).unwrap_or(false) ||
        ctx.slot_is_remapped_argument.get(id).unwrap_or(false)
      ) &&
      !ctx.default_assignment_names.contains(name) {
      compiled_rhs
    } else if direct_atom && !ssa_binding {
      emit_tmp(ctx, ir, compiled_rhs)
    } else if !ctx.in_function_method &&
      ctx.let_binding_ids.contains(id) &&
      compiled_rhs.head == "ssavalue" {
      match take_last_ssa_rvalue(ir, compiled_rhs) {
        Some(rhs) if rhs.head == "call" ||
          rhs.head == "new" ||
          rhs.head == "isdefined" ||
          rhs.head == "foreigncall" => rhs
        _ => emit_tmp(ctx, ir, compiled_rhs)
      }
    } else if is_valid_local_rvalue(compiled_rhs) &&
      !ctx.default_assignment_names.contains(name) {
      // JuliaLowering `is_valid_ir_rvalue`：普通 slot 可直接持有
      // call/new/isdefined 等表达式的结果，无需先产生 SSA 临时值。
      compiled_rhs
    } else {
      emit_tmp(ctx, ir, compiled_rhs)
    }
    ir.statements.push(SyntaxTree::node("=", [slot, rhs_node]))
    ctx.mark_slot_defined(id)
    None
  }
}

///|
fn compile_global_assignment(
  name : String,
  rhs : @expr.Value,
  ctx : LoweringContext,
  ir : LinearIR,
  needs_value : Bool,
  in_tail_pos : Bool,
  declared_type~ : @expr.Value? = None,
) -> SyntaxTree? {
  match declared_type {
    Some(ty) => {
      let type_node = compile_type_expression(ty, ctx, ir)
      let type_arg = if type_node.head == "ssavalue" ||
        is_valid_body_argument(ctx, type_node) {
        type_node
      } else {
        emit_tmp(ctx, ir, type_node)
      }
      emit_global_declaration(name, true, ctx, ir, type_arg=Some(type_arg))
      emit_global_declaration(name, true, ctx, ir)
    }
    None => emit_global_declaration(name, true, ctx, ir)
  }
  let global_tmp = Some(new_conversion_tmp(ctx, "tmp", global_binding=true))
  let compiled_rhs = match compile_value(rhs, ctx, ir, true, false) {
    Some(node) => node
    None => SyntaxTree::leaf("nothing")
  }
  let result = if needs_value {
    if compiled_rhs.head == "slot" {
      emit_tmp(ctx, ir, compiled_rhs)
    } else if is_valid_body_argument(ctx, compiled_rhs) {
      compiled_rhs
    } else {
      emit_tmp(ctx, ir, compiled_rhs)
    }
  } else if is_valid_local_rvalue(compiled_rhs) {
    compiled_rhs
  } else {
    emit_tmp(ctx, ir, compiled_rhs)
  }
  emit_global_store_typed(name, result, ctx, ir, preserved_tmp=global_tmp)
  if needs_value {
    if in_tail_pos {
      emit_return_value(ctx, ir, result)
      None
    } else {
      Some(result)
    }
  } else {
    None
  }
}

///|
/// `make_globaldecl`（closure_conversion.jl:126）：全局赋值先建立/加强绑定。
fn emit_global_declaration(
  name : String,
  strong : Bool,
  ctx : LoweringContext,
  ir : LinearIR,
  type_arg~ : SyntaxTree? = None,
) -> Unit {
  let args = [
    SyntaxTree::leaf("value", value=ctx.module_name),
    symbol_node(name),
    SyntaxTree::leaf("value", value=if strong { "true" } else { "false" }),
  ]
  match type_arg {
    Some(node) => args.push(node)
    None => ()
  }
  ignore(emit_tmp(ctx, ir, core_call("declare_global", args)))
  ir.statements.push(SyntaxTree::leaf("latestworld"))
}

///|
/// `convert_global_assignment`（closure_conversion.jl:145）：
/// 读取 binding type，转换后 `setglobal!`，但赋值表达式仍返回原始 RHS。
fn emit_global_store_typed(
  name : String,
  value : SyntaxTree,
  ctx : LoweringContext,
  ir : LinearIR,
  preserved_tmp~ : SyntaxTree? = None,
) -> Unit {
  let binding_type = emit_tmp(
    ctx,
    ir,
    core_call("get_binding_type", [
      SyntaxTree::leaf("value", value=ctx.module_name),
      symbol_node(name),
    ]),
  )
  let converted = convert_return_value(
    value,
    binding_type,
    ctx,
    ir,
    do_typeassert=false,
    preserved_tmp~,
  )
  let converted_arg = emit_tmp(ctx, ir, converted)
  emit_global_set(name, converted_arg, ctx, ir)
}

///|
fn emit_global_set(
  name : String,
  value : SyntaxTree,
  ctx : LoweringContext,
  ir : LinearIR,
) -> Unit {
  let module_name = SyntaxTree::leaf("value", value=ctx.module_name)
  let symbol = SyntaxTree::leaf("symbol", value=":" + name)
  let setglobal = SyntaxTree::leaf("core", value="setglobal!")
  ir.statements.push(
    SyntaxTree::node("call", [setglobal, module_name, symbol, value]),
  )
}

///|
fn let_contains_global_function(value : @expr.Value) -> Bool {
  match value {
    @expr.Value::Expr(head="global", args~) => {
      for arg in args {
        if is_function_definition(arg) {
          return true
        }
      }
      false
    }
    @expr.Value::Expr(head="function", ..) => false
    @expr.Value::Expr(head=_, args~) => {
      for child in args {
        if let_contains_global_function(child) {
          return true
        }
      }
      false
    }
    _ => false
  }
}

///|
fn compile_let(
  bindings : @expr.Value,
  body : @expr.Value,
  ctx : LoweringContext,
  ir : LinearIR,
  needs_value : Bool,
  in_tail_pos : Bool,
  box_bindings~ : Bool = true,
) -> SyntaxTree? {
  let capture_boxes = box_bindings && let_contains_global_function(body)
  let early_box_names : Array[String] = []
  if capture_boxes {
    // 槽尚未建立，先按名字收集；绑定声明后再写入 closure_boxed_ids。
    collect_let_function_assigned_names(body, early_box_names)
    predeclare_let_capture_boxes(body, ctx)
  }
  let previous_outer = ctx.outer_ctx
  if capture_boxes {
    ctx.outer_ctx = Some(ctx)
  }
  ctx.enter_hard_scope()
  // 绑定声明位于 body 的嵌套作用域之外；收集 body 中的显式 local，
  // 在绑定变量建槽后、类型表达式求值前声明，保证 `let x::T` 看到局部 T。
  let body_local_names : Array[String] = []
  collect_local_names(body, body_local_names)
  let mut body_locals_ready = false
  let body_assigned = assigned_before_branch(body)
  let body_capture_assigned : Array[String] = []
  collect_nested_closure_assigned_names(body, body_capture_assigned)
  for name in body_capture_assigned {
    if !early_box_names.contains(name) {
      early_box_names.push(name)
    }
  }
  for name in early_box_names {
    match ctx.lookup_slot(name) {
      Some(id) => ctx.closure_boxed_ids.set(id, true)
      None => ()
    }
  }
  let prepare_body_locals = fn() -> Unit {
    if body_locals_ready {
      return
    }
    body_locals_ready = true
    for name in body_local_names {
      if ctx.lookup_slot(name) is Some(_) {
        continue
      }
      let id = ctx.declare_slot(name, always_defined=false, fresh=true)
      if !body_assigned.contains(name) {
        ir.statements.push(SyntaxTree::node("newvar", [ctx.slot_ref(name, id)]))
      }
    }
  }
  if let_binding_has_typed_assignment(body) {
    predeclare_let_capture_boxes(body, ctx)
  }
  let typed_assignment_names : Array[String] = []
  collect_typed_assignment_names(body, typed_assignment_names)
  match bindings {
    @expr.Value::Expr(head="block", args~) =>
      for binding in args {
        compile_let_binding(
          binding,
          ctx,
          ir,
          prepare_body_locals,
          box_bindings,
          capture_boxes,
          early_box_names~,
          typed_assignment_names~,
        )
      }
    _ =>
      compile_let_binding(
        bindings,
        ctx,
        ir,
        prepare_body_locals,
        box_bindings,
        capture_boxes,
        early_box_names~,
        typed_assignment_names~,
      )
  }
  prepare_body_locals()
  // 非空 let 绑定会先建立 T/x 等槽；函数名必须在绑定之后、body 编译之前
  // 预声明，否则会被误判为全局方法。空 bindings 的提前声明在此幂等复用。
  predeclare_let_function_names(body, ctx)
  if box_bindings {
    initialize_let_function_boxes(body, ctx, ir)
  }
  let result = match body {
    @expr.Value::Expr(head="block", args~) =>
      compile_block(args, ctx, ir, needs_value, in_tail_pos)
    _ => compile_value(body, ctx, ir, needs_value, in_tail_pos)
  }
  ctx.leave_hard_scope()
  if capture_boxes {
    ctx.outer_ctx = previous_outer
  }
  // let 中的函数名槽在作用域结束后仍可能被捕获；保留其 Box 状态，
  // 但不把作用域内的临时 undef 槽泄漏给后续代码。
  result
}

///|
fn predeclare_let_function_names(
  body : @expr.Value,
  ctx : LoweringContext,
) -> Unit {
  let stmts = without_line_values(body)
  for stmt in stmts {
    match stmt {
      @expr.Value::Expr(head="function", args=[sig, _]) =>
        match function_name(sig) {
          // 关键字函数由专门的 closure family 在建完 kw_body 后声明外层槽；
          // 若此处预声明会改变 kw_body 与函数名的 slot 顺序。
          Some(name) if ctx.lookup_slot(name) is None &&
            keyword_parameters(sig).is_empty() =>
            ignore(ctx.declare_slot(name, always_defined=true))
          _ => ()
        }
      _ => ()
    }
  }
}

///|
/// 收集 let body 中被嵌套函数重新赋值的外层名字（包括 `global f()=...`
/// 形式）。此时绑定槽可能尚未建立，因此先返回名字而非 id。
fn collect_let_function_assigned_names(
  body : @expr.Value,
  names : Array[String],
) -> Unit {
  let stmts = without_line_values(body)
  for stmt in stmts {
    let unwrapped = match stmt {
      @expr.Value::Expr(head="global" | "local", args=[inner]) => inner
      _ => stmt
    }
    let fn_body = match unwrapped {
      @expr.Value::Expr(head="function", args=[_, fn_body]) => Some(fn_body)
      @expr.Value::Expr(head="=", args=[_sig, fn_body]) if is_function_definition(
          unwrapped,
        ) => Some(fn_body)
      _ => None
    }
    match fn_body {
      Some(fn_body) => collect_closure_assigned_names(fn_body, names)
      None => ()
    }
  }
}

///|
fn compile_let_binding(
  binding : @expr.Value,
  ctx : LoweringContext,
  ir : LinearIR,
  prepare_body_locals : () -> Unit,
  box_bindings : Bool,
  capture_boxes : Bool,
  early_box_names~ : Array[String] = [],
  typed_assignment_names~ : Array[String] = [],
) -> Unit {
  if is_function_definition(binding) {
    let (sig, body) = match binding {
      @expr.Value::Expr(head="=", args=[lhs, rhs]) => (lhs, rhs)
      @expr.Value::Expr(head="function", args=[sig, body]) => (sig, body)
      _ => (@expr.Value::Nothing, @expr.Value::Nothing)
    }
    compile_let_function_binding(sig, body, binding, ctx, ir)
    return
  }
  match binding {
    @expr.Value::Expr(head="=", args=[lhs, rhs]) => {
      let tuple_elimination = match lhs {
        @expr.Value::Expr(head="tuple", args=lhs_items) =>
          match rhs {
            @expr.Value::Expr(head="tuple", args=rhs_items) =>
              tuple_elimination_supported(lhs_items, rhs_items)
            _ => false
          }
        _ => false
      }
      if tuple_elimination {
        match lhs {
          @expr.Value::Expr(head="tuple", args=items) =>
            ignore(compile_tuple_assignment(items, rhs, ctx, ir, false, false))
          _ => ()
        }
        return
      }
      // 普通 let 绑定先求值 RHS，再创建本次绑定的新作用域。
      // 被后续闭包赋值的 typed local 例外：Box 必须先存在，RHS 经
      // convert_for_type_decl 后写入 contents。
      let compiled_rhs = match compile_value(rhs, ctx, ir, true, false) {
        Some(node) => node
        None => SyntaxTree::leaf("nothing")
      }
      let result = emit_tmp(ctx, ir, compiled_rhs)
      // expand_let 先物化 RHS，再进入绑定的 scope_block；scope 入口的
      // `local` 对所有 is_boxed 绑定统一执行 Box，然后才赋值。
      initialize_typed_capture_boxes(typed_assignment_names, ctx, ir)
      match lhs {
        @expr.Value::Expr(head="tuple", args=items) =>
          if tuple_has_parameters(items) {
            for item in items {
              match item {
                @expr.Value::Expr(head="parameters", args=names) =>
                  for name in names {
                    declare_binding(name, ctx, true)
                  }
                _ => declare_binding(item, ctx, true)
              }
            }
            compile_named_tuple_destructuring(items, result, ctx, ir)
          } else {
            let eliminate = match rhs {
              @expr.Value::Expr(head="tuple", args=rhs_items) =>
                rhs_items.length() == items.length() &&
                !array_has_splat(rhs_items) &&
                !tuple_has_assignment(rhs_items)
              _ => false
            }
            if eliminate {
              for item in items {
                match item {
                  @expr.Value::Sym(name) =>
                    ignore(ctx.declare_slot(name, always_defined=true))
                  @expr.Value::Expr(head="::", args=[@expr.Value::Sym(name), _]) =>
                    ignore(ctx.declare_slot(name, always_defined=true))
                  _ => ()
                }
              }
              ignore(
                compile_tuple_assignment(items, rhs, ctx, ir, false, false),
              )
            } else {
              for item in items {
                declare_binding(item, ctx, true)
              }
              let state_slot = match take_destructuring_state_slot(ctx) {
                Some(slot) => slot
                None => {
                  let id = ctx.declare_slot("", always_defined=true, fresh=true)
                  ctx.slot_ref("", id)
                }
              }
              ignore(
                compile_indexed_destructuring(
                  items,
                  rhs,
                  ctx,
                  ir,
                  false,
                  false,
                  first_rhs=Some(result),
                  preserved_rhs=Some(result),
                  initial_state=Some(state_slot),
                ),
              )
            }
          }
        _ =>
          match canonical_binding_name(lhs) {
            Some(name) => {
              // 每个 let 绑定都位于前一个绑定的嵌套作用域中；
              // 同名绑定时必须新建 slot，RHS 已在声明前编译。
              let id = ctx.declare_slot(name, always_defined=true, fresh=true)
              ctx.mark_slot_ssa_binding(id)
              if early_box_names.contains(name) {
                ctx.closure_boxed_ids.set(id, true)
              }
              if !ctx.let_binding_ids.contains(id) {
                ctx.let_binding_ids.push(id)
              }
              ctx.note_codeinfo_source_assignment(id)
              match lhs {
                @expr.Value::Expr(head="::", args=[_, ty]) => {
                  ctx.set_slot_type(id, ty)
                  // 与 analyze_variables! 对 `(decl x T)` 的遍历一致：
                  // 类型声明本身读取被声明的绑定；预声明尚未覆盖此 let
                  // binding 时，在这里补记到同一个 BindingId。
                  ctx.mark_binding_read_for_slot(id)
                  prepare_body_locals()
                  let type_node = compile_type_expression(ty, ctx, ir)
                  let type_arg = if type_node.head == "ssavalue" ||
                    is_valid_body_argument(ctx, type_node) {
                    type_node
                  } else {
                    emit_tmp(ctx, ir, type_node)
                  }
                  let assigned = convert_typed_rhs_with_type(
                    result, type_arg, ctx, ir,
                  )
                  if ctx.closure_boxed_ids.get(id).unwrap_or(false) {
                    let box = emit_tmp(ctx, ir, ctx.slot_ref(name, id))
                    ir.statements.push(
                      core_call("setfield!", [
                        box,
                        symbol_node("contents"),
                        assigned,
                      ]),
                    )
                  } else {
                    ir.statements.push(
                      SyntaxTree::node("=", [ctx.slot_ref(name, id), assigned]),
                    )
                  }
                  ctx.mark_slot_defined(id)
                }
                _ => {
                  let slot = ctx.slot_ref(name, id)
                  let needs_box = (
                      capture_boxes ||
                      (box_bindings && ctx.outer_ctx is Some(_))
                    ) &&
                    ctx.closure_boxed_ids.get(id).unwrap_or(false)
                  if needs_box {
                    ir.statements.push(
                      SyntaxTree::node("=", [slot, core_call("Box", [])]),
                    )
                    ir.statements.push(
                      core_call("setfield!", [
                        slot,
                        symbol_node("contents"),
                        result,
                      ]),
                    )
                  } else {
                    ir.statements.push(SyntaxTree::node("=", [slot, result]))
                  }
                  ctx.mark_slot_defined(id)
                }
              }
            }
            None => ()
          }
      }
    }
    _ => {
      declare_binding(binding, ctx, false)
      // 裸 `let x` / `let x::T` 没有初始化表达式；即使 body 为空，
      // 也要保留 undef 绑定的 newvar。
      match canonical_binding_name(binding) {
        Some(name) =>
          match ctx.lookup_slot(name) {
            Some(id) =>
              ir.statements.push(
                SyntaxTree::node("newvar", [ctx.slot_ref(name, id)]),
              )
            None => ()
          }
        None => ()
      }
    }
  }
}

///|
fn compile_let_function_binding(
  sig : @expr.Value,
  body : @expr.Value,
  source : @expr.Value,
  ctx : LoweringContext,
  ir : LinearIR,
) -> Unit {
  let name = function_name(sig).unwrap_or("#function")
  let function_slot_before = ctx.lookup_slot(name)
  let type_name = next_named_closure_type_name(name, ctx)
  let capture_names = closure_capture_candidates(sig, body, ctx)
  prepare_function_closure_captures(capture_names, body, ctx, ir)
  ignore(
    compile_closure_instance(
      type_name,
      sig,
      body,
      source,
      name,
      ctx,
      ir,
      false,
      false,
      capture_names~,
    ),
  )
  // 前向函数可能在声明语句执行到此处时才完成槽创建；若编译前已有
  // 同名槽，则后续 argmap 副本不能取代原函数绑定。
  match function_slot_before {
    Some(id) => {
      ctx.slot_function_binding.set(id, true)
      ctx.note_codeinfo_source_assignment(id)
      ctx.mark_binding_read_for_slot(id)
    }
    None => ctx.note_codeinfo_function_binding(name)
  }
}

///|
fn compile_local_declarations(
  args : Array[@expr.Value],
  ctx : LoweringContext,
  ir : LinearIR,
  needs_value : Bool,
  in_tail_pos : Bool,
) -> SyntaxTree? {
  let mut last_value : SyntaxTree? = None
  for arg in args {
    match arg {
      @expr.Value::Expr(head="=", args=[lhs, rhs]) => {
        declare_binding(lhs, ctx, false)
        let is_typed = match lhs {
          @expr.Value::Expr(head="::", ..) => true
          _ => false
        }
        if is_typed {
          match lhs {
            @expr.Value::Expr(head="::", args=[@expr.Value::Sym(name), ty]) =>
              match ctx.lookup_slot(name) {
                Some(id) => {
                  ctx.note_codeinfo_source_assignment(id)
                  let compiled_rhs = compile_value(rhs, ctx, ir, true, false).unwrap_or(
                    SyntaxTree::leaf("nothing"),
                  )
                  let rhs_arg = if is_valid_body_argument(ctx, compiled_rhs) {
                    emit_tmp(ctx, ir, compiled_rhs)
                  } else {
                    emit_tmp(ctx, ir, compiled_rhs)
                  }
                  last_value = Some(rhs_arg)
                  let type_node = compile_type_expression(ty, ctx, ir)
                  let type_arg = if type_node.head == "ssavalue" ||
                    is_valid_body_argument(ctx, type_node) {
                    type_node
                  } else {
                    emit_tmp(ctx, ir, type_node)
                  }
                  ignore(
                    compile_local_assignment_with_type(
                      name, id, rhs_arg, type_arg, ctx, ir, false, false,
                    ),
                  )
                }
                None => ()
              }
            _ => ()
          }
        } else {
          match lhs {
            @expr.Value::Sym(name) =>
              match ctx.lookup_slot(name) {
                Some(id) => {
                  ctx.note_codeinfo_source_assignment(id)
                  let compiled = compile_value(rhs, ctx, ir, true, false).unwrap_or(
                    SyntaxTree::leaf("nothing"),
                  )
                  ignore(
                    compile_local_assignment_untyped(
                      name, id, compiled, ctx, ir, false, false,
                    ),
                  )
                }
                None => ()
              }
            _ => ()
          }
        }
      }
      _ => declare_binding(arg, ctx, false)
    }
  }
  if in_tail_pos {
    match last_value {
      Some(value) => emit_return_value(ctx, ir, value)
      None => emit_return_value(ctx, ir, SyntaxTree::leaf("nothing"))
    }
    None
  } else if needs_value {
    Some(SyntaxTree::leaf("nothing"))
  } else {
    None
  }
}

///|
fn compile_const_declaration(
  inner : @expr.Value,
  ctx : LoweringContext,
  ir : LinearIR,
  needs_value : Bool,
  in_tail_pos : Bool,
) -> SyntaxTree? {
  match inner {
    @expr.Value::Expr(head="global", args=global_args) if global_args.length() ==
      1 =>
      match global_args[0] {
        @expr.Value::Expr(head="=", args=[lhs, rhs]) => {
          emit_global_declaration(
            canonical_binding_name(lhs).unwrap_or("x"),
            false,
            ctx,
            ir,
          )
          compile_const_assignment(lhs, rhs, ctx, ir, needs_value, in_tail_pos)
        }
        _ => None
      }
    @expr.Value::Expr(head="=", args=[sig, body]) if function_call_signature(
        sig,
      )
      is Some(_) =>
      compile_function_definition(
        sig,
        body,
        inner,
        ctx,
        ir,
        needs_value,
        in_tail_pos,
        outer_ctx=Some(ctx),
        captured_boxes=true,
      )
    @expr.Value::Expr(head="=", args=[lhs, rhs]) =>
      match lhs {
        @expr.Value::Expr(head="tuple", args=lhs_items) => {
          let rhs_items = match rhs {
            @expr.Value::Expr(head="tuple", args=items) => items
            _ => []
          }
          let preserved : Array[SyntaxTree] = []
          let tuple_args : Array[SyntaxTree] = []
          for i in 0..<lhs_items.length() {
            let value_expr = if i < rhs_items.length() {
              rhs_items[i]
            } else {
              @expr.Value::Nothing
            }
            let compiled = compile_value(value_expr, ctx, ir, true, false).unwrap_or(
              SyntaxTree::leaf("nothing"),
            )
            let value = emit_tmp(ctx, ir, compiled)
            preserved.push(value)
            tuple_args.push(compiled)
            let name = canonical_binding_name(lhs_items[i]).unwrap_or("")
            if name.length() > 0 {
              ignore(
                emit_tmp(
                  ctx,
                  ir,
                  core_call("declare_const", [
                    SyntaxTree::leaf("value", value=ctx.module_name),
                    symbol_node(name),
                    value,
                  ]),
                ),
              )
              ir.statements.push(SyntaxTree::leaf("latestworld"))
            }
          }
          let result = emit_tmp(ctx, ir, core_call("tuple", tuple_args))
          if in_tail_pos {
            emit_return_value(ctx, ir, result)
            None
          } else if needs_value {
            Some(result)
          } else {
            None
          }
        }
        _ =>
          compile_const_assignment(lhs, rhs, ctx, ir, needs_value, in_tail_pos)
      }
    _ => None
  }
}

///|
fn compile_const_assignment(
  lhs : @expr.Value,
  rhs : @expr.Value,
  ctx : LoweringContext,
  ir : LinearIR,
  needs_value : Bool,
  in_tail_pos : Bool,
) -> SyntaxTree? {
  let typed = match lhs {
    @expr.Value::Expr(head="::", args=[_, ty]) => Some(ty)
    _ => None
  }
  let name = canonical_binding_name(lhs).unwrap_or("")
  match typed {
    Some(ty) => {
      let type_node = compile_type_expression(ty, ctx, ir)
      let type_arg = if type_node.head == "ssavalue" ||
        is_valid_body_argument(ctx, type_node) {
        type_node
      } else {
        emit_tmp(ctx, ir, type_node)
      }
      let compiled = compile_value(rhs, ctx, ir, true, false).unwrap_or(
        SyntaxTree::leaf("nothing"),
      )
      let converted = convert_return_value(
        compiled,
        type_arg,
        ctx,
        ir,
        slot_name="",
      )
      ctx.mark_binding_read_for_slot(slot_id_of(converted))
      let converted_ssa = emit_tmp(ctx, ir, converted)
      ignore(
        emit_tmp(
          ctx,
          ir,
          core_call("declare_const", [
            SyntaxTree::leaf("value", value=ctx.module_name),
            symbol_node(name),
            converted_ssa,
          ]),
        ),
      )
      ir.statements.push(SyntaxTree::leaf("latestworld"))
      if in_tail_pos {
        emit_return_value(ctx, ir, converted_ssa)
        None
      } else if needs_value {
        Some(converted_ssa)
      } else {
        None
      }
    }
    None => {
      let compiled = compile_value(rhs, ctx, ir, true, false).unwrap_or(
        SyntaxTree::leaf("nothing"),
      )
      let value = if compiled.head == "ssavalue" {
        compiled
      } else if is_valid_body_argument(ctx, compiled) &&
        compiled.head != "value" &&
        compiled.head != "nothing" {
        compiled
      } else {
        emit_tmp(ctx, ir, compiled)
      }
      if name.length() > 0 {
        ignore(
          emit_tmp(
            ctx,
            ir,
            core_call("declare_const", [
              SyntaxTree::leaf("value", value=ctx.module_name),
              symbol_node(name),
              value,
            ]),
          ),
        )
        ir.statements.push(SyntaxTree::leaf("latestworld"))
      }
      if in_tail_pos {
        emit_return_value(ctx, ir, value)
        None
      } else if needs_value {
        Some(value)
      } else {
        None
      }
    }
  }
}

///|
fn compile_global_declarations(
  args : Array[@expr.Value],
  ctx : LoweringContext,
  ir : LinearIR,
  needs_value : Bool,
  in_tail_pos : Bool,
) -> SyntaxTree? {
  let mut last_assignment_value : SyntaxTree? = None
  for arg in args {
    if is_function_definition(arg) {
      let (sig, body) = match arg {
        @expr.Value::Expr(head="=", args=[sig, body]) => (sig, body)
        @expr.Value::Expr(head="function", args=[sig, body]) => (sig, body)
        _ => (@expr.Value::Nothing, @expr.Value::Nothing)
      }
      let function_global_name = function_name(sig).unwrap_or("")
      if function_global_name.length() > 0 {
        ignore(
          emit_tmp(
            ctx,
            ir,
            core_call("declare_global", [
              SyntaxTree::leaf("value", value=ctx.module_name),
              symbol_node(function_global_name),
              SyntaxTree::leaf("value", value="false"),
            ]),
          ),
        )
        ir.statements.push(SyntaxTree::leaf("latestworld"))
      }
      ignore(
        compile_function_definition(
          sig,
          body,
          arg,
          ctx,
          ir,
          false,
          false,
          outer_ctx=Some(ctx),
          captured_boxes=true,
        ),
      )
      continue
    }
    let name = match arg {
      @expr.Value::Sym(name) => name
      @expr.Value::Expr(head="=", args=[lhs, _]) =>
        canonical_binding_name(lhs).unwrap_or("")
      @expr.Value::Expr(head=h, args=[lhs, _]) if is_updating_assignment(h) =>
        canonical_binding_name(lhs).unwrap_or("")
      _ => canonical_binding_name(arg).unwrap_or("")
    }
    let assignment = match arg {
      @expr.Value::Expr(head="=", args=[lhs, rhs]) =>
        if canonical_binding_name(lhs).unwrap_or("").length() > 0 {
          Some(rhs)
        } else {
          None
        }
      _ => None
    }
    let declaration_type = match arg {
      @expr.Value::Expr(head="=", args=[lhs, _]) =>
        match lhs {
          @expr.Value::Expr(head="::", args=[_, ty]) => Some(ty)
          _ => None
        }
      @expr.Value::Expr(head="::", args=[_, ty]) => Some(ty)
      _ => None
    }
    let updating = match arg {
      @expr.Value::Expr(head=h, args=[lhs, rhs]) if is_updating_assignment(h) =>
        Some((h, lhs, rhs))
      _ => None
    }
    let emit_typed_declaration = fn(ty : @expr.Value) -> Unit {
      let type_node = compile_type_expression(ty, ctx, ir)
      let type_arg = if type_node.head == "ssavalue" ||
        is_valid_body_argument(ctx, type_node) {
        type_node
      } else {
        emit_tmp(ctx, ir, type_node)
      }
      emit_global_declaration(name, true, ctx, ir, type_arg=Some(type_arg))
    }
    if name.length() > 0 {
      match updating {
        Some(_) => {
          emit_global_declaration(name, false, ctx, ir)
          emit_global_declaration(name, true, ctx, ir)
        }
        None =>
          match assignment {
            Some(_) => {
              // `global x::T = rhs` 先由 global 声明建立弱绑定，
              // 再由赋值左侧的 `::T` 产生带类型的强声明。
              emit_global_declaration(name, false, ctx, ir)
              match declaration_type {
                Some(ty) => emit_typed_declaration(ty)
                None => ()
              }
            }
            None =>
              match declaration_type {
                Some(ty) => {
                  // 单纯的 `global x::T` 先处理 `decl x T`，再处理 `global x`。
                  emit_typed_declaration(ty)
                  emit_global_declaration(name, false, ctx, ir)
                }
                None => emit_global_declaration(name, false, ctx, ir)
              }
          }
      }
    }
    match updating {
      Some((h, lhs, rhs)) => {
        let typed_global = match lhs {
          @expr.Value::Sym(global_name) => Some(global_name)
          _ => None
        }
        let reserved_global_tmp = if typed_global is Some(_) &&
          ctx.lookup_slot(name) is None {
          Some(new_conversion_tmp(ctx, "tmp", global_binding=true))
        } else {
          None
        }
        last_assignment_value = compile_updating_assignment(
          h,
          lhs,
          rhs,
          ctx,
          ir,
          true,
          false,
          typed_global~,
          global_tmp=reserved_global_tmp,
        )
      }
      None => ()
    }
    match assignment {
      Some(rhs) => {
        let value = compile_global_assignment(name, rhs, ctx, ir, true, false)
        last_assignment_value = value
      }
      None => ()
    }
  }
  if in_tail_pos {
    let mut last_name = ""
    for arg in args {
      if is_function_definition(arg) {
        let sig = match arg {
          @expr.Value::Expr(head="=", args=[sig, _]) => sig
          @expr.Value::Expr(head="function", args=[sig, _]) => sig
          _ => @expr.Value::Nothing
        }
        last_name = function_name(sig).unwrap_or(last_name)
      } else {
        match arg {
          @expr.Value::Sym(name) => last_name = name
          @expr.Value::Expr(head="=", args=[lhs, _]) =>
            last_name = canonical_binding_name(lhs).unwrap_or(last_name)
          _ => ()
        }
      }
    }
    let returns_function = match args.last() {
      Some(arg) => is_function_definition(arg)
      None => false
    }
    let result = if !returns_function {
      match last_assignment_value {
        Some(value) => value
        None => SyntaxTree::leaf("nothing")
      }
    } else if last_name.is_empty() {
      SyntaxTree::leaf("nothing")
    } else {
      let global = global_node(ctx, last_name)
      emit_tmp(ctx, ir, global)
    }
    emit_return_value(ctx, ir, result)
    None
  } else if needs_value {
    Some(SyntaxTree::leaf("nothing"))
  } else {
    None
  }
}

///|
fn compile_islocal(
  target : @expr.Value,
  ctx : LoweringContext,
  ir : LinearIR,
  needs_value : Bool,
  in_tail_pos : Bool,
) -> SyntaxTree? {
  let name = canonical_binding_name(target).unwrap_or("")
  let result = SyntaxTree::leaf(
    "value",
    value=if ctx.is_local_binding(name) { "true" } else { "false" },
  )
  finish_value_expression(result, ctx, ir, needs_value, in_tail_pos)
}

///|
fn eval_unquote_values(value : @expr.Value, out : Array[@expr.Value]) -> Unit {
  match value {
    @expr.Value::Expr(head="$", args=[inner]) => out.push(inner)
    @expr.Value::Expr(args=children, ..) =>
      for child in children {
        eval_unquote_values(child, out)
      }
    _ => ()
  }
}

///|
fn toplevel_eval_hook(
  statements : Array[@expr.Value],
  ctx : LoweringContext,
) -> SyntaxTree {
  let children : Array[SyntaxTree] = []
  for statement in statements {
    children.push(source_ast_template(statement))
  }
  toplevel_eval_hook_templates(children, ctx)
}

///|
fn toplevel_eval_hook_templates(
  children : Array[SyntaxTree],
  ctx : LoweringContext,
) -> SyntaxTree {
  let tree = SyntaxTree::node("toplevel", children)
  let inert = SyntaxTree::node("syntaxinert", [tree])
  let hook_name = if ctx.flisp_compat {
    "Main.JuliaLowering.at_eval_hook"
  } else {
    "JuliaLowering.at_eval_hook"
  }
  SyntaxTree::node("call", [
    SyntaxTree::leaf("globalref", value=hook_name),
    SyntaxTree::leaf("value", value=ctx.module_name),
    inert,
  ])
}

///|
/// 将未 lowering 的源 AST 转成 `syntaxinert` 打印形式。与 eval_template
/// 不同，这里保留 import/public/-> 等原始 head，只去掉 LineNumberNode。
fn source_ast_template(value : @expr.Value) -> SyntaxTree {
  match value {
    @expr.Value::Quote(inner) => source_ast_template(inner)
    @expr.Value::Sym(name) => SyntaxTree::leaf("value", value=name)
    @expr.Value::Global(name=text, ..) => {
      let short = match text.split(".").to_array().last() {
        Some(view) => view.to_owned()
        None => text
      }
      SyntaxTree::leaf("value", value=short)
    }
    @expr.Value::Str(text) => SyntaxTree::leaf("value", value=json_quote(text))
    @expr.Value::Bool(b) =>
      SyntaxTree::leaf("value", value=if b { "true" } else { "false" })
    @expr.Value::Nothing => SyntaxTree::leaf("nothing")
    @expr.Value::Int64(i) => SyntaxTree::leaf("value", value=i.to_string())
    @expr.Value::Float64(f) =>
      SyntaxTree::leaf("value", value=format_julia_float(f))
    @expr.Value::Line(..) => SyntaxTree::leaf("nothing")
    @expr.Value::Expr(head="quote", args=[inner]) =>
      SyntaxTree::node("quote", [source_ast_template(inner)])
    @expr.Value::Expr(head=".", args=[base, @expr.Value::Quote(name)]) =>
      SyntaxTree::node(".", [
        source_ast_template(base),
        SyntaxTree::node("inert", [source_ast_template(name)]),
      ])
    @expr.Value::Expr(head~, args=children) => {
      let nodes : Array[SyntaxTree] = []
      for child in children {
        match child {
          @expr.Value::Line(..) => ()
          _ => nodes.push(source_ast_template(child))
        }
      }
      SyntaxTree::node(head, nodes)
    }
    _ => SyntaxTree::leaf("value", value=@expr.serialize(value))
  }
}

///|
fn eval_template(value : @expr.Value) -> SyntaxTree {
  match value {
    @expr.Value::Expr(head="quote", args=[inner]) =>
      eval_template_depth(inner, 0)
    _ => eval_template_depth(value, 0)
  }
}

///|
/// `syntaxinert` 在线性 IR 中保留源码模板树；进入 Core.CodeInfo 时，
/// Julia 已把它转换为 Base.Syntax 对象。运行时文本采用相同的 S 表达式
/// 形状，但全局函数名使用 oracle 中完整的 JuliaLowering 模块限定。
fn syntax_template_runtime_value(template : SyntaxTree) -> SyntaxTree {
  let text = syntax_template_repr(template)
  SyntaxTree::node("syntaxinert", [template]).with_runtime_value(
    "Base.Syntax", text,
  )
}

///|
fn syntax_template_repr(tree : SyntaxTree) -> String {
  match tree.head {
    "syntaxsymbol" | "identifier" => tree.value_option()
    "value" =>
      match tree.literal_value() {
        Some(value) => legacy_quote_repr(value)
        None => tree.value_option()
      }
    "globalref" => prefix_julia_lowering_global(tree.value_option())
    "inert" => {
      let inner = match tree.literal_value() {
        Some(value) => legacy_quote_repr(value)
        None => {
          let children = tree.children()
          if children.is_empty() {
            tree.value_option()
          } else {
            syntax_template_repr(children[0])
          }
        }
      }
      "(inert " + inner + ")"
    }
    "core" => "Core." + tree.value_option()
    "top" => tree.value_option()
    "nothing" => "nothing"
    _ => {
      let children = tree.children()
      if children.is_empty() {
        tree.head
      } else {
        let parts = [tree.head]
        for child in children {
          parts.push(syntax_template_repr(child))
        }
        "(" + parts.join(" ") + ")"
      }
    }
  }
}

///|
fn prefix_julia_lowering_global(name : String) -> String {
  if name.has_prefix("JuliaLowering.") {
    "Main." + name
  } else {
    name
  }
}

///|
fn eval_template_depth(value : @expr.Value, quote_depth : Int32) -> SyntaxTree {
  match value {
    @expr.Value::Expr(head="$", args=[inner]) if quote_depth == 0 =>
      SyntaxTree::node("syntaxunquote", [eval_template_depth(inner, 0)])
    @expr.Value::Expr(head="quote", args=[inner]) =>
      SyntaxTree::node("quote", [quote_inert_template(inner)])
    @expr.Value::Quote(inner) =>
      SyntaxTree::node("inert", [quote_inert_template(inner)])
    @expr.Value::Expr(head~, args=children) => {
      let child_depth = if head == "quote" {
        quote_depth + 1
      } else {
        quote_depth
      }
      let nodes : Array[SyntaxTree] = []
      for child in children {
        match child {
          @expr.Value::Line(..) => ()
          _ => nodes.push(eval_template_depth(child, child_depth))
        }
      }
      SyntaxTree::node(head, nodes)
    }
    @expr.Value::Sym(name) =>
      if quote_depth > 0 {
        SyntaxTree::leaf("value", value=name)
      } else {
        SyntaxTree::leaf("syntaxsymbol", value=name)
      }
    @expr.Value::Line(..) => SyntaxTree::leaf("nothing")
    _ => SyntaxTree::leaf("value", value=@expr.serialize(value))
  }
}

///|
fn compile_at_eval(
  args : Array[@expr.Value],
  ctx : LoweringContext,
  ir : LinearIR,
  needs_value : Bool,
  in_tail_pos : Bool,
) -> SyntaxTree? {
  let has_module = args.length() >= 4
  let module_value = if has_module {
    args[2]
  } else {
    @expr.Value::Global(mod=ctx.module_name, name=ctx.module_name)
  }
  let quoted = if has_module { args[3] } else { args[2] }
  let module_node = if !has_module {
    SyntaxTree::leaf("value", value=ctx.module_name)
  } else {
    let node = compile_value(module_value, ctx, ir, true, false).unwrap_or(
      SyntaxTree::leaf("nothing"),
    )
    if node.head == "globalref" {
      emit_tmp(ctx, ir, node)
    } else {
      node
    }
  }
  let eval_result_id = match ctx.lookup_slot("eval_result") {
    Some(id) => id
    None => ctx.declare_slot("eval_result", always_defined=true, fresh=true)
  }
  let eval_result = ctx.slot_ref("eval_result", eval_result_id)
  ctx.mark_slot_structural(eval_result_id)
  let unquoted : Array[@expr.Value] = []
  eval_unquote_values(quoted, unquoted)
  let interpolation_svecs : Array[SyntaxTree] = []
  for value in unquoted {
    let (expression, splatted) = match value {
      @expr.Value::Expr(head="...", args=[inner]) => (inner, true)
      _ => (value, false)
    }
    let node = compile_value(expression, ctx, ir, true, false).unwrap_or(
      SyntaxTree::leaf("nothing"),
    )
    let arg = if node.head == "slot" &&
      !ctx.active_loop_groups.is_empty() &&
      ctx.slot_always_defined(node) {
      node
    } else if node.head == "globalref" || node.head == "slot" {
      emit_tmp(ctx, ir, node)
    } else if is_valid_body_argument(ctx, node) {
      node
    } else {
      emit_tmp(ctx, ir, node)
    }
    if splatted {
      interpolation_svecs.push(
        emit_tmp(
          ctx,
          ir,
          SyntaxTree::node("call", [
            SyntaxTree::leaf("core", value="_apply_iterate"),
            SyntaxTree::leaf("top", value="iterate"),
            SyntaxTree::leaf("core", value="svec"),
            arg,
          ]),
        ),
      )
    } else {
      interpolation_svecs.push(emit_tmp(ctx, ir, core_call("svec", [arg])))
    }
  }
  let vals_outer = emit_tmp(ctx, ir, core_call("svec", interpolation_svecs))
  let template = eval_template(quoted)
  let interpolated = emit_tmp(
    ctx,
    ir,
    julia_lowering_call(ctx, "interpolate_syntax", [
      syntax_template_runtime_value(template),
      vals_outer,
    ]),
  )
  let context = SyntaxTree::leaf("value", value="SyntaxContext(#=omitted=#)").with_runtime_value(
    "SyntaxContext",
    "[SL(Main." + ctx.module_name + ",,*),]",
  )
  let filled = emit_tmp(
    ctx,
    ir,
    SyntaxTree::node("call", [
      SyntaxTree::leaf(
        "globalref",
        value="Base.JuliaLowering._eval_fill_context",
      ).with_runtime_value(
        "typeof(Base.JuliaLowering._eval_fill_context)", "Base.JuliaLowering._eval_fill_context",
      ),
      interpolated,
      context,
    ]),
  )
  let hook = SyntaxTree::node("call", [
    SyntaxTree::leaf("globalref", value="Base.JuliaLowering.at_eval_hook").with_runtime_value(
      "typeof(Base.JuliaLowering.at_eval_hook)", "Base.JuliaLowering.at_eval_hook",
    ),
    module_node,
    filled,
  ])
  ir.statements.push(SyntaxTree::node("=", [eval_result, hook]))
  ctx.mark_slot_defined(eval_result_id)
  if !ctx.in_function_method {
    ir.statements.push(SyntaxTree::leaf("latestworld"))
  }
  if !needs_value && !in_tail_pos {
    // _at_eval_code 的 block 最后一个表达式是 eval_result。
    ctx.mark_binding_read_for_slot(eval_result_id)
    ignore(emit_tmp(ctx, ir, eval_result))
  }
  if in_tail_pos {
    ctx.mark_binding_read_for_slot(eval_result_id)
    emit_return_value(ctx, ir, eval_result)
    None
  } else if needs_value {
    Some(eval_result)
  } else {
    None
  }
}

///|
priv struct EnumDictEntry {
  value : Int32
  name : String
}

///|
priv struct EnumDictTable {
  mut size : Int32
  mut count : Int32
  mut slots : Array[EnumDictEntry?]
}

///|
fn enum_hash(value : Int32) -> UInt64 {
  let seed = 0xbdd89aa982704029UL
  let mut mixed = 3UL * seed - value.to_int64().reinterpret_as_uint64()
  mixed = mixed ^ (mixed >> 32)
  mixed = mixed * 0x63652a4cd374b267UL
  mixed = mixed ^ (mixed >> 33)
  mixed
}

///|
fn enum_table_size(value : Int32) -> Int32 {
  let mut size = 16
  while size < value {
    size *= 2
  }
  size
}

///|
fn enum_dict_rehash(
  old : Array[EnumDictEntry?],
  new_size : Int32,
) -> Array[EnumDictEntry?] {
  let slots : Array[EnumDictEntry?] = []
  for _ in 0..<new_size {
    slots.push(None)
  }
  for entry in old {
    match entry {
      Some(item) => {
        let mut index = (enum_hash(item.value).to_int() & (new_size - 1)) + 1
        while slots[index - 1] is Some(_) {
          index = (index & (new_size - 1)) + 1
        }
        slots[index - 1] = Some(item)
      }
      None => ()
    }
  }
  slots
}

///|
fn enum_dict_insert(table : EnumDictTable, item : EnumDictEntry) -> Unit {
  if table.size == 0 {
    table.size = 4
    table.slots = enum_dict_rehash([], 4)
  }
  let mut index = (enum_hash(item.value).to_int() & (table.size - 1)) + 1
  while table.slots[index - 1] is Some(_) {
    index = (index & (table.size - 1)) + 1
  }
  table.slots[index - 1] = Some(item)
  table.count += 1
  if table.count * 3 > table.size * 2 {
    let new_size = enum_table_size(
      if table.count > 64000 {
        table.count * 2
      } else {
        table.count * 4
      },
    )
    table.slots = enum_dict_rehash(table.slots, new_size)
    table.size = new_size
  }
}

///|
fn enum_value_name(value : @expr.Value) -> String? {
  match value {
    @expr.Value::Sym(name) => Some(name)
    @expr.Value::Expr(head="::", args=[inner, _]) => enum_value_name(inner)
    _ => None
  }
}

///|
fn enum_integer_value(value : @expr.Value) -> Int32? {
  match value {
    @expr.Value::Int64(i) => Some(i.to_int())
    @expr.Value::Int32(i) => Some(i)
    @expr.Value::Int16(i) => Some(i.to_int())
    @expr.Value::Int8(i) => Some(i.to_int())
    @expr.Value::UInt8(i) => Some(i.to_int())
    @expr.Value::UInt16(i) => Some(i.to_int())
    _ => None
  }
}

///|
fn enum_template_value(text : String) -> SyntaxTree {
  SyntaxTree::leaf("value", value=text)
}

///|
fn enum_template_symbol(name : String) -> SyntaxTree {
  SyntaxTree::node("quote", [enum_template_value(name)])
}

///|
fn enum_template_call(name : String, args : Array[SyntaxTree]) -> SyntaxTree {
  let children : Array[SyntaxTree] = if name.is_empty() {
    args
  } else {
    [enum_template_value(name), ..args]
  }
  SyntaxTree::node("call", children)
}

///|
fn enum_template_dot(module_name : String, field : String) -> SyntaxTree {
  SyntaxTree::node(".", [
    enum_template_value(module_name),
    SyntaxTree::node("inert", [enum_template_value(field)]),
  ])
}

///|
/// Base.Enums `@enum` 的 source-template 展开。整段进入 at_eval_hook，
/// 常量顺序遵循 Dict 迭代顺序而非源码顺序。
fn compile_enum_macro(
  args : Array[@expr.Value],
  ctx : LoweringContext,
  ir : LinearIR,
  needs_value : Bool,
  in_tail_pos : Bool,
) -> SyntaxTree? {
  let payload = macro_payload(args)
  if payload.is_empty() {
    return None
  }
  let type_name = match enum_value_name(payload[0]) {
    Some(name) => name
    None => return None
  }
  let base_type = match payload[0] {
    @expr.Value::Expr(head="::", args=[_, @expr.Value::Sym(base)]) => base
    _ => "Int32"
  }
  let mut specs = payload[1:].to_owned()
  if specs.length() == 1 {
    match specs[0] {
      @expr.Value::Expr(head="block", args=body) => specs = body
      _ => ()
    }
  }
  let members : Array[EnumDictEntry] = []
  let mut next_value = 0
  for spec in specs {
    match spec {
      @expr.Value::Line(..) => ()
      @expr.Value::Sym(name) => {
        members.push({ value: next_value, name, })
        next_value += 1
      }
      @expr.Value::Expr(head="=" | "kw", args=[lhs, rhs]) =>
        match (enum_value_name(lhs), enum_integer_value(rhs)) {
          (Some(name), Some(value)) => {
            members.push({ value, name, })
            next_value = value + 1
          }
          _ => ()
        }
      _ => ()
    }
  }
  if members.is_empty() {
    return None
  }
  let table : EnumDictTable = { size: 0, count: 0, slots: [], }
  for kw_member in members {
    enum_dict_insert(table, kw_member)
  }
  let mut dict_text = "Dict{" + base_type + ", Symbol}("
  let mut first_dict = true
  let mut min_value = members[0].value
  let mut max_value = members[0].value
  let mut values_text = ""
  for i in 0..<members.length() {
    let value = members[i].value
    if value < min_value {
      min_value = value
    }
    if value > max_value {
      max_value = value
    }
    if i > 0 {
      values_text += ", "
    }
    values_text += value.to_string()
  }
  let ordered_members : Array[EnumDictEntry] = []
  for entry in table.slots {
    match entry {
      Some(kw_member2) => {
        ordered_members.push(kw_member2)
        if !first_dict {
          dict_text += ", "
        }
        first_dict = false
        dict_text += kw_member2.value.to_string() + " => :" + kw_member2.name
      }
      None => ()
    }
  }
  dict_text += ")"

  let type_curly = SyntaxTree::node("curly", [
    enum_template_value("Enum"),
    enum_template_value(base_type),
  ])
  let primitive = SyntaxTree::node("primitive", [
    SyntaxTree::node("<:", [
      SyntaxTree::node("escape", [enum_template_value(type_name)]),
      type_curly,
    ]),
    enum_template_value("32"),
  ])
  let definition = SyntaxTree::node("macrocall", [
    enum_template_dot("Base", "@__doc__"),
    primitive,
  ])

  let x_node = enum_template_value("x")
  let membership = if members.length() == max_value - min_value + 1 {
    SyntaxTree::node("comparison", [
      enum_template_value(min_value.to_string()),
      enum_template_value("<="),
      x_node,
      enum_template_value("<="),
      enum_template_value(max_value.to_string()),
    ])
  } else {
    let mut result : SyntaxTree? = None
    for kw_member3 in members {
      let equality = enum_template_call("==", [
        x_node,
        enum_template_value(kw_member3.value.to_string()),
      ])
      match result {
        None => result = Some(equality)
        Some(previous) =>
          result = Some(SyntaxTree::node("||", [previous, equality]))
      }
    }
    result.unwrap_or(SyntaxTree::leaf("nothing"))
  }
  let argument_error = enum_template_call("enum_argument_error", [
    enum_template_symbol(type_name),
    x_node,
  ])
  let membership_guard = SyntaxTree::node("||", [membership, argument_error])
  let bitcast = enum_template_call("bitcast", [
    enum_template_value(type_name),
    enum_template_call("convert", [enum_template_value(base_type), x_node]),
  ])
  let kw_constructor = SyntaxTree::node("function", [
    enum_template_call(type_name, [
      SyntaxTree::node("::", [x_node, enum_template_value("Integer")]),
    ]),
    SyntaxTree::node("block", [
      membership_guard,
      SyntaxTree::node("return", [bitcast]),
    ]),
  ])

  let type_arg = SyntaxTree::node("::", [
    SyntaxTree::node("curly", [
      enum_template_value("Type"),
      enum_template_value(type_name),
    ]),
  ])
  let namemap = SyntaxTree::node("=", [
    enum_template_call("", [enum_template_dot("Enums", "namemap"), type_arg]),
    SyntaxTree::node("block", [enum_template_value(dict_text)]),
  ])
  let typemin = SyntaxTree::node("=", [
    enum_template_call("", [
      enum_template_dot("Base", "typemin"),
      SyntaxTree::node("::", [
        enum_template_value("x"),
        SyntaxTree::node("curly", [
          enum_template_value("Type"),
          enum_template_value(type_name),
        ]),
      ]),
    ]),
    SyntaxTree::node("block", [
      enum_template_call(type_name, [enum_template_value(min_value.to_string())]),
    ]),
  ])
  let typemax = SyntaxTree::node("=", [
    enum_template_call("", [
      enum_template_dot("Base", "typemax"),
      SyntaxTree::node("::", [
        enum_template_value("x"),
        SyntaxTree::node("curly", [
          enum_template_value("Type"),
          enum_template_value(type_name),
        ]),
      ]),
    ]),
    SyntaxTree::node("block", [
      enum_template_call(type_name, [enum_template_value(max_value.to_string())]),
    ]),
  ])

  let type_hash = enum_template_value("type_hash")
  let hash_call = enum_template_call("hash", [enum_template_value(type_name)])
  let hash_method = SyntaxTree::node("=", [
    enum_template_call("", [
      enum_template_dot("Enums", "_enum_hash"),
      SyntaxTree::node("::", [
        enum_template_value("x"),
        enum_template_value(type_name),
      ]),
      SyntaxTree::node("::", [
        enum_template_value("h"),
        enum_template_value("UInt"),
      ]),
    ]),
    SyntaxTree::node("block", [
      enum_template_call("hash", [
        type_hash,
        enum_template_call("hash", [
          enum_template_call("Integer", [enum_template_value("x")]),
          enum_template_value("h"),
        ]),
      ]),
    ]),
  ])
  let hash_let = SyntaxTree::node("let", [
    SyntaxTree::node("=", [type_hash, hash_call]),
    SyntaxTree::node("block", [hash_method]),
  ])

  let comprehension = SyntaxTree::node("typed_comprehension", [
    enum_template_value("Any"),
    SyntaxTree::node("generator", [
      enum_template_call(type_name, [enum_template_value("v")]),
      SyntaxTree::node("=", [
        enum_template_value("v"),
        enum_template_value(base_type + "[" + values_text + "]"),
      ]),
    ]),
  ])
  let insts = enum_template_value("insts")
  let instances_method = SyntaxTree::node("=", [
    enum_template_call("", [
      enum_template_dot("Base", "instances"),
      SyntaxTree::node("::", [
        SyntaxTree::node("curly", [
          enum_template_value("Type"),
          enum_template_value(type_name),
        ]),
      ]),
    ]),
    SyntaxTree::node("block", [insts]),
  ])
  let instances_let = SyntaxTree::node("let", [
    SyntaxTree::node("=", [
      insts,
      SyntaxTree::node("tuple", [SyntaxTree::node("...", [comprehension])]),
    ]),
    SyntaxTree::node("block", [instances_method]),
  ])

  let statements = [
    definition, kw_constructor, namemap, typemin, typemax, hash_let, instances_let,
  ]
  for kw_member4 in ordered_members {
    statements.push(
      SyntaxTree::node("const", [
        SyntaxTree::node("=", [
          enum_template_value(kw_member4.name),
          enum_template_call(type_name, [
            enum_template_value(kw_member4.value.to_string()),
          ]),
        ]),
      ]),
    )
  }
  statements.push(enum_template_value("nothing"))
  let result = emit_tmp(ctx, ir, toplevel_eval_hook_templates(statements, ctx))
  ir.statements.push(SyntaxTree::leaf("latestworld"))
  if in_tail_pos {
    emit_return_value(ctx, ir, result)
    return None
  }
  if needs_value {
    return Some(result)
  }
  None
}

///|
fn macro_name_is(args : Array[@expr.Value], expected : String) -> Bool {
  let matches = fn(text : String) -> Bool {
    text == expected ||
    (expected.has_prefix("@") && text.has_suffix("." + expected)) ||
    (!expected.has_prefix("@") && text.has_suffix("." + expected))
  }
  match args.get(0) {
    Some(@expr.Value::Sym(name)) => matches(name)
    Some(@expr.Value::Global(name=text, ..)) => matches(text)
    Some(@expr.Value::Expr(head=".", args=[_, @expr.Value::Quote(name)])) =>
      match name {
        @expr.Value::Sym(text) => matches(text)
        _ => false
      }
    _ => false
  }
}

///|
fn macro_is_symbolic_goto(args : Array[@expr.Value]) -> Bool {
  macro_name_is(args, "@goto")
}

///|
fn macro_is_symbolic_label(args : Array[@expr.Value]) -> Bool {
  macro_name_is(args, "@label")
}

///|
fn macro_payload(args : Array[@expr.Value]) -> Array[@expr.Value] {
  // 行号节点可能出现在宏名之后；去掉它后剩余的就是宏参数。
  let result : Array[@expr.Value] = []
  for i in 1..<args.length() {
    match args[i] {
      @expr.Value::Line(..) => ()
      _ => result.push(args[i])
    }
  }
  result
}

///|
fn compile_symbolic_goto(
  args : Array[@expr.Value],
  ctx : LoweringContext,
  ir : LinearIR,
) -> SyntaxTree? {
  let payload = macro_payload(args)
  let name = match payload.get(0) {
    Some(@expr.Value::Sym(name)) => name
    _ => return None
  }
  let label = match ctx.symbolic_labels.get(name) {
    Some(label) => label
    None => {
      // 前向 @goto：先占用一个稳定编号，@label 出现时复用。
      let label = ctx.fresh_label()
      ctx.symbolic_labels.set(name, label)
      label
    }
  }
  emit_symbolic_goto_cleanup(ctx, ir)
  ir.statements.push(SyntaxTree::labeled_node("goto", label.to_string(), []))
  None
}

///|
/// @goto 可跳出任意 try/catch 层；按线性 IR 的跳转约定清理异常栈和 handler。
fn emit_symbolic_goto_cleanup(ctx : LoweringContext, ir : LinearIR) -> Unit {
  if !ctx.catch_tokens.is_empty() {
    let token = ctx.catch_tokens[ctx.catch_tokens.length() - 1]
    ir.statements.push(SyntaxTree::node("pop_exception", [token]))
  }
  if !ctx.handler_tokens.is_empty() {
    // catch pad 自身的 enter 已在进入 catch 前弹出；这里剩余的是
    // 外层 try 的 handler，跳出当前 try/catch 时必须全部 leave。
    emit_leave_handlers(ctx, ir, 0)
  }
}

///|
fn compile_symbolic_label(
  args : Array[@expr.Value],
  ctx : LoweringContext,
  ir : LinearIR,
  needs_value : Bool,
  in_tail_pos : Bool,
) -> SyntaxTree? {
  let payload = macro_payload(args)
  match payload.get(0) {
    Some(@expr.Value::Sym(name)) if payload.length() == 1 && name != "_" => {
      let label = match ctx.symbolic_labels.get(name) {
        Some(label) => label
        None => {
          let label = ctx.fresh_label()
          ctx.symbolic_labels.set(name, label)
          label
        }
      }
      ir.statements.push(
        SyntaxTree::labeled_node("label", label.to_string(), []),
      )
      if in_tail_pos {
        emit_return_value(ctx, ir, SyntaxTree::leaf("nothing"))
      }
      None
    }
    _ =>
      if payload.length() >= 1 {
        compile_symbolic_block(
          payload[0],
          if payload.length() >= 2 {
            Some(payload[1])
          } else {
            None
          },
          ctx,
          ir,
          needs_value,
          in_tail_pos,
        )
      } else {
        None
      }
  }
}

///|
fn compile_symbolic_block(
  first : @expr.Value,
  second : @expr.Value?,
  ctx : LoweringContext,
  ir : LinearIR,
  needs_value : Bool,
  in_tail_pos : Bool,
) -> SyntaxTree? {
  let body = match second {
    Some(body) => body
    None => first
  }
  let end_label = ctx.fresh_label()
  let result = if needs_value || in_tail_pos {
    let slot = ctx.new_late_internal_slot()
    if ctx.in_function_method {
      ctx.mark_slot_tail_temp(slot_id_of(slot))
    }
    Some(slot)
  } else {
    None
  }
  if result is Some(slot) {
    ctx.mark_slot_defined(slot_id_of(slot))
  }
  ctx.break_labels.push(end_label)
  match result {
    Some(slot) => ctx.break_value_slots.push(slot)
    None => ()
  }
  let body_value = compile_value(body, ctx, ir, result is Some(_), false)
  ignore(ctx.break_labels.pop())
  if result is Some(_) {
    ignore(ctx.break_value_slots.pop())
  }
  match (result, body_value) {
    (Some(slot), Some(value)) if value.head != "nothing" => {
      let saved = if value.head == "ssavalue" ||
        is_valid_body_argument(ctx, value) {
        value
      } else {
        emit_tmp(ctx, ir, value)
      }
      ir.statements.push(SyntaxTree::node("=", [slot, saved]))
      ctx.mark_slot_defined(slot_id_of(slot))
    }
    _ => ()
  }
  ir.statements.push(
    SyntaxTree::labeled_node("label", end_label.to_string(), []),
  )
  match result {
    Some(slot) => {
      let id = slot_id_of(slot)
      let defined_label = ctx.fresh_label()
      let done_label = ctx.fresh_label()
      let isdef = emit_tmp(ctx, ir, SyntaxTree::node("isdefined", [slot]))
      ir.statements.push(
        SyntaxTree::labeled_node("gotoifnot", defined_label.to_string(), [isdef]),
      )
      ir.statements.push(
        SyntaxTree::labeled_node("goto", done_label.to_string(), []),
      )
      ir.statements.push(
        SyntaxTree::labeled_node("label", defined_label.to_string(), []),
      )
      ir.statements.push(
        SyntaxTree::node("=", [slot, SyntaxTree::leaf("nothing")]),
      )
      ir.statements.push(
        SyntaxTree::labeled_node("label", done_label.to_string(), []),
      )
      ctx.mark_slot_read(id)
      if in_tail_pos {
        emit_return_value(ctx, ir, slot)
        None
      } else {
        Some(slot)
      }
    }
    None => None
  }
}

///|
fn compile_break_value(
  args : Array[@expr.Value],
  ctx : LoweringContext,
  ir : LinearIR,
) -> SyntaxTree? {
  // 解析结果的 `break _ value` 被拆成 `break`、`_`、`value` 三个 children。
  let value = if args.length() >= 2 {
    match args[0] {
      @expr.Value::Sym("_") => Some(args[1])
      _ => if args.length() >= 3 { Some(args[2]) } else { None }
    }
  } else {
    None
  }
  match value {
    Some(expr) =>
      match ctx.break_labels.last() {
        Some(label) => {
          let compiled = compile_value(expr, ctx, ir, true, false).unwrap_or(
            SyntaxTree::leaf("nothing"),
          )
          // 当前 @label 结果槽由 break_value_slots 栈提供。
          match ctx.break_value_slots.last() {
            Some(slot) => {
              let saved = if compiled.head == "ssavalue" ||
                is_valid_body_argument(ctx, compiled) {
                compiled
              } else {
                emit_tmp(ctx, ir, compiled)
              }
              ir.statements.push(SyntaxTree::node("=", [slot, saved]))
              ctx.mark_slot_defined(slot_id_of(slot))
            }
            None => ()
          }
          ir.statements.push(
            SyntaxTree::labeled_node("goto", label.to_string(), []),
          )
          None
        }
        None => compile_break(ctx, ir)
      }
    None => compile_break(ctx, ir)
  }
}

///|
/// Base `@show`：每个表达式先存入本地 `value`，打印 `repr(value)`，
/// 最后整个块返回最后一个 value。
fn compile_show_macro(
  args : Array[@expr.Value],
  ctx : LoweringContext,
  ir : LinearIR,
  needs_value : Bool,
  in_tail_pos : Bool,
) -> SyntaxTree? {
  let payload = macro_payload(args)
  let mut last_value : SyntaxTree? = None
  for expr in payload {
    // 与 `println(label, repr(begin local value = ex end))` 的参数顺序一致：
    // 先物化 println/repr，再对 ex 求值。
    let println_fn = emit_tmp(
      ctx,
      ir,
      SyntaxTree::leaf("globalref", value="Base.println"),
    )
    let repr_fn = emit_tmp(
      ctx,
      ir,
      SyntaxTree::leaf("globalref", value="Base.repr"),
    )
    let value = compile_value(expr, ctx, ir, true, false).unwrap_or(
      SyntaxTree::leaf("nothing"),
    )
    let value = if value.head == "ssavalue" ||
      is_valid_body_argument(ctx, value) {
      value
    } else {
      emit_tmp(ctx, ir, value)
    }
    let id = ctx.declare_slot("value", always_defined=true, fresh=true)
    let slot = ctx.slot_ref("value", id)
    ir.statements.push(SyntaxTree::node("=", [slot, value]))
    ctx.mark_slot_defined(id)
    let repr = emit_tmp(ctx, ir, SyntaxTree::node("call", [repr_fn, value]))
    let label = show_expression_label(expr)
    ir.statements.push(
      SyntaxTree::node("call", [
        println_fn,
        SyntaxTree::leaf("value", value=json_quote(label + " = ")),
        repr,
      ]),
    )
    last_value = Some(slot)
  }
  let result = last_value.unwrap_or(SyntaxTree::leaf("nothing"))
  finish_value_expression(result, ctx, ir, needs_value, in_tail_pos)
}

///|
fn show_expression_label(expr : @expr.Value) -> String {
  match expr {
    @expr.Value::Sym(name) => name
    @expr.Value::Expr(head="tuple", args=children) => {
      let parts : Array[String] = []
      for child in children {
        parts.push(show_expression_label(child))
      }
      "(" + parts.join(", ") + ")"
    }
    @expr.Value::Char(bits) => char_repr(bits)
    @expr.Value::Expr(head="call", args=children) => {
      let parts : Array[String] = []
      for child in children {
        parts.push(show_expression_label(child))
      }
      let op = if parts.is_empty() { "" } else { parts[0] }
      if parts.length() >= 3 && is_operator_source_name(op) {
        let mut text = parts[1]
        for i in 2..<parts.length() {
          text += " " + op + " " + parts[i]
        }
        text
      } else {
        let args_text = if parts.length() > 1 {
          parts[1:].join(", ")
        } else {
          ""
        }
        op + "(" + args_text + ")"
      }
    }
    _ => @expr.serialize(expr)
  }
}

///|
fn is_operator_source_name(name : String) -> Bool {
  if name.is_empty() {
    return false
  }
  let c = name[0]
  !(c >= 'a' && c <= 'z') && !(c >= 'A' && c <= 'Z') && c != '@'
}

///|
/// 对应 `expand_docs`：先求值定义并保存到 `val`，再调用 Docs.doc!。
/// 文档表达式的结果是 `val`；无定义值时最终返回 `nothing`。
fn compile_doc_macro(
  args : Array[@expr.Value],
  ctx : LoweringContext,
  ir : LinearIR,
  needs_value : Bool,
  in_tail_pos : Bool,
) -> SyntaxTree? {
  if args.length() < 4 {
    return None
  }
  let doc_value = args[2]
  let definition = args[3]
  match definition {
    @expr.Value::Expr(head="module" | "baremodule", args=_) =>
      match doc_value {
        @expr.Value::Str(_) => {
          let module_template = docmodule_ast_template(
            definition, doc_value, ctx,
          )
          let result = emit_tmp(
            ctx,
            ir,
            toplevel_eval_hook_templates([module_template], ctx),
          )
          ir.statements.push(SyntaxTree::leaf("latestworld"))
          if in_tail_pos {
            emit_return_value(ctx, ir, result)
            return None
          }
          return Some(result)
        }
        _ => ()
      }
    _ => ()
  }
  match definition {
    @expr.Value::Sym(name) =>
      return compile_doc_identifier(
        name, doc_value, ctx, ir, needs_value, in_tail_pos,
      )
    @expr.Value::Expr(head="tuple", args=targets) =>
      return compile_doc_multiple_bindings(
        targets, doc_value, ctx, ir, needs_value, in_tail_pos,
      )
    @expr.Value::Expr(head="call", ..) =>
      return compile_undocumentable_expression(
        definition, ctx, ir, needs_value, in_tail_pos,
      )
    _ => ()
  }
  let val_id = ctx.declare_slot("val", always_defined=true, fresh=true)
  let val_slot = ctx.slot_ref("val", val_id)
  ir.statements.push(SyntaxTree::node("newvar", [val_slot]))
  let defined_label = ctx.fresh_label()
  ir.statements.push(
    SyntaxTree::labeled_node("gotoifnot", defined_label.to_string(), [
      SyntaxTree::leaf("value", value="true"),
    ]),
  )
  let saved_source_location = ir.source_location
  match definition {
    @expr.Value::Expr(head="struct", args=[_, _, body])
    | @expr.Value::Expr(head="struct", args=[_, body]) =>
      match body {
        @expr.Value::Expr(head="block", args~) => {
          let mut next_line = saved_source_location
          let mut found = false
          for child in args {
            if !found {
              match child {
                @expr.Value::Line(line~, ..) => next_line = line
                @expr.Value::Str(_) => ()
                _ if next_line > saved_source_location + 1 => {
                  ir.source_location = next_line
                  found = true
                }
                _ => ()
              }
            }
          }
        }
        _ => ()
      }
    _ => ()
  }
  let definition_value = compile_value(definition, ctx, ir, true, false)
  ir.source_location = saved_source_location
  match definition_value {
    Some(node) => {
      let value_arg = if node.head == "ssavalue" ||
        is_valid_body_argument(ctx, node) {
        node
      } else {
        emit_tmp(ctx, ir, node)
      }
      ir.statements.push(SyntaxTree::node("=", [val_slot, value_arg]))
    }
    None =>
      ir.statements.push(
        SyntaxTree::node("=", [val_slot, SyntaxTree::leaf("nothing")]),
      )
  }
  ctx.mark_slot_defined(val_id)
  ir.statements.push(
    SyntaxTree::labeled_node("label", defined_label.to_string(), []),
  )
  let target_name = doc_binding_name(definition)
  let binding = emit_tmp(
    ctx,
    ir,
    SyntaxTree::node("call", [
      SyntaxTree::leaf("globalref", value="Base.Docs.Binding").with_runtime_value(
        "DataType", "Base.Docs.Binding",
      ),
      SyntaxTree::leaf("value", value=ctx.module_name),
      symbol_node(target_name),
    ]),
  )
  let field_docs = doc_struct_field_docs(definition)
  let is_struct_definition = match definition {
    @expr.Value::Expr(head="struct", ..) => true
    _ => false
  }
  let docstr = compile_doc_string(
    doc_value,
    ctx,
    ir,
    field_docs~,
    always_include_fields=is_struct_definition,
  )
  let signature = doc_signature_type(definition, ctx, ir)
  ignore(
    emit_tmp(
      ctx,
      ir,
      SyntaxTree::node("call", [
        SyntaxTree::leaf("globalref", value="Base.Docs.doc!").with_runtime_value(
          "typeof(Base.Docs.doc!)", "Base.Docs.doc!",
        ),
        SyntaxTree::leaf("value", value=ctx.module_name),
        binding,
        docstr,
        signature,
      ]),
    ),
  )
  let done_label = ctx.fresh_label()
  ir.statements.push(
    SyntaxTree::labeled_node("gotoifnot", done_label.to_string(), [
      SyntaxTree::leaf("value", value="true"),
    ]),
  )
  ctx.mark_slot_read(val_id)
  if in_tail_pos {
    emit_return_value(ctx, ir, val_slot)
    ir.statements.push(
      SyntaxTree::labeled_node("label", done_label.to_string(), []),
    )
    emit_return_value(ctx, ir, SyntaxTree::leaf("nothing"))
    None
  } else {
    ir.statements.push(
      SyntaxTree::labeled_node("label", done_label.to_string(), []),
    )
    if needs_value {
      Some(val_slot)
    } else {
      None
    }
  }
}

///|
/// 非 basic 表达式不能作为文档绑定；Base.docm 在宏展开期生成 error 调用。
fn compile_undocumentable_expression(
  definition : @expr.Value,
  ctx : LoweringContext,
  ir : LinearIR,
  needs_value : Bool,
  in_tail_pos : Bool,
) -> SyntaxTree? {
  let rendered = show_expression_label(definition)
  let message = "cannot document the following expression:\n\n" + rendered
  let call = SyntaxTree::node("call", [
    SyntaxTree::leaf("value", value="error"),
    SyntaxTree::leaf("value", value=json_quote(message)),
    SyntaxTree::leaf("value", value=json_quote("\n")),
  ])
  finish_value_expression(call, ctx, ir, needs_value, in_tail_pos)
}

///|
/// `@doc x y` 中的 y 是被引用的 binding，不会作为普通表达式先求值。
fn compile_doc_identifier(
  name : String,
  doc_value : @expr.Value,
  ctx : LoweringContext,
  ir : LinearIR,
  needs_value : Bool,
  in_tail_pos : Bool,
) -> SyntaxTree? {
  let binding = emit_tmp(
    ctx,
    ir,
    SyntaxTree::node("call", [
      SyntaxTree::leaf("globalref", value="Base.Docs.Binding").with_runtime_value(
        "DataType", "Base.Docs.Binding",
      ),
      SyntaxTree::leaf("value", value=ctx.module_name),
      symbol_node(name),
    ]),
  )
  let docstr = compile_doc_string(doc_value, ctx, ir, field_docs=[])
  let union_node = emit_tmp(ctx, ir, global_node(ctx, "Union"))
  let signature = emit_tmp(ctx, ir, core_call("apply_type", [union_node]))
  let result = emit_tmp(
    ctx,
    ir,
    SyntaxTree::node("call", [
      SyntaxTree::leaf("globalref", value="Base.Docs.doc!").with_runtime_value(
        "typeof(Base.Docs.doc!)", "Base.Docs.doc!",
      ),
      SyntaxTree::leaf("value", value=ctx.module_name),
      binding,
      docstr,
      signature,
    ]),
  )
  finish_value_expression(result, ctx, ir, needs_value, in_tail_pos)
}

///|
fn compile_doc_multiple_bindings(
  targets : Array[@expr.Value],
  doc_value : @expr.Value,
  ctx : LoweringContext,
  ir : LinearIR,
  needs_value : Bool,
  in_tail_pos : Bool,
) -> SyntaxTree? {
  let ref_value = SyntaxTree::leaf(
    "value",
    value="Base.RefValue{Base.Docs.DocStr}(#undef)",
  )
  let mut result : SyntaxTree? = None
  let mut first = true
  for target in targets {
    let name = doc_binding_name(target)
    if name.is_empty() {
      continue
    }
    let binding = emit_tmp(
      ctx,
      ir,
      SyntaxTree::node("call", [
        SyntaxTree::leaf("globalref", value="Base.Docs.Binding").with_runtime_value(
          "DataType", "Base.Docs.Binding",
        ),
        SyntaxTree::leaf("value", value=ctx.module_name),
        symbol_node(name),
      ]),
    )
    let shared_docstr = if first {
      first = false
      let docstr = compile_doc_string(doc_value, ctx, ir, field_docs=[])
      let stored = emit_tmp(
        ctx,
        ir,
        SyntaxTree::node("call", [
          SyntaxTree::leaf("value", value="setindex!"),
          ref_value,
          docstr,
        ]),
      )
      emit_tmp(
        ctx,
        ir,
        SyntaxTree::node("call", [
          SyntaxTree::leaf("value", value="getindex"),
          stored,
        ]),
      )
    } else {
      emit_tmp(
        ctx,
        ir,
        SyntaxTree::node("call", [
          SyntaxTree::leaf("value", value="getindex"),
          ref_value,
        ]),
      )
    }
    let metadata = doc_metadata_dict(ctx, ir, [])
    let docstr = emit_tmp(
      ctx,
      ir,
      SyntaxTree::node("call", [
        SyntaxTree::leaf("globalref", value="Base.Docs.docstr"),
        shared_docstr,
        metadata,
      ]),
    )
    let union_node = emit_tmp(ctx, ir, global_node(ctx, "Union"))
    let sig = emit_tmp(ctx, ir, core_call("apply_type", [union_node]))
    result = Some(
      emit_tmp(
        ctx,
        ir,
        SyntaxTree::node("call", [
          SyntaxTree::leaf("globalref", value="Base.Docs.doc!"),
          SyntaxTree::leaf("value", value=ctx.module_name),
          binding,
          docstr,
          sig,
        ]),
      ),
    )
  }
  match result {
    Some(value) =>
      finish_value_expression(value, ctx, ir, needs_value, in_tail_pos)
    None =>
      finish_value_expression(
        SyntaxTree::leaf("nothing"),
        ctx,
        ir,
        needs_value,
        in_tail_pos,
      )
  }
}

///|
fn compile_doc_string(
  doc_value : @expr.Value,
  ctx : LoweringContext,
  ir : LinearIR,
  field_docs~ : Array[(String, String)],
  always_include_fields~ : Bool = false,
) -> SyntaxTree {
  match doc_value {
    @expr.Value::Expr(head="macrocall", args=macro_args) if macro_args.length() >=
      3 =>
      match macro_args[0] {
        @expr.Value::Sym("@raw_str")
        | @expr.Value::Global(name="@raw_str", ..) =>
          match macro_args[2] {
            @expr.Value::Str(text) => {
              let metadata = doc_metadata_dict(
                ctx,
                ir,
                field_docs,
                always_include_fields~,
              )
              let text_node = SyntaxTree::leaf("value", value=json_quote(text))
              return emit_tmp(
                ctx,
                ir,
                SyntaxTree::node("call", [
                  SyntaxTree::leaf("globalref", value="Base.Docs.docstr"),
                  text_node,
                  metadata,
                ]),
              )
            }
            _ => ()
          }
        _ => ()
      }
    _ => ()
  }
  match doc_value {
    @expr.Value::Str(text) => {
      let svec = emit_tmp(
        ctx,
        ir,
        SyntaxTree::node("call", [
          SyntaxTree::leaf("globalref", value="Core.svec").with_runtime_value(
            "typeof(Core.svec)", "Core.svec",
          ),
          SyntaxTree::leaf("value", value=json_quote(text)),
        ]),
      )
      let metadata = doc_metadata_dict(
        ctx,
        ir,
        field_docs,
        always_include_fields~,
      )
      return emit_tmp(
        ctx,
        ir,
        SyntaxTree::node("call", [
          SyntaxTree::leaf("globalref", value="Base.Docs.docstr").with_runtime_value(
            "typeof(Base.Docs.docstr)", "Base.Docs.docstr",
          ),
          svec,
          metadata,
        ]),
      )
    }
    _ => ()
  }
  let parts : Array[SyntaxTree] = []
  let is_string = match doc_value {
    @expr.Value::Expr(head="string", ..) => true
    _ => false
  }
  if is_string {
    match doc_value {
      @expr.Value::Expr(head="string", args=children) =>
        for child in children {
          match compile_value(child, ctx, ir, true, false) {
            Some(node) =>
              if is_valid_body_argument(ctx, node) {
                parts.push(node)
              } else {
                parts.push(emit_tmp(ctx, ir, node))
              }
            None => ()
          }
        }
      _ => ()
    }
  } else {
    let doc_object = match compile_value(doc_value, ctx, ir, true, false) {
      Some(node) => emit_tmp(ctx, ir, node)
      None => SyntaxTree::leaf("value", value="\"\"")
    }
    let metadata = doc_metadata_dict(
      ctx,
      ir,
      field_docs,
      always_include_fields~,
    )
    return emit_tmp(
      ctx,
      ir,
      SyntaxTree::node("call", [
        SyntaxTree::leaf("globalref", value="Base.Docs.docstr"),
        doc_object,
        metadata,
      ]),
    )
  }
  let svec = emit_tmp(
    ctx,
    ir,
    SyntaxTree::node(
      "call",
      [SyntaxTree::leaf("globalref", value="Core.svec"), ..parts],
    ),
  )
  let metadata = doc_metadata_dict(ctx, ir, field_docs, always_include_fields~)
  emit_tmp(
    ctx,
    ir,
    SyntaxTree::node("call", [
      SyntaxTree::leaf("globalref", value="Base.Docs.docstr").with_runtime_value(
        "typeof(Base.Docs.docstr)", "Base.Docs.docstr",
      ),
      svec,
      metadata,
    ]),
  )
}

///|
/// Base.@doc 对 module 的标准展开：保留 module，在其 body 末尾追加
/// `Base.Docs.doc!`。这里构造的是 syntaxinert 中的源码模板，不提前求值。
fn docmodule_ast_template(
  definition : @expr.Value,
  doc_value : @expr.Value,
  ctx : LoweringContext,
) -> SyntaxTree {
  match definition {
    @expr.Value::Expr(head=module_head, args=module_args) => {
      let new_args : Array[SyntaxTree] = []
      let mut module_name = ""
      for i in 0..<(module_args.length() - 1) {
        let arg = module_args[i]
        match arg {
          @expr.Value::Sym(name) if i == 1 => module_name = name
          _ => ()
        }
        new_args.push(source_ast_template(arg))
      }
      match module_args.last() {
        Some(@expr.Value::Expr(head="block", args=body)) => {
          let body_nodes : Array[SyntaxTree] = []
          for child in body {
            match child {
              @expr.Value::Line(..) => ()
              _ => body_nodes.push(source_ast_template(child))
            }
          }
          body_nodes.push(docmodule_call_template(module_name, doc_value, ctx))
          new_args.push(SyntaxTree::node("block", body_nodes))
        }
        Some(arg) => new_args.push(source_ast_template(arg))
        None => ()
      }
      SyntaxTree::node(module_head, new_args)
    }
    _ => source_ast_template(definition)
  }
}

///|
fn docmodule_call_template(
  module_name : String,
  doc_value : @expr.Value,
  ctx : LoweringContext,
) -> SyntaxTree {
  let doc_text = match doc_value {
    @expr.Value::Str(text) => text
    _ => ""
  }
  let module_sym = SyntaxTree::leaf("value", value=module_name)
  let module_quote = SyntaxTree::node("quote", [module_sym])
  let module_binding = SyntaxTree::node("call", [
    SyntaxTree::leaf("globalref", value="Base.Docs.Binding"),
    SyntaxTree::node("macrocall", [
      SyntaxTree::node(".", [
        SyntaxTree::leaf("value", value="Base"),
        SyntaxTree::node("inert", [
          SyntaxTree::leaf("value", value="@__MODULE__"),
        ]),
      ]),
    ]),
    module_quote,
  ])
  let source_path = json_quote(ctx.source_filename)
  let source_line = ctx.source_first_line.to_string()
  let metadata = SyntaxTree::node("call", [
    SyntaxTree::leaf("top", value="Dict{Symbol, Any}"),
    SyntaxTree::leaf("value", value=":path => " + source_path),
    SyntaxTree::leaf("value", value=":linenumber => " + source_line),
    SyntaxTree::node("call", [
      SyntaxTree::leaf("top", value="Pair"),
      SyntaxTree::node("inert", [SyntaxTree::leaf("value", value="module")]),
      module_sym,
    ]),
  ])
  let docstr = SyntaxTree::node("call", [
    SyntaxTree::leaf("globalref", value="Base.Docs.docstr"),
    SyntaxTree::node("call", [
      SyntaxTree::leaf("globalref", value="Core.svec"),
      SyntaxTree::leaf("value", value=json_quote(doc_text)),
    ]),
    metadata,
  ])
  SyntaxTree::node("call", [
    SyntaxTree::leaf("globalref", value="Base.Docs.doc!"),
    module_sym,
    module_binding,
    docstr,
  ])
}

///|
fn doc_binding_name(definition : @expr.Value) -> String {
  match definition {
    @expr.Value::Sym(name) => name
    @expr.Value::Expr(head="struct", args=[_, header, _])
    | @expr.Value::Expr(head="struct", args=[header, _]) => {
      let (name, _, _) = parse_type_header(header)
      if name.is_empty() {
        canonical_binding_name(header).unwrap_or("")
      } else {
        name
      }
    }
    @expr.Value::Expr(head="abstract", args=[spec])
    | @expr.Value::Expr(head="primitive", args=[spec, _]) => {
      let (name, _, _) = parse_type_header(spec)
      name
    }
    _ =>
      match struct_def_signature(definition) {
        Some(sig) =>
          match function_call_signature(sig) {
            Some(
              @expr.Value::Expr(
                head="call",
                args=[@expr.Value::Expr(head="::", args=[_, ty]), ..],
              ),
            ) => doc_callable_type_name(ty)
            _ => function_name(sig).unwrap_or("")
          }
        None => ""
      }
  }
}

///|
fn doc_callable_type_name(ty : @expr.Value) -> String {
  match ty {
    @expr.Value::Sym(text) => text
    @expr.Value::Expr(head="::", args=[_, inner]) =>
      canonical_binding_name(inner).unwrap_or("")
    _ => canonical_binding_name(ty).unwrap_or("")
  }
}

///|
fn doc_metadata_dict(
  ctx : LoweringContext,
  ir : LinearIR,
  field_docs : Array[(String, String)],
  always_include_fields~ : Bool = false,
) -> SyntaxTree {
  let mut fields_pair : SyntaxTree? = None
  if always_include_fields || !field_docs.is_empty() {
    let pairs : Array[SyntaxTree] = []
    for (name, text) in field_docs {
      pairs.push(
        emit_tmp(
          ctx,
          ir,
          SyntaxTree::node("call", [
            SyntaxTree::leaf("top", value="Pair{Symbol, Any}").with_runtime_value(
              "DataType", "Pair{Symbol, Any}",
            ),
            symbol_node(name),
            SyntaxTree::leaf("value", value=json_quote(text)),
          ]),
        ),
      )
    }
    let fields_dict = emit_tmp(
      ctx,
      ir,
      SyntaxTree::node(
        "call",
        [
          SyntaxTree::leaf("top", value="Dict{Symbol, Any}").with_runtime_value(
            "DataType", "Dict{Symbol, Any}",
          ),
          ..pairs,
        ],
      ),
    )
    fields_pair = Some(
      emit_tmp(
        ctx,
        ir,
        SyntaxTree::node("call", [
          SyntaxTree::leaf("top", value="Pair").with_runtime_value(
            "UnionAll", "Pair",
          ),
          symbol_node("fields"),
          fields_dict,
        ]),
      ),
    )
  }
  let path_text = json_quote(ctx.source_filename)
  let path_pair = doc_metadata_pair(
    "Pair{Symbol, String}",
    ":path => " + path_text,
  )
  let line_text = ctx.source_first_line.to_string()
  let line_pair = doc_metadata_pair(
    "Pair{Symbol, Int64}",
    ":linenumber => " + line_text,
  )
  let module_pair = doc_metadata_pair(
    "Pair{Symbol, Module}",
    ":module => " + ctx.module_name,
    repr=":module => Main." + ctx.module_name,
  )
  if fields_pair is None {
    emit_tmp(
      ctx,
      ir,
      SyntaxTree::node("call", [
        SyntaxTree::leaf("top", value="Dict{Symbol, Any}").with_runtime_value(
          "DataType", "Dict{Symbol, Any}",
        ),
        path_pair,
        line_pair,
        module_pair,
      ]),
    )
  } else {
    emit_tmp(
      ctx,
      ir,
      SyntaxTree::node("call", [
        SyntaxTree::leaf("top", value="Dict{Symbol, Any}").with_runtime_value(
          "DataType", "Dict{Symbol, Any}",
        ),
        path_pair,
        line_pair,
        module_pair,
        fields_pair.unwrap_or(SyntaxTree::leaf("nothing")),
      ]),
    )
  }
}

///|
/// 文档元数据的 Pair 参数在线性 IR 中仍显示为 `:key => value`，但在
/// Core.CodeInfo 中是已经求值的 Pair 对象。仅附加 CodeInfo 运行时表示。
fn doc_metadata_pair(
  ty : String,
  text : String,
  repr~ : String = text,
) -> SyntaxTree {
  SyntaxTree::leaf("value", value=text).with_runtime_value(ty, repr)
}

///|
fn doc_struct_field_docs(definition : @expr.Value) -> Array[(String, String)] {
  let result : Array[(String, String)] = []
  let body = match definition {
    @expr.Value::Expr(head="struct", args=[_, _, body]) => body
    @expr.Value::Expr(head="struct", args=[_, body]) => body
    _ => return result
  }
  match body {
    @expr.Value::Expr(head="block", args~) => {
      let pending_doc : Array[String] = []
      for arg in args {
        match arg {
          @expr.Value::Str(text) => {
            pending_doc.clear()
            pending_doc.push(text)
          }
          @expr.Value::Line(..) => ()
          _ =>
            if !pending_doc.is_empty() {
              match struct_field_name(arg) {
                Some(name) => result.push((name, pending_doc[0]))
                None => ()
              }
              pending_doc.clear()
            }
        }
      }
    }
    _ => ()
  }
  result
}

///|
fn doc_signature_type(
  definition : @expr.Value,
  ctx : LoweringContext,
  ir : LinearIR,
) -> SyntaxTree {
  let is_type_definition = match definition {
    @expr.Value::Expr(head="struct" | "abstract" | "primitive", ..) => true
    _ => false
  }
  if is_type_definition {
    let union = emit_tmp(ctx, ir, global_node(ctx, "Union"))
    return emit_tmp(ctx, ir, core_call("apply_type", [union]))
  }
  let doc_sig = match struct_def_signature(definition) {
    Some(sig) => sig
    None => definition
  }
  let layers = where_layers(doc_sig)
  if layers.is_empty() {
    let union = emit_tmp(ctx, ir, global_node(ctx, "Union"))
    let params = positional_parameters(doc_sig)
    let tuple = emit_tmp(ctx, ir, global_node(ctx, "Tuple"))
    let type_args : Array[SyntaxTree] = [tuple]
    let is_callable = match function_call_signature(doc_sig) {
      Some(@expr.Value::Expr(head="call", args=[callee, ..])) =>
        callee is @expr.Value::Expr(head="::", ..)
      _ => false
    }
    for param in params {
      if is_callable && parameter_name(param) != "#unused#" {
        continue
      }
      match parameter_type(param) {
        Some(ty) => {
          let ty_node = compile_type_expression(ty, ctx, ir)
          type_args.push(doc_type_argument(ty_node, ctx, ir))
        }
        None => type_args.push(SyntaxTree::leaf("core", value="Any"))
      }
    }
    let tuple_type = emit_tmp(ctx, ir, core_call("apply_type", type_args))
    return emit_tmp(ctx, ir, core_call("apply_type", [union, tuple_type]))
  }
  // where 签名先创建 TypeVar，再读取 Union/Tuple 等类型构造器。
  let tv_slots : Array[(String, SyntaxTree)] = []
  for layer in layers {
    for spec in layer {
      match static_parameter_name(spec) {
        Some(name) => {
          let tv = compile_method_typevars_for(name, doc_sig, ctx, ir)
          match tv {
            Some(node) => {
              let id = match ctx.lookup_slot(name) {
                Some(existing) => existing
                None => ctx.declare_slot(name, always_defined=true, fresh=true)
              }
              let slot = ctx.slot_ref(name, id)
              ir.statements.push(SyntaxTree::node("=", [slot, node]))
              ctx.mark_slot_defined(id)
              tv_slots.push((name, slot))
            }
            None => ()
          }
        }
        None => ()
      }
    }
  }
  let union = emit_tmp(ctx, ir, global_node(ctx, "Union"))
  let tuple = emit_tmp(ctx, ir, global_node(ctx, "Tuple"))
  let type_args : Array[SyntaxTree] = [tuple]
  for param in positional_parameters(doc_sig) {
    let is_vararg = parameter_is_vararg(param)
    match parameter_type(param) {
      Some(ty) => {
        let override_slot = doc_static_type_slot(ty, tv_slots)
        if is_vararg {
          let vararg = emit_tmp(ctx, ir, global_node(ctx, "Vararg"))
          let ty_arg = match override_slot {
            Some(slot) => slot
            None =>
              doc_type_argument(compile_type_expression(ty, ctx, ir), ctx, ir)
          }
          type_args.push(
            emit_tmp(ctx, ir, core_call("apply_type", [vararg, ty_arg])),
          )
        } else {
          match override_slot {
            Some(slot) => type_args.push(slot)
            None =>
              type_args.push(
                doc_type_argument(compile_type_expression(ty, ctx, ir), ctx, ir),
              )
          }
        }
      }
      None =>
        if is_vararg {
          let vararg = emit_tmp(ctx, ir, global_node(ctx, "Vararg"))
          let any_arg = emit_tmp(ctx, ir, global_node(ctx, "Any"))
          type_args.push(
            emit_tmp(ctx, ir, core_call("apply_type", [vararg, any_arg])),
          )
        } else {
          let param_name = parameter_name(param)
          let mut matched : SyntaxTree? = None
          for (sp, slot) in tv_slots {
            if sp == param_name {
              matched = Some(slot)
            }
          }
          match matched {
            Some(slot) => type_args.push(slot)
            None => type_args.push(global_node(ctx, "Any"))
          }
        }
    }
  }
  let tuple_type = emit_tmp(ctx, ir, core_call("apply_type", type_args))
  let mut signature = emit_tmp(
    ctx,
    ir,
    core_call("apply_type", [union, tuple_type]),
  )
  let mut i = tv_slots.length()
  while i > 0 {
    i -= 1
    let (_, slot) = tv_slots[i]
    signature = emit_tmp(ctx, ir, core_call("UnionAll", [slot, signature]))
  }
  signature
}

///|
fn doc_static_type_slot(
  ty : @expr.Value,
  tv_slots : Array[(String, SyntaxTree)],
) -> SyntaxTree? {
  match ty {
    @expr.Value::Sym(name) =>
      for (sp, slot) in tv_slots {
        if sp == name {
          return Some(slot)
        }
      }
    _ => ()
  }
  None
}

///|
fn doc_type_argument(
  node : SyntaxTree,
  ctx : LoweringContext,
  ir : LinearIR,
) -> SyntaxTree {
  if node.head == "slot" {
    let parts = node.value.unwrap_or("").split("/").to_array()
    let id = @string.parse_int(parts[0]) catch { _ => 0 }
    if id > 0 {
      return node
    }
  }
  if node.head == "ssavalue" || is_valid_body_argument(ctx, node) {
    if node.head == "globalref" {
      emit_tmp(ctx, ir, node)
    } else {
      node
    }
  } else {
    emit_tmp(ctx, ir, node)
  }
}

///|
fn macro_is_aliasscope(args : Array[@expr.Value]) -> Bool {
  macro_name_is(args, "@aliasscope")
}

///|
fn compile_aliasscope(
  args : Array[@expr.Value],
  ctx : LoweringContext,
  ir : LinearIR,
  needs_value : Bool,
  in_tail_pos : Bool,
) -> SyntaxTree? {
  ir.statements.push(SyntaxTree::leaf("aliasscope"))
  let body = if args.length() >= 3 { args[2] } else { @expr.Value::Nothing }
  let value = compile_value(body, ctx, ir, true, false).unwrap_or(
    SyntaxTree::leaf("nothing"),
  )
  let slot = ctx.new_named_internal_slot("aliasscope_result")
  ir.statements.push(SyntaxTree::node("=", [slot, value]))
  ctx.mark_slot_defined(slot_id_of(slot))
  ir.statements.push(SyntaxTree::leaf("popaliasscope"))
  let slot_id = slot_id_of(slot)
  if in_tail_pos {
    ctx.mark_binding_read_for_slot(slot_id)
    emit_return_value(ctx, ir, slot)
    None
  } else if needs_value {
    ctx.mark_binding_read_for_slot(slot_id)
    Some(slot)
  } else {
    None
  }
}

///|
fn compile_locals(
  ctx : LoweringContext,
  ir : LinearIR,
  needs_value : Bool,
  in_tail_pos : Bool,
) -> SyntaxTree? {
  let dict_type = emit_tmp(
    ctx,
    ir,
    core_call("apply_type", [
      SyntaxTree::leaf("globalref", value="top.Dict"),
      SyntaxTree::leaf("core", value="Symbol"),
      SyntaxTree::leaf("core", value="Any"),
    ]),
  )
  let dict = emit_tmp(ctx, ir, SyntaxTree::node("call", [dict_type]))
  let seen : Array[String] = []
  for i in 0..<ctx.slots.length() {
    let id = i + 1
    let name = ctx.slots[i]
    if name.is_empty() ||
      ctx.slot_internal.get(id).unwrap_or(false) ||
      seen.contains(name) {
      continue
    }
    seen.push(name)
    ctx.mark_slot_read(id)
    let slot = ctx.slot_ref(name, id)
    let isdefined = emit_tmp(ctx, ir, SyntaxTree::node("isdefined", [slot]))
    let done_label = ctx.fresh_label().to_string()
    ir.statements.push(
      SyntaxTree::labeled_node("gotoifnot", done_label, [isdefined]),
    )
    let value = if ctx.slot_always_defined(slot) {
      slot
    } else {
      emit_tmp(ctx, ir, slot)
    }
    ir.statements.push(top_call("setindex!", [dict, value, symbol_node(name)]))
    ir.statements.push(SyntaxTree::labeled_node("label", done_label, []))
  }
  let sparams : Array[(String, Int32)] = []
  ctx.static_parameters.each(fn(name, index) {
    if !seen.contains(name) {
      sparams.push((name, index))
    }
  })
  sparams.sort_by(fn(a, b) { a.1.compare(b.1) })
  for entry in sparams {
    let (name, index) = entry
    let sp = SyntaxTree::leaf("static_parameter", value=index.to_string())
    let isdefined = emit_tmp(ctx, ir, SyntaxTree::node("isdefined", [sp]))
    let done_label = ctx.fresh_label().to_string()
    ir.statements.push(
      SyntaxTree::labeled_node("gotoifnot", done_label, [isdefined]),
    )
    let value = emit_tmp(ctx, ir, sp)
    ir.statements.push(top_call("setindex!", [dict, value, symbol_node(name)]))
    ir.statements.push(SyntaxTree::labeled_node("label", done_label, []))
  }
  finish_value_expression(dict, ctx, ir, needs_value, in_tail_pos)
}

///|
fn compile_isdefined(
  target : @expr.Value,
  ctx : LoweringContext,
  ir : LinearIR,
  needs_value : Bool,
  in_tail_pos : Bool,
) -> SyntaxTree? {
  let name = canonical_binding_name(target).unwrap_or("")
  if ctx.in_function_method &&
    ctx.outer_ctx is Some(_) &&
    ctx.lookup_slot(name) is None &&
    ctx.outer_has_slot(name) &&
    !ctx.closure_capture_fields.contains(name) {
    ctx.closure_capture_fields.set(name, 2)
  }
  let result = if ctx.closure_capture_fields.contains(name) {
    let field_kind = ctx.closure_capture_fields.get(name).unwrap_or(1)
    if field_kind == 2 {
      let self_id = ctx.lookup_slot("#self#").unwrap_or(1)
      let field = SyntaxTree::node("call", [
        SyntaxTree::leaf("core", value="getfield"),
        ctx.slot_ref("#self#", self_id),
        symbol_node(name),
      ])
      let box = emit_tmp(ctx, ir, field)
      emit_tmp(ctx, ir, core_call("isdefined", [box, symbol_node("contents")]))
    } else {
      SyntaxTree::leaf("value", value="true")
    }
  } else {
    match ctx.lookup_slot(name) {
      Some(id) if ctx.slot_argument.get(id).unwrap_or(false) &&
        !ctx.closure_boxed_ids.get(id).unwrap_or(false) => {
        ctx.mark_slot_read(id)
        SyntaxTree::leaf("value", value="true")
      }
      Some(id) if ctx.closure_boxed_ids.get(id).unwrap_or(false) => {
        ctx.mark_slot_read(id)
        let box = emit_tmp(ctx, ir, ctx.slot_ref(name, id))
        emit_tmp(
          ctx,
          ir,
          core_call("isdefined", [box, symbol_node("contents")]),
        )
      }
      Some(id) => {
        ctx.mark_slot_read(id)
        let slot = ctx.slot_ref(name, id)
        emit_tmp(ctx, ir, SyntaxTree::node("isdefined", [slot]))
      }
      None if ctx.outer_has_slot(name) => {
        let index = ctx.capture_slot(name)
        let box = SyntaxTree::leaf("captured_local", value=index.to_string())
        let box_tmp = emit_tmp(ctx, ir, box)
        emit_tmp(
          ctx,
          ir,
          core_call("isdefined", [box_tmp, symbol_node("contents")]),
        )
      }
      None =>
        emit_tmp(
          ctx,
          ir,
          core_call("isdefinedglobal", [
            SyntaxTree::leaf("value", value=ctx.module_name),
            symbol_node(name),
          ]),
        )
    }
  }
  finish_value_expression(result, ctx, ir, needs_value, in_tail_pos)
}

///|
/// 当前 parser 把 `break _ 42` 保留为同一行的三个独立表达式；
/// JuliaSyntax 的 canonical AST 是单个 `(break _ 42)`。在 block 边界合并。
fn merge_break_value_syntax(values : Array[@expr.Value]) -> Array[@expr.Value] {
  let result : Array[@expr.Value] = []
  let mut i = 0
  while i < values.length() {
    match values[i] {
      @expr.Value::Expr(head="break", args=break_args) if i + 2 <
        values.length() =>
        match (values[i + 1], values[i + 2]) {
          (@expr.Value::Sym("_"), value) => {
            let merged : Array[@expr.Value] = []
            for arg in break_args {
              merged.push(arg)
            }
            merged.push(@expr.Value::Sym("_"))
            merged.push(value)
            result.push(@expr.Value::Expr(head="break", args=merged))
            i += 3
            continue
          }
          _ => ()
        }
      _ => ()
    }
    result.push(values[i])
    i += 1
  }
  result
}

///|
fn compile_block(
  args : Array[@expr.Value],
  ctx : LoweringContext,
  ir : LinearIR,
  needs_value : Bool,
  in_tail_pos : Bool,
) -> SyntaxTree? {
  let stmts = without_line_values(@expr.Value::Expr(head="block", args~))
  let stmts = merge_break_value_syntax(stmts)
  if stmts.is_empty() {
    let nothing = SyntaxTree::leaf("nothing")
    if in_tail_pos {
      emit_return_value(ctx, ir, nothing)
      return None
    } else if needs_value {
      return Some(nothing)
    } else {
      return None
    }
  }
  let mut last : SyntaxTree? = None
  for i in 0..<stmts.length() {
    let is_last = i == stmts.length() - 1
    last = compile_value(
      stmts[i],
      ctx,
      ir,
      needs_value && is_last,
      in_tail_pos && is_last,
    )
  }
  last
}
