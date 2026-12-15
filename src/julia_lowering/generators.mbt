///|
/// Generator/comprehension lowering，对应 JuliaLowering `desugaring.jl`
/// 的 `func_for_generator` 与 `expand_generator`：
/// 每个非恒等映射生成一个匿名闭包，迭代域为 product/Filter，
/// 多层生成器由 Flatten 串联。

///|
let generator_closure_counter : Ref[Int32] = Ref(0)

///|
fn compile_generator(
  body : @expr.Value,
  specs : ArrayView[@expr.Value],
  ctx : LoweringContext,
  ir : LinearIR,
  needs_value : Bool,
  in_tail_pos : Bool,
) -> SyntaxTree? {
  let compiled = compile_generator_expr(body, specs, ctx, ir)
  finish_value_expression(compiled, ctx, ir, needs_value, in_tail_pos)
}

///|
fn compile_generator_expr(
  body : @expr.Value,
  specs : ArrayView[@expr.Value],
  ctx : LoweringContext,
  ir : LinearIR,
) -> SyntaxTree {
  // `flatten` 输入是 parser 已经嵌套好的两层 generator：先降低内层，
  // 再把外层映射函数应用到内层整体并包 Flatten。
  if body_is_generator(body) {
    return compile_nested_generator(body, specs, ctx, ir)
  }
  let iter_body = body
  let inherited_outer_names = generator_outer_iteration_names(ctx)
  let mut filter_test : @expr.Value? = None
  let actual_specs : Array[@expr.Value] = []
  for spec in specs {
    match spec {
      @expr.Value::Expr(head="filter", args=filter_args) => {
        if filter_args.length() > 0 {
          filter_test = Some(filter_args[0])
        }
        for iteration in filter_args[1:] {
          for item in generator_iteration_specs(iteration) {
            actual_specs.push(item)
          }
        }
      }
      @expr.Value::Expr(head="iteration", args=inner) =>
        for item in inner {
          actual_specs.push(item)
        }
      _ => actual_specs.push(spec)
    }
  }
  let lhs_items : Array[@expr.Value] = []
  let range_items : Array[@expr.Value] = []
  for spec in actual_specs {
    match spec {
      @expr.Value::Expr(head="=" | "in", args=[lhs, range]) => {
        lhs_items.push(lhs)
        range_items.push(range)
      }
      _ => ()
    }
  }
  let iter_lhs = if lhs_items.length() == 1 {
    lhs_items[0]
  } else {
    @expr.Value::Expr(head="tuple", args=lhs_items)
  }
  let func = if generator_body_is_quote(body) {
    quoted_generator_func(body, iter_lhs, ctx, ir)
  } else {
    func_for_generator(
      iter_body,
      iter_lhs,
      ctx,
      ir,
      outer_capture_names=inherited_outer_names,
    )
  }
  // 与 `Generator(func, iter)` 的参数求值顺序一致：先构造映射闭包，
  // 再构造 filter 闭包，最后求值迭代域。
  let body = generator_outervar_let(body, inherited_outer_names)
  let filtered = match filter_test {
    Some(predicate) => {
      let filter_func = func_for_generator(
        predicate,
        iter_lhs,
        ctx,
        ir,
        outer_capture_names=inherited_outer_names,
      )
      let iterable = compile_generator_iterable(range_items, ctx, ir)
      emit_tmp(ctx, ir, top_call("Filter", [filter_func, iterable]))
    }
    None => compile_generator_iterable(range_items, ctx, ir)
  }
  top_call("Generator", [func, filtered])
}

///|
fn body_is_generator(body : @expr.Value) -> Bool {
  match body {
    @expr.Value::Expr(head="generator", ..) => true
    @expr.Value::Expr(head="flatten", args=[inner]) => body_is_generator(inner)
    _ => false
  }
}

///|
fn compile_nested_generator(
  inner : @expr.Value,
  outer_specs : ArrayView[@expr.Value],
  ctx : LoweringContext,
  ir : LinearIR,
) -> SyntaxTree {
  let mut filter_test : @expr.Value? = None
  let actual_specs : Array[@expr.Value] = []
  for spec in outer_specs {
    match spec {
      @expr.Value::Expr(head="filter", args=filter_args) => {
        if filter_args.length() > 0 {
          filter_test = Some(filter_args[0])
        }
        for iteration in filter_args[1:] {
          for item in generator_iteration_specs(iteration) {
            actual_specs.push(item)
          }
        }
      }
      @expr.Value::Expr(head="iteration", args=items) =>
        for item in items {
          actual_specs.push(item)
        }
      _ => actual_specs.push(spec)
    }
  }
  let outer_lhs = generator_lhs(actual_specs[:])
  let inherited_outer_names = ctx.generator_outer_names
  let inner_with_outervars = generator_with_outervar_let(inner, actual_specs[:])
  // 内层 generator 作为外层闭包的方法体延迟降低，因此类型声明顺序与
  // JuliaLowering 一致：先外层 #15#16，再在方法体内创建 #17#18。
  let outer_func = func_for_generator(
    inner_with_outervars,
    outer_lhs,
    ctx,
    ir,
    outer_capture_names=inherited_outer_names,
  )
  let outer_ranges = generator_ranges(actual_specs[:])
  let filter_func = match filter_test {
    Some(predicate) =>
      Some(
        func_for_generator(
          predicate,
          outer_lhs,
          ctx,
          ir,
          outer_capture_names=inherited_outer_names,
        ),
      )
    None => None
  }
  let mut iterable = compile_generator_iterable(outer_ranges, ctx, ir)
  match filter_func {
    Some(func) =>
      iterable = emit_tmp(ctx, ir, top_call("Filter", [func, iterable]))
    None => ()
  }
  top_call("Generator", [outer_func, iterable])
}

///|
fn body_contains_generator(body : @expr.Value) -> Bool {
  match body {
    @expr.Value::Expr(head="generator", ..) => true
    @expr.Value::Expr(head="flatten", args=[inner]) =>
      body_contains_generator(inner)
    _ => false
  }
}

///|
fn collect_generator_iteration_names(
  body : @expr.Value,
  names : Array[String],
) -> Unit {
  match body {
    @expr.Value::Expr(head="generator", args=[inner, .. specs]) => {
      for spec in specs {
        for name in generator_spec_lhs_names(spec) {
          if !names.contains(name) {
            names.push(name)
          }
        }
      }
      collect_generator_iteration_names(inner, names)
    }
    @expr.Value::Expr(head="flatten", args=[inner]) =>
      collect_generator_iteration_names(inner, names)
    _ => ()
  }
}

///|
fn generator_spec_lhs_names(spec : @expr.Value) -> Array[String] {
  let names : Array[String] = []
  match spec {
    @expr.Value::Expr(head="=" | "in", args=[lhs, _]) =>
      collect_destructuring_leaf_names(lhs, names)
    @expr.Value::Expr(head="iteration", args=items) =>
      for item in items {
        match item {
          @expr.Value::Expr(head="=" | "in", args=[lhs, _]) =>
            collect_destructuring_leaf_names(lhs, names)
          _ => ()
        }
      }
    @expr.Value::Expr(head="filter", args~) =>
      for iteration in args[1:] {
        for item in generator_iteration_specs(iteration) {
          match item {
            @expr.Value::Expr(head="=" | "in", args=[lhs, _]) =>
              collect_destructuring_leaf_names(lhs, names)
            _ => ()
          }
        }
      }
    _ => ()
  }
  names
}

///|
fn generator_iteration_specs(spec : @expr.Value) -> Array[@expr.Value] {
  match spec {
    @expr.Value::Expr(head="iteration", args=items) => items
    _ => [spec]
  }
}

///|
fn generator_outer_iteration_names(ctx : LoweringContext) -> Array[String] {
  ctx.generator_outer_names
}

///|
/// 多层生成器的外层变量需要在最内层映射中重建本地绑定。名字由遍历
/// 外层 iteration 规格得到，而不是扫描整个方法体，避免把函数局部
/// 或普通赋值误当成捕获字段。
fn generator_outervar_let(
  body : @expr.Value,
  names : Array[String],
) -> @expr.Value {
  if names.is_empty() {
    return body
  }
  let assignments : Array[@expr.Value] = []
  for name in names {
    assignments.push(
      @expr.Value::Expr(head="=", args=[
        @expr.Value::Sym(name),
        @expr.Value::Sym(name),
      ]),
    )
  }
  @expr.Value::Expr(head="generator_let", args=[
    @expr.Value::Expr(head="block", args=assignments),
    @expr.Value::Expr(head="block", args=[body]),
  ])
}

///|
/// `expand_generator` 会为除最内层以外的迭代组在生成器函数体外层加入
/// `let x = x`。同名变量因此在每次内层映射中建立新的局部绑定，而不是
/// 直接复用迭代参数。
fn generator_with_outervar_let(
  inner : @expr.Value,
  outer_specs : ArrayView[@expr.Value],
) -> @expr.Value {
  let names : Array[String] = []
  for spec in outer_specs {
    match spec {
      @expr.Value::Expr(head="=" | "in", args=[lhs, _]) =>
        collect_destructuring_leaf_names(lhs, names)
      _ => ()
    }
  }
  if names.is_empty() {
    return inner
  }
  generator_add_outervar_let(inner, names)
}

///|
fn generator_add_outervar_let(
  value : @expr.Value,
  names : Array[String],
) -> @expr.Value {
  match value {
    @expr.Value::Expr(head="flatten", args=[nested]) =>
      @expr.Value::Expr(head="flatten", args=[
        generator_add_outervar_let(nested, names),
      ])
    @expr.Value::Expr(head="generator", args=[body, .. rest]) => {
      let args : Array[@expr.Value] = [generator_add_outervar_let(body, names)]
      for item in rest {
        args.push(item)
      }
      @expr.Value::Expr(head="generator", args~)
    }
    @expr.Value::Expr(head="generator_let", args=[bindings, body]) => {
      let assignments : Array[@expr.Value] = []
      match bindings {
        @expr.Value::Expr(head="block", args=existing) =>
          for binding in existing {
            assignments.push(binding)
          }
        _ => assignments.push(bindings)
      }
      for name in names {
        let mut found = false
        for binding in assignments {
          if canonical_binding_name(binding) == Some(name) {
            found = true
          }
        }
        if !found {
          assignments.push(
            @expr.Value::Expr(head="=", args=[
              @expr.Value::Sym(name),
              @expr.Value::Sym(name),
            ]),
          )
        }
      }
      @expr.Value::Expr(head="generator_let", args=[
        @expr.Value::Expr(head="block", args=assignments),
        body,
      ])
    }
    _ =>
      @expr.Value::Expr(head="generator_let", args=[
        @expr.Value::Expr(head="block", args=generator_outer_assignments(names)),
        @expr.Value::Expr(head="block", args=[value]),
      ])
  }
}

///|
fn generator_outer_assignments(names : Array[String]) -> Array[@expr.Value] {
  let assignments : Array[@expr.Value] = []
  for name in names {
    assignments.push(
      @expr.Value::Expr(head="=", args=[
        @expr.Value::Sym(name),
        @expr.Value::Sym(name),
      ]),
    )
  }
  assignments
}

///|
fn generator_lhs(specs : ArrayView[@expr.Value]) -> @expr.Value {
  let lhs_items : Array[@expr.Value] = []
  for spec in specs {
    match spec {
      @expr.Value::Expr(head="=" | "in", args=[lhs, _]) => lhs_items.push(lhs)
      @expr.Value::Expr(head="iteration", args=inner) =>
        for item in inner {
          match item {
            @expr.Value::Expr(head="=" | "in", args=[lhs, _]) =>
              lhs_items.push(lhs)
            _ => ()
          }
        }
      _ => ()
    }
  }
  if lhs_items.length() == 1 {
    lhs_items[0]
  } else {
    @expr.Value::Expr(head="tuple", args=lhs_items)
  }
}

///|
fn generator_ranges(specs : ArrayView[@expr.Value]) -> Array[@expr.Value] {
  let ranges : Array[@expr.Value] = []
  for spec in specs {
    match spec {
      @expr.Value::Expr(head="=" | "in", args=[_, range]) => ranges.push(range)
      @expr.Value::Expr(head="iteration", args=inner) =>
        for item in inner {
          match item {
            @expr.Value::Expr(head="=" | "in", args=[_, range]) =>
              ranges.push(range)
            _ => ()
          }
        }
      _ => ()
    }
  }
  ranges
}

///|
fn compile_generator_iterable(
  ranges : Array[@expr.Value],
  ctx : LoweringContext,
  ir : LinearIR,
) -> SyntaxTree {
  if ranges.length() == 1 {
    let value = compile_value(ranges[0], ctx, ir, true, false).unwrap_or(
      SyntaxTree::leaf("nothing"),
    )
    if value.head == "globalref" || value.head == "slot" {
      emit_tmp(ctx, ir, value)
    } else if is_valid_body_argument(ctx, value) {
      value
    } else {
      emit_tmp(ctx, ir, value)
    }
  } else {
    let args : Array[SyntaxTree] = []
    for range in ranges {
      let value = compile_value(range, ctx, ir, true, false).unwrap_or(
        SyntaxTree::leaf("nothing"),
      )
      if value.head == "globalref" || value.head == "slot" {
        args.push(emit_tmp(ctx, ir, value))
      } else if is_valid_body_argument(ctx, value) {
        args.push(value)
      } else {
        args.push(emit_tmp(ctx, ir, value))
      }
    }
    emit_tmp(ctx, ir, top_call("product", args))
  }
}

///|
fn func_for_generator(
  body : @expr.Value,
  iter_lhs : @expr.Value,
  ctx : LoweringContext,
  ir : LinearIR,
  outer_capture_names~ : Array[String] = [],
) -> SyntaxTree {
  if expressions_same_identifier(body, iter_lhs) {
    return SyntaxTree::leaf("top", value="identity")
  }
  let simple_name = match iter_lhs {
    @expr.Value::Sym(name) if name != "_" => Some(name)
    _ => None
  }
  let param_name = simple_name.unwrap_or("")
  let type_name = next_generator_type_name()
  let definition_ctx = match ctx.generator_lift_ctx {
    Some(outer) => outer
    None => ctx
  }
  let definition_ir = match ctx.generator_lift_ir {
    Some(outer_ir) => outer_ir
    None => ir
  }
  // 嵌套 generator 的定义按闭包类型、内层方法、外层方法的顺序提升。
  let nested_lift_ir = if ctx.generator_lift_ir is Some(_) {
    Some(definition_ir)
  } else {
    None
  }
  definition_ctx.generator_lift_ir = nested_lift_ir
  let used_names : Array[String] = []
  collect_value_names(body, used_names)
  let current_names : Array[String] = []
  collect_destructuring_leaf_names(iter_lhs, current_names)
  let nested_generator = body_contains_generator(body)
  if nested_generator {
    collect_generator_iteration_names(body, used_names)
  }
  let capture_names : Array[String] = []
  for name in outer_capture_names {
    if used_names.contains(name) &&
      !capture_names.contains(name) &&
      !current_names.contains(name) {
      capture_names.push(name)
    }
  }
  let visible_outer_names : Array[String] = []
  for name in outer_capture_names {
    if !visible_outer_names.contains(name) {
      visible_outer_names.push(name)
    }
  }
  for name in current_names {
    if !visible_outer_names.contains(name) {
      visible_outer_names.push(name)
    }
  }
  let field_syms : Array[SyntaxTree] = []
  let field_boxes : Array[SyntaxTree] = []
  for name in capture_names {
    field_syms.push(symbol_node(name))
    field_boxes.push(SyntaxTree::leaf("value", value="false"))
  }
  let closure_params = emit_tmp(
    definition_ctx,
    definition_ir,
    core_call("svec", []),
  )
  let closure_field_types = emit_tmp(
    definition_ctx,
    definition_ir,
    core_call("svec", field_syms),
  )
  let closure_type_params = emit_tmp(
    definition_ctx,
    definition_ir,
    core_call("svec", field_boxes),
  )
  ignore(
    emit_tmp(
      definition_ctx,
      definition_ir,
      core_call("eval_closure_type", [
        SyntaxTree::leaf("value", value=ctx.module_name),
        symbol_node(type_name),
        closure_params,
        closure_field_types,
        closure_type_params,
      ]),
    ),
  )
  definition_ir.statements.push(SyntaxTree::leaf("latestworld"))
  let type_ref = SyntaxTree::leaf("globalref", value=type_name)
  let type_ssa = emit_tmp(ctx, ir, type_ref)
  let mut closure_type = type_ssa
  if !capture_names.is_empty() {
    let type_args : Array[SyntaxTree] = [type_ssa]
    for name in capture_names {
      let value = if ctx.closure_capture_fields.contains(name) {
        closure_capture_field_node(name, ctx)
      } else {
        match ctx.lookup_slot(name) {
          Some(id) => {
            ctx.mark_slot_read(id)
            ctx.slot_ref(name, id)
          }
          None => SyntaxTree::leaf("globalref", value=name)
        }
      }
      let captured_value = if is_valid_body_argument(ctx, value) {
        value
      } else {
        emit_tmp(ctx, ir, value)
      }
      type_args.push(
        emit_tmp(
          ctx,
          ir,
          core_call("_typeof_captured_variable", [captured_value]),
        ),
      )
    }
    closure_type = emit_tmp(ctx, ir, core_call("apply_type", type_args))
  }
  let init_args : Array[SyntaxTree] = [closure_type]
  for name in capture_names {
    let value = if ctx.closure_capture_fields.contains(name) {
      closure_capture_field_node(name, ctx)
    } else {
      match ctx.lookup_slot(name) {
        Some(id) => {
          ctx.mark_slot_read(id)
          ctx.slot_ref(name, id)
        }
        None => SyntaxTree::leaf("globalref", value=name)
      }
    }
    let value_arg = if is_valid_body_argument(ctx, value) {
      value
    } else {
      emit_tmp(ctx, ir, value)
    }
    init_args.push(value_arg)
  }
  let instance = emit_tmp(ctx, ir, SyntaxTree::node("new", init_args))
  let param = if simple_name.is_some() {
    @expr.Value::Sym(param_name)
  } else {
    iter_lhs
  }
  let sig = @expr.Value::Expr(head="call", args=[
    @expr.Value::Sym(type_name),
    param,
  ])
  ignore(
    compile_single_method(
      sig,
      body,
      body,
      definition_ctx,
      definition_ir,
      false,
      false,
      true,
      None,
      false,
      outer_ctx=Some(ctx),
      captured_boxes=true,
      closure_capture_names=capture_names,
      closure_type=Some(type_name),
      generator_destructuring=true,
      generator_capture_names=capture_names,
      generator_outer_names=if body_contains_generator(body) {
        visible_outer_names
      } else {
        []
      },
    ),
  )
  definition_ir.statements.push(SyntaxTree::leaf("latestworld"))
  let id = ctx.declare_slot("#->#", always_defined=true, fresh=true)
  let slot = ctx.slot_ref("#->#", id)
  ir.statements.push(SyntaxTree::node("=", [slot, instance]))
  ctx.mark_slot_defined(id)
  ctx.mark_slot_read(id)
  slot
}

///|
fn compile_typed_comprehension(
  ty : @expr.Value,
  generator : @expr.Value,
  ctx : LoweringContext,
  ir : LinearIR,
  needs_value : Bool,
  in_tail_pos : Bool,
) -> SyntaxTree? {
  match generator {
    @expr.Value::Expr(head="generator", args=[body, .. specs]) =>
      match compile_typed_comprehension_loops(body, specs, ty, ctx, ir) {
        Some(result) =>
          finish_value_expression(result, ctx, ir, needs_value, in_tail_pos)
        None => {
          // 多个 `for` 组或带 filter 的形式仍走 Generator + collect。
          let value = compile_generator_expr(body, specs, ctx, ir)
          let ty_node = compile_type_expression(ty, ctx, ir)
          let ty_arg = emit_tmp(ctx, ir, ty_node)
          finish_value_expression(
            top_call("collect", [ty_arg, value]),
            ctx,
            ir,
            needs_value,
            in_tail_pos,
          )
        }
      }
    _ => None
  }
}

///|
/// 对应 JuliaLowering `expand_comprehension_to_loops`：
/// `T[(x, y) for x in xs, y in ys]` 不创建映射闭包，而是反向嵌套循环，
/// 根据 `IteratorSize` 在 `push!` 与 `setindex!` 之间选择。
fn compile_typed_comprehension_loops(
  body : @expr.Value,
  specs : ArrayView[@expr.Value],
  ty : @expr.Value,
  ctx : LoweringContext,
  ir : LinearIR,
) -> SyntaxTree? {
  if body_is_generator(body) {
    return None
  }
  let iter_specs : Array[@expr.Value] = []
  for spec in specs {
    match spec {
      @expr.Value::Expr(head="iteration", args=items) =>
        for item in items {
          match item {
            @expr.Value::Expr(head="=" | "in", args=[_, _]) =>
              iter_specs.push(item)
            _ => return None
          }
        }
      @expr.Value::Expr(head="=" | "in", args=[_, _]) => iter_specs.push(spec)
      _ => return None
    }
  }
  if iter_specs.is_empty() {
    return None
  }
  let idx = ctx.new_named_internal_slot("")
  let idx_id = slot_id_of(idx)
  let iter_nodes : Array[SyntaxTree] = []
  for spec in iter_specs {
    match spec {
      @expr.Value::Expr(head="=" | "in", args=[_, range]) => {
        let value = compile_value(range, ctx, ir, true, false).unwrap_or(
          SyntaxTree::leaf("nothing"),
        )
        let iter = if value.head == "globalref" ||
          value.head == "slot" ||
          !is_valid_body_argument(ctx, value) {
          emit_tmp(ctx, ir, value)
        } else {
          value
        }
        match range {
          @expr.Value::Sym(name) =>
            ctx.typed_comprehension_iters.set(name, iter)
          _ => ()
        }
        iter_nodes.push(iter)
      }
      _ => return None
    }
  }
  let full_iter = if iter_nodes.length() == 1 {
    iter_nodes[0]
  } else {
    emit_tmp(ctx, ir, top_call("product", iter_nodes))
  }
  let iter_size = emit_tmp(ctx, ir, top_call("IteratorSize", [full_iter]))
  let size_unknown = emit_tmp(
    ctx,
    ir,
    core_call("isa", [iter_size, SyntaxTree::leaf("top", value="SizeUnknown")]),
  )
  let ty_node = compile_type_expression(ty, ctx, ir)
  let ty_arg = if ty_node.head == "ssavalue" ||
    is_valid_body_argument(ctx, ty_node) {
    ty_node
  } else {
    emit_tmp(ctx, ir, ty_node)
  }
  let result = emit_tmp(
    ctx,
    ir,
    top_call("_array_for", [ty_arg, full_iter, iter_size]),
  )
  let linear_indices = emit_tmp(ctx, ir, top_call("LinearIndices", [result]))
  let first_index = top_call("first", [linear_indices])
  ir.statements.push(SyntaxTree::node("=", [idx, first_index]))
  ctx.mark_slot_defined(idx_id)

  // 参考实现对 `Iterators.reverse(new_iterspecs)` 生成循环：
  // 最右迭代变量位于最外层，最左变量位于最内层。
  let reversed : Array[@expr.Value] = []
  let mut i = iter_specs.length()
  while i > 0 {
    i -= 1
    reversed.push(iter_specs[i])
  }
  ctx.typed_comprehension_stack.push((result, idx, size_unknown))
  ignore(
    compile_for(
      @expr.Value::Expr(head="iteration", args=reversed),
      body,
      ctx,
      ir,
      false,
      false,
      emit_result=false,
      typed_comprehension_body=true,
    ),
  )
  ignore(ctx.typed_comprehension_stack.pop())
  Some(result)
}

///|
/// typed comprehension 的循环体由 `compile_for` 在每条迭代路径上编译。
fn compile_typed_comprehension_body(
  body : @expr.Value,
  result : SyntaxTree,
  idx : SyntaxTree,
  size_unknown : SyntaxTree,
  ctx : LoweringContext,
  ir : LinearIR,
) -> Unit {
  let value = compile_value(body, ctx, ir, true, false).unwrap_or(
    SyntaxTree::leaf("nothing"),
  )
  let value = emit_tmp(ctx, ir, value)
  let false_label = ctx.fresh_label()
  let done_label = ctx.fresh_label()
  ir.statements.push(
    SyntaxTree::labeled_node("gotoifnot", false_label.to_string(), [
      size_unknown,
    ]),
  )
  ir.statements.push(top_call("push!", [result, value]))
  ir.statements.push(
    SyntaxTree::labeled_node("goto", done_label.to_string(), []),
  )
  ir.statements.push(
    SyntaxTree::labeled_node("label", false_label.to_string(), []),
  )
  let idx_read = emit_tmp(ctx, ir, idx)
  ctx.mark_slot_read(slot_id_of(idx))
  ir.statements.push(top_call("setindex!", [result, value, idx_read]))
  ir.statements.push(
    SyntaxTree::labeled_node("label", done_label.to_string(), []),
  )
  let idx_old = emit_tmp(ctx, ir, idx)
  ctx.mark_slot_read(slot_id_of(idx))
  let next = top_call("add_int", [idx_old, SyntaxTree::leaf("value", value="1")])
  ir.statements.push(SyntaxTree::node("=", [idx, next]))
  ctx.mark_slot_defined(slot_id_of(idx))
}

///|
/// `:(return x)` 在 generator 中只是被引用的语法，不应触发 return 校验；
/// JuliaLowering 对整个 quote 使用 copyast+inert。
fn generator_body_is_quote(body : @expr.Value) -> Bool {
  match body {
    @expr.Value::Expr(head="quote", ..) => true
    @expr.Value::Quote(_) => true
    _ => false
  }
}

///|
fn quoted_generator_func(
  body : @expr.Value,
  iter_lhs : @expr.Value,
  ctx : LoweringContext,
  ir : LinearIR,
) -> SyntaxTree {
  let type_name = next_generator_type_name()
  let definition_ctx = match ctx.generator_lift_ctx {
    Some(outer) => outer
    None => ctx
  }
  let definition_ir = match ctx.generator_lift_ir {
    Some(outer_ir) => outer_ir
    None => ir
  }
  let closure_params = emit_tmp(
    definition_ctx,
    definition_ir,
    core_call("svec", []),
  )
  let closure_field_types = emit_tmp(
    definition_ctx,
    definition_ir,
    core_call("svec", []),
  )
  let closure_type_params = emit_tmp(
    definition_ctx,
    definition_ir,
    core_call("svec", []),
  )
  ignore(
    emit_tmp(
      definition_ctx,
      definition_ir,
      core_call("eval_closure_type", [
        SyntaxTree::leaf("value", value=ctx.module_name),
        symbol_node(type_name),
        closure_params,
        closure_field_types,
        closure_type_params,
      ]),
    ),
  )
  definition_ir.statements.push(SyntaxTree::leaf("latestworld"))
  let type_ref = SyntaxTree::leaf("globalref", value=type_name)
  let type_ssa = emit_tmp(ctx, ir, type_ref)
  let instance = emit_tmp(ctx, ir, SyntaxTree::node("new", [type_ssa]))
  let sig = @expr.Value::Expr(head="call", args=[
    @expr.Value::Sym(type_name),
    @expr.Value::Sym("#unused#"),
  ])
  let quoted = match body {
    @expr.Value::Expr(head="quote", args=[inner]) => legacy_quote_repr(inner)
    @expr.Value::Quote(inner) => legacy_quote_repr(inner)
    _ => legacy_quote_repr(body)
  }
  let copy_body = @expr.Value::Expr(head="copyast_inert", args=[
    @expr.Value::Sym(quoted),
  ])
  ignore(
    compile_single_method(
      sig,
      copy_body,
      body,
      definition_ctx,
      definition_ir,
      false,
      false,
      true,
      None,
      false,
      outer_ctx=Some(ctx),
      captured_boxes=true,
      closure_type=Some(type_name),
    ),
  )
  definition_ir.statements.push(SyntaxTree::leaf("latestworld"))
  let id = ctx.declare_slot("#->#", always_defined=true, fresh=true)
  let slot = ctx.slot_ref("#->#", id)
  ir.statements.push(SyntaxTree::node("=", [slot, instance]))
  ctx.mark_slot_defined(id)
  ctx.mark_slot_read(id)
  slot
}

///|
fn legacy_quote_repr(value : @expr.Value) -> String {
  match value {
    @expr.Value::Sym(name) => name
    @expr.Value::Expr(head~, args~) => {
      let parts : Array[String] = [head]
      for arg in args {
        match arg {
          @expr.Value::Line(..) => ()
          _ => parts.push(legacy_quote_repr(arg))
        }
      }
      "(" + parts.join(" ") + ")"
    }
    @expr.Value::Quote(inner) => ":" + legacy_quote_repr(inner)
    _ => @expr.serialize(value)
  }
}

///|
fn next_generator_type_name() -> String {
  let first = module_unique_counter()
  let second = module_unique_counter()
  "#" + first.to_string() + "#" + second.to_string()
}

///|
fn expressions_same_identifier(body : @expr.Value, lhs : @expr.Value) -> Bool {
  match (body, lhs) {
    (@expr.Value::Sym(a), @expr.Value::Sym(b)) => a == b && a != "_"
    _ => false
  }
}

///|
fn collect_lhs_local_names(
  value : @expr.Value,
  out : Array[@expr.Value],
) -> Unit {
  match value {
    @expr.Value::Sym(name) if name != "_" && name != "" =>
      out.push(@expr.Value::Sym(name))
    @expr.Value::Expr(head="::" | "...", args=[inner, ..]) =>
      collect_lhs_local_names(inner, out)
    @expr.Value::Expr(args=children) =>
      for child in children {
        collect_lhs_local_names(child, out)
      }
    _ => ()
  }
}
