///|
fn compile_ref(
  args : Array[@expr.Value],
  ctx : LoweringContext,
  ir : LinearIR,
  needs_value : Bool,
  in_tail_pos : Bool,
) -> SyntaxTree? {
  if args.is_empty() {
    return None
  }
  if ref_has_splat(args) {
    let call = compile_splat_ref_getindex(args, ctx, ir)
    finish_value_expression(call, ctx, ir, needs_value, in_tail_pos)
  } else {
    let assignment_base = if args.length() == 1 {
      match args[0] {
        @expr.Value::Expr(head="=", args=[lhs, rhs]) => Some((lhs, rhs))
        _ => None
      }
    } else {
      None
    }
    match assignment_base {
      Some((lhs, rhs)) => {
        // 赋值作为零索引表达式的数组侧时，赋值值直接成为 getindex 参数；
        // 先完成绑定与类型转换，再读取一次结果值。
        let rhs_node = compile_value(rhs, ctx, ir, true, false).unwrap_or(
          SyntaxTree::leaf("nothing"),
        )
        let preserved = if is_valid_body_argument(ctx, rhs_node) {
          rhs_node
        } else {
          emit_tmp(ctx, ir, rhs_node)
        }
        compile_preserved_assignment(lhs, preserved, ctx, ir)
        let getindex = top_call("getindex", [preserved])
        ignore(
          finish_value_expression(getindex, ctx, ir, needs_value, in_tail_pos),
        )
        return None
      }
      None => ()
    }
    let components = prepare_ref_components(args, ctx, ir, defer_beginend=true)
    let value = emit_prepared_ref_getindex(components, ctx, ir)
    finish_value_expression(value, ctx, ir, needs_value, in_tail_pos)
  }
}

///|
fn compile_ref_assignment(
  args : Array[@expr.Value],
  rhs : @expr.Value,
  ctx : LoweringContext,
  ir : LinearIR,
  needs_value : Bool,
  in_tail_pos : Bool,
) -> SyntaxTree? {
  if args.is_empty() {
    return None
  }
  if ref_has_splat(args) {
    let (_, preserved_rhs) = compile_splat_ref_setindex(args, rhs, ctx, ir)
    if in_tail_pos {
      emit_return_value(ctx, ir, preserved_rhs)
      None
    } else if needs_value {
      Some(preserved_rhs)
    } else {
      None
    }
  } else {
    // 不含 begin/end 的普通 setindex!：JuliaLowering 先求值并保存 RHS，
    // 再求值被索引对象与下标。含 begin/end 时必须先冻结数组以计算
    // firstindex/lastindex，保持“组件先于 RHS”的既有顺序。
    let needs_array_freeze = args.any(fn(arg) {
      expression_mentions_beginend(arg)
    })
    let components = if needs_array_freeze {
      Some(prepare_ref_components(args, ctx, ir, defer_indices=true))
    } else {
      None
    }
    let rhs_value = match compile_value(rhs, ctx, ir, true, false) {
      Some(node) => node
      None => SyntaxTree::leaf("nothing")
    }
    let rhs_node = if needs_array_freeze {
      if is_valid_body_argument(ctx, rhs_value) {
        rhs_value
      } else {
        emit_tmp(ctx, ir, rhs_value)
      }
    } else {
      emit_tmp(ctx, ir, rhs_value)
    }
    let components = match components {
      Some(c) => c
      None => prepare_ref_components(args, ctx, ir, defer_indices=true)
    }
    emit_prepared_ref_setindex(components, rhs_node, ctx, ir)
    if in_tail_pos {
      emit_return_value(ctx, ir, rhs_node)
      None
    } else if needs_value {
      Some(rhs_node)
    } else {
      None
    }
  }
}

///|
/// ref 组件在两次调用（读取与回写）之间可能需要复用。
/// 简单源码参数保留 Source，在每次调用时按 compile_args 规则重新求值；
/// 有副作用的组件已提前冻结为 Frozen SSA。
priv enum RefComponent {
  Source(@expr.Value)
  Frozen(SyntaxTree)
  DeferredSource(@expr.Value)
  DeferredBeginEnd(@expr.Value, Int32, Int32)
}

///|
/// 预求值 ref 的数组与索引，使同一组组件可安全用于 getindex/setindex!。
/// 含 `begin`/`end` 时数组必须先冻结；其他非 effect-free 组件也在此冻结。
fn prepare_ref_components(
  args : Array[@expr.Value],
  ctx : LoweringContext,
  ir : LinearIR,
  defer_indices~ : Bool = false,
  defer_beginend~ : Bool = false,
) -> Array[RefComponent] {
  let mut has_beginend = false
  for i in 1..<args.length() {
    if expression_mentions_beginend(args[i]) {
      has_beginend = true
    }
  }
  let compiled : Array[RefComponent] = []
  if args.is_empty() {
    return compiled
  }
  let arr = args[0]
  if !has_beginend && expression_is_simple_arg(arr) {
    compiled.push(RefComponent::Source(arr))
  } else {
    let arr_value = compile_value(arr, ctx, ir, true, false).unwrap_or(
      SyntaxTree::leaf("nothing"),
    )
    if arr_value.head == "ssavalue" {
      compiled.push(RefComponent::Frozen(arr_value))
    } else {
      compiled.push(RefComponent::Frozen(emit_tmp(ctx, ir, arr_value)))
    }
  }
  for i in 1..<args.length() {
    let arg = args[i]
    if expression_mentions_beginend(arg) {
      if defer_indices || defer_beginend {
        compiled.push(RefComponent::DeferredBeginEnd(arg, i, args.length() - 1))
        continue
      }
      let arr_node = match compiled[0] {
        RefComponent::Frozen(node) => node
        RefComponent::Source(value) | RefComponent::DeferredSource(value) =>
          // has_beginend 时数组已在上方冻结；此分支仅作兜底。
          emit_tmp(
            ctx,
            ir,
            compile_value(arr, ctx, ir, true, false).unwrap_or(
              SyntaxTree::leaf("nothing"),
            ),
          )
        RefComponent::DeferredBeginEnd(_, _, _) => SyntaxTree::leaf("nothing")
      }
      let value = replace_beginend(arg, arr_node, i, args.length() - 1, ctx, ir)
      compiled.push(RefComponent::Frozen(value))
    } else if expression_is_simple_arg(arg) {
      if defer_indices {
        compiled.push(RefComponent::DeferredSource(arg))
      } else {
        compiled.push(RefComponent::Source(arg))
      }
    } else {
      let value = compile_value(arg, ctx, ir, true, false).unwrap_or(
        SyntaxTree::leaf("nothing"),
      )
      if value.head == "ssavalue" {
        compiled.push(RefComponent::Frozen(value))
      } else {
        compiled.push(RefComponent::Frozen(emit_tmp(ctx, ir, value)))
      }
    }
  }
  compiled
}

///|
fn expression_mentions_beginend(value : @expr.Value) -> Bool {
  match value {
    @expr.Value::Sym("begin") | @expr.Value::Sym("end") => true
    @expr.Value::Expr(args=children) => {
      for child in children {
        if expression_mentions_beginend(child) {
          return true
        }
      }
      false
    }
    _ => false
  }
}

///|
fn replace_beginend(
  value : @expr.Value,
  arr : SyntaxTree,
  index_position : Int32,
  index_count : Int32,
  ctx : LoweringContext,
  ir : LinearIR,
) -> SyntaxTree {
  match value {
    @expr.Value::Sym("begin") | @expr.Value::Sym("end") => {
      let index_name = if value is @expr.Value::Sym("begin") {
        "firstindex"
      } else {
        "lastindex"
      }
      let index_args : Array[SyntaxTree] = [arr]
      if index_count > 1 || index_position != 1 {
        index_args.push(
          SyntaxTree::leaf("value", value=index_position.to_string()),
        )
      }
      ignore(index_count)
      emit_tmp(ctx, ir, top_call(index_name, index_args))
    }
    @expr.Value::Expr(head="...", args=[inner]) =>
      replace_beginend(inner, arr, index_position, index_count, ctx, ir)
    _ =>
      compile_value(value, ctx, ir, true, false).unwrap_or(
        SyntaxTree::leaf("nothing"),
      )
  }
}

///|
/// 将一组 ref 组件转换为线性 IR 调用参数。
/// `force_ssa` 对应 JuliaLowering 中“存在非 simple 参数”的情况。
fn lower_ref_components(
  components : Array[RefComponent],
  ctx : LoweringContext,
  ir : LinearIR,
) -> Array[SyntaxTree] {
  let mut all_simple = true
  for component in components {
    match component {
      RefComponent::Source(value) | RefComponent::DeferredSource(value) =>
        if !expression_is_simple_arg(value) {
          all_simple = false
        }
      RefComponent::Frozen(_) | RefComponent::DeferredBeginEnd(_, _, _) =>
        all_simple = false
    }
  }
  let args : Array[SyntaxTree] = []
  for component in components {
    match component {
      RefComponent::Frozen(node) => args.push(node)
      RefComponent::DeferredBeginEnd(value, position, count) => {
        let arr_node = match components[0] {
          RefComponent::Frozen(node) => node
          RefComponent::Source(value) | RefComponent::DeferredSource(value) =>
            compile_value(value, ctx, ir, true, false).unwrap_or(
              SyntaxTree::leaf("nothing"),
            )
          RefComponent::DeferredBeginEnd(_, _, _) => SyntaxTree::leaf("nothing")
        }
        let previous_array = ctx.index_array
        let previous_position = ctx.index_position
        let previous_count = ctx.index_count
        ctx.index_array = Some(arr_node)
        ctx.index_position = position
        ctx.index_count = count
        args.push(replace_beginend(value, arr_node, position, count, ctx, ir))
        ctx.index_array = previous_array
        ctx.index_position = previous_position
        ctx.index_count = previous_count
      }
      RefComponent::Source(value) | RefComponent::DeferredSource(value) => {
        let node = compile_value(value, ctx, ir, true, false).unwrap_or(
          SyntaxTree::leaf("nothing"),
        )
        let const_read = match value {
          @expr.Value::Sym(name) if ctx.lookup_slot(name) is Some(id) =>
            ctx.slot_assignment_count.get(id).unwrap_or(0) <= 1
          @expr.Value::Sym(_) | @expr.Value::Global(..) => true
          _ if expression_is_simple_arg(value) => true
          _ => false
        }
        if is_valid_body_argument(ctx, node) && (all_simple || const_read) {
          match value {
            @expr.Value::Expr(head="=", ..) =>
              args.push(emit_tmp(ctx, ir, node))
            _ => args.push(node)
          }
        } else if node.head == "ssavalue" {
          args.push(node)
        } else {
          args.push(emit_tmp(ctx, ir, node))
        }
      }
    }
  }
  args
}

///|
fn emit_prepared_ref_getindex(
  components : Array[RefComponent],
  ctx : LoweringContext,
  ir : LinearIR,
) -> SyntaxTree {
  let lowered = lower_ref_components(components, ctx, ir)
  if components.length() > 1 &&
    components[1] is RefComponent::DeferredBeginEnd(_, _, _) &&
    lowered[1].head == "slot" {
    lowered[1] = emit_tmp(ctx, ir, lowered[1])
  }
  let call_args = [SyntaxTree::leaf("top", value="getindex"), ..lowered]
  emit_tmp(ctx, ir, SyntaxTree::node("call", call_args))
}

///|
fn emit_prepared_dotview(
  components : Array[RefComponent],
  ctx : LoweringContext,
  ir : LinearIR,
) -> SyntaxTree {
  let lowered = lower_ref_components(components, ctx, ir)
  let call_args = [SyntaxTree::leaf("top", value="dotview"), ..lowered]
  emit_tmp(ctx, ir, SyntaxTree::node("call", call_args))
}

///|
fn emit_prepared_ref_setindex(
  components : Array[RefComponent],
  rhs : SyntaxTree,
  ctx : LoweringContext,
  ir : LinearIR,
) -> Unit {
  if components.is_empty() {
    return
  }
  let lowered = lower_ref_components(components, ctx, ir)
  let call_args = [SyntaxTree::leaf("top", value="setindex!"), lowered[0], rhs]
  for i in 1..<lowered.length() {
    call_args.push(lowered[i])
  }
  ir.statements.push(SyntaxTree::node("call", call_args))
}

///|
fn emit_ref_set_with_value(
  args : Array[@expr.Value],
  rhs : SyntaxTree,
  ctx : LoweringContext,
  ir : LinearIR,
) -> Unit {
  let components = prepare_ref_components(args, ctx, ir)
  emit_prepared_ref_setindex(components, rhs, ctx, ir)
}

///|
fn ref_has_splat(args : Array[@expr.Value]) -> Bool {
  for i in 1..<args.length() {
    match args[i] {
      @expr.Value::Expr(head="...", ..) => return true
      _ => ()
    }
  }
  false
}

///|
priv enum SplatRefPart {
  Source(@expr.Value)
  Node(SyntaxTree)
  Splatted(SyntaxTree)
}

///|
fn compile_splat_ref_getindex(
  args : Array[@expr.Value],
  ctx : LoweringContext,
  ir : LinearIR,
) -> SyntaxTree {
  let (call, _) = compile_splat_ref_call(args, None, ctx, ir)
  call
}

///|
fn compile_splat_ref_setindex(
  args : Array[@expr.Value],
  rhs : @expr.Value,
  ctx : LoweringContext,
  ir : LinearIR,
) -> (SyntaxTree, SyntaxTree) {
  let (call, rhs_node) = compile_splat_ref_call(args, Some(rhs), ctx, ir)
  (call, rhs_node.unwrap_or(call))
}

///|
fn compile_splat_ref_call(
  args : Array[@expr.Value],
  rhs_source : @expr.Value?,
  ctx : LoweringContext,
  ir : LinearIR,
) -> (SyntaxTree, SyntaxTree?) {
  let has_beginend = {
    let mut found = false
    for i in 1..<args.length() {
      if expression_mentions_beginend(args[i]) {
        found = true
      }
    }
    found
  }
  let arr_value = compile_value(args[0], ctx, ir, true, false).unwrap_or(
    SyntaxTree::leaf("nothing"),
  )
  let arr_node = if has_beginend || !is_valid_body_argument(ctx, arr_value) {
    if arr_value.head == "ssavalue" {
      arr_value
    } else {
      emit_tmp(ctx, ir, arr_value)
    }
  } else {
    arr_value
  }
  let parts : Array[SplatRefPart] = [SplatRefPart::Node(arr_node)]
  let mut preserved_rhs : SyntaxTree? = None
  let prior_splats : Array[SyntaxTree] = []
  let index_count = args.length() - 1
  for i in 1..<args.length() {
    let (is_splat, index_value) = match args[i] {
      @expr.Value::Expr(head="...", args=[inner]) => (true, inner)
      value => (false, value)
    }
    if expression_mentions_beginend(index_value) {
      let position = i
      let splat_count = prior_splats.length()
      let index_name = match index_value {
        @expr.Value::Sym("begin") => "firstindex"
        _ => "lastindex"
      }
      let index_args : Array[SyntaxTree] = [arr_node]
      if splat_count == 0 {
        if index_count > 1 || position != 1 {
          index_args.push(SyntaxTree::leaf("value", value=position.to_string()))
        }
      } else {
        let offset = position - splat_count
        let plus_args = [
          SyntaxTree::leaf("top", value="+"),
          SyntaxTree::leaf("value", value=offset.to_string()),
        ]
        for splat in prior_splats {
          plus_args.push(emit_tmp(ctx, ir, top_call("length", [splat])))
        }
        index_args.push(emit_tmp(ctx, ir, SyntaxTree::node("call", plus_args)))
      }
      let idx = emit_tmp(ctx, ir, top_call(index_name, index_args))
      parts.push(SplatRefPart::Node(idx))
    } else if is_splat {
      let value = compile_value(index_value, ctx, ir, true, false).unwrap_or(
        SyntaxTree::leaf("nothing"),
      )
      let node = if is_valid_body_argument(ctx, value) ||
        value.head == "ssavalue" {
        value
      } else {
        emit_tmp(ctx, ir, value)
      }
      prior_splats.push(node)
      parts.push(SplatRefPart::Splatted(node))
    } else {
      parts.push(SplatRefPart::Source(index_value))
    }
  }
  match rhs_source {
    Some(rhs) => {
      let rhs_value = compile_value(rhs, ctx, ir, true, false).unwrap_or(
        SyntaxTree::leaf("nothing"),
      )
      let rhs_node = emit_tmp(ctx, ir, rhs_value)
      preserved_rhs = Some(rhs_node)
    }
    None => ()
  }
  let wrapped : Array[SyntaxTree] = []
  let regular : Array[SyntaxTree] = []
  let flush_regular = fn() -> Unit {
    if regular.is_empty() {
      return
    }
    let tuple = core_call("tuple", regular)
    wrapped.push(emit_tmp(ctx, ir, tuple))
    regular.clear()
  }
  for part_index in 0..<parts.length() {
    if part_index == 1 {
      match preserved_rhs {
        Some(rhs) => regular.push(rhs)
        None => ()
      }
    }
    match parts[part_index] {
      SplatRefPart::Splatted(node) => {
        flush_regular()
        wrapped.push(node)
      }
      SplatRefPart::Node(node) => regular.push(node)
      SplatRefPart::Source(value) => {
        let node = compile_value(value, ctx, ir, true, false).unwrap_or(
          SyntaxTree::leaf("nothing"),
        )
        if is_valid_body_argument(ctx, node) || node.head == "ssavalue" {
          regular.push(node)
        } else {
          regular.push(emit_tmp(ctx, ir, node))
        }
      }
    }
  }
  flush_regular()
  let f = if rhs_source is Some(_) {
    SyntaxTree::leaf("top", value="setindex!")
  } else {
    SyntaxTree::leaf("top", value="getindex")
  }
  let apply_args = [SyntaxTree::leaf("top", value="iterate"), f, ..wrapped]
  (emit_tmp(ctx, ir, core_call("_apply_iterate", apply_args)), preserved_rhs)
}

///|
fn tuple_has_parameters(items : Array[@expr.Value]) -> Bool {
  for item in items {
    match item {
      @expr.Value::Expr(head="parameters", ..) => return true
      _ => ()
    }
  }
  false
}

///|
fn compile_named_tuple_destructuring(
  items : Array[@expr.Value],
  rhs : SyntaxTree,
  ctx : LoweringContext,
  ir : LinearIR,
) -> Unit {
  for item in items {
    match item {
      @expr.Value::Expr(head="parameters", args=names) =>
        for name in names {
          let value = SyntaxTree::node("call", [
            SyntaxTree::leaf("top", value="getproperty"),
            rhs,
            property_symbol(name),
          ])
          compile_preserved_assignment(name, value, ctx, ir)
        }
      _ => ()
    }
  }
}

///|
fn property_symbol(value : @expr.Value) -> SyntaxTree {
  match value {
    @expr.Value::Sym(name) => symbol_node(name)
    @expr.Value::Expr(head="::", args=[inner, _]) => property_symbol(inner)
    _ => SyntaxTree::leaf("symbol", value=":" + parameter_name(value))
  }
}

///|
/// 同长度 tuple RHS 可直接逐元素赋值，并保留原 tuple 值作为表达式结果。
fn compile_tuple_assignment(
  lhs_items : Array[@expr.Value],
  rhs : @expr.Value,
  ctx : LoweringContext,
  ir : LinearIR,
  needs_value : Bool,
  in_tail_pos : Bool,
) -> SyntaxTree? {
  if tuple_has_parameters(lhs_items) {
    let rhs_value = compile_value(rhs, ctx, ir, true, false).unwrap_or(
      SyntaxTree::leaf("nothing"),
    )
    let rhs_ssa = emit_tmp(ctx, ir, rhs_value)
    for item in lhs_items {
      match item {
        @expr.Value::Expr(head="parameters", args=names) =>
          for name in names {
            declare_binding(name, ctx, true)
            let value = SyntaxTree::node("call", [
              SyntaxTree::leaf("top", value="getproperty"),
              rhs_ssa,
              property_symbol(name),
            ])
            match name {
              @expr.Value::Expr(head="::", args=[inner, ty]) => {
                let value_ssa = emit_tmp(ctx, ir, value)
                let type_node = compile_type_expression(ty, ctx, ir)
                let type_arg = if type_node.head == "ssavalue" ||
                  is_valid_body_argument(ctx, type_node) {
                  type_node
                } else {
                  emit_tmp(ctx, ir, type_node)
                }
                let converted = convert_typed_rhs_with_type(
                  value_ssa, type_arg, ctx, ir,
                )
                compile_preserved_assignment(inner, converted, ctx, ir)
              }
              _ => compile_preserved_assignment(name, value, ctx, ir)
            }
          }
        _ => ()
      }
    }
    if in_tail_pos {
      emit_return_value(ctx, ir, rhs_ssa)
      None
    } else if needs_value {
      Some(rhs_ssa)
    } else {
      None
    }
  } else {
    match rhs {
      @expr.Value::Expr(head="tuple", args=rhs_items) if tuple_elimination_supported(
          lhs_items, rhs_items,
        ) =>
        compile_tuple_elimination(
          lhs_items, rhs_items, ctx, ir, needs_value, in_tail_pos,
        )
      _ => {
        let state_id = if lhs_items.length() > 1 {
          Some(new_destructuring_state_slot(ctx))
        } else {
          None
        }
        compile_indexed_destructuring(
          lhs_items,
          rhs,
          ctx,
          ir,
          needs_value,
          in_tail_pos,
          initial_state=state_id,
        )
      }
    }
  }
}

///|
fn tuple_rhs_is_nothrow_atom(value : @expr.Value) -> Bool {
  match value {
    @expr.Value::Int64(_)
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
/// `tuple_to_assignments`：先按源码顺序固化有副作用的 RHS 项，
/// 再逐项赋值；slurp 中段先组成 tuple。最终 tuple 仅在值被使用时重建。
fn compile_tuple_elimination(
  lhs_items : Array[@expr.Value],
  rhs_items : Array[@expr.Value],
  ctx : LoweringContext,
  ir : LinearIR,
  needs_value : Bool,
  in_tail_pos : Bool,
) -> SyntaxTree? {
  let values : Array[SyntaxTree] = []
  let splatted : Array[Bool] = []
  for source in rhs_items {
    let (value_source, is_splat) = match source {
      @expr.Value::Expr(head="...", args=[inner]) => (inner, true)
      other => (other, false)
    }
    let compiled = match compile_value(value_source, ctx, ir, true, false) {
      Some(node) => node
      None => SyntaxTree::leaf("nothing")
    }
    let value = if tuple_rhs_is_nothrow_atom(value_source) {
      compiled
    } else if compiled.head == "ssavalue" ||
      is_valid_body_argument(ctx, compiled) {
      if compiled.head == "globalref" || compiled.head == "slot" {
        emit_tmp(ctx, ir, compiled)
      } else {
        compiled
      }
    } else {
      emit_tmp(ctx, ir, compiled)
    }
    values.push(value)
    splatted.push(is_splat)
  }
  let mut li = 0
  let mut ri = 0
  while li < lhs_items.length() && ri < values.length() {
    match lhs_items[li] {
      @expr.Value::Expr(head="...", args=[slurped]) => {
        let mut tail_lhs = 0
        let tail_start = li + 1
        for j in tail_start..<lhs_items.length() {
          match lhs_items[j] {
            @expr.Value::Expr(head="...", ..) => ()
            _ => tail_lhs += 1
          }
        }
        let middle_end = values.length() - tail_lhs
        let middle : Array[SyntaxTree] = []
        for j in ri..<middle_end {
          middle.push(values[j])
        }
        let tuple = core_call("tuple", middle)
        let tuple_ssa = if tuple.head == "call" {
          emit_tmp(ctx, ir, tuple)
        } else {
          tuple
        }
        compile_preserved_assignment(slurped, tuple_ssa, ctx, ir)
        ri = middle_end
        li += 1
      }
      lhs =>
        if splatted[ri] {
          let remaining_lhs : Array[@expr.Value] = []
          for j in li..<lhs_items.length() {
            remaining_lhs.push(lhs_items[j])
          }
          ignore(
            compile_indexed_destructuring(
              remaining_lhs,
              rhs_items[ri],
              ctx,
              ir,
              false,
              false,
              preserved_rhs=Some(values[ri]),
            ),
          )
          li = lhs_items.length()
        } else {
          compile_preserved_assignment(lhs, values[ri], ctx, ir)
          li += 1
          ri += 1
        }
    }
  }
  if !needs_value && !in_tail_pos {
    return None
  }
  let tuple_args : Array[SplatArg] = []
  for i in 0..<values.length() {
    if splatted[i] {
      tuple_args.push(SplatArg::Splatted(values[i]))
    } else {
      tuple_args.push(SplatArg::Node(values[i]))
    }
  }
  let has_splat = {
    let mut found = false
    for flag in splatted {
      if flag {
        found = true
      }
    }
    found
  }
  let tuple = if has_splat {
    lower_splat_apply(
      SyntaxTree::leaf("core", value="tuple"),
      tuple_args,
      ctx,
      ir,
      emit_result=false,
    )
  } else {
    core_call("tuple", values)
  }
  if in_tail_pos {
    emit_return_value(ctx, ir, tuple)
    None
  } else {
    Some(tuple)
  }
}

///|
fn take_destructuring_state_slot(ctx : LoweringContext) -> SyntaxTree? {
  if ctx.destructuring_state_slots.is_empty() {
    return None
  }
  Some(ctx.destructuring_state_slots.remove(0))
}

///|
fn new_destructuring_state_slot(ctx : LoweringContext) -> SyntaxTree {
  match take_destructuring_state_slot(ctx) {
    Some(slot) => slot
    None => {
      let id = ctx.declare_slot("", always_defined=true, fresh=true)
      ctx.force_implicit_slot_sort(id)
      ctx.slot_ref("", id)
    }
  }
}

///|
fn destructure_state_assignment_count(lhs_items : Array[@expr.Value]) -> Int32 {
  let mut count = 0
  for i in 0..<lhs_items.length() {
    match lhs_items[i] {
      @expr.Value::Expr(head="...", ..) if i + 1 < lhs_items.length() => break
      @expr.Value::Expr(head="...", ..) => ()
      _ => if i + 1 < lhs_items.length() { count += 1 }
    }
  }
  count
}

///|
fn compile_indexed_destructuring(
  lhs_items : Array[@expr.Value],
  rhs : @expr.Value,
  ctx : LoweringContext,
  ir : LinearIR,
  needs_value : Bool,
  in_tail_pos : Bool,
  preserved_rhs~ : SyntaxTree? = None,
  first_rhs~ : SyntaxTree? = None,
  initial_state~ : SyntaxTree? = None,
) -> SyntaxTree? {
  let rhs_value = match preserved_rhs {
    Some(node) => node
    None =>
      compile_value(rhs, ctx, ir, true, false).unwrap_or(
        SyntaxTree::leaf("nothing"),
      )
  }
  let rhs_is_global_name = match rhs {
    @expr.Value::Sym(_) => rhs_value.head != "slot"
    _ => false
  }
  let rhs_needs_tmp = preserved_rhs is None && !rhs_is_global_name
  let rhs_ssa = if rhs_needs_tmp {
    emit_tmp(ctx, ir, rhs_value)
  } else if is_valid_body_argument(ctx, rhs_value) {
    rhs_value
  } else {
    emit_tmp(ctx, ir, rhs_value)
  }
  let mut state_slot : SyntaxTree? = initial_state
  let mut state_id = match initial_state {
    Some(slot) => slot_id_of(slot)
    None => 0
  }
  if state_slot.is_none() && lhs_items.length() > 1 {
    let slot = new_destructuring_state_slot(ctx)
    state_id = slot_id_of(slot)
    state_slot = Some(slot)
  }
  let mut has_state = false
  let state_assignment_count = destructure_state_assignment_count(lhs_items)
  let pending_nested : Array[(Array[@expr.Value], SyntaxTree)] = []
  let mut i = 0
  while i < lhs_items.length() {
    let item = lhs_items[i]
    let is_last = i + 1 == lhs_items.length()
    match item {
      @expr.Value::Expr(head="...", args=[slurped]) if !is_last => {
        let remaining_after = lhs_items.length() - i - 1
        let base = if i == 0 || preserved_rhs is Some(_) {
          rhs_ssa
        } else {
          let node = compile_value(rhs, ctx, ir, true, false).unwrap_or(rhs_ssa)
          emit_tmp(ctx, ir, node)
        }
        let split_args = [
          base,
          SyntaxTree::leaf("value", value=remaining_after.to_string()),
        ]
        if i > 0 && has_state {
          match state_slot {
            Some(slot) => {
              if state_assignment_count > 1 {
                split_args.push(emit_tmp(ctx, ir, slot))
              } else {
                split_args.push(slot)
              }
              ctx.mark_slot_read(state_id)
            }
            None => ()
          }
        }
        let split = emit_tmp(ctx, ir, top_call("split_rest", split_args))
        let first = SyntaxTree::node("call", [
          SyntaxTree::leaf("core", value="getfield"),
          split,
          SyntaxTree::leaf("value", value="1"),
        ])
        compile_preserved_assignment(slurped, first, ctx, ir)
        let tail = emit_tmp(
          ctx,
          ir,
          SyntaxTree::node("call", [
            SyntaxTree::leaf("core", value="getfield"),
            split,
            SyntaxTree::leaf("value", value="2"),
          ]),
        )
        let remaining : Array[@expr.Value] = []
        let later_start = i + 1
        for j in later_start..<lhs_items.length() {
          remaining.push(lhs_items[j])
        }
        let tail_state = if remaining.length() > 1 {
          match state_slot {
            Some(slot) => Some(slot)
            None => {
              let slot = new_destructuring_state_slot(ctx)
              state_id = slot_id_of(slot)
              state_slot = Some(slot)
              Some(slot)
            }
          }
        } else {
          None
        }
        ignore(
          compile_indexed_destructuring(
            remaining,
            rhs,
            ctx,
            ir,
            false,
            false,
            preserved_rhs=Some(tail),
            initial_state=tail_state,
          ),
        )
        i = lhs_items.length()
        continue
      }
      _ => ()
    }
    match item {
      @expr.Value::Expr(head="...", args=[slurped]) if is_last => {
        let base = if i == 0 || preserved_rhs is Some(_) {
          rhs_ssa
        } else {
          let node = compile_value(rhs, ctx, ir, true, false).unwrap_or(rhs_ssa)
          emit_tmp(ctx, ir, node)
        }
        let rest_args = [base]
        let rest_args = if i > 0 && has_state {
          match state_slot {
            Some(slot) => {
              ctx.mark_slot_read(state_id)
              [base, slot]
            }
            None => rest_args
          }
        } else {
          rest_args
        }
        let rest = top_call("rest", rest_args)
        compile_preserved_assignment(slurped, rest, ctx, ir)
        i += 1
        continue
      }
      _ => ()
    }
    let index = (i + 1).to_string()
    let base = if i == 0 {
      match first_rhs {
        Some(node) => node
        None => rhs_ssa
      }
    } else if preserved_rhs is Some(_) || rhs_needs_tmp {
      rhs_ssa
    } else {
      let node = match compile_value(rhs, ctx, ir, true, false) {
        Some(node) => node
        None => rhs_ssa
      }
      emit_tmp(ctx, ir, node)
    }
    let iterate_args = [base, SyntaxTree::leaf("value", value=index)]
    if has_state {
      match state_slot {
        Some(slot) => {
          if state_assignment_count > 1 {
            iterate_args.push(emit_tmp(ctx, ir, slot))
          } else {
            iterate_args.push(slot)
          }
          ctx.mark_slot_read(state_id)
        }
        None => ()
      }
    }
    let iter_result = emit_tmp(
      ctx,
      ir,
      top_call("indexed_iterate", iterate_args),
    )
    let value = SyntaxTree::node("call", [
      SyntaxTree::leaf("core", value="getfield"),
      iter_result,
      SyntaxTree::leaf("value", value="1"),
    ])
    match lhs_items[i] {
      @expr.Value::Expr(head="tuple", args=nested) => {
        // 递归 lhs 先暂存组件，待整个外层迭代结束后再赋值。
        let component = emit_tmp(ctx, ir, value)
        pending_nested.push((nested, component))
      }
      _ => compile_preserved_assignment(lhs_items[i], value, ctx, ir)
    }
    if i + 1 < lhs_items.length() {
      let current_state = match state_slot {
        Some(slot) => slot
        None => {
          let slot = new_destructuring_state_slot(ctx)
          state_id = slot_id_of(slot)
          state_slot = Some(slot)
          slot
        }
      }
      let next_state = SyntaxTree::node("call", [
        SyntaxTree::leaf("core", value="getfield"),
        iter_result,
        SyntaxTree::leaf("value", value="2"),
      ])
      ir.statements.push(SyntaxTree::node("=", [current_state, next_state]))
      ctx.mark_slot_defined(state_id)
      has_state = true
    }
    i += 1
  }
  for entry in pending_nested {
    let (nested, component) = entry
    let nested_state = if nested.length() > 1 {
      Some(new_destructuring_state_slot(ctx))
    } else {
      None
    }
    ignore(
      compile_indexed_destructuring(
        nested,
        rhs,
        ctx,
        ir,
        false,
        false,
        preserved_rhs=Some(component),
        initial_state=nested_state,
      ),
    )
  }
  let result = match rhs {
    @expr.Value::Sym(_) => rhs_ssa
    _ => rhs_ssa
  }
  if in_tail_pos {
    match rhs {
      @expr.Value::Sym(_) =>
        emit_return_value(
          ctx,
          ir,
          compile_value(rhs, ctx, ir, true, false).unwrap_or(result),
        )
      _ => emit_return_value(ctx, ir, result)
    }
    None
  } else if needs_value {
    Some(result)
  } else {
    None
  }
}
