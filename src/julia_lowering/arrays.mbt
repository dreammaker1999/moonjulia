///|
fn array_is_hvcat(args : Array[@expr.Value]) -> Bool {
  let mut rows = 0
  for arg in args {
    match arg {
      @expr.Value::Expr(head="row", ..) => rows += 1
      _ => ()
    }
  }
  if rows >= 1 {
    return true
  }
  // 单行中含 splat 时也走 hvcat_rows，以便逐行构造 tuple。
  for arg in args {
    match arg {
      @expr.Value::Expr(head="row", args=items) =>
        for item in items {
          match item {
            @expr.Value::Expr(head="...", ..) => return true
            _ => ()
          }
        }
      _ => ()
    }
  }
  false
}

///|
fn array_has_splat(args : Array[@expr.Value]) -> Bool {
  for arg in args {
    match arg {
      @expr.Value::Expr(head="...", ..) => return true
      _ => ()
    }
  }
  false
}

///|
/// 数组展开中的非常量操作数先分配 SSA（JuliaLowering 的参数预求值）。
fn emit_array_operand(
  node : SyntaxTree,
  ctx : LoweringContext,
  ir : LinearIR,
) -> SyntaxTree {
  ignore(ctx)
  match node.head {
    "value" | "nothing" | "ssavalue" | "inert" | "top" | "core" | "symbol" =>
      node
    _ => emit_tmp(ctx, ir, node)
  }
}

///|
fn compile_array_expr(
  value : @expr.Value,
  args : Array[@expr.Value],
  ctx : LoweringContext,
  ir : LinearIR,
  needs_value : Bool,
  in_tail_pos : Bool,
) -> SyntaxTree? {
  let head = match value {
    @expr.Value::Expr(head=h, ..) => h
    _ => "vect"
  }
  let typed = head.has_prefix("typed_")
  let op_name = if head == "ncat" {
    "hvncat"
  } else if head == "typed_ncat" {
    "typed_hvncat"
  } else {
    head
  }
  let op_node = SyntaxTree::leaf("top", value=op_name)
  let mut regular : Array[SyntaxTree] = []
  let chunks : Array[SyntaxTree] = []
  if array_has_splat(args) {
    let start = if typed { 1 } else { 0 }
    if typed && !args.is_empty() {
      let type_node = compile_type_expression(args[0], ctx, ir)
      regular.push(emit_array_operand(type_node, ctx, ir))
    }
    let mut i = start
    while i < args.length() {
      match args[i] {
        @expr.Value::Expr(head="...", args=[splat]) => {
          if !regular.is_empty() {
            let tuple = core_call("tuple", regular)
            chunks.push(emit_tmp(ctx, ir, tuple))
            regular = []
          }
          let splat_value = compile_value(splat, ctx, ir, true, false)
          let node = splat_value.unwrap_or(SyntaxTree::leaf("nothing"))
          chunks.push(emit_array_operand(node, ctx, ir))
        }
        _ => {
          let node = match compile_value(args[i], ctx, ir, true, false) {
            Some(node) =>
              if is_valid_body_argument(ctx, node) {
                node
              } else {
                emit_tmp(ctx, ir, node)
              }
            None => SyntaxTree::leaf("nothing")
          }
          regular.push(node)
        }
      }
      i += 1
    }
    if !regular.is_empty() {
      chunks.push(emit_tmp(ctx, ir, core_call("tuple", regular)))
    }
    let apply_args = [SyntaxTree::leaf("top", value="iterate"), op_node]
    for chunk in chunks {
      apply_args.push(chunk)
    }
    let call = core_call("_apply_iterate", apply_args)
    finish_value_expression(call, ctx, ir, needs_value, in_tail_pos)
  } else {
    let call_args : Array[SyntaxTree] = [op_node]
    let start = if typed { 1 } else { 0 }
    if typed && !args.is_empty() {
      call_args.push(
        emit_array_operand(compile_type_expression(args[0], ctx, ir), ctx, ir),
      )
    }
    for i in start..<args.length() {
      match compile_value(args[i], ctx, ir, true, false) {
        Some(node) => call_args.push(emit_array_operand(node, ctx, ir))
        None => ()
      }
    }
    finish_value_expression(
      SyntaxTree::node("call", call_args),
      ctx,
      ir,
      needs_value,
      in_tail_pos,
    )
  }
}

///|
fn array_has_row_splat(args : Array[@expr.Value]) -> Bool {
  for arg in args {
    match arg {
      @expr.Value::Expr(head="row", args=items) =>
        for item in items {
          match item {
            @expr.Value::Expr(head="...", ..) => return true
            _ => ()
          }
        }
      _ => ()
    }
  }
  false
}

///|
fn compile_hvcat_rows(
  args : Array[@expr.Value],
  ctx : LoweringContext,
  ir : LinearIR,
  needs_value : Bool,
  in_tail_pos : Bool,
  typed : Bool,
) -> SyntaxTree? {
  let start = if typed { 1 } else { 0 }
  let type_node = if typed && !args.is_empty() {
    Some(emit_array_operand(compile_type_expression(args[0], ctx, ir), ctx, ir))
  } else {
    None
  }
  let row_tuples : Array[SyntaxTree] = []
  for i in start..<args.length() {
    let items = match args[i] {
      @expr.Value::Expr(head="row", args=row_items) => row_items
      _ => [args[i]]
    }
    if array_has_splat(items) {
      let regular : Array[SyntaxTree] = []
      let chunks : Array[SyntaxTree] = []
      for item in items {
        match item {
          @expr.Value::Expr(head="...", args=[splat]) => {
            if !regular.is_empty() {
              chunks.push(emit_tmp(ctx, ir, core_call("tuple", regular)))
              regular.clear()
            }
            let value = compile_value(splat, ctx, ir, true, false)
            let node = value.unwrap_or(SyntaxTree::leaf("nothing"))
            chunks.push(emit_array_operand(node, ctx, ir))
          }
          _ =>
            match compile_value(item, ctx, ir, true, false) {
              Some(node) => regular.push(node)
              None => ()
            }
        }
      }
      if !regular.is_empty() {
        chunks.push(emit_tmp(ctx, ir, core_call("tuple", regular)))
      }
      let tuple_node = core_call(
        "_apply_iterate",
        [
          SyntaxTree::leaf("top", value="iterate"),
          SyntaxTree::leaf("core", value="tuple"),
        ] +
        chunks,
      )
      row_tuples.push(emit_tmp(ctx, ir, tuple_node))
    } else {
      let nodes : Array[SyntaxTree] = []
      for item in items {
        match compile_value(item, ctx, ir, true, false) {
          Some(node) => nodes.push(node)
          None => ()
        }
      }
      row_tuples.push(emit_tmp(ctx, ir, core_call("tuple", nodes)))
    }
  }
  let op_name = if typed { "typed_hvcat_rows" } else { "hvcat_rows" }
  let call_args = [SyntaxTree::leaf("top", value=op_name)]
  match type_node {
    Some(node) => call_args.push(node)
    None => ()
  }
  for row in row_tuples {
    call_args.push(row)
  }
  finish_value_expression(
    SyntaxTree::node("call", call_args),
    ctx,
    ir,
    needs_value,
    in_tail_pos,
  )
}

///|
fn ncat_contains_row(value : @expr.Value) -> Bool {
  match value {
    @expr.Value::Expr(head="row", ..) => true
    @expr.Value::Expr(head="nrow", args=children) => {
      for i in 1..<children.length() {
        if ncat_contains_row(children[i]) {
          return true
        }
      }
      false
    }
    _ => false
  }
}

///|
fn nrow_flipdim(row_major : Bool, dim : Int32) -> Int32 {
  if !row_major {
    dim
  } else if dim == 1 {
    2
  } else if dim == 2 {
    1
  } else {
    dim
  }
}

///|
fn ncat_int(value : @expr.Value) -> Int32 {
  match value {
    @expr.Value::Int64(i) => i.to_int()
    @expr.Value::Int32(i) => i
    @expr.Value::Int16(i) => i.to_int()
    @expr.Value::Int8(i) => i.to_int()
    _ => 0
  }
}

///|
fn flatten_ncat_rows(
  value : @expr.Value,
  parent_layout_dim : Int32,
  row_major : Bool,
  flat : Array[@expr.Value],
  spans : Array[(Int32, Int32)],
) -> Unit {
  let (layout_dim, children) = match value {
    @expr.Value::Expr(head="row", args=items) => (1, items)
    @expr.Value::Expr(head="nrow", args=all) =>
      if all.length() >= 2 {
        (nrow_flipdim(row_major, ncat_int(all[0])), all[1:].to_owned())
      } else {
        (1, [])
      }
    _ => {
      flat.push(value)
      let mut ld = parent_layout_dim - 1
      while ld >= 1 {
        spans.push((ld, 1))
        ld -= 1
      }
      return
    }
  }
  let row_start = flat.length()
  for child in children {
    flatten_ncat_rows(child, layout_dim, row_major, flat, spans)
  }
  let count = flat.length() - row_start
  let mut ld = parent_layout_dim - 1
  while ld >= layout_dim {
    spans.push((ld, @string.parse_int(count.to_string()) catch { _ => 0 }))
    ld -= 1
  }
}

///|
fn compile_ncat_expr(
  args : Array[@expr.Value],
  typed : Bool,
  ctx : LoweringContext,
  ir : LinearIR,
  needs_value : Bool,
  in_tail_pos : Bool,
) -> SyntaxTree? {
  let start = if typed { 2 } else { 1 }
  let outer_dim = if (if typed { args.get(1) } else { args.get(0) })
    is Some(dim) {
    ncat_int(dim)
  } else {
    1
  }
  let elements = args[start:].to_owned()
  let mut structured = false
  for element in elements {
    match element {
      @expr.Value::Expr(head="row" | "nrow", ..) => structured = true
      _ => ()
    }
  }
  let op_name = if typed { "typed_hvncat" } else { "hvncat" }
  let call_args : Array[SyntaxTree] = [SyntaxTree::leaf("top", value=op_name)]
  if typed && !args.is_empty() {
    call_args.push(
      emit_array_operand(compile_type_expression(args[0], ctx, ir), ctx, ir),
    )
  }
  if !structured && array_has_splat(elements) {
    let chunks : Array[SyntaxTree] = []
    let regular : Array[SyntaxTree] = []
    if typed && !args.is_empty() {
      regular.push(
        emit_array_operand(compile_type_expression(args[0], ctx, ir), ctx, ir),
      )
    }
    regular.push(SyntaxTree::leaf("value", value=outer_dim.to_string()))
    for element in elements {
      match element {
        @expr.Value::Expr(head="...", args=[splat]) => {
          if !regular.is_empty() {
            chunks.push(emit_tmp(ctx, ir, core_call("tuple", regular)))
            regular.clear()
          }
          let value = compile_value(splat, ctx, ir, true, false).unwrap_or(
            SyntaxTree::leaf("nothing"),
          )
          chunks.push(emit_array_operand(value, ctx, ir))
        }
        _ => {
          let value = compile_value(element, ctx, ir, true, false).unwrap_or(
            SyntaxTree::leaf("nothing"),
          )
          regular.push(emit_array_operand(value, ctx, ir))
        }
      }
    }
    if !regular.is_empty() {
      chunks.push(emit_tmp(ctx, ir, core_call("tuple", regular)))
    }
    let apply_args = [
      SyntaxTree::leaf("top", value="iterate"),
      SyntaxTree::leaf("top", value=op_name),
      ..chunks,
    ]
    let result = finish_value_expression(
      core_call("_apply_iterate", apply_args),
      ctx,
      ir,
      needs_value,
      in_tail_pos,
    )
    return result
  } else if !structured {
    call_args.push(SyntaxTree::leaf("value", value=outer_dim.to_string()))
    for element in elements {
      match compile_value(element, ctx, ir, true, false) {
        Some(node) => call_args.push(emit_array_operand(node, ctx, ir))
        None => ()
      }
    }
  } else {
    let row_major = {
      let mut found = false
      for element in elements {
        if ncat_contains_row(element) {
          found = true
        }
      }
      found
    }
    let flat : Array[@expr.Value] = []
    let spans : Array[(Int32, Int32)] = []
    let parent_dim = nrow_flipdim(row_major, outer_dim)
    for element in elements {
      flatten_ncat_rows(element, parent_dim, row_major, flat, spans)
    }
    spans.push(
      (outer_dim, @string.parse_int(flat.length().to_string()) catch { _ => 0 }),
    )
    // 稳定排序：按 layout dimension 分组，保留同维 span 的出现顺序。
    let sorted : Array[(Int32, Int32)] = []
    let mut dim = 1
    while dim <= outer_dim {
      for span in spans {
        if span.0 == dim {
          sorted.push(span)
        }
      }
      dim += 1
    }
    let mut balanced = true
    let dim_lengths : Array[Int32] = []
    let mut i = 0
    let mut prev_dimspan = 1
    while i < sorted.length() {
      let layout_dim = sorted[i].0
      let dimspan = sorted[i].1
      let mut j = i
      while j < sorted.length() && sorted[j].0 == layout_dim {
        if sorted[j].1 != dimspan {
          balanced = false
          break
        }
        j += 1
      }
      if !balanced {
        break
      }
      let length = if prev_dimspan == 0 { 0 } else { dimspan / prev_dimspan }
      while dim_lengths.length() <= layout_dim {
        dim_lengths.push(0)
      }
      dim_lengths[layout_dim] = length
      prev_dimspan = dimspan
      i = j
    }
    let shape_args : Array[SyntaxTree] = []
    if balanced {
      if row_major && dim_lengths.length() > 2 {
        let first = dim_lengths[1]
        dim_lengths[1] = dim_lengths[2]
        dim_lengths[2] = first
      }
      for d in 1..<dim_lengths.length() {
        shape_args.push(
          SyntaxTree::leaf("value", value=dim_lengths[d].to_string()),
        )
      }
    } else {
      let mut index = 0
      while index < sorted.length() {
        let layout_dim = sorted[index].0
        let groups : Array[SyntaxTree] = []
        let mut j = index
        while j < sorted.length() && sorted[j].0 == layout_dim {
          groups.push(SyntaxTree::leaf("value", value=sorted[j].1.to_string()))
          j += 1
        }
        shape_args.push(emit_tmp(ctx, ir, core_call("tuple", groups)))
        index = j
      }
    }
    call_args.push(emit_tmp(ctx, ir, core_call("tuple", shape_args)))
    call_args.push(
      SyntaxTree::leaf("value", value=if row_major { "true" } else { "false" }),
    )
    for element in flat {
      match compile_value(element, ctx, ir, true, false) {
        Some(node) => call_args.push(emit_array_operand(node, ctx, ir))
        None => ()
      }
    }
  }
  finish_value_expression(
    SyntaxTree::node("call", call_args),
    ctx,
    ir,
    needs_value,
    in_tail_pos,
  )
}

///|
fn compile_hvcat_expr(
  value : @expr.Value,
  args : Array[@expr.Value],
  ctx : LoweringContext,
  ir : LinearIR,
  needs_value : Bool,
  in_tail_pos : Bool,
) -> SyntaxTree? {
  let original_head = match value {
    @expr.Value::Expr(head=h, ..) => h
    _ => "hvcat"
  }
  let typed = original_head.has_prefix("typed_")
  let has_row_splat = array_has_row_splat(args)
  if has_row_splat {
    return compile_hvcat_rows(args, ctx, ir, needs_value, in_tail_pos, typed)
  }
  let op_name = if typed { "typed_hvcat" } else { "hvcat" }
  let op_node = SyntaxTree::leaf("top", value=op_name)
  let call_args : Array[SyntaxTree] = [op_node]
  let mut start = 0
  if typed && !args.is_empty() {
    call_args.push(
      emit_array_operand(compile_type_expression(args[0], ctx, ir), ctx, ir),
    )
    start = 1
  }
  let row_args = args[start:]
  let row_lengths : Array[Int32] = []
  for row in row_args {
    match row {
      @expr.Value::Expr(head="row", args=items) =>
        row_lengths.push(items.length())
      _ => row_lengths.push(1)
    }
  }
  let dims : Array[SyntaxTree] = []
  for length in row_lengths {
    dims.push(SyntaxTree::leaf("value", value=length.to_string()))
  }
  call_args.push(emit_tmp(ctx, ir, core_call("tuple", dims)))
  for i in start..<args.length() {
    match args[i] {
      @expr.Value::Expr(head="row", args=items) =>
        for item in items {
          match compile_value(item, ctx, ir, true, false) {
            Some(node) => call_args.push(emit_array_operand(node, ctx, ir))
            None => ()
          }
        }
      item =>
        match compile_value(item, ctx, ir, true, false) {
          Some(node) => call_args.push(emit_array_operand(node, ctx, ir))
          None => ()
        }
    }
  }
  finish_value_expression(
    SyntaxTree::node("call", call_args),
    ctx,
    ir,
    needs_value,
    in_tail_pos,
  )
}
