///|
priv struct TypegroupEntry {
  name : String
  name_slot : SyntaxTree
  mut info : SyntaxTree
  source_line : Int32
}

///|
/// 对应 `expand_typegroup_def`：所有类型先以 TypeVar 占位，再统一
/// resolve，允许字段与超类型互相引用同组中尚未建完的类型。
fn compile_typegroup_definition(
  body : @expr.Value,
  ctx : LoweringContext,
  ir : LinearIR,
  needs_value : Bool,
  in_tail_pos : Bool,
) -> SyntaxTree? {
  let definitions : Array[@expr.Value] = []
  let definition_lines : Array[Int32] = []
  let mut current_line = 1
  match body {
    @expr.Value::Expr(head="block", args~) =>
      for arg in args {
        match arg {
          @expr.Value::Line(line~, ..) => current_line = line
          _ => {
            definitions.push(arg)
            definition_lines.push(current_line)
          }
        }
      }
    _ => ()
  }
  if definitions.is_empty() {
    return finish_value_expression(
      SyntaxTree::leaf("nothing"),
      ctx,
      ir,
      needs_value,
      in_tail_pos,
    )
  }
  let names : Array[String] = []
  let headers : Array[(@expr.Value, Bool)] = []
  for def in definitions {
    let args = match def {
      @expr.Value::Expr(head="struct", args~) => args
      _ => []
    }
    let (is_mutable, header) = match args {
      [@expr.Value::Bool(mutable), header, _] => (mutable, header)
      [header, _] => (false, header)
      _ => continue
    }
    let (name, _, _) = parse_type_header(header)
    names.push(name)
    headers.push((header, is_mutable))
    emit_global_declaration(name, false, ctx, ir)
  }
  let entries : Array[TypegroupEntry] = []
  for i in 0..<names.length() {
    let name = names[i]
    let name_id = ctx.declare_slot(name, always_defined=true, fresh=true)
    let name_slot = ctx.slot_ref(name, name_id)
    let placeholder = core_call("TypeVar", [symbol_node(name)])
    ignore(emit_tmp(ctx, ir, placeholder))
    ignore(ir.statements.pop())
    ir.statements.push(SyntaxTree::node("=", [name_slot, placeholder]))
    ctx.mark_slot_defined(name_id)
    ctx.mark_binding_read_for_slot(name_id)
    entries.push(TypegroupEntry::{
      name,
      name_slot,
      info: SyntaxTree::leaf("nothing"),
      source_line: definition_lines[i],
    })
  }
  ctx.in_struct_type_info = true
  ctx.in_typegroup_def = true
  for i in 0..<entries.length() {
    let (header, is_mutable) = headers[i]
    let (_, type_params, supertype) = parse_type_header(header)
    let tv_slots = create_definition_typevars(type_params, ctx, ir)
    let field_names : Array[String] = []
    let field_types : Array[@expr.Value] = []
    let field_attrs : Array[(Int32, String)] = []
    let inner_defs : Array[@expr.Value] = []
    let def = definitions[i]
    let struct_body = match def {
      @expr.Value::Expr(head="struct", args=[_, _, body]) => body
      @expr.Value::Expr(head="struct", args=[_, body]) => body
      _ => @expr.Value::Nothing
    }
    collect_struct_fields(
      struct_body, field_names, field_types, field_attrs, inner_defs,
    )
    ignore(inner_defs)
    let name_svec = emit_tmp(ctx, ir, core_call("svec", tv_slots))
    let field_symbols : Array[SyntaxTree] = []
    for field_name in field_names {
      field_symbols.push(symbol_node(field_name))
    }
    let fields_svec = emit_tmp(ctx, ir, core_call("svec", field_symbols))
    let attrs_nodes : Array[SyntaxTree] = []
    for (index, attr) in field_attrs {
      attrs_nodes.push(SyntaxTree::leaf("value", value=index.to_string()))
      attrs_nodes.push(symbol_node(attr))
    }
    let attrs_svec = emit_tmp(ctx, ir, core_call("svec", attrs_nodes))
    let super_node = match supertype {
      Some(ty) => {
        let node = compile_type_expression(ty, ctx, ir)
        struct_type_argument(node, ctx, ir)
      }
      None => SyntaxTree::leaf("core", value="Any")
    }
    let field_type_nodes : Array[SyntaxTree] = []
    for ty in field_types {
      let node = if ty is @expr.Value::Sym("Any") {
        SyntaxTree::leaf("core", value="Any")
      } else {
        compile_type_expression(ty, ctx, ir)
      }
      field_type_nodes.push(struct_type_argument(node, ctx, ir))
    }
    let field_types_svec = emit_tmp(
      ctx,
      ir,
      core_call("svec", field_type_nodes),
    )
    let min_initialized = field_names.length()
    entries[i].info = emit_tmp(
      ctx,
      ir,
      core_call("svec", [
        name_svec,
        fields_svec,
        attrs_svec,
        SyntaxTree::leaf(
          "value",
          value=if is_mutable { "true" } else { "false" },
        ),
        SyntaxTree::leaf("value", value=min_initialized.to_string()),
        super_node,
        field_types_svec,
      ]),
    )
  }
  ctx.in_struct_type_info = false
  ctx.in_typegroup_def = false
  let old_values : Array[SyntaxTree] = []
  for entry in entries {
    let old_type = ctx.new_named_internal_slot("")
    let old_id = slot_id_of(old_type)
    let old_defined = emit_tmp(
      ctx,
      ir,
      core_call("isdefinedglobal", [
        SyntaxTree::leaf("value", value=ctx.module_name),
        symbol_node(entry.name),
        SyntaxTree::leaf("value", value="false"),
      ]),
    )
    let use_old = ctx.fresh_label()
    let old_done = ctx.fresh_label()
    ir.statements.push(
      SyntaxTree::labeled_node("gotoifnot", use_old.to_string(), [old_defined]),
    )
    let existing = emit_tmp(ctx, ir, global_node(ctx, entry.name))
    ir.statements.push(SyntaxTree::node("=", [old_type, existing]))
    ctx.mark_slot_defined(old_id)
    ir.statements.push(
      SyntaxTree::labeled_node("goto", old_done.to_string(), []),
    )
    ir.statements.push(
      SyntaxTree::labeled_node("label", use_old.to_string(), []),
    )
    ir.statements.push(
      SyntaxTree::node("=", [old_type, SyntaxTree::leaf("nothing")]),
    )
    ctx.mark_slot_defined(old_id)
    ir.statements.push(
      SyntaxTree::labeled_node("label", old_done.to_string(), []),
    )
    old_values.push(emit_tmp(ctx, ir, old_type))
  }
  let name_args : Array[SyntaxTree] = []
  let info_args : Array[SyntaxTree] = []
  let old_args : Array[SyntaxTree] = []
  for i in 0..<entries.length() {
    name_args.push(emit_tmp(ctx, ir, entries[i].name_slot))
    info_args.push(entries[i].info)
    old_args.push(old_values[i])
  }
  let typevar_svec = emit_tmp(ctx, ir, core_call("svec", name_args))
  let info_svec = emit_tmp(ctx, ir, core_call("svec", info_args))
  let old_svec = emit_tmp(ctx, ir, core_call("svec", old_args))
  let resolved = emit_tmp(
    ctx,
    ir,
    core_call("resolve_typegroup", [
      SyntaxTree::leaf("value", value=ctx.module_name),
      typevar_svec,
      info_svec,
      old_svec,
    ]),
  )
  for i in 0..<entries.length() {
    let resolved_type = core_call("getfield", [
      resolved,
      SyntaxTree::leaf("value", value=(i + 1).to_string()),
    ])
    ir.statements.push(
      SyntaxTree::node("=", [entries[i].name_slot, resolved_type]),
    )
    let const_arg = emit_tmp(ctx, ir, entries[i].name_slot)
    ignore(
      emit_tmp(
        ctx,
        ir,
        core_call("declare_const", [
          SyntaxTree::leaf("value", value=ctx.module_name),
          symbol_node(entries[i].name),
          const_arg,
        ]),
      ),
    )
    ir.statements.push(SyntaxTree::leaf("latestworld"))
  }
  for entry in entries {
    let global_type = emit_tmp(ctx, ir, global_node(ctx, entry.name))
    let source_loc = SyntaxTree::leaf(
      "sourcelocation",
      value=entry.source_line.to_string(),
    )
    let source_arg = emit_tmp(ctx, ir, source_loc)
    ignore(
      emit_tmp(ctx, ir, top_call("_defaultctors", [global_type, source_arg])),
    )
  }
  ir.statements.push(SyntaxTree::leaf("latestworld"))
  finish_value_expression(
    SyntaxTree::leaf("nothing"),
    ctx,
    ir,
    needs_value,
    in_tail_pos,
  )
}

///|
fn struct_type_argument(
  node : SyntaxTree,
  ctx : LoweringContext,
  ir : LinearIR,
) -> SyntaxTree {
  if node.head == "slot" {
    emit_tmp(ctx, ir, node)
  } else if node.head == "ssavalue" || is_valid_body_argument(ctx, node) {
    node
  } else {
    emit_tmp(ctx, ir, node)
  }
}

///|
/// JuliaLowering 的闭包名计数器在一次批量 lowering 中持续递增。
let struct_closure_counter : Ref[Int32] = Ref(0)

///|
/// 对应 JuliaLowering `_constructor_min_initialized`：扫描内部构造器中
/// 的 `new(...)`，取所有构造路径里最少初始化的字段数；没有内部构造器
/// 时为全部字段数。
fn struct_min_initialized(
  defs : Array[@expr.Value],
  field_count : Int32,
) -> Int32 {
  let mut result = field_count
  for def in defs {
    let n = constructor_min_initialized(def)
    if n < result {
      result = n
    }
  }
  result
}

///|
fn constructor_min_initialized(value : @expr.Value) -> Int32 {
  match value {
    @expr.Value::Expr(head="call", args=children) =>
      match new_call_type_args(children[0]) {
        Some(_) => {
          let has_splat = children[1:].any(fn(arg) -> Bool {
            arg is @expr.Value::Expr(head="...", ..)
          })
          let n = if has_splat { 0x7fffffff } else { children.length() - 1 }
          let mut min = n
          for arg in children[1:] {
            let inner = constructor_min_initialized(arg)
            if inner < min {
              min = inner
            }
          }
          min
        }
        None => children_min_initialized(children)
      }
    @expr.Value::Expr(head=_, args=children) =>
      children_min_initialized(children)
    _ => 0x7fffffff
  }
}

///|
fn children_min_initialized(children : Array[@expr.Value]) -> Int32 {
  let mut min = 0x7fffffff
  for child in children {
    let n = constructor_min_initialized(child)
    if n < min {
      min = n
    }
  }
  min
}

///|
fn compile_struct_definition(
  args : Array[@expr.Value],
  ctx : LoweringContext,
  ir : LinearIR,
  needs_value : Bool,
  in_tail_pos : Bool,
) -> SyntaxTree? {
  let (is_mutable, header, body) = match args {
    [@expr.Value::Bool(mutable), header, body] => (mutable, header, body)
    [header, body] => (false, header, body)
    _ => return None
  }
  let (name, type_params, supertype) = parse_type_header(header)
  emit_global_declaration(name, false, ctx, ir)
  // struct 名先作为占位 TypeVar；槽顺序固定为类型名、用户 TypeVar。
  let name_id = ctx.declare_slot(name, always_defined=true, fresh=true)
  let name_slot = ctx.slot_ref(name, name_id)
  let placeholder_call = core_call("TypeVar", [symbol_node(name)])
  ignore(emit_tmp(ctx, ir, placeholder_call))
  ignore(ir.statements.pop())
  ir.statements.push(SyntaxTree::node("=", [name_slot, placeholder_call]))
  ctx.mark_slot_defined(name_id)
  ctx.mark_binding_read_for_slot(name_id)
  let tv_names : Array[String] = []
  for param in type_params {
    match static_parameter_name(param) {
      Some(tv_name) => tv_names.push(tv_name)
      None => ()
    }
  }
  ctx.in_struct_type_info = true
  let tv_slots = create_definition_typevars(type_params, ctx, ir)
  let field_names : Array[String] = []
  let field_types : Array[@expr.Value] = []
  let field_attrs : Array[(Int32, String)] = []
  let inner_defs : Array[@expr.Value] = []
  collect_struct_fields(body, field_names, field_types, field_attrs, inner_defs)
  // 非构造函数的内部函数会变成捕获闭包；其 slot 在 old_type 之前编号。
  let inner_function_names : Array[String] = []
  for def in inner_defs {
    match struct_def_signature(def) {
      Some(sig) =>
        if function_name(sig) != Some(name) {
          match function_name(sig) {
            Some(function_name_text) =>
              if !inner_function_names.contains(function_name_text) {
                inner_function_names.push(function_name_text)
              }
            None => ()
          }
        }
      None => ()
    }
  }
  for function_name_text in inner_function_names {
    let id = ctx.declare_slot(
      function_name_text,
      always_defined=true,
      fresh=true,
    )
    ctx.mark_slot_ssa_binding(id)
  }
  let name_svec = emit_tmp(ctx, ir, core_call("svec", tv_slots))
  let field_symbols : Array[SyntaxTree] = []
  for field_name in field_names {
    field_symbols.push(symbol_node(field_name))
  }
  let fields_svec = emit_tmp(ctx, ir, core_call("svec", field_symbols))
  let attrs_nodes : Array[SyntaxTree] = []
  for (index, attr) in field_attrs {
    attrs_nodes.push(SyntaxTree::leaf("value", value=index.to_string()))
    attrs_nodes.push(symbol_node(attr))
  }
  let attrs_svec = emit_tmp(ctx, ir, core_call("svec", attrs_nodes))
  let super_node = match supertype {
    Some(ty) => {
      let node = compile_type_expression(ty, ctx, ir)
      if node.head == "ssavalue" || is_valid_body_argument(ctx, node) {
        node
      } else {
        emit_tmp(ctx, ir, node)
      }
    }
    None => SyntaxTree::leaf("core", value="Any")
  }
  let field_type_nodes : Array[SyntaxTree] = []
  for ty in field_types {
    let node = if ty is @expr.Value::Sym("Any") {
      SyntaxTree::leaf("core", value="Any")
    } else {
      compile_type_expression(ty, ctx, ir)
    }
    field_type_nodes.push(
      if node.head == "ssavalue" || is_valid_body_argument(ctx, node) {
        node
      } else {
        emit_tmp(ctx, ir, node)
      },
    )
  }
  ctx.in_struct_type_info = false
  let field_types_svec = emit_tmp(ctx, ir, core_call("svec", field_type_nodes))
  let min_initialized = struct_min_initialized(inner_defs, field_names.length())
  let info = emit_tmp(
    ctx,
    ir,
    core_call("svec", [
      name_svec,
      fields_svec,
      attrs_svec,
      SyntaxTree::leaf("value", value=if is_mutable { "true" } else { "false" }),
      SyntaxTree::leaf("value", value=min_initialized.to_string()),
      super_node,
      field_types_svec,
    ]),
  )
  let old_type = ctx.new_named_internal_slot("")
  let old_id = slot_id_of(old_type)
  let old_defined = emit_tmp(
    ctx,
    ir,
    core_call("isdefinedglobal", [
      SyntaxTree::leaf("value", value=ctx.module_name),
      symbol_node(name),
      SyntaxTree::leaf("value", value="false"),
    ]),
  )
  let use_old = ctx.fresh_label()
  let old_done = ctx.fresh_label()
  ir.statements.push(
    SyntaxTree::labeled_node("gotoifnot", use_old.to_string(), [old_defined]),
  )
  let existing = emit_tmp(ctx, ir, global_node(ctx, name))
  ir.statements.push(SyntaxTree::node("=", [old_type, existing]))
  ctx.mark_slot_defined(old_id)
  ir.statements.push(SyntaxTree::labeled_node("goto", old_done.to_string(), []))
  ir.statements.push(SyntaxTree::labeled_node("label", use_old.to_string(), []))
  ir.statements.push(
    SyntaxTree::node("=", [old_type, SyntaxTree::leaf("nothing")]),
  )
  ctx.mark_slot_defined(old_id)
  ir.statements.push(
    SyntaxTree::labeled_node("label", old_done.to_string(), []),
  )
  let old_arg = emit_tmp(ctx, ir, old_type)
  let name_arg = emit_tmp(ctx, ir, name_slot)
  let typevar_svec = emit_tmp(ctx, ir, core_call("svec", [name_arg]))
  let info_svec = emit_tmp(ctx, ir, core_call("svec", [info]))
  let old_svec = emit_tmp(ctx, ir, core_call("svec", [old_arg]))
  let resolved = emit_tmp(
    ctx,
    ir,
    core_call("resolve_typegroup", [
      SyntaxTree::leaf("value", value=ctx.module_name),
      typevar_svec,
      info_svec,
      old_svec,
    ]),
  )
  let resolved_type = core_call("getfield", [
    resolved,
    SyntaxTree::leaf("value", value="1"),
  ])
  ir.statements.push(SyntaxTree::node("=", [name_slot, resolved_type]))
  ignore(tv_slots)
  let const_arg = emit_tmp(ctx, ir, name_slot)
  ignore(
    emit_tmp(
      ctx,
      ir,
      core_call("declare_const", [
        SyntaxTree::leaf("value", value=ctx.module_name),
        symbol_node(name),
        const_arg,
      ]),
    ),
  )
  ir.statements.push(SyntaxTree::leaf("latestworld"))
  if inner_defs.is_empty() {
    let global_type = emit_tmp(ctx, ir, global_node(ctx, name))
    let source_loc = SyntaxTree::leaf(
      "sourcelocation",
      value=ir.source_location.to_string(),
    )
    let source_arg = emit_tmp(ctx, ir, source_loc)
    ignore(
      emit_tmp(ctx, ir, top_call("_defaultctors", [global_type, source_arg])),
    )
  } else {
    ctx.ctor_pending_count = inner_defs.length()
    ctx.ctor_struct_name = name
    for def in inner_defs {
      ctx.ctor_pending_count -= 1
      let ctor = struct_inner_constructor_sig(def, name, tv_names.length())
      match ctor {
        Some((sig, is_ctor, ctor_curly_args)) => {
          let ctor_type = if is_ctor {
            let full_type = match ctor_curly_args {
              Some(args) => {
                for layer in where_layers(sig) {
                  for spec in layer {
                    match static_parameter_name(spec) {
                      Some(sp) =>
                        match compile_method_typevars_for(sp, sig, ctx, ir) {
                          Some(tv) => ctx.set_typevar_value(sp, tv)
                          None => ()
                        }
                      None => ()
                    }
                  }
                }
                let global_type = emit_tmp(ctx, ir, global_node(ctx, name))
                let arg_nodes : Array[SyntaxTree] = [global_type]
                for arg in args {
                  let node = compile_type_expression(arg, ctx, ir)
                  arg_nodes.push(
                    if node.head == "ssavalue" ||
                      is_valid_body_argument(ctx, node) {
                      node
                    } else {
                      emit_tmp(ctx, ir, node)
                    },
                  )
                }
                emit_tmp(ctx, ir, core_call("apply_type", arg_nodes))
              }
              None => emit_tmp(ctx, ir, global_node(ctx, name))
            }
            Some(
              emit_tmp(
                ctx,
                ir,
                core_call("apply_type", [
                  SyntaxTree::leaf("core", value="Type"),
                  full_type,
                ]),
              ),
            )
          } else {
            None
          }
          ignore(
            compile_single_method(
              sig,
              struct_ctor_body(def),
              def,
              ctx,
              ir,
              false,
              false,
              true,
              None,
              false,
              constructor_type_arg=ctor_type,
              constructor_struct_name=name,
              constructor_self_available=is_ctor,
              constructor_field_types=field_types,
              constructor_typevar_names=tv_names,
              constructor_param_names=ctor_parameter_names(sig),
              outer_ctx=Some(ctx),
              captured_boxes=true,
              reuse_existing_typevars=ctor_curly_args is Some(_),
              source_location=Some(source_line(def)),
            ),
          )
        }
        None =>
          match struct_def_signature(def) {
            Some(sig) if function_name(sig) != Some(name) =>
              compile_struct_inner_function(
                def, sig, name, field_types, tv_names, ctx, ir,
              )
            _ => ignore(compile_value(def, ctx, ir, false, false))
          }
      }
    }
  }
  ir.statements.push(SyntaxTree::leaf("latestworld"))
  finish_value_expression(
    SyntaxTree::leaf("nothing"),
    ctx,
    ir,
    needs_value,
    in_tail_pos,
  )
}

///|
fn collect_struct_fields(
  body : @expr.Value,
  names : Array[String],
  types : Array[@expr.Value],
  attrs : Array[(Int32, String)],
  inner_defs : Array[@expr.Value],
) -> Unit {
  match body {
    @expr.Value::Expr(head="block", args~) =>
      for arg in args {
        match arg {
          @expr.Value::Line(..) => ()
          @expr.Value::Expr(head="=" | "function", ..) => inner_defs.push(arg)
          _ => {
            match struct_field_name(arg) {
              Some(field_name) => names.push(field_name)
              None => ()
            }
            if struct_field_is_docstring(arg) {
              ()
            } else {
              types.push(struct_field_type(arg))
            }
            let index = names.length()
            let (kw_atomic, is_const) = struct_field_attrs(arg)
            if kw_atomic {
              attrs.push((index, "atomic"))
            }
            if is_const {
              attrs.push((index, "const"))
            }
          }
        }
      }
    _ => ()
  }
}

///|
fn struct_field_is_docstring(field : @expr.Value) -> Bool {
  match field {
    @expr.Value::Str(_) => true
    _ => false
  }
}

///|
fn struct_field_name(field : @expr.Value) -> String? {
  match field {
    @expr.Value::Str(_) => None
    @expr.Value::Sym(name) if name != "_" => Some(name)
    @expr.Value::Expr(head="::" | "const", args=[inner, ..]) =>
      struct_field_name(inner)
    @expr.Value::Expr(head="macrocall", args=macro_args) => {
      for i in 1..<macro_args.length() {
        match macro_args[i] {
          @expr.Value::Line(..) => ()
          other => return struct_field_name(other)
        }
      }
      None
    }
    _ => canonical_binding_name(field)
  }
}

///|
fn struct_field_attrs(field : @expr.Value) -> (Bool, Bool) {
  match field {
    @expr.Value::Expr(head="const", args=[inner]) => {
      let (kw_atomic2, _) = struct_field_attrs(inner)
      (kw_atomic2, true)
    }
    @expr.Value::Expr(head="macrocall", args=macro_args) =>
      (macro_name_is(macro_args, "@atomic"), false)
    _ => (false, false)
  }
}

///|
fn struct_inner_constructor_sig(
  def : @expr.Value,
  struct_name : String,
  struct_typevar_count : Int32,
) -> (@expr.Value, Bool, Array[@expr.Value]?)? {
  let sig = match def {
    @expr.Value::Expr(head="function", args=[sig, _]) => sig
    @expr.Value::Expr(head="=", args=[sig, _]) => sig
    _ => return None
  }
  let call_sig = match function_call_signature(sig) {
    Some(call) => call
    None => return None
  }
  let callee = match call_sig {
    @expr.Value::Expr(head="call", args=[callee, ..]) => callee
    _ => return None
  }
  let (callee_name, curly_args) = match callee {
    @expr.Value::Sym(name) => (name, None)
    @expr.Value::Expr(head="curly", args=all_args) if all_args.length() >= 1 =>
      match all_args[0] {
        @expr.Value::Sym(curly_name) =>
          (curly_name, Some(all_args[1:].to_owned()))
        _ => return None
      }
    _ => return None
  }
  if callee_name != struct_name {
    return None
  }
  let params = positional_parameters(sig)
  let has_where = match sig {
    @expr.Value::Expr(head="where", ..) => true
    _ => false
  }
  let is_ctor = match curly_args {
    Some(args) => args.length() == struct_typevar_count || has_where
    None => true
  }
  if !is_ctor {
    return Some((sig, false, None))
  }
  let self_param = @expr.Value::Expr(head="::", args=[
    @expr.Value::Sym("#ctor-self#"),
    @expr.Value::Expr(head="ctor_type", args=[@expr.Value::Sym(struct_name)]),
  ])
  let ctor_params : Array[@expr.Value] = [self_param]
  for param in params {
    ctor_params.push(param)
  }
  Some((map_signature_parameters(sig, ctor_params), true, curly_args))
}

///|
/// struct 内的普通函数不是全局方法：JuliaLowering 将其改写为局部闭包类型，
/// 供后续内部构造函数以 captured_local 引用。
fn compile_struct_inner_function(
  def : @expr.Value,
  sig : @expr.Value,
  struct_name : String,
  field_types : Array[@expr.Value],
  typevar_names : Array[String],
  ctx : LoweringContext,
  ir : LinearIR,
) -> Unit {
  let function_name_text = function_name(sig).unwrap_or("#function")
  let closure_id = struct_closure_counter.val
  struct_closure_counter.val += 1
  // struct 辅助函数与 generator 共用全局闭包唯一编号；JuliaLowering
  // 黄金 IR 中 struct X 的 f 从 #f#f##1 开始。
  let type_name = "#" +
    function_name_text +
    "#" +
    function_name_text +
    "##" +
    closure_id.to_string()
  let closure_params = emit_tmp(ctx, ir, core_call("svec", []))
  let closure_field_types = emit_tmp(ctx, ir, core_call("svec", []))
  let closure_type_params = emit_tmp(ctx, ir, core_call("svec", []))
  ignore(
    emit_tmp(
      ctx,
      ir,
      core_call("eval_closure_type", [
        SyntaxTree::leaf("value", value=ctx.module_name),
        symbol_node(type_name),
        closure_params,
        closure_field_types,
        closure_type_params,
      ]),
    ),
  )
  ir.statements.push(SyntaxTree::leaf("latestworld"))
  let type_ref = SyntaxTree::leaf("globalref", value=type_name)
  let type_ssa = emit_tmp(ctx, ir, type_ref)
  let instance = emit_tmp(ctx, ir, SyntaxTree::node("new", [type_ssa]))
  ignore(
    compile_single_method(
      sig,
      struct_ctor_body(def),
      def,
      ctx,
      ir,
      false,
      false,
      true,
      None,
      false,
      closure_type=Some(type_name),
      outer_ctx=Some(ctx),
      captured_boxes=true,
      constructor_struct_name=struct_name,
      constructor_field_types=field_types,
      constructor_typevar_names=typevar_names,
    ),
  )
  ir.statements.push(SyntaxTree::leaf("latestworld"))
  match ctx.lookup_slot(function_name_text) {
    Some(id) => {
      let slot = ctx.slot_ref(function_name_text, id)
      ir.statements.push(SyntaxTree::node("=", [slot, instance]))
      ctx.mark_slot_defined(id)
      ctx.mark_slot_read(id)
    }
    None => ()
  }
}

///|
fn is_last_struct_constructor(ctx : LoweringContext, name : String) -> Bool {
  ctx.ctor_struct_name == name && ctx.ctor_pending_count <= 0
}

///|
fn ctor_parameter_names(sig : @expr.Value) -> Array[String] {
  let names : Array[String] = []
  for param in positional_parameters(sig) {
    let name = parameter_name(param)
    if name != "#unused#" && !names.contains(name) {
      names.push(name)
    }
  }
  names
}

///|
fn struct_def_signature(def : @expr.Value) -> @expr.Value? {
  match def {
    @expr.Value::Expr(head="function", args=[sig, _]) => Some(sig)
    @expr.Value::Expr(head="=", args=[sig, _]) => Some(sig)
    _ => None
  }
}

///|
fn struct_ctor_body(def : @expr.Value) -> @expr.Value {
  match def {
    @expr.Value::Expr(head="function", args=[_, body]) => body
    @expr.Value::Expr(head="=", args=[_, body]) => body
    _ => @expr.Value::Nothing
  }
}

///|
fn struct_field_type(field : @expr.Value) -> @expr.Value {
  match field {
    @expr.Value::Expr(head="::", args=[_, ty]) => ty
    @expr.Value::Expr(head="const", args=[inner]) => struct_field_type(inner)
    @expr.Value::Expr(head="macrocall", args=macro_args) => {
      for arg in macro_args {
        match arg {
          @expr.Value::Expr(head="::", ..) => return struct_field_type(arg)
          _ => ()
        }
      }
      @expr.Value::Sym("Any")
    }
    _ => @expr.Value::Sym("Any")
  }
}

///|
/// abstract/primitive 类型定义，对应 JuliaLowering `desugaring.jl`
/// `expand_abstracttype` / `expand_primitivetype` 及其 typegroup 公共流程。

///|
fn compile_abstract_type(
  spec : @expr.Value,
  ctx : LoweringContext,
  ir : LinearIR,
  needs_value : Bool,
  in_tail_pos : Bool,
) -> SyntaxTree? {
  compile_simple_type_definition(
    spec,
    None,
    false,
    ctx,
    ir,
    needs_value,
    in_tail_pos,
  )
}

///|
fn compile_primitive_type(
  spec : @expr.Value,
  size : @expr.Value,
  ctx : LoweringContext,
  ir : LinearIR,
  needs_value : Bool,
  in_tail_pos : Bool,
) -> SyntaxTree? {
  compile_simple_type_definition(
    spec,
    Some(size),
    true,
    ctx,
    ir,
    needs_value,
    in_tail_pos,
  )
}

///|
fn compile_simple_type_definition(
  spec : @expr.Value,
  primitive_size : @expr.Value?,
  is_primitive : Bool,
  ctx : LoweringContext,
  ir : LinearIR,
  needs_value : Bool,
  in_tail_pos : Bool,
) -> SyntaxTree? {
  let (name, type_params, supertype) = parse_type_header(spec)
  emit_global_declaration(name, false, ctx, ir)
  // 类型名 slot 先于 TypeVar slot 创建，与 JuliaLowering 的槽顺序一致。
  let type_name = ctx.declare_slot(name, always_defined=true, fresh=true)
  let type_slot = ctx.slot_ref(name, type_name)
  ctx.mark_binding_read_for_slot(type_name)
  let tv_slots = create_definition_typevars(type_params, ctx, ir)
  let tv_args : Array[SyntaxTree] = []
  for tv in tv_slots {
    tv_args.push(tv)
  }
  let tv_svec = emit_tmp(ctx, ir, core_call("svec", tv_args))
  let type_node = if is_primitive {
    let size_value = primitive_size.unwrap_or(@expr.Value::Int64(8))
    let size_node = compile_value(size_value, ctx, ir, true, false).unwrap_or(
      SyntaxTree::leaf("nothing"),
    )
    let size_arg = if size_node.head == "ssavalue" ||
      is_valid_body_argument(ctx, size_node) {
      size_node
    } else {
      emit_tmp(ctx, ir, size_node)
    }
    emit_tmp(
      ctx,
      ir,
      core_call("_primitivetype", [
        SyntaxTree::leaf("value", value=ctx.module_name),
        symbol_node(name),
        tv_svec,
        size_arg,
      ]),
    )
  } else {
    emit_tmp(
      ctx,
      ir,
      core_call("_abstracttype", [
        SyntaxTree::leaf("value", value=ctx.module_name),
        symbol_node(name),
        tv_svec,
      ]),
    )
  }
  ir.statements.push(SyntaxTree::node("=", [type_slot, type_node]))
  ctx.mark_slot_defined(type_name)
  let type_arg = type_node
  let super_node = match supertype {
    Some(ty) => {
      let node = compile_type_expression(ty, ctx, ir)
      if node.head == "ssavalue" || is_valid_body_argument(ctx, node) {
        node
      } else {
        emit_tmp(ctx, ir, node)
      }
    }
    None => SyntaxTree::leaf("core", value="Any")
  }
  ignore(emit_tmp(ctx, ir, core_call("_setsuper!", [type_arg, super_node])))
  ir.statements.push(
    SyntaxTree::node("call", [
      SyntaxTree::leaf("core", value="_typebody!"),
      type_slot,
    ]),
  )
  emit_typedef_binding(name, type_arg, ctx, ir)
  finish_value_expression(
    SyntaxTree::leaf("nothing"),
    ctx,
    ir,
    needs_value,
    in_tail_pos,
  )
}

///|
fn parse_type_header(
  spec : @expr.Value,
) -> (String, Array[@expr.Value], @expr.Value?) {
  let mut base = spec
  let mut supertype : @expr.Value? = None
  match spec {
    @expr.Value::Expr(head="<:", args=[inner, ub]) => {
      base = inner
      supertype = Some(ub)
    }
    _ => ()
  }
  match base {
    @expr.Value::Sym(name) => (name, [], supertype)
    @expr.Value::Expr(head="curly", args=all_args) if all_args.length() >= 1 => {
      let name_node = all_args[0]
      let params : Array[@expr.Value] = []
      for i in 1..<all_args.length() {
        params.push(all_args[i])
      }
      let name = canonical_binding_name(name_node).unwrap_or("#type")
      (name, params, supertype)
    }
    _ => (canonical_binding_name(base).unwrap_or("#type"), [], supertype)
  }
}

///|
fn create_definition_typevars(
  params : Array[@expr.Value],
  ctx : LoweringContext,
  ir : LinearIR,
) -> Array[SyntaxTree] {
  let slots : Array[SyntaxTree] = []
  for param in params {
    let name = static_parameter_name(param).unwrap_or("#T")
    let tv_args : Array[SyntaxTree] = [symbol_node(name)]
    match param {
      @expr.Value::Expr(head="<:", args=[_, ub]) => {
        let bound = compile_type_expression(ub, ctx, ir)
        tv_args.push(
          if bound.head == "ssavalue" || is_valid_body_argument(ctx, bound) {
            bound
          } else {
            emit_tmp(ctx, ir, bound)
          },
        )
      }
      @expr.Value::Expr(head=">:", args=[_, lb]) => {
        let bound = compile_type_expression(lb, ctx, ir)
        tv_args.push(
          if bound.head == "ssavalue" || is_valid_body_argument(ctx, bound) {
            bound
          } else {
            emit_tmp(ctx, ir, bound)
          },
        )
        tv_args.push(SyntaxTree::leaf("core", value="Any"))
      }
      @expr.Value::Expr(head="comparison", args=comps) if comps.length() >= 5 => {
        let op = comparison_operator(comps[1])
        if op == "<:" {
          let lb = compile_type_expression(comps[0], ctx, ir)
          let ub = compile_type_expression(comps[4], ctx, ir)
          tv_args.push(
            if lb.head == "ssavalue" || is_valid_body_argument(ctx, lb) {
              lb
            } else {
              emit_tmp(ctx, ir, lb)
            },
          )
          tv_args.push(
            if ub.head == "ssavalue" || is_valid_body_argument(ctx, ub) {
              ub
            } else {
              emit_tmp(ctx, ir, ub)
            },
          )
        }
      }
      _ => ()
    }
    let tv_call = core_call("TypeVar", tv_args)
    let tv = emit_tmp(ctx, ir, tv_call)
    let id = ctx.declare_slot(name, always_defined=true, fresh=true)
    let slot = ctx.slot_ref(name, id)
    // 黄金 IR 将 TypeVar 的 SSA 定义与 slot 赋值合并为一条普通语句。
    ignore(ir.statements.pop())
    ignore(tv)
    ir.statements.push(SyntaxTree::node("=", [slot, tv_call]))
    ctx.mark_slot_defined(id)
    ctx.bindings.add_assign(ctx.binding_id_for_slot(id))
    ctx.mark_binding_read_for_slot(id)
    ctx.set_typevar_value(name, slot)
    slots.push(slot)
  }
  slots
}

///|
/// 已存在的等价类型定义复用原绑定；否则 declare_const 并进入新世界。
fn emit_typedef_binding(
  name : String,
  type_slot : SyntaxTree,
  ctx : LoweringContext,
  ir : LinearIR,
) -> Unit {
  let isdefined = emit_tmp(
    ctx,
    ir,
    core_call("isdefinedglobal", [
      SyntaxTree::leaf("value", value=ctx.module_name),
      symbol_node(name),
      SyntaxTree::leaf("value", value="false"),
    ]),
  )
  let const_label = ctx.fresh_label()
  let done_label = ctx.fresh_label()
  ir.statements.push(
    SyntaxTree::labeled_node("gotoifnot", const_label.to_string(), [isdefined]),
  )
  let existing = emit_tmp(ctx, ir, global_node(ctx, name))
  let equiv = emit_tmp(
    ctx,
    ir,
    core_call("_equiv_typedef", [existing, type_slot]),
  )
  ir.statements.push(
    SyntaxTree::labeled_node("gotoifnot", const_label.to_string(), [equiv]),
  )
  ir.statements.push(
    SyntaxTree::labeled_node("goto", done_label.to_string(), []),
  )
  ir.statements.push(
    SyntaxTree::labeled_node("label", const_label.to_string(), []),
  )
  ignore(
    emit_tmp(
      ctx,
      ir,
      core_call("declare_const", [
        SyntaxTree::leaf("value", value=ctx.module_name),
        symbol_node(name),
        type_slot,
      ]),
    ),
  )
  ir.statements.push(SyntaxTree::leaf("latestworld"))
  ir.statements.push(
    SyntaxTree::labeled_node("label", done_label.to_string(), []),
  )
}
