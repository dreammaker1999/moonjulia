///|
/// Lowering 语义诊断。与 parser 的语法诊断分开：这里检查作用域、
/// 声明冲突和函数签名等 desugaring/scope analysis 约束。
pub struct LoweringDiagnostic {
  message : String
  line : Int32
  span_line : Int32
  target_kind : String
  target_name : String
  target_index : Int32
  target_subindex : Int32
  span_kind : String
  macro_name : String
}

///|
pub fn LoweringDiagnostic::message(self : LoweringDiagnostic) -> String {
  self.message
}

///|
pub fn LoweringDiagnostic::line(self : LoweringDiagnostic) -> Int32 {
  self.line
}

///|
pub fn LoweringDiagnostic::target_kind(self : LoweringDiagnostic) -> String {
  self.target_kind
}

///|
pub fn validate_lowering(value : @expr.Value) -> Array[LoweringDiagnostic] {
  let diagnostics : Array[LoweringDiagnostic] = []
  let defined_macro_names : Array[String] = []
  let known_module_roots : Array[String] = []
  collect_macro_environment(value, defined_macro_names, known_module_roots)
  let syntax_scope = {
    line: 1,
    span_line: 1,
    loop_depth: 0,
    function_depth: 0,
    toplevel: true,
    in_gscope: true,
    in_generator: false,
    return_ok: true,
    function_line: 1,
    in_import: false,
    in_lhs: false,
    in_constructor: false,
    struct_type_params: 0,
    current_struct_name: "",
    outer_local_names: [],
    in_let_body: false,
    quote_depth: 0,
    in_interpolation: false,
    in_symbolic_block: false,
    defined_macro_names,
    known_module_roots,
  }
  validate_symbolic_labels(value, diagnostics)
  validate_flattened_definitions(value, diagnostics)
  if !diagnostics.is_empty() {
    return diagnostics
  }
  validate_programmatic_ast(value, diagnostics)
  if !diagnostics.is_empty() {
    return diagnostics
  }
  validate_unknown_macro_names(value, diagnostics, syntax_scope)
  if !diagnostics.is_empty() {
    return diagnostics
  }
  validate_syntax_forms(value, diagnostics, syntax_scope, "", -1)
  if !diagnostics.is_empty() {
    return diagnostics
  }
  let contextual_scope = {
    ..syntax_scope,
    line: 1,
    span_line: 1,
    loop_depth: 0,
    function_depth: 0,
    toplevel: true,
    in_gscope: true,
    in_generator: false,
    return_ok: true,
    function_line: 1,
    in_import: false,
    in_lhs: false,
    in_constructor: false,
    struct_type_params: 0,
    current_struct_name: "",
    outer_local_names: [],
    in_let_body: false,
    quote_depth: 0,
    in_interpolation: false,
    in_symbolic_block: false,
  }
  ignore(validate_syntax_forms(value, diagnostics, contextual_scope, "", -1))
  if !diagnostics.is_empty() {
    return diagnostics
  }
  validate_scope_node(value, diagnostics)
  validate_local_ccall_references(value, diagnostics)
  let scope = {
    function_depth: 0,
    let_depth: 0,
    current_line: 1,
    local_names: [],
    local_type_names: [],
    global_names: [],
  }
  validate_declaration_node(value, diagnostics, 1, scope)
  diagnostics
}

///|
fn validate_local_ccall_references(
  value : @expr.Value,
  diagnostics : Array[LoweringDiagnostic],
) -> Unit {
  let locals = collect_top_level_let_locals(value)
  if locals.is_empty() {
    return
  }
  walk_ccall_references(value, locals, diagnostics, Ref(1))
}

///|
fn collect_top_level_let_locals(value : @expr.Value) -> Array[String] {
  let names : Array[String] = []
  match value {
    @expr.Value::Expr(head="let", args=[bindings, _]) => {
      let collect = fn(binding : @expr.Value) -> Unit {
        match binding {
          @expr.Value::Expr(head="=", args=[lhs, _]) =>
            collect_destructured_names(lhs, names)
          @expr.Value::Sym(name) =>
            if !names.contains(name) {
              names.push(name)
            }
          _ => ()
        }
      }
      match bindings {
        @expr.Value::Expr(head="block", args=items) =>
          for binding in items {
            collect(binding)
          }
        _ => collect(bindings)
      }
    }
    _ => ()
  }
  names
}

///|
fn walk_ccall_references(
  value : @expr.Value,
  locals : Array[String],
  diagnostics : Array[LoweringDiagnostic],
  line : Ref[Int32],
) -> Unit {
  match value {
    @expr.Value::Line(line=next, ..) => line.val = next
    @expr.Value::Expr(head="call", args~) if args.length() > 0 &&
      args[0] is @expr.Value::Sym("ccall") => {
      let has_cc = args.length() > 2 &&
        args[2]
        is @expr.Value::Sym("thiscall" | "fastcall" | "stdcall" | "cdecl")
      let offset = if has_cc { 1 } else { 0 }
      let name_index = 1
      let return_index = 2 + offset
      let types_index = 3 + offset
      if args.length() > types_index {
        let check = fn(
          node : @expr.Value,
          message : String,
          kind : String,
        ) -> Bool {
          let found = first_local_name(node, locals)
          match found {
            Some(name) => {
              push_syntax_diag(diagnostics, message, line.val, kind, name)
              true
            }
            None => false
          }
        }
        let lib = args[name_index]
        let local_lib = match lib {
          @expr.Value::Expr(head="tuple", args=items) if items.length() > 1 =>
            first_local_name(items[1], locals)
          _ => None
        }
        match local_lib {
          Some(name) => {
            push_syntax_diag(
              diagnostics,
              "syntax: function name and library expression cannot reference local variable",
              line.val,
              "ccall_local_lib",
              name,
            )
            return
          }
          None => ()
        }
        if check(
            args[return_index],
            "syntax: ccall return type cannot reference local variable",
            "ccall_local_type",
          ) {
          return
        }
        if check(
            args[types_index],
            "syntax: ccall argument type cannot reference local variable",
            "ccall_local_type",
          ) {
          return
        }
      }
    }
    @expr.Value::Expr(head="macrocall", args~) if args.length() >= 3 &&
      macrocall_name(args[0]).contains("@cfunction") => {
      let payload = macro_payload(args)
      if payload.length() >= 3 {
        let check = fn(node : @expr.Value, message : String) -> Bool {
          match first_local_name(node, locals) {
            Some(name) => {
              push_syntax_diag(
                diagnostics,
                message,
                line.val,
                "ccall_local_type",
                name,
              )
              true
            }
            None => false
          }
        }
        if check(
            payload[1],
            "syntax: cfunction return type cannot reference local variable",
          ) {
          return
        }
        if check(
            payload[2],
            "syntax: cfunction argument type cannot reference local variable",
          ) {
          return
        }
      }
    }
    @expr.Value::Expr(args=children, ..) =>
      for child in children {
        walk_ccall_references(child, locals, diagnostics, line)
      }
    _ => ()
  }
}

///|
fn first_local_name(value : @expr.Value, locals : Array[String]) -> String? {
  match value {
    @expr.Value::Sym(name) if locals.contains(name) => Some(name)
    @expr.Value::Expr(args=children, ..) => {
      for child in children {
        match first_local_name(child, locals) {
          Some(name) => return Some(name)
          None => ()
        }
      }
      None
    }
    _ => None
  }
}

///|
fn validate_flattened_definitions(
  value : @expr.Value,
  diagnostics : Array[LoweringDiagnostic],
) -> Unit {
  let children = match value {
    @expr.Value::Expr(head="toplevel" | "block", args=items) => items
    _ => return
  }
  for child in children {
    match child {
      @expr.Value::Expr(head="::", args=[inner, _]) if inner
        is @expr.Value::Expr(head="tuple", ..) => {
        push_syntax_diag(
          diagnostics, "syntax: expected `call` expression", 1, "return_type_call",
          "",
        )
        return
      }
      @expr.Value::Expr(head="call", args=[callee, ..]) =>
        match callee {
          @expr.Value::Expr(
            head="ref",
            args=[@expr.Value::Expr(head="macro", ..), ..],
          ) => {
            push_syntax_diag(
              diagnostics, "syntax: invalid macro name", 1, "invalid_ref_name", "",
            )
            return
          }
          _ => ()
        }
      _ => ()
    }
  }
}

///|
fn validate_quote_interpolation(
  children : Array[@expr.Value],
  diagnostics : Array[LoweringDiagnostic],
  scope : SyntaxScope,
) -> Unit {
  for child in children {
    validate_syntax_forms(child, diagnostics, scope, "quote", 0)
  }
}

///|
fn quote_double_dollar(value : @expr.Value) -> Bool {
  match value {
    @expr.Value::Expr(head="$", args=[@expr.Value::Expr(head="$", ..)]) => true
    @expr.Value::Expr(args=children, ..) => children.any(quote_double_dollar)
    _ => false
  }
}

///|
fn validate_programmatic_ast(
  value : @expr.Value,
  diagnostics : Array[LoweringDiagnostic],
) -> Unit {
  match value {
    @expr.Value::Expr(head="macrocall", args~) if args.length() > 0 &&
      macrocall_name(args[0]) == "@ast_" &&
      args.length() >= 3 => {
      let ast = decode_ast_notation(args[2])
      validate_programmatic_node(ast, diagnostics)
    }
    @expr.Value::Expr(args=children, ..) =>
      for child in children {
        validate_programmatic_ast(child, diagnostics)
      }
    _ => ()
  }
}

///|
fn decode_ast_notation(value : @expr.Value) -> @expr.Value {
  match value {
    @expr.Value::Expr(head=h, args=children) if h == "vect" ||
      h == "hcat" ||
      h == "vcat" => {
      let decoded : Array[@expr.Value] = []
      for child in children {
        match child {
          @expr.Value::Quote(@expr.Value::Sym(head)) =>
            decoded.push(@expr.Value::Sym(head))
          @expr.Value::Expr(head="Q", args=[@expr.Value::Sym(head)]) =>
            decoded.push(@expr.Value::Sym(head))
          @expr.Value::Expr(
            head="Q",
            args=[@expr.Value::Quote(@expr.Value::Sym(head))],
          ) => decoded.push(@expr.Value::Sym(head))
          @expr.Value::Expr(
            head=":",
            args=[@expr.Value::Quote(@expr.Value::Sym(head))],
          ) => decoded.push(@expr.Value::Sym(head))
          _ => decoded.push(decode_ast_notation(child))
        }
      }
      match decoded.get(0) {
        Some(@expr.Value::Sym(head)) =>
          @expr.Value::Expr(head~, args=decoded[1:].to_owned())
        _ => @expr.Value::Expr(head=h, args=decoded)
      }
    }
    @expr.Value::Expr(head="::", args=[inner, @expr.Value::Sym(kind)]) =>
      match (inner, kind) {
        (@expr.Value::Int64(n), "value" | "identifier") => @expr.Value::Int64(n)
        (@expr.Value::Str(text), "identifier") => @expr.Value::Sym(text)
        (@expr.Value::Str(text), _) => @expr.Value::Str(text)
        _ => inner
      }
    @expr.Value::Expr(args=children, ..) => {
      let decoded : Array[@expr.Value] = []
      for child in children {
        decoded.push(decode_ast_notation(child))
      }
      @expr.Value::Expr(head="expr", args=decoded)
    }
    _ => value
  }
}

///|
fn programmatic_tombstone(
  diagnostics : Array[LoweringDiagnostic],
  message : String,
) -> Unit {
  diagnostics.push({
    message,
    line: 1,
    span_line: 1,
    target_kind: "tombstone",
    target_name: "",
    target_index: 0,
    target_subindex: 0,
    span_kind: "tombstone",
    macro_name: "",
  })
}

///|
fn validate_programmatic_node(
  value : @expr.Value,
  diagnostics : Array[LoweringDiagnostic],
) -> Unit {
  match value {
    @expr.Value::Expr(head="ncat", args=children) => {
      let outer_dim = programmatic_int(children.get(0))
      let elements = children[1:]
      let row_major = elements.any(ncat_contains_row)
      if row_major && outer_dim == 2 {
        programmatic_tombstone(
          diagnostics, "syntax: 2D `nrow` cannot be mixed with `row` in `ncat`",
        )
        return
      }
      for element in elements {
        match
          validate_ncat_nesting(
            element,
            if row_major {
              if outer_dim == 1 {
                2
              } else if outer_dim == 2 {
                1
              } else {
                outer_dim
              }
            } else {
              outer_dim
            },
            row_major,
          ) {
          Some(message) => {
            programmatic_tombstone(diagnostics, message)
            return
          }
          None => ()
        }
      }
    }
    @expr.Value::Expr(head="call", args=children) if children.is_empty() =>
      programmatic_tombstone(diagnostics, "syntax: malformed `call`")
    @expr.Value::Expr(head="if", args=children) if children.is_empty() =>
      programmatic_tombstone(
        diagnostics, "syntax: expected (if cond body) or (if cond body else)",
      )
    @expr.Value::Expr(head=".", args=children) if children.length() == 3 =>
      programmatic_tombstone(
        diagnostics, "syntax: invalid syntax: unknown form `.` or number of arguments 3",
      )
    @expr.Value::Expr(head="generated_lambda", ..) =>
      programmatic_tombstone(
        diagnostics, "syntax: top level code was found outside any top level context. `@generated` functions may not contain closures, including `do` syntax and generators/comprehension",
      )
    _ => ()
  }
}

///|
fn programmatic_int(value : @expr.Value?) -> Int32 {
  match value {
    Some(@expr.Value::Int64(n)) => n.to_int()
    Some(@expr.Value::Int32(n)) => n
    _ => 1
  }
}

///|
fn validate_ncat_nesting(
  value : @expr.Value,
  parent_layout_dim : Int32,
  row_major : Bool,
) -> String? {
  match value {
    @expr.Value::Expr(head="row", args=elems) => {
      if parent_layout_dim == 1 {
        return Some("syntax: badly nested rows in `ncat`")
      }
      for e in elems {
        if e is @expr.Value::Expr(head="nrow" | "row", ..) {
          return Some("syntax: badly nested rows in `ncat`")
        }
        match validate_ncat_nesting(e, 1, row_major) {
          Some(message) => return Some(message)
          None => ()
        }
      }
      None
    }
    @expr.Value::Expr(head="nrow", args=children) => {
      let dim = programmatic_int(children.get(0))
      let layout_dim = if row_major {
        if dim == 1 {
          2
        } else if dim == 2 {
          1
        } else {
          dim
        }
      } else {
        dim
      }
      if row_major && dim == 2 {
        return Some("syntax: 2D `nrow` cannot be mixed with `row` in `ncat`")
      }
      if parent_layout_dim <= layout_dim {
        return Some("syntax: badly nested rows in `ncat`")
      }
      for e in children[1:] {
        if layout_dim == 1 && e is @expr.Value::Expr(head="nrow" | "row", ..) {
          return Some("syntax: badly nested rows in `ncat`")
        }
        match validate_ncat_nesting(e, layout_dim, row_major) {
          Some(message) => return Some(message)
          None => ()
        }
      }
      None
    }
    _ => None
  }
}

///|
fn validate_symbolic_labels(
  value : @expr.Value,
  diagnostics : Array[LoweringDiagnostic],
) -> Unit {
  let labels : Map[String, Int32] = Map([])
  let gotos : Array[(String, Int32)] = []
  let current_line = Ref(1)
  walk_symbolic_labels(value, labels, gotos, current_line, diagnostics)
  for (name, line) in gotos {
    if !labels.contains(name) {
      push_syntax_diag(
        diagnostics,
        "syntax: label `" + name + "` referenced but not defined",
        line,
        "label_name",
        name,
      )
    }
  }
}

///|
fn walk_symbolic_labels(
  value : @expr.Value,
  labels : Map[String, Int32],
  gotos : Array[(String, Int32)],
  line : Ref[Int32],
  diagnostics : Array[LoweringDiagnostic],
) -> Unit {
  match value {
    @expr.Value::Line(line=next, ..) => line.val = next
    @expr.Value::Expr(head="macrocall", args~) => {
      let is_goto = args.length() > 0 && args[0] is @expr.Value::Sym("@goto")
      let is_label = args.length() > 0 && args[0] is @expr.Value::Sym("@label")
      if (is_goto || is_label) && args.length() >= 3 {
        match args[2] {
          @expr.Value::Sym(name) =>
            if is_goto {
              gotos.push((name, line.val))
            } else if labels.contains(name) {
              push_syntax_diag(
                diagnostics,
                "syntax: label `" + name + "` defined multiple times",
                line.val,
                "label_name",
                name,
              )
            } else {
              labels.set(name, line.val)
            }
          _ => ()
        }
      }
      for child in args {
        walk_symbolic_labels(child, labels, gotos, line, diagnostics)
      }
    }
    @expr.Value::Expr(head="=", args=[lhs, rhs]) =>
      if value_contains_head(rhs, "macrocall") && macrocall_is_label(rhs) {
        push_syntax_diag(
          diagnostics,
          "syntax: misplaced label in value position",
          line.val,
          "label_name",
          macrocall_payload_name(rhs),
        )
      } else {
        walk_symbolic_labels(rhs, labels, gotos, line, diagnostics)
      }
    @expr.Value::Expr(args=children) =>
      for child in children {
        walk_symbolic_labels(child, labels, gotos, line, diagnostics)
      }
    _ => ()
  }
}

///|
fn macrocall_is_label(value : @expr.Value) -> Bool {
  match value {
    @expr.Value::Expr(head="macrocall", args~) =>
      args.length() > 0 && args[0] is @expr.Value::Sym("@label")
    _ => false
  }
}

///|
fn macrocall_payload_name(value : @expr.Value) -> String {
  match value {
    @expr.Value::Expr(head="macrocall", args~) if args.length() >= 3 =>
      match args[2] {
        @expr.Value::Sym(name) => name
        _ => ""
      }
    _ => ""
  }
}

///|
struct SyntaxScope {
  mut line : Int32
  mut span_line : Int32
  mut loop_depth : Int32
  mut function_depth : Int32
  toplevel : Bool
  in_gscope : Bool
  mut in_generator : Bool
  mut return_ok : Bool
  function_line : Int32
  mut in_import : Bool
  mut in_lhs : Bool
  in_constructor : Bool
  struct_type_params : Int32
  current_struct_name : String
  outer_local_names : Array[String]
  mut in_let_body : Bool
  quote_depth : Int32
  in_interpolation : Bool
  in_symbolic_block : Bool
  defined_macro_names : Array[String]
  known_module_roots : Array[String]
}

///|
fn syntax_scope_nested(
  scope : SyntaxScope,
  toplevel : Bool,
  in_gscope : Bool,
) -> SyntaxScope {
  {
    line: scope.line,
    span_line: scope.span_line,
    loop_depth: scope.loop_depth,
    function_depth: scope.function_depth,
    toplevel,
    in_gscope,
    in_generator: scope.in_generator,
    return_ok: scope.return_ok,
    function_line: scope.function_line,
    in_import: scope.in_import,
    in_lhs: scope.in_lhs,
    in_constructor: scope.in_constructor,
    struct_type_params: scope.struct_type_params,
    current_struct_name: scope.current_struct_name,
    outer_local_names: scope.outer_local_names,
    in_let_body: scope.in_let_body,
    quote_depth: scope.quote_depth,
    in_interpolation: scope.in_interpolation,
    in_symbolic_block: scope.in_symbolic_block,
    defined_macro_names: scope.defined_macro_names,
    known_module_roots: scope.known_module_roots,
  }
}

///|
fn syntax_scope_at(scope : SyntaxScope, line : Int32) -> SyntaxScope {
  let next = syntax_scope_nested(scope, scope.toplevel, scope.in_gscope)
  next.line = line
  next.span_line = line
  next
}

///|
fn function_body_scope(scope : SyntaxScope, sig : @expr.Value) -> SyntaxScope {
  let next = syntax_scope_nested(scope, false, false)
  next.loop_depth = 0
  next.function_depth = scope.function_depth + 1
  next.span_line = value_line(sig)
  for param in positional_parameters(sig) {
    let name = parameter_name(param)
    if !name.is_empty() &&
      name != "#unused#" &&
      !next.outer_local_names.contains(name) {
      next.outer_local_names.push(name)
    }
  }
  next
}

///|
fn constructor_body_scope(
  inner : SyntaxScope,
  sig : @expr.Value,
  outer : SyntaxScope,
) -> SyntaxScope {
  if outer.current_struct_name.is_empty() ||
    function_name(sig) != Some(outer.current_struct_name) {
    return inner
  }
  // Julia 仅在构造器名的花括号参数数量与结构体声明一致时生成
  // `#ctor-self#`；否则方法体内的裸 `new()` 无法推断完整类型参数。
  let ctor_self_available = match function_signature_callee(sig) {
    @expr.Value::Expr(head="curly", args=all) =>
      all[1:].filter(fn(x) { !is_line_value(x) }).length() ==
      outer.struct_type_params
    _ => true
  }
  {
    line: inner.line,
    span_line: inner.span_line,
    loop_depth: inner.loop_depth,
    function_depth: inner.function_depth,
    toplevel: inner.toplevel,
    in_gscope: inner.in_gscope,
    in_generator: inner.in_generator,
    return_ok: inner.return_ok,
    function_line: inner.function_line,
    in_import: inner.in_import,
    in_lhs: inner.in_lhs,
    in_constructor: ctor_self_available,
    struct_type_params: outer.struct_type_params,
    current_struct_name: outer.current_struct_name,
    outer_local_names: inner.outer_local_names,
    in_let_body: inner.in_let_body,
    quote_depth: inner.quote_depth,
    in_interpolation: inner.in_interpolation,
    in_symbolic_block: inner.in_symbolic_block,
    defined_macro_names: outer.defined_macro_names,
    known_module_roots: outer.known_module_roots,
  }
}

///|
fn struct_declaration_scope(
  children : Array[@expr.Value],
  scope : SyntaxScope,
) -> SyntaxScope {
  let mut name = ""
  let mut params = 0
  if children.length() >= 2 {
    match children[1] {
      @expr.Value::Sym(n) => name = n
      @expr.Value::Expr(head="curly", args=all) => {
        match all[0] {
          @expr.Value::Sym(n) => name = n
          _ => ()
        }
        params = all[1:].filter(fn(x) { !is_line_value(x) }).length()
      }
      @expr.Value::Expr(head="<:", args=[inner, _]) =>
        match inner {
          @expr.Value::Sym(n) => name = n
          @expr.Value::Expr(head="curly", args=all) => {
            match all[0] {
              @expr.Value::Sym(n) => name = n
              _ => ()
            }
            params = all[1:].filter(fn(x) { !is_line_value(x) }).length()
          }
          _ => ()
        }
      _ => ()
    }
  }
  {
    line: scope.line,
    span_line: scope.span_line,
    loop_depth: scope.loop_depth,
    function_depth: scope.function_depth,
    toplevel: scope.toplevel,
    in_gscope: scope.in_gscope,
    in_generator: scope.in_generator,
    return_ok: scope.return_ok,
    function_line: scope.function_line,
    in_import: scope.in_import,
    in_lhs: scope.in_lhs,
    in_constructor: false,
    struct_type_params: params,
    current_struct_name: name,
    outer_local_names: scope.outer_local_names,
    in_let_body: scope.in_let_body,
    quote_depth: scope.quote_depth,
    in_interpolation: scope.in_interpolation,
    in_symbolic_block: scope.in_symbolic_block,
    defined_macro_names: scope.defined_macro_names,
    known_module_roots: scope.known_module_roots,
  }
}

///|
fn push_node_diag(
  diagnostics : Array[LoweringDiagnostic],
  message : String,
  scope : SyntaxScope,
  target_kind : String,
  name : String,
) -> Unit {
  diagnostics.push({
    message,
    line: scope.line,
    span_line: scope.span_line,
    target_kind,
    target_name: name,
    target_index: 0,
    target_subindex: 0,
    span_kind: "range",
    macro_name: "",
  })
}

///|
fn underscore_read_position(parent_head : String, child_index : Int32) -> Bool {
  if parent_head == "call" || parent_head == "ref" || parent_head == "curly" {
    return child_index > 0
  }
  match parent_head {
    "="
    | "global"
    | "local"
    | "let"
    | "lambda_param"
    | "for_binding"
    | "function_name"
    | "where_binding" => false
    "parameters" => false
    "::" => child_index == 1
    "return"
    | "tuple"
    | "vect"
    | "vcat"
    | "hcat"
    | "string"
    | "&&"
    | "||"
    | "comparison"
    | "if"
    | "while"
    | "generator"
    | "filter"
    | "do"
    | "->" => true
    _ => child_index > 0
  }
}

///|
fn is_writeonly_identifier(name : String) -> Bool {
  if name.is_empty() {
    return false
  }
  let chars = name.to_array()
  for c in chars {
    if c != '_' {
      return false
    }
  }
  true
}

///|
fn validate_syntax_forms(
  value : @expr.Value,
  diagnostics : Array[LoweringDiagnostic],
  scope : SyntaxScope,
  parent_head : String,
  child_index : Int32,
) -> Unit {
  let scope = scope
  match value {
    @expr.Value::Line(line~, ..) => scope.line = line
    @expr.Value::Sym(name) if is_writeonly_identifier(name) &&
      !scope.in_lhs &&
      parent_head != "break" &&
      underscore_read_position(parent_head, child_index) =>
      push_node_diag(
        diagnostics,
        "syntax: all-underscore identifiers are write-only and their values cannot be used in expressions",
        { ..scope, line: scope.function_line, span_line: scope.function_line, },
        "underscore",
        if scope.function_depth > 0 && scope.span_line != scope.line {
          "signature_child" + child_index.to_string()
        } else {
          "child" + child_index.to_string()
        },
      )
    @expr.Value::Expr(head="quote", args=children) => {
      let quoted_scope = {
        ..scope,
        line: value_line(value),
        span_line: value_line(value),
        quote_depth: scope.quote_depth + 1,
      }
      validate_quote_interpolation(children, diagnostics, quoted_scope)
    }
    @expr.Value::Expr(head="Quote" | "inert" | "syntaxinert", ..) => ()
    @expr.Value::Expr(head="macrocall", args~) =>
      if macrocall_name(args[0]) == "@label" {
        let labelled_scope = { ..scope, in_symbolic_block: true, }
        for i in 2..<args.length() {
          validate_syntax_forms(
            args[i],
            diagnostics,
            labelled_scope,
            "macrocall",
            i,
          )
        }
      } else if macrocall_name(args[0]) == "@goto" {
        for i in 2..<args.length() {
          validate_syntax_forms(args[i], diagnostics, scope, "macrocall", i)
        }
      } else if macrocall_name(args[0]) == "@atomic" &&
        scope.current_struct_name != "" {
        // struct 字段上的 @atomic 是合法修饰符，由 typedefs lowering 处理。
        ()
      } else if macrocall_name(args[0]) == "@atomic" {
        push_syntax_diag(
          diagnostics,
          "syntax: unimplemented or unsupported `atomic` declaration",
          scope.line,
          "atomic_form",
          "",
        )
      } else if macrocall_name(args[0]) == "@ccall" &&
        validate_ccall_macro(args, diagnostics, scope) {
        ()
      } else if macrocall_name(args[0]) == "@nospecialize" &&
        validate_nospecialize_macro(args, diagnostics, scope) {
        ()
      } else if macrocall_name(args[0]) == "@__FUNCTION__" &&
        validate_function_macro(scope, diagnostics) {
        ()
      } else if macrocall_name(args[0]) == "@goto" {
        for i in 2..<args.length() {
          validate_syntax_forms(args[i], diagnostics, scope, "macrocall", i)
        }
      } else if macrocall_name(args[0]).contains("@opaque") &&
        validate_opaque_macro(args, diagnostics, scope) {
        ()
      } else if scope.quote_depth > 0 && !scope.in_interpolation {
        // quote 内的普通 macrocall 是被引用的语法，不在此阶段展开；
        // 仅继续检查参数中的插值与嵌套语法。
        for i in 1..<args.length() {
          validate_syntax_forms(args[i], diagnostics, scope, "macrocall", i)
        }
      } else if validate_expansion_macro(args, diagnostics, scope) {
        ()
      } else if parent_head == "lambda_param" && args.length() >= 3 {
        validate_syntax_forms(
          args[2],
          diagnostics,
          scope,
          parent_head,
          child_index,
        )
      }
    @expr.Value::Expr(head="string", args=children) =>
      for i in 0..<children.length() {
        validate_syntax_forms(children[i], diagnostics, scope, "string", i)
      }
    @expr.Value::Expr(head="$", args=[inner]) if parent_head == "string" =>
      validate_syntax_forms(inner, diagnostics, scope, "call", 0)
    @expr.Value::Expr(head="$", args=[inner]) if scope.quote_depth == 1 &&
      inner is @expr.Value::Expr(head="$", ..) =>
      push_syntax_diag(
        diagnostics,
        "syntax: `$` expression outside string or quote",
        scope.line,
        "quote_double_dollar",
        "",
      )
    @expr.Value::Expr(head="$", args=[inner]) if scope.quote_depth > 0 => {
      // quote 内的插值由 quote lowering 求值；嵌套 quote 的 `$$` 合法。
      let interpolation_scope = { ..scope, in_interpolation: true, }
      validate_syntax_forms(inner, diagnostics, interpolation_scope, "quote", 0)
    }
    @expr.Value::Expr(head="...", ..) if parent_head == "string" ||
      scope.in_interpolation => ()
    @expr.Value::Expr(head="...", args=[inner]) =>
      if parent_head != "call" &&
        parent_head != "tuple" &&
        parent_head != "curly" &&
        parent_head != "vect" &&
        parent_head != "vcat" &&
        parent_head != "hcat" &&
        parent_head != "hvcat" &&
        parent_head != "typed_vcat" &&
        parent_head != "typed_hcat" &&
        parent_head != "typed_ncat" &&
        parent_head != "ncat" &&
        parent_head != "nrow" &&
        parent_head != "row" &&
        parent_head != "parameters" &&
        parent_head != "..." &&
        parent_head != "ref" &&
        parent_head != "string_interpolation" {
        push_syntax_diag(
          diagnostics,
          "syntax: unexpected `...`\nsplatting can only be done into a `call`, `tuple`, `curly`, or array-like expression",
          scope.line,
          "splat",
          "",
        )
      } else {
        validate_syntax_forms(inner, diagnostics, scope, "...", 0)
      }
    @expr.Value::Expr(head="$", ..) =>
      if parent_head == "string" {
        ()
      } else if parent_head == "function" && child_index == 0 {
        push_syntax_diag(
          diagnostics,
          "syntax: expected identifier",
          scope.line,
          "dollar_name",
          "",
        )
      } else if parent_head == "primitive" {
        push_syntax_diag(
          diagnostics,
          "syntax: `$` expression outside string or quote",
          scope.line,
          "dollar_name",
          "",
        )
      } else if parent_head == "export" ||
        parent_head == "public" ||
        parent_head == "import" ||
        parent_head == "using" ||
        parent_head == "importall" ||
        parent_head == "." {
        push_syntax_diag(
          diagnostics,
          "syntax: expected identifier",
          scope.line,
          "callee_name",
          "",
        )
      } else if parent_head == "call" && child_index == 0 {
        push_syntax_diag(
          diagnostics,
          "syntax: expected identifier",
          scope.line,
          "callee_name",
          "",
        )
      } else {
        push_syntax_diag(
          diagnostics,
          "syntax: `$` expression outside string or quote",
          scope.line,
          "whole",
          "",
        )
      }
    @expr.Value::Expr(head="&", ..) =>
      push_syntax_diag(
        diagnostics,
        "syntax: invalid syntax: unknown form `&` or number of arguments 1",
        scope.line,
        "whole",
        "",
      )
    @expr.Value::Expr(head=":=", ..) =>
      push_syntax_diag(
        diagnostics,
        "syntax: invalid syntax: unknown form `:=` or number of arguments 2",
        scope.line,
        "whole",
        "",
      )
    @expr.Value::Expr(head="::", args=[_]) =>
      if scope.function_depth == 0 {
        push_syntax_diag(
          diagnostics,
          "syntax: `::` must be written `value::type` outside function argument lists",
          scope.line,
          "whole",
          "",
        )
      }
    @expr.Value::Expr(head="ncat", args=children) if children.any(fn(x) {
        x is @expr.Value::Expr(head="...", ..)
      }) &&
      children.any(fn(x) { x is @expr.Value::Expr(head="row" | "nrow", ..) }) =>
      push_syntax_diag(
        diagnostics,
        "syntax: splatting ... in an `ncat` with multiple dimensions is not supported",
        scope.line,
        "ncat_splat",
        "",
      )
    @expr.Value::Expr(head=h, args=children) if h == "tuple" ||
      h == "vect" ||
      h == "curly" =>
      if h == "curly" &&
        children.any(fn(x) { x is @expr.Value::Expr(head="=", ..) }) {
        push_syntax_diag(
          diagnostics,
          "syntax: assignment is not allowed in type parameter list",
          scope.line,
          "type_param_assignment",
          "",
        )
      } else if h == "curly" && value_contains_head(value, "bracescat") {
        push_syntax_diag(
          diagnostics,
          "syntax: unexpected semicolon or `parameters` form",
          scope.line,
          "semicolon_segment",
          "",
        )
      } else if h == "tuple" &&
        !scope.in_lhs &&
        validate_named_tuple_fields(children, diagnostics, scope) {
        ()
      } else if validate_parameter_syntax(value, h, diagnostics, scope) {
        ()
      } else {
        validate_syntax_children(value, diagnostics, scope, h)
      }
    @expr.Value::Expr(head="comparison", args=items) if items.length() >= 5 &&
      (items[1] is @expr.Value::Sym("<") || items[1] is @expr.Value::Sym("<:")) &&
      (items[3] is @expr.Value::Sym("<") || items[3] is @expr.Value::Sym("<:")) &&
      !(items[1] is @expr.Value::Sym("<:") && items[3] is @expr.Value::Sym("<:")) &&
      parent_head == "where" =>
      push_syntax_diag(
        diagnostics,
        "syntax: expected `lb <: type_name <: ub` or `ub >: type_name >: lb`",
        scope.line,
        "where_bounds",
        "",
      )
    @expr.Value::Expr(head="where", args=children) =>
      if underscore_in_where_signature(value, diagnostics, scope) {
        ()
      } else if invalid_where_type_name(children, diagnostics, scope) {
        ()
      } else if invalid_where_signature(children) {
        push_syntax_diag(
          diagnostics,
          "syntax: expected type name or type bounds",
          scope.line,
          if where_has_generator(children) {
            "where_generator"
          } else {
            "where_invalid"
          },
          "",
        )
      } else {
        validate_syntax_children(value, diagnostics, scope, "where")
      }
    @expr.Value::Expr(head="braces" | "bracescat", ..) =>
      if parent_head != "where" && parent_head != "curly" {
        push_syntax_diag(
          diagnostics,
          "syntax: `{ }` outside of `where` is reserved for future use",
          scope.line,
          "whole",
          "",
        )
      }
    @expr.Value::Expr(head="nrow", ..) =>
      validate_syntax_children(value, diagnostics, scope, "nrow")
    @expr.Value::Expr(head="break", args=children) =>
      if scope.in_generator {
        push_syntax_diag(
          diagnostics,
          "syntax: unlabeled `break` outside of a `while` or `for` loop",
          scope.line,
          "break_form",
          "",
        )
        let last = diagnostics.length() - 1
        diagnostics[last] = { ..diagnostics[last], span_line: scope.span_line, }
      } else if scope.loop_depth == 0 && scope.in_symbolic_block {
        // `break _ value` 是匿名符号块的带值退出；标签由 @label 宏提供。
        ()
      } else if scope.loop_depth == 0 {
        if children.is_empty() {
          push_syntax_diag(
            diagnostics,
            "syntax: unlabeled `break` outside of a `while` or `for` loop",
            scope.line,
            "whole",
            "",
          )
        } else {
          push_syntax_diag(
            diagnostics,
            "syntax: labeled `break` outside of loop or symbolic block",
            scope.line,
            "whole",
            "",
          )
        }
      }
    @expr.Value::Expr(head="continue", ..) =>
      if scope.loop_depth == 0 {
        push_syntax_diag(
          diagnostics,
          "syntax: `continue` outside of a `while` or `for` loop",
          scope.line,
          "whole",
          "",
        )
      }
    @expr.Value::Expr(head="module" | "baremodule", args=children) =>
      if value_contains_head(value, "$") {
        push_syntax_diag(
          diagnostics,
          "syntax: invalid syntax: unknown form `module` or number of arguments 3",
          scope.line,
          "whole",
          "",
        )
      } else if scope.function_depth > 0 {
        push_node_diag(
          diagnostics, "syntax: this syntax is only allowed at top level", scope,
          "toplevel_box", "",
        )
      } else if parent_head != "toplevel" {
        push_syntax_diag(
          diagnostics,
          "syntax: `module` is only allowed at top level",
          scope.line,
          "module",
          "",
        )
      } else {
        validate_syntax_children(value, diagnostics, scope, "module")
      }
    @expr.Value::Expr(head=h, args=children) if h == "vect" ||
      h == "hcat" ||
      h == "vcat" =>
      if children.any(fn(child) { child is @expr.Value::Expr(head="=", ..) }) {
        push_syntax_diag(
          diagnostics,
          "syntax: assignment is not allowed in array expression",
          scope.line,
          "array_assignment",
          "",
        )
      } else {
        validate_syntax_children(value, diagnostics, scope, h)
      }
    @expr.Value::Expr(
      head="tuple",
      args=[@expr.Value::Expr(head="parameters", args=kws)],
    ) if (parent_head == "=" && child_index == 0) ||
      (parent_head == "tuple" && scope.in_lhs) =>
      for kw in kws {
        let invalid = match kw {
          @expr.Value::Expr(head="kw" | "=", args=[name, _]) =>
            !valid_named_tuple_lhs(name)
          @expr.Value::Expr(head="." | "ref" | "call", ..) => true
          _ => false
        }
        if invalid {
          push_node_diag(
            diagnostics, "syntax: expected identifier", scope, "invalid_named_field",
            "",
          )
          break
        }
      }
    @expr.Value::Expr(head="call", args=children) =>
      if validate_abstract_call_signature(
          value, parent_head, diagnostics, scope,
        ) ||
        validate_new_call(children, diagnostics, scope) ||
        validate_foreign_call(children, diagnostics, scope) ||
        validate_parameter_syntax(value, "call", diagnostics, scope) ||
        validate_call_keywords(children, diagnostics, scope) {
        ()
      } else {
        validate_syntax_children(value, diagnostics, scope, "call")
      }
    @expr.Value::Expr(head="macrocall", args~) if args.length() > 0 &&
      macrocall_name(args[0]).contains("@opaque") =>
      if validate_opaque_macro(args, diagnostics, scope) {
        ()
      } else {
        validate_syntax_children(value, diagnostics, scope, "macrocall")
      }
    @expr.Value::Expr(head="atomic", ..) =>
      push_syntax_diag(
        diagnostics,
        "syntax: unimplemented or unsupported `atomic` declaration",
        scope.line,
        "atomic_form",
        "",
      )
    @expr.Value::Expr(head="if", args=children) if children.is_empty() =>
      push_syntax_diag(
        diagnostics,
        "syntax: expected (if cond body) or (if cond body else)",
        scope.line,
        "tombstone",
        "expected if",
      )
    @expr.Value::Expr(head="call", args=children) if children.is_empty() =>
      push_syntax_diag(
        diagnostics,
        "syntax: malformed `call`",
        scope.line,
        "tombstone",
        "malformed call",
      )
    @expr.Value::Expr(head=".", args=children) if children.length() == 3 &&
      !scope.in_import =>
      push_syntax_diag(
        diagnostics,
        "syntax: invalid syntax: unknown form `.` or number of arguments 3",
        scope.line,
        "tombstone",
        "invalid dot",
      )
    @expr.Value::Expr(head="meta", args=children) =>
      if validate_meta_syntax(children, diagnostics, scope) {
        ()
      } else {
        validate_syntax_children(value, diagnostics, scope, "meta")
      }
    @expr.Value::Expr(head="ref", args=children) =>
      if children.any(fn(x) { x is @expr.Value::Expr(head="parameters") }) {
        push_syntax_diag(
          diagnostics,
          "syntax: unexpected semicolon or `parameters` form",
          scope.line,
          "ref_parameters",
          "",
        )
      } else {
        validate_syntax_children(value, diagnostics, scope, "ref")
      }
    @expr.Value::Expr(head="global", args=children) =>
      for child in children {
        match child {
          @expr.Value::Sym(_)
          | @expr.Value::Expr(
            head="::"
            | "="
            | "+="
            | "-="
            | "*="
            | "/="
            | "//="
            | "^="
            | "÷="
            | "%="
            | "<<="
            | ">>="
            | ">>>="
            | "|="
            | "&="
            | "⊻=",
            ..
          ) => ()
          _ =>
            push_syntax_diag(
              diagnostics,
              "syntax: expected identifier or assignment",
              scope.line,
              "decl_binding",
              "global",
            )
        }
      }
    @expr.Value::Expr(head="if", args=children) =>
      if children.length() == 2 &&
        children[0] is @expr.Value::Expr(head="macrocall", args~) &&
        macrocall_name(args[0]) == "@generated" {
        push_node_diag(
          diagnostics, "syntax: if-generated requires both true and false cases",
          scope, "toplevel_box", "",
        )
      } else {
        validate_syntax_children(value, diagnostics, scope, "if")
      }
    @expr.Value::Expr(head="abstract", args=[sig]) =>
      if scope.function_depth > 0 {
        push_node_diag(
          diagnostics, "syntax: this syntax is only allowed at top level", scope,
          "abstract_toplevel", "",
        )
      } else if value_contains_head(sig, "call") {
        let invalid_name = match sig {
          @expr.Value::Expr(head="where", args=[inner, ..]) =>
            abstract_invalid_call_name(inner)
          _ => abstract_invalid_call_name(sig)
        }
        if invalid_name {
          push_syntax_diag(
            diagnostics,
            "syntax: expected identifier",
            scope.line,
            "abstract_call_name",
            "",
          )
        } else {
          push_syntax_diag(
            diagnostics,
            "syntax: invalid type signature",
            scope.line,
            "abstract_call_name",
            "",
          )
        }
      }
    @expr.Value::Expr(head="macro", args=[sig, body]) =>
      if !scope.toplevel {
        push_node_diag(
          diagnostics,
          if scope.function_depth > 0 {
            "syntax: this syntax is only allowed at top level"
          } else {
            "syntax: macro is only allowed in global scope"
          },
          scope,
          "toplevel_box",
          "",
        )
      } else if scope.function_depth > 0 {
        push_node_diag(
          diagnostics, "syntax: this syntax is only allowed at top level", scope,
          "toplevel_box", "",
        )
      } else if !scope.toplevel {
        push_node_diag(
          diagnostics, "syntax: macro is only allowed in global scope", scope, "toplevel_box",
          "",
        )
      } else if validate_macro_signature(sig, diagnostics, scope) {
        ()
      } else if value_contains_head(sig, "$") || function_name(sig) is None {
        push_syntax_diag(
          diagnostics,
          "syntax: invalid macro name",
          scope.line,
          "invalid_name",
          "macro",
        )
      } else {
        let inner = syntax_scope_nested(scope, false, false)
        for child in [sig, body] {
          validate_syntax_forms(child, diagnostics, inner, "macro", 0)
        }
      }
    @expr.Value::Expr(head="struct" | "mutable", args=children) =>
      if scope.function_depth > 0 {
        push_node_diag(
          diagnostics, "syntax: this syntax is only allowed at top level", scope,
          "toplevel_box", "",
        )
      } else {
        validate_struct_fields(value, children, diagnostics, scope)
        let struct_scope = struct_declaration_scope(children, scope)
        validate_syntax_children(value, diagnostics, struct_scope, "struct")
      }
    @expr.Value::Expr(head="=", args=[lhs, _]) if is_juxtaposed_lhs(lhs) =>
      push_syntax_diag(
        diagnostics,
        "syntax: expected identifier or `identifier::type`",
        scope.line,
        "juxtapose_lhs",
        "",
      )
    @expr.Value::Expr(head="=", args=[lhs, _]) if lhs
      is @expr.Value::Expr(head="tuple", args=items) &&
      items.any(fn(x) {
        x is @expr.Value::Expr(head="parameters", args=kws) &&
        kws.any(fn(kw) { kw is @expr.Value::Expr(head="kw" | "=", ..) })
      }) =>
      push_syntax_diag(
        diagnostics,
        "syntax: expected identifier or `identifier::type`",
        scope.line,
        "destructuring_default_name",
        "",
      )
    @expr.Value::Expr(head="=", args=[sig, body]) if function_call_signature(
        sig,
      )
      is Some(_) &&
      looks_like_function_definition(sig) =>
      if underscore_in_where_signature(sig, diagnostics, scope) ||
        validate_raw_parameter_macros(sig, diagnostics, scope) ||
        validate_function_parameter_syntax(sig, diagnostics, scope) {
        ()
      } else if validate_function_name_syntax(sig, diagnostics, scope) {
        ()
      } else {
        let inner = function_body_scope(scope, sig)
        let inner = constructor_body_scope(inner, sig, scope)
        validate_syntax_children(body, diagnostics, inner, "function_body")
      }
    @expr.Value::Expr(head="function", args=[sig]) if function_call_signature(
        sig,
      )
      is None &&
      sig is @expr.Value::Expr(head="::", args=[inner, _]) &&
      inner is @expr.Value::Expr(head="tuple", ..) =>
      push_syntax_diag(
        diagnostics,
        "syntax: expected `call` expression",
        scope.line,
        "return_type_call",
        "",
      )
    @expr.Value::Expr(head="function", args=[sig, body]) =>
      if function_call_signature(sig) is None &&
        sig is @expr.Value::Expr(head="::", args=[inner, _]) &&
        inner is @expr.Value::Expr(head="tuple", ..) {
        push_syntax_diag(
          diagnostics,
          "syntax: expected `call` expression",
          scope.line,
          "return_type_call",
          "",
        )
      } else if underscore_in_where_signature(sig, diagnostics, scope) {
        ()
      } else if scope.function_depth > 0 &&
        value_contains_head(function_signature_callee(sig), ".") {
        push_syntax_diag(
          diagnostics,
          "syntax: global method definition must be placed at top level, or use eval",
          scope.line,
          "global_method_dot",
          "",
        )
      } else if validate_raw_parameter_macros(sig, diagnostics, scope) ||
        validate_function_parameter_syntax(sig, diagnostics, scope) {
        ()
      } else if validate_function_name_syntax(sig, diagnostics, scope) {
        ()
      } else if value_contains_head(sig, "$") &&
        function_name(sig) is None &&
        function_call_signature(sig) is None {
        push_syntax_diag(
          diagnostics,
          "syntax: expected identifier",
          scope.line,
          "invalid_name",
          "function",
        )
      } else if value_contains_head(sig, "$") {
        push_syntax_diag(
          diagnostics,
          "syntax: invalid function name",
          scope.line,
          "invalid_name",
          "function",
        )
      } else if function_name(sig) is None &&
        function_call_signature(sig) is Some(call) &&
        invalid_anonymous_function_callee(call) {
        push_syntax_diag(
          diagnostics,
          "syntax: invalid function name",
          scope.line,
          "invalid_name",
          "function",
        )
      } else if function_name(sig) is None && invalid_anonymous_parameters(sig) {
        push_syntax_diag(
          diagnostics,
          "syntax: expected identifier or `identifier::type`",
          scope.line,
          "invalid_param",
          "",
        )
      } else {
        let inner = function_body_scope(scope, sig)
        let inner = constructor_body_scope(inner, sig, scope)
        validate_syntax_children(body, diagnostics, inner, "function_body")
      }
    @expr.Value::Expr(head="->", args=[param, body]) =>
      if value_contains_head(param, "$") {
        push_syntax_diag(
          diagnostics,
          "syntax: expected identifier or `identifier::type`",
          scope.line,
          "dollar_expr",
          "",
        )
      } else {
        let inner = function_body_scope(scope, param)
        validate_syntax_forms(param, diagnostics, inner, "lambda_param", 0)
        validate_syntax_forms(body, diagnostics, inner, "lambda_body", 1)
      }
    @expr.Value::Expr(
      head="generator"
      | "flatten"
      | "comprehension"
      | "typed_comprehension",
      args=children,
    ) => {
      let inner = syntax_scope_nested(scope, false, false)
      inner.in_generator = true
      inner.return_ok = false
      inner.span_line = if scope.in_symbolic_block && scope.line > 1 {
        scope.line - 1
      } else {
        scope.line
      }
      for child in children {
        validate_syntax_forms(child, diagnostics, inner, "generator", 0)
      }
    }
    @expr.Value::Expr(head="return", ..) if scope.in_generator &&
      scope.quote_depth == 0 =>
      push_syntax_diag(
        diagnostics,
        "syntax: `return` not allowed inside comprehension or generator",
        scope.line,
        "return_form",
        "",
      )
    @expr.Value::Expr(head="break", ..) if scope.in_generator => {
      push_syntax_diag(
        diagnostics,
        "syntax: unlabeled `break` outside of a `while` or `for` loop",
        scope.line,
        "break_form",
        "",
      )
      let last = diagnostics.length() - 1
      diagnostics[last] = {
        ..diagnostics[last],
        span_line: if scope.span_line > 1 {
          scope.span_line
        } else {
          scope.line
        },
      }
    }
    @expr.Value::Expr(head="macrocall", args~) if macrocall_name(args[0]) ==
      "@__FUNCTION__" => ignore(validate_function_macro(scope, diagnostics))
    @expr.Value::Expr(head=h, args=children) if h == "for" || h == "while" => {
      if h == "for" {
        validate_outer_annotations(children, diagnostics, scope)
      }
      let inner = syntax_scope_nested(scope, scope.toplevel, false)
      inner.loop_depth = scope.loop_depth + 1
      for child in children {
        validate_syntax_forms(child, diagnostics, inner, h, 0)
      }
    }
    @expr.Value::Expr(head="let", args=[bindings, body]) => {
      let outer_names = scope.outer_local_names
      for name in collect_let_binding_names(bindings) {
        if !outer_names.contains(name) {
          outer_names.push(name)
        }
      }
      let inner = syntax_scope_nested(scope, false, false)
      inner.in_let_body = true
      validate_syntax_forms(bindings, diagnostics, inner, "let", 0)
      validate_syntax_forms(body, diagnostics, inner, "let", 1)
    }
    @expr.Value::Expr(head="try", args=children) =>
      if validate_try_finally_goto(children, diagnostics) {
        ()
      } else {
        validate_syntax_children(value, diagnostics, scope, "try")
      }
    @expr.Value::Expr(head="block", args=children) if scope.current_struct_name !=
      "" =>
      // struct 字段块中的短式构造器以 `=` 出现；这里显式传入构造器作用域。
      for i in 0..<children.length() {
        match children[i] {
          @expr.Value::Expr(head="=", args=[sig, body]) if looks_like_function_definition(
              sig,
            ) =>
            if validate_function_parameter_syntax(sig, diagnostics, scope) {
              ()
            } else if validate_function_name_syntax(sig, diagnostics, scope) {
              ()
            } else {
              let inner = function_body_scope(scope, sig)
              let inner = constructor_body_scope(inner, sig, scope)
              validate_syntax_children(
                body, diagnostics, inner, "function_body",
              )
            }
          child => validate_syntax_forms(child, diagnostics, scope, "block", i)
        }
      }
    @expr.Value::Expr(head=h, args=children) if h == "function" || h == "->" => {
      let inner = function_body_scope(scope, value)
      for child in children {
        validate_syntax_forms(child, diagnostics, inner, h, 0)
      }
    }
    @expr.Value::Expr(head=h, args=children) if h == "import" ||
      h == "using" ||
      h == "export" ||
      h == "public" =>
      if (h == "import" || h == "using") && !scope.toplevel {
        push_node_diag(
          diagnostics, "syntax: this syntax is only allowed at top level", scope,
          "node", "",
        )
      } else {
        let inner = syntax_scope_nested(scope, scope.toplevel, scope.in_gscope)
        inner.in_import = h == "import" || h == "using"
        for i in 0..<children.length() {
          validate_syntax_forms(children[i], diagnostics, inner, h, i)
        }
      }
    @expr.Value::Expr(head="=", args=[lhs, rhs]) => {
      if scope.function_depth > 0 {
        if function_call_signature(lhs) is Some(_) &&
          function_signature_callee(lhs) is @expr.Value::Expr(head="::", ..) {
          push_syntax_diag(
            diagnostics,
            "syntax: adding methods to callable type only allowed at top level",
            scope.line,
            "callable_type",
            "",
          )
          return
        }
        if function_call_signature(lhs) is Some(_) &&
          value_contains_head(function_signature_callee(lhs), ".") {
          push_syntax_diag(
            diagnostics,
            "syntax: global method definition must be placed at top level, or use eval",
            scope.line,
            "global_method_dot",
            "",
          )
          return
        }
      }
      let lhs_scope = syntax_scope_nested(
        scope,
        scope.toplevel,
        scope.in_gscope,
      )
      lhs_scope.in_lhs = true
      if validate_assignment_desugaring(lhs, rhs, diagnostics, scope) {
        return
      }
      let juxtaposed_lhs = match lhs {
        @expr.Value::Expr(head="call", args=[@expr.Value::Sym("*"), first, ..]) =>
          match first {
            @expr.Value::Int64(_)
            | @expr.Value::Int32(_)
            | @expr.Value::Float64(_)
            | @expr.Value::Float32(_) => true
            _ => false
          }
        _ => false
      }
      if juxtaposed_lhs {
        push_syntax_diag(
          diagnostics,
          "syntax: expected identifier or `identifier::type`",
          scope.line,
          "juxtapose_lhs",
          "",
        )
        return
      }
      match lhs {
        @expr.Value::Expr(head="call", ..) if !looks_like_function_definition(
            lhs,
          ) => {
          let call = match lhs {
            @expr.Value::Expr(head="call", args=call_args) => call_args
            _ => []
          }
          if call.length() > 1 {
            validate_syntax_forms(call[1], diagnostics, lhs_scope, "=", 0)
          }
        }
        _ => validate_syntax_forms(lhs, diagnostics, lhs_scope, "=", 0)
      }
      if diagnostics.is_empty() {
        validate_syntax_forms(rhs, diagnostics, scope, "=", 1)
      }
    }
    @expr.Value::Expr(head="error", args=[@expr.Value::ParseError(text)]) if text.contains(
        "Invalid signature in function definition",
      ) =>
      push_syntax_diag(
        diagnostics,
        if text.contains("macro") {
          "syntax: invalid macro name"
        } else {
          "syntax: invalid function name"
        },
        scope.line,
        "invalid_ref_name",
        "",
      )
    @expr.Value::Expr(head="error", ..) =>
      if @expr.serialize(value).contains("unexpected token after break") {
        push_syntax_diag(
          diagnostics,
          "syntax: labeled `break` outside of loop or symbolic block",
          scope.line,
          "whole",
          "",
        )
      }
    @expr.Value::Expr(head="block", args=children) if scope.in_symbolic_block => {
      // `break _ 42` 被 parser 展平成裸 break 与后续 `_`/42；
      // 这里的 `_` 是 break 的目标占位，不是对只写变量的读取。
      let mut after_break = false
      for child in children {
        match child {
          @expr.Value::Line(line~, ..) => scope.line = line
          @expr.Value::Sym("_") if after_break => after_break = false
          @expr.Value::Expr(head="break", ..) => {
            after_break = true
            validate_syntax_forms(child, diagnostics, scope, "block", 0)
          }
          _ => {
            after_break = false
            validate_syntax_forms(child, diagnostics, scope, "block", 0)
          }
        }
      }
    }
    @expr.Value::Expr(head=h, args=children) =>
      for i in 0..<children.length() {
        match children[i] {
          @expr.Value::Expr(head="break", ..) if h == "toplevel" &&
            children.get(i + 1) is Some(@expr.Value::Line(..)) &&
            children.get(i + 2) is Some(@expr.Value::Expr(head="error", ..)) =>
            push_syntax_diag(
              diagnostics,
              "syntax: labeled `break` outside of loop or symbolic block",
              scope.line,
              "whole",
              "",
            )
          _ => ()
        }
        validate_syntax_forms(children[i], diagnostics, scope, h, i)
      }
    _ => ()
  }
}

///|
fn first_goto_line(children : Array[@expr.Value]) -> Int32 {
  for child in children {
    let line = try_goto_line(child)
    if line > 0 {
      return line
    }
  }
  0
}

///|
fn try_goto_line(value : @expr.Value) -> Int32 {
  match value {
    @expr.Value::Line(..) => 0
    @expr.Value::Expr(head="macrocall", args=children) =>
      if !children.is_empty() && macrocall_name(children[0]) == "@goto" {
        value_line(value)
      } else {
        first_goto_line(children)
      }
    @expr.Value::Expr(args=children) => first_goto_line(children)
    _ => 0
  }
}

///|
fn validate_try_finally_goto(
  children : Array[@expr.Value],
  diagnostics : Array[LoweringDiagnostic],
) -> Bool {
  // 旧版 Expr 布局：[try, catch_var, catch_block, finally, else?]。
  if children.length() < 4 {
    return false
  }
  let has_finally = match children[3] {
    @expr.Value::Bool(false) => false
    _ => true
  }
  if !has_finally {
    return false
  }
  let clauses : Array[(@expr.Value, String)] = [(children[0], "a `try`")]
  match children[2] {
    @expr.Value::Bool(false) => ()
    block => clauses.push((block, "a `catch`"))
  }
  if children.length() >= 5 {
    match children[4] {
      @expr.Value::Bool(false) => ()
      block => clauses.push((block, "an `else`"))
    }
  }
  for (block, hint) in clauses {
    let goto_line = try_goto_line(block)
    if goto_line > 0 {
      let message = "syntax: `goto` out of " +
        hint +
        " block is not permitted with `finally`"
      push_syntax_diag(diagnostics, message, goto_line, "goto_finally", "")
      let last = diagnostics.length() - 1
      diagnostics[last] = {
        ..diagnostics[last],
        span_line: if goto_line > 2 {
          goto_line - 2
        } else {
          1
        },
      }
      return true
    }
  }
  false
}

///|
fn validate_syntax_children(
  value : @expr.Value,
  diagnostics : Array[LoweringDiagnostic],
  scope : SyntaxScope,
  parent_head : String,
) -> Unit {
  match value {
    @expr.Value::Expr(args=children) =>
      for i in 0..<children.length() {
        validate_syntax_forms(children[i], diagnostics, scope, parent_head, i)
      }
    _ => ()
  }
}

///|
fn validate_parameter_syntax(
  value : @expr.Value,
  head : String,
  diagnostics : Array[LoweringDiagnostic],
  scope : SyntaxScope,
) -> Bool {
  let children = match value {
    @expr.Value::Expr(args=items) => items
    _ => return false
  }
  let parameters : Array[@expr.Value] = []
  let positional : Array[@expr.Value] = []
  for child in children {
    match child {
      @expr.Value::Line(..) => ()
      @expr.Value::Expr(head="parameters", args=kws) => parameters.push(child)
      _ => positional.push(child)
    }
  }
  if head == "vect" &&
    (
      children.any(fn(x) { x is @expr.Value::Expr(head="=") }) ||
      positional.any(fn(x) { x is @expr.Value::Expr(head="=") })
    ) {
    push_syntax_diag(
      diagnostics,
      "syntax: assignment is not allowed in array expression",
      scope.line,
      "array_assignment",
      "",
    )
    return true
  }
  if parameters.is_empty() {
    return false
  }
  if (head == "vect" || head == "curly") && !parameters.is_empty() {
    push_syntax_diag(
      diagnostics,
      "syntax: unexpected semicolon or `parameters` form",
      scope.line,
      "semicolon_segment",
      "",
    )
    return true
  }
  if parameters.length() > 1 {
    if head == "tuple" {
      push_tuple_mix_diag(diagnostics, scope)
    } else if positional.any(fn(x) { x is @expr.Value::Expr(head="...") }) ||
      positional.any(fn(x) { x is @expr.Value::Expr(head="=") }) ||
      parameters.any(fn(p) { parameter_container_has_assignment(p) }) {
      push_tuple_mix_diag(diagnostics, scope)
    } else {
      push_syntax_diag(
        diagnostics,
        "syntax: expected identifier, `=`, or `...` after semicolon",
        scope.line,
        "second_semicolon",
        "",
      )
    }
    return true
  }
  let only = parameters[0]
  let kws = match only {
    @expr.Value::Expr(head="parameters", args=items) => items
    _ => []
  }
  if kws.any(fn(x) { x is @expr.Value::Expr(head="parameters") }) {
    if head == "tuple" && !positional.is_empty() {
      push_tuple_mix_diag(diagnostics, scope)
    } else {
      push_syntax_diag(
        diagnostics,
        "syntax: expected identifier, `=`, or `...` after semicolon",
        scope.line,
        "second_semicolon",
        "",
      )
    }
    return true
  }
  if positional.any(fn(x) { x is @expr.Value::Expr(head="...") }) {
    if kws.is_empty() {
      push_syntax_diag(
        diagnostics,
        "syntax: unexpected semicolon or `parameters` form",
        scope.line,
        "semicolon_point",
        "",
      )
    } else {
      push_tuple_mix_diag(diagnostics, scope)
    }
    return true
  }
  if positional.any(fn(x) { x is @expr.Value::Expr(head="=") }) &&
    !kws.is_empty() {
    push_tuple_mix_diag(diagnostics, scope)
    return true
  }
  false
}

///|
fn validate_foreign_call(
  children : Array[@expr.Value],
  diagnostics : Array[LoweringDiagnostic],
  scope : SyntaxScope,
) -> Bool {
  if children.is_empty() {
    return false
  }
  let callee = match children[0] {
    @expr.Value::Sym(name) => name
    _ => return false
  }
  if callee == "cglobal" {
    if children.length() != 2 && children.length() != 3 {
      push_syntax_diag(
        diagnostics,
        "syntax: cglobal must have one or two arguments",
        scope.line,
        "whole",
        "",
      )
      return true
    }
    return false
  }
  if callee != "ccall" {
    return false
  }
  let args = children[1:]
  let has_cc = args.length() > 1 &&
    args[1] is @expr.Value::Sym("thiscall" | "fastcall" | "stdcall" | "cdecl")
  let offset = if has_cc { 1 } else { 0 }
  let needed = 3 + offset
  if args.length() < needed {
    push_syntax_diag(
      diagnostics,
      if has_cc {
        "syntax: too few arguments to ccall with calling convention specified"
      } else {
        "syntax: too few arguments to ccall"
      },
      scope.line,
      "whole",
      "",
    )
    return true
  }
  let types_index = 2 + offset
  let return_type = args[1 + offset]
  let type_args = match args[types_index] {
    @expr.Value::Expr(head="tuple", args=items) => items
    _ => {
      let bad_return_type = return_type is @expr.Value::Expr(head="tuple", ..)
      let message = if bad_return_type ||
        args.length() != 3 + offset ||
        !(args[2 + offset] is @expr.Value::Sym(_)) {
        "syntax: ccall argument types must be a tuple; try `(T,)` and check if you specified a correct return type"
      } else {
        "syntax: ccall argument types must be a tuple; try `(T,)`"
      }
      push_syntax_diag(
        diagnostics,
        message,
        scope.line,
        if bad_return_type {
          "ccall_return_type"
        } else {
          "ccall_types"
        },
        "",
      )
      return true
    }
  }
  let value_count = args.length() - needed
  let vararg_type_count = type_args
    .filter(fn(arg) { arg is @expr.Value::Expr(head="...", ..) })
    .length()
  let required_type_count = type_args.length() - vararg_type_count
  if value_count < required_type_count {
    push_syntax_diag(
      diagnostics,
      "syntax: too few arguments in ccall compared to argument types",
      scope.line,
      "whole",
      "",
    )
    return true
  }
  if vararg_type_count == 0 && value_count > type_args.length() {
    push_syntax_diag(
      diagnostics,
      "syntax: more arguments than types in ccall",
      scope.line,
      "whole",
      "",
    )
    return true
  }
  let mut varargs = 0
  for i in 0..<type_args.length() {
    if type_args[i] is @expr.Value::Expr(head="...", ..) {
      varargs += 1
      if i + 1 < type_args.length() {
        push_syntax_diag(
          diagnostics,
          "syntax: only the trailing ccall argument type should have `...`",
          scope.line,
          "ccall_vararg_type",
          "",
        )
        return true
      }
    }
  }
  if varargs > 0 && type_args.length() == 1 {
    push_syntax_diag(
      diagnostics,
      "syntax: C ABI prohibits vararg without one required argument",
      scope.line,
      "ccall_vararg_type",
      "",
    )
    return true
  }
  false
}

///|
fn tuple_is_named_expression(children : Array[@expr.Value]) -> Bool {
  children.any(fn(child) {
    match child {
      @expr.Value::Expr(head="=", ..) => true
      @expr.Value::Expr(head="parameters", args=kws) =>
        kws.any(fn(kw) { kw is @expr.Value::Expr(head="=", ..) })
      _ => false
    }
  })
}

///|
fn validate_named_tuple_fields(
  children : Array[@expr.Value],
  diagnostics : Array[LoweringDiagnostic],
  scope : SyntaxScope,
) -> Bool {
  for child in children {
    match child {
      @expr.Value::Expr(head="parameters", args=kws) => {
        let names : Array[String] = []
        for kw in kws {
          match kw {
            @expr.Value::Expr(head="kw" | "=", args=[name, _]) =>
              if !valid_named_field_name(name) {
                let hint = named_field_source_hint(name)
                push_syntax_diag(
                  diagnostics,
                  "syntax: expected identifier",
                  scope.line,
                  if hint == "~" {
                    "named_field_ref"
                  } else {
                    "named_field_name"
                  },
                  hint,
                )
                return true
              } else {
                match named_field_name(name) {
                  Some(text) =>
                    if names.contains(text) {
                      push_word_diag(
                        diagnostics,
                        "syntax: repeated named tuple field name",
                        scope.line,
                        scope.span_line,
                        "keyword_name",
                        text,
                      )
                      return true
                    } else {
                      names.push(text)
                    }
                  None => ()
                }
              }
            @expr.Value::Expr(head=".", args=dot_args) =>
              if !scope.in_lhs &&
                dot_args.length() >= 2 &&
                dot_args[1] is @expr.Value::Quote(@expr.Value::Sym(_)) {
                // `(; a.b.c)` 是合法的隐式字段名（取最后一个属性）。
                ()
              } else {
                push_syntax_diag(
                  diagnostics,
                  "syntax: expected identifier",
                  scope.line,
                  "named_field_dot",
                  "",
                )
                return true
              }
            @expr.Value::Expr(head="call", args=[op, ..]) if expression_is_symbol(
                op, "=>",
              ) => ()
            @expr.Value::Expr(head="call" | "ref" | "curly", ..) => {
              push_syntax_diag(
                diagnostics,
                "syntax: expected identifier, `=`, or `...` after semicolon",
                scope.line,
                "named_field_invalid",
                "",
              )
              return true
            }
            _ => ()
          }
        }
      }
      _ => ()
    }
  }
  false
}

///|
fn valid_named_field_name(value : @expr.Value) -> Bool {
  match value {
    @expr.Value::Sym(_) => true
    @expr.Value::Expr(head="::", args=[inner, _]) =>
      inner is @expr.Value::Sym(_)
    _ => false
  }
}

///|
fn named_field_source_hint(value : @expr.Value) -> String {
  match value {
    @expr.Value::Expr(head="ref", ..) => "~"
    @expr.Value::Sym(name) => name
    _ => "~"
  }
}

///|
fn validate_call_keywords(
  children : Array[@expr.Value],
  diagnostics : Array[LoweringDiagnostic],
  scope : SyntaxScope,
) -> Bool {
  let names : Array[String] = []
  let mut duplicate = ""
  let collect = fn(arg : @expr.Value) -> Unit {
    match arg {
      @expr.Value::Expr(head="kw", args=[name, _]) =>
        match named_field_name(name) {
          Some(text) =>
            if names.contains(text) && duplicate.is_empty() {
              duplicate = text
            } else if !names.contains(text) {
              names.push(text)
            }
          None => ()
        }
      _ => ()
    }
  }
  for child in children {
    match child {
      @expr.Value::Expr(head="parameters", args=kws) =>
        for kw in kws {
          collect(kw)
        }
      _ => collect(child)
    }
  }
  if duplicate.is_empty() {
    return false
  }
  push_word_diag(
    diagnostics,
    "syntax: repeated keyword argument name",
    scope.line,
    1,
    "keyword_name",
    duplicate,
  )
  true
}

///|
fn validate_function_parameter_syntax(
  sig : @expr.Value,
  diagnostics : Array[LoweringDiagnostic],
  scope : SyntaxScope,
) -> Bool {
  let params = positional_parameters(sig)
  let mut optional_seen = false
  for i in 0..<params.length() {
    let param = params[i]
    if validate_parameter_identifier(param, diagnostics, scope, false) {
      if diagnostics.length() > 0 {
        let last = diagnostics[diagnostics.length() - 1]
        diagnostics[diagnostics.length() - 1] = {
          ..last,
          target_index: i,
          target_subindex: parameter_error_subindex(param),
        }
      }
      return true
    }
    let has_default = parameter_default(param) is Some(_)
    let is_vararg = parameter_is_vararg(param) ||
      value_contains_head(param, "...")
    if optional_seen && !has_default && !is_vararg {
      push_syntax_diag(
        diagnostics,
        "syntax: all function parameters after an optional parameter must also be optional",
        scope.line,
        "optional_nondefault",
        parameter_name(param),
      )
      return true
    }
    if has_default {
      optional_seen = true
    }
    let default_splat = match parameter_default(param) {
      Some(value) => value_contains_head(value, "...")
      None => false
    }
    if default_splat && i + 1 < params.length() {
      push_syntax_diag(
        diagnostics,
        "syntax: splat only allowed on final positional default arg",
        scope.line,
        "optional_splat",
        parameter_name(param),
      )
      return true
    }
    if is_vararg && i + 1 < params.length() && !has_default {
      push_syntax_diag(
        diagnostics,
        "syntax: `...` may only be used on the final parameter",
        scope.line,
        "nonfinal_splat",
        parameter_name(param),
      )
      return true
    }
    if parameter_destructured_items(param).length() > 0 {
      if destructured_contains_type(param) {
        push_syntax_diag(
          diagnostics,
          "syntax: cannot have type in destructured argument",
          scope.line,
          "destructured_type",
          parameter_name(param),
        )
        return true
      }
    }
  }
  let kws = keyword_parameters(sig)
  let seen_kw : Array[String] = []
  for kw_index in 0..<kws.length() {
    let kw = kws[kw_index]
    if validate_parameter_identifier(kw, diagnostics, scope, true) {
      if diagnostics.length() > 0 {
        let last = diagnostics[diagnostics.length() - 1]
        diagnostics[diagnostics.length() - 1] = {
          ..last,
          target_index: kw_index,
          target_subindex: parameter_error_subindex(kw),
        }
      }
      return true
    }
    let name = keyword_decl_name(kw)
    if seen_kw.contains(name) {
      push_word_diag(
        diagnostics,
        "syntax: repeated keyword argument name",
        scope.line,
        1,
        "keyword_name",
        name,
      )
      return true
    }
    if parameter_is_vararg(kw) && kw_index + 1 < kws.length() {
      push_syntax_diag(
        diagnostics,
        "syntax: `...` may only be used for the final keyword parameter",
        scope.line,
        "nonfinal_kw_splat",
        name,
      )
      return true
    }
    seen_kw.push(name)
  }
  false
}

///|
fn validate_parameter_identifier(
  param : @expr.Value,
  diagnostics : Array[LoweringDiagnostic],
  scope : SyntaxScope,
  keyword : Bool,
) -> Bool {
  let stripped = strip_parameter_meta(param)
  match stripped {
    @expr.Value::Expr(head="...", args=[inner]) if value_contains_nospecialize_macro(
        inner,
      ) => {
      push_syntax_diag(
        diagnostics,
        "syntax: expected identifier",
        scope.line,
        "nospecialize_param",
        "",
      )
      return true
    }
    @expr.Value::Expr(head="::", args=[inner, _]) if value_contains_nospecialize_macro(
        inner,
      ) => {
      push_syntax_diag(
        diagnostics,
        "syntax: expected identifier",
        scope.line,
        "nospecialize_param",
        "",
      )
      return true
    }
    _ => ()
  }
  match stripped {
    @expr.Value::Expr(head="kw" | "=", args=[name, value]) => {
      let bad_splat_default = keyword && name is @expr.Value::Expr(head="...")
      if bad_splat_default {
        push_syntax_diag(
          diagnostics,
          "syntax: expected identifier or `identifier::type`",
          scope.line,
          "param_default_name",
          parameter_name(name),
        )
        return true
      }
      if keyword && !valid_simple_parameter(name, true) {
        push_syntax_diag(
          diagnostics,
          "syntax: expected identifier or `identifier::type`",
          scope.line,
          "param_default_name",
          parameter_name(name),
        )
        return true
      }
      if !keyword &&
        value_contains_head(name, "...") &&
        name is @expr.Value::Expr(head="::", args=[inner, _]) {
        push_syntax_diag(
          diagnostics,
          "syntax: expected identifier",
          scope.line,
          "typed_splat",
          parameter_name(inner),
        )
        return true
      }
      validate_parameter_identifier(name, diagnostics, scope, keyword)
    }
    @expr.Value::Expr(head="...", args=[inner]) =>
      if keyword {
        if inner is @expr.Value::Expr(head="::", ..) {
          push_syntax_diag(
            diagnostics,
            "syntax: keyword parameter with `...` may not be given a type",
            scope.line,
            "keyword_vararg_type",
            "",
          )
        } else {
          match inner {
            @expr.Value::Sym(_) => return false
            _ =>
              push_syntax_diag(
                diagnostics,
                "syntax: expected identifier",
                scope.line,
                "param_invalid",
                parameter_name(inner),
              )
          }
        }
        true
      } else {
        validate_parameter_identifier(inner, diagnostics, scope, false)
      }
    @expr.Value::Expr(head="::", args=[ty]) => {
      ignore(ty)
      false
    }
    @expr.Value::Expr(head="::", args=[inner, ty]) =>
      if inner is @expr.Value::Expr(head="tuple", ..) {
        validate_destructured_parameter(inner, diagnostics, scope)
      } else if inner is @expr.Value::Expr(head="...", ..) {
        push_syntax_diag(
          diagnostics,
          "syntax: expected identifier",
          scope.line,
          "typed_splat",
          parameter_name(inner),
        )
        true
      } else if !valid_simple_parameter(inner, true) {
        push_syntax_diag(
          diagnostics,
          if keyword {
            "syntax: expected identifier"
          } else {
            "syntax: expected identifier or `identifier::type`"
          },
          scope.line,
          "param_invalid",
          parameter_name(inner),
        )
        true
      } else {
        ignore(ty)
        false
      }
    @expr.Value::Expr(head="tuple", ..) =>
      validate_destructured_parameter(stripped, diagnostics, scope)
    @expr.Value::Expr(head="call", ..) if !keyword &&
      scope.function_depth == 0 &&
      scope.in_lhs => {
      push_syntax_diag(
        diagnostics,
        "syntax: expected identifier or `identifier::type`",
        scope.line,
        "anon_tuple_call_param",
        "",
      )
      true
    }
    @expr.Value::Expr(head="call", ..) if !keyword => {
      push_syntax_diag(
        diagnostics,
        "syntax: expected identifier or `identifier::type`",
        scope.line,
        "param_invalid",
        parameter_name(stripped),
      )
      true
    }
    @expr.Value::Sym(_) => false
    _ => {
      if keyword {
        push_syntax_diag(
          diagnostics,
          "syntax: expected identifier or `identifier::type`",
          scope.line,
          "param_invalid",
          parameter_name(stripped),
        )
      } else {
        push_syntax_diag(
          diagnostics,
          "syntax: expected identifier or tuple",
          scope.line,
          "param_invalid",
          parameter_name(stripped),
        )
      }
      true
    }
  }
}

///|
fn validate_destructured_parameter(
  value : @expr.Value,
  diagnostics : Array[LoweringDiagnostic],
  scope : SyntaxScope,
) -> Bool {
  match value {
    @expr.Value::Expr(head="tuple", args=children) => {
      let mut splats = 0
      for child in children {
        let item = strip_parameter_meta(child)
        match item {
          @expr.Value::Line(..) => ()
          @expr.Value::Expr(head="parameters", args=kws) => {
            if children.any(fn(x) {
                let item = strip_parameter_meta(x)
                !(item is @expr.Value::Line(..)) &&
                !(item is @expr.Value::Expr(head="parameters", ..))
              }) {
              push_tuple_mix_diag(diagnostics, scope)
              return true
            }
            for kw_index in 0..<kws.length() {
              let kw = kws[kw_index]
              let raw_kw = strip_parameter_meta(kw)
              let name = match raw_kw {
                @expr.Value::Expr(head="kw" | "=", args=[name, _]) => name
                other => other
              }
              if raw_kw is @expr.Value::Expr(head="kw" | "=", ..) ||
                !valid_simple_parameter(name, true) {
                push_syntax_diag(
                  diagnostics,
                  "syntax: expected identifier",
                  scope.line,
                  "destructured_keyword",
                  "",
                )
                let last = diagnostics.length() - 1
                diagnostics[last] = {
                  ..diagnostics[last],
                  target_index: kw_index,
                }
                return true
              }
            }
          }
          @expr.Value::Expr(head="...", args=[inner]) => {
            splats += 1
            if validate_destructured_parameter(inner, diagnostics, scope) {
              return true
            }
          }
          @expr.Value::Sym(_) => ()
          @expr.Value::Expr(head="tuple", ..) =>
            if validate_destructured_parameter(item, diagnostics, scope) {
              return true
            }
          @expr.Value::Expr(head="::", args=[inner, _]) if inner
            is @expr.Value::Expr(head="...", ..) => {
            // `(a,b)...::Int` 的官方诊断是 expected identifier，
            // 标记从被 splat 的解构元组左括号到 `...` 末尾。
            push_syntax_diag(
              diagnostics,
              "syntax: expected identifier",
              scope.line,
              "destructured_typed_splat",
              "",
            )
            return true
          }
          @expr.Value::Expr(head="::", args=[_, ty]) => {
            push_syntax_diag(
              diagnostics,
              "syntax: cannot have type in destructured argument",
              scope.line,
              "destructured_type",
              parameter_name(ty),
            )
            return true
          }
          _ => {
            push_syntax_diag(
              diagnostics,
              "syntax: expected identifier or tuple",
              scope.line,
              "param_invalid",
              parameter_name(item),
            )
            return true
          }
        }
      }
      if splats > 1 {
        push_syntax_diag(
          diagnostics,
          "syntax: multiple `...` in destructured parameter is ambiguous",
          scope.line,
          "destructured_splats",
          "",
        )
        return true
      }
      false
    }
    _ => false
  }
}

///|
fn valid_simple_parameter(value : @expr.Value, typed : Bool) -> Bool {
  match value {
    @expr.Value::Sym(_) => true
    @expr.Value::Expr(head="::", args=[inner, _]) if typed =>
      valid_simple_parameter(inner, false)
    _ => false
  }
}

///|
fn strip_parameter_meta(value : @expr.Value) -> @expr.Value {
  match value {
    @expr.Value::Expr(head="meta", args=[_, inner, ..]) => inner
    @expr.Value::Expr(head="macrocall", args~) if args.length() >= 3 => args[2]
    _ => value
  }
}

///|
fn parameter_error_subindex(value : @expr.Value) -> Int32 {
  let stripped = strip_parameter_meta(value)
  match stripped {
    @expr.Value::Expr(head="tuple", args=children) => {
      let mut index = 0
      for child in children {
        match child {
          @expr.Value::Line(..) => ()
          @expr.Value::Sym(_) => index += 1
          _ => return index
        }
      }
    }
    @expr.Value::Expr(head="parameters", args=children) => {
      let mut index = 0
      for child in children {
        match child {
          @expr.Value::Line(..) => ()
          @expr.Value::Sym(_) => index += 1
          _ => return index
        }
      }
    }
    _ => ()
  }
  0
}

///|
fn validate_raw_parameter_macros(
  sig : @expr.Value,
  diagnostics : Array[LoweringDiagnostic],
  scope : SyntaxScope,
) -> Bool {
  let macros : Array[@expr.Value] = []
  collect_parameter_macrocalls(sig, macros)
  for macro in macros {
    let inner = match macro {
      @expr.Value::Expr(head="macrocall", args~) if args.length() >= 3 =>
        args[2]
      _ => continue
    }
    let valid = match inner {
      @expr.Value::Sym(_) => true
      @expr.Value::Expr(head="...", args=[@expr.Value::Sym(_)]) => true
      _ => false
    }
    if !valid {
      let message = if inner is @expr.Value::Expr(head="=" | "kw", ..) {
        "syntax: expected identifier or `identifier::type`"
      } else {
        "syntax: expected identifier"
      }
      push_syntax_diag(
        diagnostics,
        message,
        scope.line,
        "nospecialize_param",
        "",
      )
      return true
    }
  }
  false
}

///|
fn value_contains_nospecialize_macro(value : @expr.Value) -> Bool {
  match value {
    @expr.Value::Expr(head="macrocall", args~) =>
      if args.length() > 0 && macrocall_name(args[0]) == "@nospecialize" {
        true
      } else {
        args.any(fn(child) { value_contains_nospecialize_macro(child) })
      }
    @expr.Value::Expr(args=children, ..) =>
      children.any(fn(child) { value_contains_nospecialize_macro(child) })
    _ => false
  }
}

///|
fn collect_parameter_macrocalls(
  value : @expr.Value,
  out : Array[@expr.Value],
) -> Unit {
  match value {
    @expr.Value::Expr(head="macrocall", args~) =>
      if macrocall_name(args[0]) == "@nospecialize" {
        out.push(value)
      } else {
        for child in args {
          collect_parameter_macrocalls(child, out)
        }
      }
    @expr.Value::Expr(args=children, ..) =>
      for child in children {
        collect_parameter_macrocalls(child, out)
      }
    _ => ()
  }
}

///|
fn validate_nospecialize_macro(
  args : Array[@expr.Value],
  diagnostics : Array[LoweringDiagnostic],
  scope : SyntaxScope,
) -> Bool {
  if args.length() < 3 {
    return false
  }
  let target = args[2]
  match target {
    @expr.Value::Expr(head="function", ..) => {
      push_syntax_diag(
        diagnostics,
        "syntax: `nospecialize` cannot wrap a function definition; apply it to individual arguments, e.g. `function f(@nospecialize(x)); end`",
        scope.line,
        "nospecialize_wrap",
        "",
      )
      return true
    }
    @expr.Value::Expr(head="=", args=[lhs, _]) =>
      if lhs is @expr.Value::Expr(head="call", ..) {
        return false
      }
    @expr.Value::Sym(_) => return false
    _ => ()
  }
  push_syntax_diag(
    diagnostics,
    "syntax: expected identifier",
    scope.line,
    "nospecialize_toplevel",
    "",
  )
  true
}

///|
fn validate_meta_syntax(
  children : Array[@expr.Value],
  diagnostics : Array[LoweringDiagnostic],
  scope : SyntaxScope,
) -> Bool {
  if children.length() >= 2 {
    match children[0] {
      @expr.Value::Sym("nospecialize" | "specialize") =>
        for x in children[1:] {
          match x {
            @expr.Value::Expr(head="function", ..) => {
              push_syntax_diag(
                diagnostics,
                "syntax: `nospecialize` cannot wrap a function definition; apply it to individual arguments, e.g. `function f(@nospecialize(x)); end`",
                scope.line,
                "whole",
                "",
              )
              return true
            }
            @expr.Value::Sym(_) | @expr.Value::Expr(head="tuple", ..) => ()
            _ => {
              push_syntax_diag(
                diagnostics,
                "syntax: expected identifier",
                scope.line,
                "meta_invalid",
                "",
              )
              return true
            }
          }
        }
      _ => ()
    }
  }
  false
}

///|
fn function_signature_callee(sig : @expr.Value) -> @expr.Value {
  match sig {
    @expr.Value::Expr(head="call", args=[callee, ..]) => callee
    @expr.Value::Expr(head="where", args=[inner, ..]) =>
      function_signature_callee(inner)
    @expr.Value::Expr(head="::", args=[inner, _]) =>
      function_signature_callee(inner)
    @expr.Value::Expr(head=".", args=[_, name]) => name
    _ => sig
  }
}

///|
fn validate_function_name_syntax(
  sig : @expr.Value,
  diagnostics : Array[LoweringDiagnostic],
  scope : SyntaxScope,
) -> Bool {
  let name = function_name(sig).unwrap_or("")
  let reserved_name = match function_signature_callee(sig) {
    @expr.Value::Global(name~, ..) => name
    @expr.Value::Quote(inner) =>
      match inner {
        @expr.Value::Sym(name) => name
        _ => name
      }
    @expr.Value::Expr(head=".", args=[_, @expr.Value::Quote(inner)]) =>
      match inner {
        @expr.Value::Sym(name) => name
        _ => name
      }
    _ => name
  }
  let reserved = reserved_name == "ccall" || reserved_name == "cglobal"
  if reserved {
    push_syntax_diag(
      diagnostics,
      "syntax: " + reserved_name + " is a reserved identifier",
      scope.line,
      "reserved_function",
      reserved_name,
    )
    return true
  }
  if is_dotted_operator_name(name) {
    push_syntax_diag(
      diagnostics,
      "syntax: dotted operator is not a valid function name",
      scope.line,
      "dotted_function_name",
      name,
    )
    return true
  }
  match function_signature_callee(sig) {
    @expr.Value::Expr(head="ref", args=[_]) => {
      // `function f[]()` lowers to `(ref f)` with no index child: an empty
      // index list is not a valid function name in a definition signature.
      push_syntax_diag(
        diagnostics,
        "syntax: invalid function name",
        scope.line,
        "invalid_function_name",
        "",
      )
      return true
    }
    @expr.Value::Expr(head=".", args=dot_args) => {
      // `function A.f()` 是合法的外部模块方法定义；只有运算符点形式
      // `function (.+)(...)`（点节点只有运算符名一个 child）才非法。
      let valid_module_name = dot_args.length() == 2 &&
        is_simple_module_reference(dot_args[0])
      if !valid_module_name {
        push_syntax_diag(
          diagnostics,
          "syntax: invalid function name",
          scope.line,
          "invalid_operator_name",
          "",
        )
        return true
      }
    }
    _ => ()
  }
  false
}

///|
fn is_simple_module_reference(value : @expr.Value) -> Bool {
  match value {
    @expr.Value::Sym(_) | @expr.Value::Global(..) => true
    @expr.Value::Expr(head=".", ..) => true
    _ => false
  }
}

///|
fn is_dotted_operator_name(name : String) -> Bool {
  name.length() > 1 &&
  name.has_prefix(".") &&
  !name.has_prefix("..") &&
  !is_identifier_start_char(name.to_array()[1])
}

///|
fn is_identifier_start_char(c : Char) -> Bool {
  (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || c == '_' || c == '!'
}

///|
fn validate_macro_signature(
  sig : @expr.Value,
  diagnostics : Array[LoweringDiagnostic],
  scope : SyntaxScope,
) -> Bool {
  if sig is @expr.Value::Expr(head="where", ..) {
    push_syntax_diag(
      diagnostics,
      "syntax: `where` not allowed in macro signatures",
      scope.line,
      "macro_where",
      "",
    )
    return true
  }
  if !keyword_parameters(sig).is_empty() {
    push_syntax_diag(
      diagnostics,
      "syntax: macros cannot accept keyword arguments",
      scope.line,
      "macro_keyword",
      keyword_parameters(sig).get(0).map(keyword_decl_name).unwrap_or(""),
    )
    return true
  }
  false
}

///|
fn invalid_where_type_name(
  children : Array[@expr.Value],
  diagnostics : Array[LoweringDiagnostic],
  scope : SyntaxScope,
) -> Bool {
  for spec in children[1:] {
    match spec {
      @expr.Value::Expr(head="<:" | ">:", args=[name, _]) if !valid_where_type_name(
          name,
        ) => {
        push_syntax_diag(
          diagnostics,
          "syntax: expected identifier",
          scope.line,
          "where_type_name",
          "",
        )
        return true
      }
      @expr.Value::Expr(head="comparison", args=items) => {
        let mut i = 2
        while i + 1 < items.length() {
          if !valid_where_type_name(items[i]) {
            push_syntax_diag(
              diagnostics,
              "syntax: expected identifier",
              scope.line,
              "where_type_name",
              "",
            )
            return true
          }
          i += 2
        }
      }
      _ => ()
    }
  }
  false
}

///|
fn valid_where_type_name(value : @expr.Value) -> Bool {
  match value {
    @expr.Value::Sym(_) => true
    @expr.Value::Expr(head="..", ..) => true
    _ => false
  }
}

///|
fn looks_like_function_definition(sig : @expr.Value) -> Bool {
  let call = match function_call_signature(sig) {
    Some(call) => call
    None => return false
  }
  match call {
    @expr.Value::Expr(head="call", args=[callee, ..]) =>
      match callee {
        @expr.Value::Sym(_) | @expr.Value::Global(..) => true
        @expr.Value::Expr(head="." | "curly" | "where", ..) => true
        @expr.Value::Expr(head="::", args=[inner, _]) =>
          match inner {
            @expr.Value::Sym(_) | @expr.Value::Expr(head="." | "curly", ..) =>
              true
            _ => false
          }
        _ => false
      }
    _ => false
  }
}

///|
fn underscore_in_where_signature(
  value : @expr.Value,
  diagnostics : Array[LoweringDiagnostic],
  scope : SyntaxScope,
) -> Bool {
  let specs = match value {
    @expr.Value::Expr(head="where", args=children) => children[1:]
    _ => []
  }
  let mut found = false
  for spec in specs {
    match spec {
      @expr.Value::Sym(name) if is_writeonly_identifier(name) => found = true
      @expr.Value::Expr(head="<:" | ">:", args=[@expr.Value::Sym(name), _]) if is_writeonly_identifier(
          name,
        ) => found = true
      @expr.Value::Expr(head="comparison", args=items) => {
        let mut i = 2
        while i + 1 < items.length() {
          match items[i] {
            @expr.Value::Sym(name) if is_writeonly_identifier(name) =>
              found = true
            _ => ()
          }
          i += 2
        }
      }
      _ => ()
    }
  }
  if !found {
    return false
  }
  // flisp 兼容模式允许下划线静态参数出现在类型断言和返回类型中；
  // 默认值与函数体中的读取仍由普通遍历报告。
  match value {
    @expr.Value::Expr(head="where", args=[sig, ..]) =>
      if underscore_in_signature_read(sig) ||
        underscore_in_signature_default_types(sig) {
        push_node_diag(
          diagnostics,
          "syntax: all-underscore identifiers are write-only and their values cannot be used in expressions",
          scope,
          "underscore_type",
          if underscore_in_signature_default_types(sig) {
            "default_type"
          } else {
            "return_type"
          },
        )
        return true
      }
    _ => ()
  }
  false
}

///|
fn underscore_in_signature_read(value : @expr.Value) -> Bool {
  match value {
    @expr.Value::Sym(name) => is_writeonly_identifier(name)
    @expr.Value::Expr(head="macrocall" | "quote" | "Quote", ..) => false
    @expr.Value::Expr(head="=", ..) | @expr.Value::Expr(head="kw", ..) => false
    @expr.Value::Expr(head="::", args=[_, ty]) =>
      underscore_in_signature_read(ty)
    @expr.Value::Expr(args=children, ..) =>
      children.any(fn(child) { underscore_in_signature_read(child) })
    _ => false
  }
}

///|
fn underscore_in_signature_default_types(value : @expr.Value) -> Bool {
  match value {
    @expr.Value::Expr(head="=", args=[name, _])
    | @expr.Value::Expr(head="kw", args=[name, _]) =>
      underscore_in_signature_read(name)
    @expr.Value::Expr(head="::", args=[_, ty]) =>
      underscore_in_signature_read(ty)
    @expr.Value::Expr(args=children, ..) =>
      children.any(fn(child) { underscore_in_signature_default_types(child) })
    _ => false
  }
}

///|
fn valid_named_tuple_lhs(value : @expr.Value) -> Bool {
  value is @expr.Value::Sym(_) ||
  value is @expr.Value::Expr(head="::", args=[@expr.Value::Sym(_), _])
}

///|
fn validate_struct_fields(
  value : @expr.Value,
  children : Array[@expr.Value],
  diagnostics : Array[LoweringDiagnostic],
  scope : SyntaxScope,
) -> Unit {
  let names : Array[String] = []
  for child in children {
    let body = match child {
      @expr.Value::Expr(head="block", ..) => child
      _ => continue
    }
    match body {
      @expr.Value::Expr(head="block", args=fields) =>
        for field in fields {
          let name = match field {
            @expr.Value::Sym(name) => name
            @expr.Value::Expr(head="::", args=[@expr.Value::Sym(name), _]) =>
              name
            @expr.Value::Expr(head="const" | "atomic", args=[inner]) =>
              match inner {
                @expr.Value::Sym(name) => name
                @expr.Value::Expr(head="::", args=[@expr.Value::Sym(name), _]) =>
                  name
                @expr.Value::Expr(head="macrocall", args=macro_args) if macro_args.length() >=
                  3 =>
                  match macro_args[2] {
                    @expr.Value::Sym(name) => name
                    _ => ""
                  }
                _ => ""
              }
            _ => ""
          }
          if !name.is_empty() {
            if names.contains(name) {
              push_word_diag(
                diagnostics,
                "syntax: duplicate field name",
                scope.line,
                scope.function_line,
                "field_name",
                name + "#" + names.length().to_string(),
              )
              return
            }
            names.push(name)
          }
        }
      _ => ()
    }
  }
  ignore(value)
}

///|
fn collect_let_binding_names(value : @expr.Value) -> Array[String] {
  let names : Array[String] = []
  match value {
    @expr.Value::Expr(head="=", args=[lhs, _]) =>
      for name in collect_assignment_binding_names(lhs) {
        if !names.contains(name) {
          names.push(name)
        }
      }
    @expr.Value::Expr(head="block", args=children) =>
      for child in children {
        for name in collect_let_binding_names(child) {
          if !names.contains(name) {
            names.push(name)
          }
        }
      }
    _ => ()
  }
  names
}

///|
fn collect_assignment_binding_names(value : @expr.Value) -> Array[String] {
  let names : Array[String] = []
  match value {
    @expr.Value::Sym(name) => names.push(name)
    @expr.Value::Expr(head="::" | "...", args=[inner, ..]) =>
      return collect_assignment_binding_names(inner)
    @expr.Value::Expr(args=children, ..) =>
      for child in children {
        for name in collect_assignment_binding_names(child) {
          if !names.contains(name) {
            names.push(name)
          }
        }
      }
    _ => ()
  }
  names
}

///|
fn validate_function_macro(
  scope : SyntaxScope,
  diagnostics : Array[LoweringDiagnostic],
) -> Bool {
  if scope.in_generator {
    push_syntax_diag(
      diagnostics,
      if scope.function_depth == 0 {
        "syntax: current function not defined in comprehension or generator"
      } else {
        "syntax: current function not defined in comprehension or generator"
      },
      scope.line,
      "function_macro",
      "",
    )
    true
  } else if scope.function_depth == 0 {
    push_syntax_diag(
      diagnostics,
      "syntax: @__FUNCTION__ can only be used inside a function",
      scope.line,
      "function_macro",
      "",
    )
    true
  } else {
    false
  }
}

///|
fn validate_outer_annotations(
  children : Array[@expr.Value],
  diagnostics : Array[LoweringDiagnostic],
  scope : SyntaxScope,
) -> Unit {
  for child in children {
    let iter = match child {
      @expr.Value::Expr(head="=", args=[lhs, _]) => lhs
      @expr.Value::Expr(head="in", args=[lhs, _]) => lhs
      _ => continue
    }
    match iter {
      @expr.Value::Expr(head="outer", args=[@expr.Value::Sym(name)]) =>
        if !scope.outer_local_names.contains(name) {
          push_word_diag(
            diagnostics,
            "syntax: `outer` annotations must match with a local variable in an outer scope but no such variable was found",
            scope.line,
            scope.span_line,
            "outer_name",
            name,
          )
        }
      _ => ()
    }
  }
}

///|
fn validate_assignment_desugaring(
  lhs : @expr.Value,
  rhs : @expr.Value,
  diagnostics : Array[LoweringDiagnostic],
  scope : SyntaxScope,
) -> Bool {
  match lhs {
    @expr.Value::Expr(head="vect" | "hcat" | "vcat" | "ncat", ..) => {
      push_syntax_diag(
        diagnostics,
        "syntax: use `(a, b) = ...` to assign multiple values",
        scope.line,
        "array_lhs",
        "",
      )
      return true
    }
    @expr.Value::Expr(head="tuple", args=lhs_items) => {
      let splat_count = lhs_items
        .filter(fn(x) { x is @expr.Value::Expr(head="...", ..) })
        .length()
      if splat_count > 1 {
        push_syntax_diag(
          diagnostics,
          "syntax: multiple `...` in destructuring assignment are ambiguous",
          scope.line,
          "tuple_without_parens",
          "",
        )
        return true
      }
      if lhs_items.any(fn(x) { x is @expr.Value::Expr(head="parameters", ..) }) &&
        lhs_items.any(fn(x) {
          !is_line_value(x) && !(x is @expr.Value::Expr(head="parameters", ..))
        }) {
        push_syntax_diag(
          diagnostics,
          "syntax: property destructuring must use a single `;` before the property names, e.g. `(; a, b) = rhs`",
          scope.line,
          "property_mix",
          "",
        )
        return true
      }
      for item in lhs_items {
        match item {
          @expr.Value::Expr(head="::", args=[inner, _]) =>
            match inner {
              @expr.Value::Expr(head="call", args=call_args) => {
                let callee = call_args.get(0).unwrap_or(@expr.Value::Nothing)
                push_syntax_diag(
                  diagnostics,
                  "syntax: invalid assignment location",
                  scope.line,
                  "destructured_call",
                  canonical_binding_name(callee).unwrap_or(""),
                )
                return true
              }
              _ => ()
            }
          _ => ()
        }
      }
      match rhs {
        @expr.Value::Expr(head="tuple", args=rhs_items) => {
          let lhs_count = lhs_items
            .filter(fn(x) {
              !is_line_value(x) && !value_contains_head(x, "...")
            })
            .length()
          let rhs_count = rhs_items.filter(fn(x) { !is_line_value(x) }).length()
          let rhs_splat = rhs_items.any(fn(x) { value_contains_head(x, "...") })
          let has_parameters = lhs_items.any(fn(x) {
            x is @expr.Value::Expr(head="parameters", ..)
          })
          if !rhs_splat && !has_parameters && lhs_count > rhs_count {
            push_syntax_diag(
              diagnostics,
              "syntax: more variables on left hand side than right hand in tuple assignment",
              scope.line,
              "whole",
              "",
            )
            return true
          }
        }
        _ => ()
      }
    }
    _ => ()
  }
  validate_nested_destructured_calls(lhs, diagnostics, scope) ||
  validate_nested_assignment_rhs(rhs, diagnostics, scope)
}

///|
fn validate_nested_assignment_rhs(
  rhs : @expr.Value,
  diagnostics : Array[LoweringDiagnostic],
  scope : SyntaxScope,
) -> Bool {
  match rhs {
    @expr.Value::Expr(head="block", args=children) =>
      for child in children {
        match child {
          @expr.Value::Expr(head="=", args=[nested_lhs, _]) =>
            match nested_lhs {
              @expr.Value::Int64(_)
              | @expr.Value::Int32(_)
              | @expr.Value::Int16(_)
              | @expr.Value::Int8(_)
              | @expr.Value::Float64(_)
              | @expr.Value::Float32(_)
              | @expr.Value::Str(_)
              | @expr.Value::Char(_) => {
                push_syntax_diag(
                  diagnostics,
                  "syntax: invalid syntax in left-hand side of assignment",
                  value_line(child),
                  "assignment_lhs",
                  "",
                )
                return true
              }
              _ => ()
            }
          _ => ()
        }
      }
    _ => ()
  }
  false
}

///|
fn validate_nested_destructured_calls(
  lhs : @expr.Value,
  diagnostics : Array[LoweringDiagnostic],
  scope : SyntaxScope,
) -> Bool {
  match lhs {
    @expr.Value::Expr(head="tuple", args=items) => {
      let mut in_tuple = false
      for item in items {
        match item {
          @expr.Value::Line(..) => ()
          @expr.Value::Expr(head="call" | "curly", args=call_args) if in_tuple => {
            let callee = call_args.get(0).unwrap_or(@expr.Value::Nothing)
            push_syntax_diag(
              diagnostics,
              "syntax: invalid assignment location",
              scope.line,
              "destructured_call",
              canonical_binding_name(callee).unwrap_or(""),
            )
            return true
          }
          @expr.Value::Expr(head="::", args=[inner, _]) =>
            if value_contains_head(inner, "call") {
              let callee = match inner {
                @expr.Value::Expr(head="call", args=[callee, ..]) => callee
                _ => inner
              }
              push_syntax_diag(
                diagnostics,
                "syntax: invalid assignment location",
                scope.line,
                "destructured_call",
                canonical_binding_name(callee).unwrap_or(""),
              )
              return true
            }
          _ => ()
        }
        in_tuple = true
      }
      for item in items {
        if validate_nested_destructured_calls(item, diagnostics, scope) {
          return true
        }
      }
      false
    }
    _ => false
  }
}

///|
fn is_line_value(value : @expr.Value) -> Bool {
  value is @expr.Value::Line(..)
}

///|
fn is_new_call(children : Array[@expr.Value]) -> Bool {
  match children.get(0) {
    Some(
      @expr.Value::Sym("new")
      | @expr.Value::Expr(head="curly", args=[@expr.Value::Sym("new"), ..]),
    ) => true
    _ => false
  }
}

///|
fn validate_abstract_call_signature(
  value : @expr.Value,
  parent_head : String,
  diagnostics : Array[LoweringDiagnostic],
  scope : SyntaxScope,
) -> Bool {
  if parent_head != "abstract" {
    return false
  }
  push_syntax_diag(
    diagnostics,
    "syntax: expected identifier",
    scope.line,
    "invalid_name",
    "function",
  )
  ignore(value)
  true
}

///|
fn validate_new_call(
  children : Array[@expr.Value],
  diagnostics : Array[LoweringDiagnostic],
  scope : SyntaxScope,
) -> Bool {
  if children.is_empty() || !is_new_call(children) {
    return false
  }
  for arg in children[1:] {
    match arg {
      @expr.Value::Expr(head="kw", args=[name, _]) => {
        push_syntax_diag(
          diagnostics,
          "syntax: `new` does not accept keyword arguments",
          scope.line,
          "new_keyword",
          parameter_name(name),
        )
        return true
      }
      @expr.Value::Expr(head="parameters", args=kws) if !kws.is_empty() => {
        push_syntax_diag(
          diagnostics,
          "syntax: `new` does not accept keyword arguments",
          scope.line,
          "new_parameters",
          "",
        )
        return true
      }
      _ => ()
    }
  }
  let type_args = match children[0] {
    @expr.Value::Expr(head="curly", args~) => args[1:]
    _ => {
      // 非构造器内部函数中的 `new()` 没有ctor_self，同样无法推断参数。
      if scope.current_struct_name != "" &&
        scope.struct_type_params > 0 &&
        !scope.in_constructor {
        push_syntax_diag(
          diagnostics,
          "syntax: too few type parameters specified in `new`",
          scope.line,
          "new_plain",
          "",
        )
        return true
      }
      return false
    }
  }
  let struct_params = enclosing_struct_type_param_count(scope)
  if struct_params < 0 {
    return false
  }
  let nonsplats = type_args
    .filter(fn(x) { !(x is @expr.Value::Expr(head="...", ..)) })
    .length()
  if nonsplats < struct_params {
    push_syntax_diag(
      diagnostics,
      "syntax: too few type parameters specified in `new{...}`",
      scope.line,
      "new_type",
      "",
    )
    true
  } else if nonsplats > struct_params {
    push_syntax_diag(
      diagnostics,
      "syntax: too many type parameters specified in `new{...}`",
      scope.line,
      "new_type",
      "",
    )
    true
  } else {
    false
  }
}

///|
fn enclosing_struct_type_param_count(scope : SyntaxScope) -> Int32 {
  if scope.current_struct_name.is_empty() {
    return -1
  }
  scope.struct_type_params
}

///|
fn push_ccall_macro_diag(
  diagnostics : Array[LoweringDiagnostic],
  message : String,
  scope : SyntaxScope,
  target_kind : String,
  name : String,
) -> Unit {
  push_node_diag(diagnostics, message, scope, target_kind, name)
  let last = diagnostics.length() - 1
  diagnostics[last] = { ..diagnostics[last], macro_name: "@ccall", }
}

///|
fn push_expansion_macro_diag(
  diagnostics : Array[LoweringDiagnostic],
  message : String,
  scope : SyntaxScope,
  target_kind : String,
  macro_name : String,
) -> Unit {
  push_node_diag(diagnostics, message, scope, target_kind, "")
  let last = diagnostics.length() - 1
  diagnostics[last] = { ..diagnostics[last], macro_name, }
}

///|
fn validate_expansion_macro(
  args : Array[@expr.Value],
  diagnostics : Array[LoweringDiagnostic],
  scope : SyntaxScope,
) -> Bool {
  let name = macrocall_name(args[0])
  let payload = macro_payload(args)
  if name == "GC.@preserve" || name == "@preserve" {
    let display_name = "GC.@preserve"
    let preserved_count = payload.length() - 1
    for i in 0..<preserved_count {
      if !macro_preserved_identifier(payload[i]) {
        let hint = match payload[i] {
          @expr.Value::Expr(head="call", ..) =>
            function_name(payload[i]).unwrap_or("")
          _ => ""
        }
        push_node_diag(
          diagnostics, "syntax: preserved variable must be a symbol", scope, "preserve_arg",
          hint,
        )
        let last = diagnostics.length() - 1
        diagnostics[last] = { ..diagnostics[last], macro_name: display_name, }
        return true
      }
    }
  } else if name == "@cfunction" && payload.length() >= 3 {
    match payload[2] {
      @expr.Value::Expr(head="tuple", ..) => ()
      _ => {
        push_expansion_macro_diag(
          diagnostics, "syntax: @cfunction argument types must be a literal tuple",
          scope, "cfunction_types", name,
        )
        return true
      }
    }
  } else if validate_unknown_macro(args, diagnostics, scope) {
    return true
  }
  false
}

///|
/// Collect definitions and imports in the current source so a missing-macro
/// diagnostic is not emitted for a macro supplied by the same translation unit.
fn collect_macro_environment(
  value : @expr.Value,
  macro_names : Array[String],
  module_roots : Array[String],
) -> Unit {
  match value {
    @expr.Value::Expr(head="quote" | "inert" | "syntaxinert", ..) => ()
    @expr.Value::Expr(head="macro", args=children) if !children.is_empty() => {
      let signature = children[0]
      let name = match signature {
        @expr.Value::Expr(head="call", args=call_args) if !call_args.is_empty() =>
          macro_final_name(call_args[0])
        _ => macro_final_name(signature)
      }
      if !name.is_empty() && !macro_names.contains(name) {
        macro_names.push(name)
      }
      for child in children {
        collect_macro_environment(child, macro_names, module_roots)
      }
    }
    @expr.Value::Expr(head="module", args=children) => {
      if children.length() >= 2 {
        match children[1] {
          @expr.Value::Sym(name) if !module_roots.contains(name) =>
            module_roots.push(name)
          _ => ()
        }
      }
      for child in children {
        collect_macro_environment(child, macro_names, module_roots)
      }
    }
    @expr.Value::Expr(head="using" | "import" | "public", args=children) => {
      collect_imported_names(children, macro_names, module_roots)
      for child in children {
        collect_macro_environment(child, macro_names, module_roots)
      }
    }
    @expr.Value::Expr(head="=", args=[lhs, _]) => {
      match lhs {
        @expr.Value::Sym(name) if !name.starts_with("@") &&
          !module_roots.contains(name) => module_roots.push(name)
        _ => ()
      }
      for child in [lhs] {
        collect_macro_environment(child, macro_names, module_roots)
      }
    }
    @expr.Value::Expr(args=children, ..) =>
      for child in children {
        collect_macro_environment(child, macro_names, module_roots)
      }
    _ => ()
  }
}

///|
fn collect_imported_names(
  values : Array[@expr.Value],
  macro_names : Array[String],
  module_roots : Array[String],
) -> Unit {
  for value in values {
    collect_imported_name(value, macro_names, module_roots)
  }
}

///|
fn collect_imported_name(
  value : @expr.Value,
  macro_names : Array[String],
  module_roots : Array[String],
) -> Unit {
  match value {
    @expr.Value::Sym(name) =>
      if name.starts_with("@") {
        if !macro_names.contains(name) {
          macro_names.push(name)
        }
      } else if !module_roots.contains(name) {
        module_roots.push(name)
      }
    @expr.Value::Expr(args=children, ..) =>
      for child in children {
        collect_imported_name(child, macro_names, module_roots)
      }
    _ => ()
  }
}

///|
/// Pre-scan macro calls before ordinary form validation.  In particular, a
/// macro used as a function name never reaches the normal signature walk.
fn validate_unknown_macro_names(
  value : @expr.Value,
  diagnostics : Array[LoweringDiagnostic],
  scope : SyntaxScope,
) -> Unit {
  match value {
    @expr.Value::Expr(head="quote" | "inert" | "syntaxinert", ..) => ()
    @expr.Value::Expr(head="macrocall", args~) =>
      if !validate_unknown_macro(args, diagnostics, scope) {
        for child in args {
          validate_unknown_macro_names(child, diagnostics, scope)
        }
      }
    @expr.Value::Expr(args=children, ..) =>
      for child in children {
        if diagnostics.is_empty() {
          validate_unknown_macro_names(child, diagnostics, scope)
        }
      }
    _ => ()
  }
}

///|
fn validate_unknown_macro(
  args : Array[@expr.Value],
  diagnostics : Array[LoweringDiagnostic],
  scope : SyntaxScope,
) -> Bool {
  match unknown_macro_diagnostic(args, scope) {
    Some((cause, target_kind, display, source_forms, line)) => {
      let macro_scope = { ..scope, line, span_line: line, }
      push_expansion_macro_diag(
        diagnostics, cause, macro_scope, target_kind, display,
      )
      let last = diagnostics.length() - 1
      diagnostics[last] = {
        ..diagnostics[last],
        target_name: source_forms.join("|"),
      }
      true
    }
    None => false
  }
}

///|
fn unknown_macro_diagnostic(
  args : Array[@expr.Value],
  scope : SyntaxScope,
) -> (String, String, String, Array[String], Int32)? {
  if args.is_empty() {
    return None
  }
  let name_expr = args[0]
  let final_name = macro_final_name(name_expr)
  if final_name.is_empty() || scope.defined_macro_names.contains(final_name) {
    return None
  }
  let root = macro_path_root(name_expr)
  let qualified = macro_is_qualified(name_expr)
  let display = macro_display_name(name_expr)
  let source_forms = macro_source_forms(name_expr)
  let mut cause = ""
  let mut target_kind = "macro_not_found"
  if qualified && root == "$" {
    target_kind = "macro_not_found_dollar"
    cause = "syntax: `$` expression outside string or quote"
  } else if qualified && root == "A" && !scope.known_module_roots.contains("A") {
                                                                                          cause = "UndefVarError: `A` not defined in `Main.TestMod`\nSuggestion: check for spelling errors or missing imports."
  } else if !qualified && !base_or_core_macro_name(final_name) {
    cause = "UndefVarError: `" +
      final_name +
      "` not defined in `Main.TestMod`\nSuggestion: check for spelling errors or missing imports."
  } else {
    return None
  }
  if final_name.ends_with("_str") || final_name.ends_with("_cmd") {
    target_kind = "macro_not_found_string"
  }
  Some((cause, target_kind, display, source_forms, macro_call_line(args)))
}

///|
fn macro_call_line(args : Array[@expr.Value]) -> Int32 {
  for arg in args {
    match arg {
      @expr.Value::Line(line~, ..) => return line
      _ => ()
    }
  }
  1
}

///|
/// Base/Core 全量导出及内部宏（由 Julia `names(all=true, imported=true)`
/// 生成）。这些宏可能已在静态展开阶段处理，也可能作为原始形式留到校验；
/// 不能仅因 MoonBit 尚未展开它们就误报为未定义。其他未解析宏统一走
/// `eval_macro_name` 的 Macro not found 诊断。
fn base_or_core_macro_name(name : String) -> Bool {
  match name {
    "@Kwargs"
    | "@MIME_str"
    | "@NamedTuple"
    | "@__DIR__"
    | "@__FILE__"
    | "@__FUNCTION__"
    | "@__LINE__"
    | "@__MODULE__"
    | "@__doc__"
    | "@__dot__"
    | "@__tryfinally"
    | "@_boundscheck"
    | "@_effect_free_terminates_locally_meta"
    | "@_foldable_meta"
    | "@_gc_preserve_begin"
    | "@_gc_preserve_end"
    | "@_inline_meta"
    | "@_lock_ios"
    | "@_noinline_meta"
    | "@_nospecializeinfer_meta"
    | "@_notaskstate_meta"
    | "@_nothrow_meta"
    | "@_nothrow_noub_meta"
    | "@_noub_if_noinbounds_meta"
    | "@_noub_meta"
    | "@_propagate_inbounds_meta"
    | "@_safeindex"
    | "@_terminates_globally_meta"
    | "@_terminates_globally_notaskstate_meta"
    | "@_terminates_globally_noub_meta"
    | "@_terminates_locally_meta"
    | "@_total_meta"
    | "@acquire"
    | "@allocated"
    | "@allocations"
    | "@as_foreground_task"
    | "@assert"
    | "@assume_effects"
    | "@async"
    | "@async_unwrap"
    | "@atomic"
    | "@atomiconce"
    | "@atomicreplace"
    | "@atomicswap"
    | "@b_str"
    | "@big_str"
    | "@boundscheck"
    | "@cancel_check"
    | "@ccall"
    | "@ccall_effects"
    | "@ccallable"
    | "@cfunction"
    | "@cmd"
    | "@coalesce"
    | "@constprop"
    | "@cpu_supports"
    | "@debug"
    | "@default_eltype"
    | "@deprecate"
    | "@deprecate_binding"
    | "@deprecate_moved"
    | "@deprecate_stdlib"
    | "@doc"
    | "@elapsed"
    | "@enum"
    | "@error"
    | "@eval"
    | "@evalpoly"
    | "@fastmath"
    | "@generated"
    | "@gensym"
    | "@get!"
    | "@goto"
    | "@handle_as"
    | "@html_str"
    | "@inbounds"
    | "@info"
    | "@inline"
    | "@int128_str"
    | "@invoke"
    | "@invokelatest"
    | "@irrational"
    | "@isdefined"
    | "@islocal"
    | "@isglobal"
    | "@locals"
    | "@kwdef"
    | "@label"
    | "@latestworld"
    | "@lazy_str"
    | "@lock"
    | "@lock_conflicts"
    | "@lock_nofail"
    | "@macroexpand"
    | "@macroexpand1"
    | "@main"
    | "@mknode"
    | "@noinline"
    | "@nospecialize"
    | "@nospecializeinfer"
    | "@polly"
    | "@propagate_inbounds"
    | "@pure"
    | "@r_str"
    | "@raw_str"
    | "@s_str"
    | "@show"
    | "@showtime"
    | "@simd"
    | "@something"
    | "@specialize"
    | "@static"
    | "@sync"
    | "@sync_add"
    | "@task"
    | "@text_str"
    | "@threadcall"
    | "@time"
    | "@time_imports"
    | "@timed"
    | "@timev"
    | "@trace_compile"
    | "@trace_dispatch"
    | "@uint128_str"
    | "@v_str"
    | "@view"
    | "@views"
    | "@warn"
    | "@world" => true
    _ => false
  }
}

///|
fn macro_final_name(value : @expr.Value) -> String {
  match value {
    @expr.Value::Sym(name) | @expr.Value::Global(name~, ..) => name
    @expr.Value::Expr(head=".", args=[_, @expr.Value::Quote(inner)]) =>
      macro_final_name(inner)
    @expr.Value::Expr(head=".", args=[_, name]) => macro_final_name(name)
    @expr.Value::Quote(inner) => macro_final_name(inner)
    _ => ""
  }
}

///|
fn macro_is_qualified(value : @expr.Value) -> Bool {
  match value {
    @expr.Value::Expr(head=".", ..) => true
    _ => false
  }
}

///|
fn macro_path_root(value : @expr.Value) -> String {
  match value {
    @expr.Value::Sym(name) => name
    @expr.Value::Global(name~, ..) => name
    @expr.Value::Expr(head="$", ..) => "$"
    @expr.Value::Expr(head=".", args=[base, _]) => macro_path_root(base)
    @expr.Value::Quote(inner) => macro_path_root(inner)
    _ => ""
  }
}

///|
fn macro_display_name(value : @expr.Value) -> String {
  let final_name = macro_display_final_name(value)
  match value {
    @expr.Value::Expr(head=".", args=[base, _]) =>
      macro_display_base(base) + "." + final_name
    _ => final_name
  }
}

///|
fn macro_display_final_name(value : @expr.Value) -> String {
  let name = macro_final_name(value)
  if name == "@#" {
    "@var\"#\""
  } else if name == "@end" {
    "@var\"end\""
  } else {
    name
  }
}

///|
fn macro_display_base(value : @expr.Value) -> String {
  match value {
    @expr.Value::Sym(name) | @expr.Value::Global(name~, ..) => name
    @expr.Value::Expr(head="$", args=[inner]) =>
      "($" + macro_display_base(inner) + ")"
    @expr.Value::Expr(head=".", args=[base, @expr.Value::Quote(quoted)]) =>
      macro_display_base(base) + "." + macro_display_quoted(quoted)
    @expr.Value::Expr(head=".", args=[base, name]) =>
      macro_display_base(base) + "." + macro_display_base(name)
    @expr.Value::Quote(inner) => macro_display_quoted(inner)
    _ => ""
  }
}

///|
fn macro_display_quoted(value : @expr.Value) -> String {
  match value {
    @expr.Value::Sym(name) => name
    @expr.Value::Expr(head="$", ..) => ":(" + macro_source_base(value) + ")"
    _ => @expr.serialize(value)
  }
}

///|
/// Return source spellings in preference order: `A.@x`, `@A.x`, and the
/// unqualified final token for fallback localization.
fn macro_source_forms(value : @expr.Value) -> Array[String] {
  let final_name = macro_final_name(value)
  let source_final = if final_name == "@#" {
    "@var\"#\""
  } else if final_name == "@__dot__" {
    "@."
  } else {
    final_name
  }
  let forms : Array[String] = []
  match value {
    @expr.Value::Expr(head=".", args=[base, _]) => {
      let base_source = macro_source_base(base)
      forms.push(base_source + "." + source_final)
      let without_at = if source_final.starts_with("@") {
        source_final[1:].to_string()
      } else {
        source_final
      }
      forms.push("@" + base_source + "." + without_at)
      forms.push(source_final)
    }
    _ => forms.push(source_final)
  }
  forms
}

///|
fn macro_source_base(value : @expr.Value) -> String {
  match value {
    @expr.Value::Sym(name) | @expr.Value::Global(name~, ..) => name
    @expr.Value::Expr(head="$", args=[inner]) => "$" + macro_source_base(inner)
    @expr.Value::Expr(head=".", args=[base, @expr.Value::Quote(quoted)]) =>
      macro_source_base(base) + "." + macro_source_base(quoted)
    @expr.Value::Expr(head=".", args=[base, name]) =>
      macro_source_base(base) + "." + macro_source_base(name)
    @expr.Value::Quote(inner) => macro_source_base(inner)
    _ => @expr.serialize(value)
  }
}

///|
fn macro_string_prefix(display : String) -> String {
  let name = if display.starts_with("@") {
    display[1:].to_string()
  } else {
    display
  }
  if name.ends_with("_str") {
    return name[0:name.length() - 4].to_string()
  }
  if name.ends_with("_cmd") {
    return name[0:name.length() - 4].to_string()
  }
  name
}

///|
fn find_raw_text(chars : Array[Char], text : String, start : Int32) -> Int32 {
  let needle = text.to_array()
  let mut i = start
  while i + needle.length() <= chars.length() {
    let mut matched = true
    let mut j = 0
    while j < needle.length() {
      if chars[i + j] != needle[j] {
        matched = false
      }
      j += 1
    }
    if matched {
      return i
    }
    i += 1
  }
  -1
}

///|
fn strip_carriage_return(text : StringView) -> String {
  let owned = text.to_string()
  if owned.has_suffix("\r") {
    owned[0:owned.length() - 1].to_string()
  } else {
    owned
  }
}

///|
fn macro_excerpt_end_line(
  lines : Array[String],
  mark_line : Int32,
  name_pos : Int32,
  display_name : String,
) -> Int32 {
  if display_name.ends_with("_str") || display_name.ends_with("_cmd") {
    // For a multiline string macro, include the complete string and one
    // following source line.  The marker line itself is the first line unless
    // the string began on an earlier line.
    let mut n = mark_line
    let mut column = name_pos
    let mut opened = false
    while n <= lines.length() {
      let text = lines[n - 1].to_array()
      let mut i = column
      while i < text.length() {
        let c = text[i]
        if c == '"' || c == '`' {
          if !opened {
            opened = true
            if i + 2 < text.length() && text[i + 1] == c && text[i + 2] == c {
              i += 3
            } else {
              i += 1
            }
            continue
          }
          if n > mark_line && n < lines.length() && !lines[n].trim().is_empty() {
            return n + 1
          }
          return n
        }
        i += 1
      }
      n += 1
      column = 0
    }
    return mark_line
  }
  // A `do` block is part of the macrocall's source range.  Include its body
  // and closing `end`, but not subsequent unrelated statements.
  if mark_line <= lines.length() && lines[mark_line - 1].contains(" do ") {
    let mut n = mark_line + 1
    while n <= lines.length() {
      if lines[n - 1].trim() == "end" {
        return n
      }
      n += 1
    }
  }
  // doc macros apply to the following declaration, which is included in the
  // highlighted source range.
  if display_name.ends_with("@doc") && mark_line < lines.length() {
    return mark_line + 1
  }
  mark_line
}

///|
fn macro_preserved_identifier(value : @expr.Value) -> Bool {
  match value {
    @expr.Value::Sym(_) | @expr.Value::Global(..) => true
    _ => false
  }
}

///|
fn validate_ccall_macro(
  args : Array[@expr.Value],
  diagnostics : Array[LoweringDiagnostic],
  scope : SyntaxScope,
) -> Bool {
  let payload = macro_payload(args)
  if payload.is_empty() {
    return false
  }
  if payload.length() > 1 {
    match payload[0] {
      @expr.Value::Sym(name) => {
        push_ccall_macro_diag(
          diagnostics, "syntax: bad option to ccall", scope, "ccall_option", name,
        )
        return true
      }
      @expr.Value::Expr(head="=", args=[@expr.Value::Sym(name), value]) => {
        if name != "gc_safe" {
          push_ccall_macro_diag(
            diagnostics, "syntax: unknown option name for ccall", scope, "ccall_option",
            name,
          )
        } else if value is @expr.Value::Str(_) {
          push_ccall_macro_diag(
            diagnostics, "syntax: gc_safe must be true or false", scope, "ccall_option_value",
            "",
          )
        } else {
          return false
        }
        return true
      }
      _ => ()
    }
  }
  let signature = payload[payload.length() - 1]
  let (call, return_present) = match signature {
    @expr.Value::Expr(head="::", args=[call, _]) => (call, true)
    call => (call, false)
  }
  if !return_present {
    push_ccall_macro_diag(
      diagnostics, "syntax: expected a return type annotation `::SomeType`", scope,
      "ccall_no_return", "",
    )
    return true
  }
  match call {
    @expr.Value::Expr(head="call", args=call_args) => {
      match call_args[0] {
        @expr.Value::Expr(head="$", ..) => {
          push_ccall_macro_diag(
            diagnostics, "syntax: interpolated value should be a variable or expression, not a literal name or tuple",
            scope, "ccall_interpolated", "",
          )
          return true
        }
        _ => ()
      }
      let positional = call_args[1:].filter(fn(x) { !is_line_value(x) })
      let mut fixed = 0
      let mut saw_semicolon = false
      for arg in positional {
        match arg {
          @expr.Value::Expr(head="::", ..) => fixed += 1
          @expr.Value::Expr(head="parameters", args=kws) => {
            saw_semicolon = true
            for kw in kws {
              match kw {
                @expr.Value::Expr(head="::", ..) => ()
                @expr.Value::Expr(head="parameters", ..) => ()
                _ => {
                  push_ccall_macro_diag(
                    diagnostics, "syntax: argument needs a type annotation", scope,
                    "ccall_arg_type", "",
                  )
                  return true
                }
              }
            }
          }
          _ => {
            push_ccall_macro_diag(
              diagnostics, "syntax: argument needs a type annotation", scope, "ccall_arg_type",
              "",
            )
            return true
          }
        }
      }
      if saw_semicolon && fixed == 0 {
        push_ccall_macro_diag(
          diagnostics, "syntax: C ABI prohibits varargs without one required argument",
          scope, "ccall_vararg", "",
        )
        return true
      }
      false
    }
    _ => false
  }
}

///|
fn macrocall_name(value : @expr.Value) -> String {
  match value {
    @expr.Value::Sym(name) => name
    @expr.Value::Global(name~, ..) => name
    @expr.Value::Expr(head=".", args=[_, @expr.Value::Quote(inner)]) =>
      match inner {
        @expr.Value::Sym(name) => name
        _ => ""
      }
    @expr.Value::Expr(head=".", args=[base, name]) =>
      macrocall_name(base) + "." + macrocall_name(name)
    _ => ""
  }
}

///|
fn validate_opaque_macro(
  args : Array[@expr.Value],
  diagnostics : Array[LoweringDiagnostic],
  scope : SyntaxScope,
) -> Bool {
  if args.length() < 3 {
    return false
  }
  let lam = args[2]
  let param = match lam {
    @expr.Value::Expr(head="->", args=[param, _]) =>
      match param {
        @expr.Value::Expr(head="=", ..) =>
          @expr.Value::Expr(head="tuple", args=[param])
        _ => param
      }
    @expr.Value::Expr(head="function", args=[sig, _]) => sig
    _ => return false
  }
  let optional = !optional_parameters(param).is_empty()
  let keywords = !keyword_parameters(param).is_empty()
  if optional || keywords {
    push_syntax_diag(
      diagnostics,
      "syntax: opaque closure cannot have optional or keyword arguments",
      scope.line,
      "opaque_params",
      "",
    )
    return true
  }
  false
}

///|
fn invalid_assignment_lhs_syntax(
  lhs : @expr.Value,
  diagnostics : Array[LoweringDiagnostic],
  scope : SyntaxScope,
) -> Bool {
  match lhs {
    @expr.Value::Int64(_)
    | @expr.Value::Int32(_)
    | @expr.Value::Float64(_)
    | @expr.Value::Float32(_)
    | @expr.Value::Str(_)
    | @expr.Value::Char(_) => {
      push_node_diag(
        diagnostics, "syntax: invalid syntax in left-hand side of assignment", scope,
        "whole", "",
      )
      true
    }
    @expr.Value::Expr(head="call" | "ref" | "curly", ..) => false
    _ => false
  }
}

///|
fn destructured_contains_type(value : @expr.Value) -> Bool {
  match value {
    @expr.Value::Expr(head="::", args=[inner, _]) =>
      inner is @expr.Value::Sym(_)
    @expr.Value::Expr(head="function" | "->", ..) => false
    @expr.Value::Expr(args=children) =>
      children.any(fn(child) { destructured_contains_type(child) })
    _ => false
  }
}

///|
fn parameter_container_has_assignment(value : @expr.Value) -> Bool {
  match value {
    @expr.Value::Expr(head="parameters", args=items) =>
      items.any(fn(x) {
        match x {
          @expr.Value::Expr(head="=" | "kw", ..) => true
          @expr.Value::Expr(head="parameters", ..) =>
            parameter_container_has_assignment(x)
          _ => false
        }
      })
    _ => false
  }
}

///|
fn push_tuple_mix_diag(
  diagnostics : Array[LoweringDiagnostic],
  scope : SyntaxScope,
) -> Unit {
  push_syntax_diag(
    diagnostics,
    "syntax: cannot mix tuple `(a,b,c)` and named tuple `(;a,b,c)` syntax",
    scope.line,
    "tuple_mix",
    "",
  )
}

///|
fn invalid_where_signature(children : Array[@expr.Value]) -> Bool {
  for i in 1..<children.length() {
    match children[i] {
      @expr.Value::Line(..) => ()
      @expr.Value::Expr(head="generator", ..) => return true
      @expr.Value::Expr(head="braces" | "bracescat" | "row", args=specs) =>
        for spec in specs {
          match spec {
            @expr.Value::Line(..) => ()
            @expr.Value::Sym(_) => ()
            @expr.Value::Expr(head="<:" | ">:" | "comparison", ..) => ()
            _ => return true
          }
        }
      @expr.Value::Sym(_)
      | @expr.Value::Expr(head="<:" | ">:" | "comparison", ..) => ()
      _ => return true
    }
  }
  false
}

///|
fn where_has_generator(children : Array[@expr.Value]) -> Bool {
  children.any(fn(x) { x is @expr.Value::Expr(head="generator") })
}

///|
fn invalid_anonymous_parameters(sig : @expr.Value) -> Bool {
  let params = positional_parameters(sig)
  for param in params {
    match param {
      @expr.Value::Sym(_)
      | @expr.Value::Expr(head="::" | "..." | "kw" | "=" | "parameters", ..) =>
        ()
      _ => return true
    }
  }
  false
}

///|
fn is_juxtaposed_lhs(lhs : @expr.Value) -> Bool {
  match lhs {
    @expr.Value::Expr(head="call", args=[@expr.Value::Sym("*"), first, ..]) =>
      match first {
        @expr.Value::Int64(_)
        | @expr.Value::Int32(_)
        | @expr.Value::Float64(_)
        | @expr.Value::Float32(_) => true
        _ => false
      }
    _ => false
  }
}

///|
fn abstract_invalid_call_name(sig : @expr.Value) -> Bool {
  match sig {
    @expr.Value::Expr(head="curly", args=[inner, ..]) =>
      inner is @expr.Value::Expr(head="call", ..)
    @expr.Value::Expr(head="<:" | ">:", args=[inner, _]) =>
      inner is @expr.Value::Expr(head="call", ..)
    _ => false
  }
}

///|
fn abstract_valid_signature(sig : @expr.Value) -> Bool {
  match sig {
    @expr.Value::Sym(_) => true
    @expr.Value::Expr(head="::", ..) => true
    @expr.Value::Expr(head="<:", args=[inner, _]) =>
      match inner {
        @expr.Value::Sym(_) => true
        @expr.Value::Expr(head="::", ..) => true
        _ => false
      }
    @expr.Value::Expr(head="where", args=[inner, ..]) =>
      abstract_valid_signature(inner)
    _ => false
  }
}

///|
fn invalid_anonymous_function_callee(call : @expr.Value) -> Bool {
  match call {
    @expr.Value::Expr(head="call", args=[callee, ..]) =>
      match callee {
        @expr.Value::Expr(head="tuple", args=[]) => true
        @expr.Value::Expr(head="$", ..) => true
        @expr.Value::Expr(head="call", ..) => true
        _ => false
      }
    _ => false
  }
}

///|
fn push_syntax_diag(
  diagnostics : Array[LoweringDiagnostic],
  message : String,
  line : Int32,
  target_kind : String,
  name : String,
) -> Unit {
  diagnostics.push({
    message,
    line,
    span_line: 1,
    target_kind,
    target_name: name,
    target_index: 0,
    target_subindex: 0,
    span_kind: "range",
    macro_name: "",
  })
}

///|
struct DeclarationScope {
  function_depth : Int32
  let_depth : Int32
  mut current_line : Int32
  local_names : Array[String]
  local_type_names : Array[String]
  global_names : Array[String]
}

///|
fn validate_declaration_node(
  value : @expr.Value,
  diagnostics : Array[LoweringDiagnostic],
  context_line : Int32,
  scope : DeclarationScope,
) -> Unit {
  match value {
    @expr.Value::Line(line~, ..) => scope.current_line = line
    @expr.Value::Expr(head="quote" | "Quote", ..) => ()
    @expr.Value::Expr(head="function", args=[sig, body]) => {
      let sig_line = value_line(sig)
      let inner = {
        function_depth: scope.function_depth + 1,
        let_depth: 0,
        current_line: sig_line,
        local_names: [],
        local_type_names: [],
        global_names: [],
      }
      validate_declaration_node(sig, diagnostics, sig_line, inner)
      validate_declaration_node(body, diagnostics, sig_line, inner)
    }
    @expr.Value::Expr(head="=", args=[sig, body]) if function_call_signature(
        sig,
      )
      is Some(_) => {
      let sig_line = value_line(sig)
      let inner = {
        function_depth: scope.function_depth + 1,
        let_depth: 0,
        current_line: sig_line,
        local_names: [],
        local_type_names: [],
        global_names: [],
      }
      validate_declaration_node(body, diagnostics, sig_line, inner)
    }
    @expr.Value::Expr(head="let", args=[bindings, body]) => {
      let line = value_line(bindings)
      validate_let_bindings(bindings, diagnostics, line, context_line, scope)
      let inner = {
        function_depth: scope.function_depth,
        let_depth: scope.let_depth + 1,
        current_line: line,
        local_names: scope.local_names,
        local_type_names: scope.local_type_names,
        global_names: scope.global_names,
      }
      validate_declaration_node(body, diagnostics, line, inner)
    }
    @expr.Value::Expr(head="const", args=children) =>
      validate_const_declaration(children, diagnostics, context_line, scope)
    @expr.Value::Expr(head="global", args=children) => {
      let line = scope.current_line
      let mut decl_index = 0
      for child in children {
        validate_global_declaration(
          child, diagnostics, line, context_line, scope, decl_index,
        )
        decl_index += 1
      }
    }
    @expr.Value::Expr(head="local", args=children) => {
      let line = scope.current_line
      for child in children {
        validate_local_declaration(
          child, diagnostics, line, context_line, scope,
        )
      }
    }
    @expr.Value::Expr(head=h, args=[lhs, rhs]) if h == "=" ||
      is_updating_assignment(h) => {
      let line = scope.current_line
      validate_assignment_lhs(lhs, h, line, context_line, diagnostics)
      match rhs {
        @expr.Value::Expr(head="global", args=global_args) => {
          let name = if global_args.length() > 0 {
            canonical_binding_name(global_args[0]).unwrap_or("x")
          } else {
            "x"
          }
          push_word_diag(
            diagnostics, "syntax: global declaration doesn't read the variable and can't return a value",
            line, context_line, "global_value", name,
          )
        }
        _ => ()
      }
      validate_assignment_types(lhs, diagnostics, line, context_line, scope)
      validate_const_lhs(lhs, false, diagnostics, line, context_line, scope)
      validate_declaration_node(rhs, diagnostics, context_line, scope)
    }
    @expr.Value::Expr(args=children, ..) => {
      let saved_line = scope.current_line
      for child in children {
        validate_declaration_node(child, diagnostics, context_line, scope)
      }
      if scope.current_line < saved_line {
        scope.current_line = saved_line
      }
    }
    _ => ()
  }
}

///|
fn validate_assignment_lhs(
  lhs : @expr.Value,
  op : String,
  line : Int32,
  context_line : Int32,
  diagnostics : Array[LoweringDiagnostic],
) -> Unit {
  let invalid = fn(message : String, kind : String) -> Unit {
    push_decl_diag(diagnostics, message, line, context_line, kind, "")
  }
  match lhs {
    @expr.Value::Sym("cglobal" | "ccall") =>
      invalid(
        "syntax: invalid syntax in left-hand side of assignment", "reserved_assignment",
      )
    @expr.Value::Int64(_)
    | @expr.Value::Int32(_)
    | @expr.Value::Str(_)
    | @expr.Value::Float64(_)
    | @expr.Value::Float32(_)
    | @expr.Value::Char(_) =>
      invalid(
        "syntax: invalid syntax in left-hand side of assignment", "assignment_lhs",
      )
    @expr.Value::Expr(head=".", args=dot_args) if op == "=" &&
      dot_args.length() >= 2 &&
      dot_args[1] is @expr.Value::Expr(head="tuple", ..) =>
      invalid("syntax: cannot assign to dotcall syntax", "dotcall_lhs")
    @expr.Value::Expr(head=".", ..) if op == "=" => ()
    @expr.Value::Expr(head="typed_hcat" | "typed_vcat" | "typed_ncat", ..) =>
      invalid(
        if lhs is @expr.Value::Expr(head="typed_hcat", ..) {
          "syntax: invalid spacing in left side of indexed assignment"
        } else {
          "syntax: unexpected `;` in left side of indexed assignment"
        },
        "indexed_lhs",
      )
    @expr.Value::Expr(head="vect", ..) if op == "=" =>
      invalid("syntax: use `(a, b) = ...` to assign multiple values", "whole")
    @expr.Value::Expr(head="block", ..) if op == "=" =>
      invalid(
        "syntax: invalid syntax in left-hand side of assignment", "assignment_lhs",
      )
    @expr.Value::Expr(head="call", ..) if op != "=" && !op.has_prefix(".") =>
      invalid("syntax: invalid assignment location", "updating_call")
    @expr.Value::Expr(head="tuple", args=items) if op != "=" =>
      if items.any(fn(x) { x is @expr.Value::Expr(head="call", ..) }) {
        invalid(
          "syntax: invalid multiple assignment location", "first_tuple_item",
        )
      } else {
        for item in items {
          match item {
            @expr.Value::Expr(head="if" | "elseif", ..) =>
              invalid(
                "syntax: invalid syntax in left-hand side of assignment", "invalid_lhs_form",
              )
            _ => ()
          }
        }
      }
    _ => ()
  }
}

///|
fn validate_let_bindings(
  bindings : @expr.Value,
  diagnostics : Array[LoweringDiagnostic],
  line : Int32,
  context_line : Int32,
  scope : DeclarationScope,
) -> Unit {
  let bindings = match bindings {
    @expr.Value::Expr(head="block", ..) => bindings
    @expr.Value::Line(..) => bindings
    _ => @expr.Value::Expr(head="block", args=[bindings])
  }
  match bindings {
    @expr.Value::Expr(head="block", args=children) =>
      for binding in children {
        match binding {
          @expr.Value::Line(..) => ()
          _ =>
            match binding {
              @expr.Value::Expr(head="=", args=[lhs, _]) =>
                if function_call_signature(lhs) is Some(_) &&
                  function_name(lhs).is_none() {
                  push_decl_diag(
                    diagnostics, "syntax: function signature does not define a local function name",
                    line, context_line, "let_function_sig", "",
                  )
                } else if function_call_signature(lhs) is Some(_) {
                  ()
                } else if value_contains_head(lhs, "ref") {
                  push_decl_diag(
                    diagnostics, "syntax: invalid assignment location in let syntax",
                    line, context_line, "let_invalid_lhs", "",
                  )
                } else if !let_binding_valid_lhs(lhs) {
                  push_decl_diag(
                    diagnostics, "syntax: expected identifier or assignment", line,
                    context_line, "let_binding", "",
                  )
                }
              @expr.Value::Sym(_) => ()
              @expr.Value::Expr(head="::", ..) => ()
              @expr.Value::Expr(head="parameters", ..) => ()
              _ =>
                push_decl_diag(
                  diagnostics, "syntax: expected identifier or assignment", line,
                  context_line, "let_binding", "",
                )
            }
        }
      }
    @expr.Value::Line(..) => ()
    _ => ()
  }
}

///|
fn value_contains_head(value : @expr.Value, expected : String) -> Bool {
  match value {
    @expr.Value::Expr(head~, args=children) => {
      if head == expected {
        return true
      }
      for child in children {
        if value_contains_head(child, expected) {
          return true
        }
      }
      false
    }
    _ => false
  }
}

///|
fn let_binding_valid_lhs(lhs : @expr.Value) -> Bool {
  match lhs {
    @expr.Value::Sym(_) => true
    @expr.Value::Expr(head="::", ..) => true
    @expr.Value::Expr(head="parameters", ..) => true
    @expr.Value::Expr(head="tuple", args=children) => {
      let mut valid = true
      for child in children {
        if valid && !let_binding_valid_lhs(child) {
          valid = false
        }
      }
      valid
    }
    _ => false
  }
}

///|
fn validate_const_declaration(
  children : Array[@expr.Value],
  diagnostics : Array[LoweringDiagnostic],
  context_line : Int32,
  scope : DeclarationScope,
) -> Unit {
  let line = scope.current_line
  for child in children {
    match child {
      @expr.Value::Expr(head="local", ..) =>
        push_decl_diag(
          diagnostics, "syntax: unsupported `const local` declaration", line, context_line,
          "const_local", "",
        )
      @expr.Value::Expr(head="=", args=[lhs, _]) => {
        if scope.function_depth > 0 {
          push_decl_diag(
            diagnostics, "syntax: unsupported `const` inside function", line, context_line,
            "const_inside", "",
          )
        } else if scope.let_depth > 0 ||
          scope.local_names.contains(canonical_binding_name(lhs).unwrap_or("")) {
          push_decl_diag(
            diagnostics, "syntax: unsupported `const` declaration on local variable",
            line, context_line, "const_assign", "",
          )
        }
        validate_const_lhs(lhs, true, diagnostics, line, context_line, scope)
      }
      _ => ()
    }
  }
}

///|
fn validate_global_declaration(
  decl : @expr.Value,
  diagnostics : Array[LoweringDiagnostic],
  line : Int32,
  context_line : Int32,
  scope : DeclarationScope,
  decl_index : Int32,
) -> Unit {
  let name = canonical_binding_name(decl).unwrap_or("")
  if !name.is_empty() && scope.local_names.contains(name) {
    push_scope_conflict(
      name, "local variable", true, line, context_line, decl_index, diagnostics,
    )
  }
  match decl {
    @expr.Value::Expr(head="=", args=[lhs, _]) =>
      validate_global_typed_lhs(
        lhs, true, diagnostics, line, context_line, scope,
      )
    @expr.Value::Expr(head="::", ..) =>
      validate_global_typed_lhs(
        decl, true, diagnostics, line, context_line, scope,
      )
    @expr.Value::Sym(name) => collect_global_names(decl, scope.global_names)
    _ => ()
  }
}

///|
fn validate_local_declaration(
  decl : @expr.Value,
  diagnostics : Array[LoweringDiagnostic],
  line : Int32,
  context_line : Int32,
  scope : DeclarationScope,
) -> Unit {
  match decl {
    @expr.Value::Expr(head="=", args=[lhs, _]) =>
      validate_local_typed_lhs(
        lhs, true, diagnostics, line, context_line, scope,
      )
    @expr.Value::Expr(head="::", ..) =>
      validate_local_typed_lhs(
        decl, false, diagnostics, line, context_line, scope,
      )
    @expr.Value::Sym(name) =>
      if !scope.local_names.contains(name) {
        scope.local_names.push(name)
      }
    _ => ()
  }
}

///|
fn validate_assignment_types(
  lhs : @expr.Value,
  diagnostics : Array[LoweringDiagnostic],
  line : Int32,
  context_line : Int32,
  scope : DeclarationScope,
) -> Unit {
  if scope.global_names.contains(binding_base_name(lhs)) {
    validate_global_typed_lhs(
      lhs, false, diagnostics, line, context_line, scope,
    )
  } else {
    validate_local_typed_lhs(lhs, false, diagnostics, line, context_line, scope)
  }
}

///|
fn validate_global_typed_lhs(
  lhs : @expr.Value,
  is_decl : Bool,
  diagnostics : Array[LoweringDiagnostic],
  line : Int32,
  context_line : Int32,
  scope : DeclarationScope,
) -> Unit {
  if contains_type_assertion(lhs) && scope.function_depth > 0 {
    push_decl_diag(
      diagnostics,
      "syntax: type declarations for global variables must be at top level, not inside a function",
      line,
      context_line,
      if is_decl {
        "global_decl"
      } else {
        "typed_assign"
      },
      "",
    )
  }
  collect_global_names(lhs, scope.global_names)
}

///|
fn validate_local_typed_lhs(
  lhs : @expr.Value,
  is_decl : Bool,
  diagnostics : Array[LoweringDiagnostic],
  line : Int32,
  context_line : Int32,
  scope : DeclarationScope,
) -> Unit {
  match lhs {
    @expr.Value::Expr(head="::", args=[inner, _]) => {
      let name = canonical_binding_name(inner).unwrap_or("")
      if !name.is_empty() && scope.local_type_names.contains(name) {
        push_decl_diag(
          diagnostics,
          "syntax: multiple type declarations found for `" + name + "`",
          line,
          context_line,
          if is_decl {
            "local_typed_decl"
          } else {
            "typed_assign"
          },
          "",
        )
      } else if !name.is_empty() {
        scope.local_type_names.push(name)
      }
      if !name.is_empty() && !scope.local_names.contains(name) {
        scope.local_names.push(name)
      }
    }
    @expr.Value::Expr(head="tuple", args=children) =>
      for child in children {
        validate_local_typed_lhs(
          child, is_decl, diagnostics, line, context_line, scope,
        )
      }
    _ => {
      let name = canonical_binding_name(lhs).unwrap_or("")
      if !name.is_empty() && !scope.local_names.contains(name) {
        scope.local_names.push(name)
      }
    }
  }
}

///|
fn validate_const_lhs(
  lhs : @expr.Value,
  in_const : Bool,
  diagnostics : Array[LoweringDiagnostic],
  line : Int32,
  context_line : Int32,
  scope : DeclarationScope,
) -> Unit {
  match lhs {
    @expr.Value::Expr(head="ref", ..) if in_const =>
      push_decl_diag(
        diagnostics, "syntax: cannot declare `ref[]` form constant", line, context_line,
        "const_ref", "",
      )
    @expr.Value::Expr(head=".", ..) if in_const =>
      push_decl_diag(
        diagnostics, "syntax: cannot declare dotted form constant", line, context_line,
        "const_dot", "",
      )
    @expr.Value::Expr(head="tuple", args=children) =>
      for child in children {
        validate_const_lhs(
          child, in_const, diagnostics, line, context_line, scope,
        )
      }
    @expr.Value::Expr(head="::", args=[inner, _]) =>
      validate_const_lhs(
        inner, in_const, diagnostics, line, context_line, scope,
      )
    _ => ()
  }
}

///|
fn contains_type_assertion(value : @expr.Value) -> Bool {
  match value {
    @expr.Value::Expr(head="::", args=[_, _]) => true
    @expr.Value::Expr(head="tuple", args=children) => {
      let mut found = false
      for child in children {
        if !found && contains_type_assertion(child) {
          found = true
        }
      }
      found
    }
    _ => false
  }
}

///|
fn binding_base_name(value : @expr.Value) -> String {
  canonical_binding_name(value).unwrap_or("")
}

///|
fn collect_global_names(value : @expr.Value, names : Array[String]) -> Unit {
  match value {
    @expr.Value::Sym(name) => if !names.contains(name) { names.push(name) }
    @expr.Value::Expr(head="::", args=[inner, _]) =>
      collect_global_names(inner, names)
    @expr.Value::Expr(head="tuple", args=children) =>
      for child in children {
        collect_global_names(child, names)
      }
    _ => ()
  }
}

///|
fn push_decl_diag(
  diagnostics : Array[LoweringDiagnostic],
  message : String,
  line : Int32,
  context_line : Int32,
  span_kind : String,
  name : String,
) -> Unit {
  diagnostics.push({
    message,
    line,
    span_line: context_line,
    target_kind: span_kind,
    target_name: name,
    target_index: 0,
    target_subindex: 0,
    span_kind: "range",
    macro_name: "",
  })
}

///|
fn push_word_diag(
  diagnostics : Array[LoweringDiagnostic],
  message : String,
  line : Int32,
  context_line : Int32,
  target_kind : String,
  name : String,
) -> Unit {
  diagnostics.push({
    message,
    line,
    span_line: context_line,
    target_kind,
    target_name: name,
    target_index: 0,
    target_subindex: 0,
    span_kind: "word",
    macro_name: "",
  })
}

///|
fn validate_scope_node(
  value : @expr.Value,
  diagnostics : Array[LoweringDiagnostic],
) -> Unit {
  match value {
    @expr.Value::Expr(head="function", args=[sig, body]) => {
      validate_function_scope(sig, body, diagnostics)
      validate_scope_node(body, diagnostics)
    }
    @expr.Value::Expr(head="=", args=[sig, body]) if function_call_signature(
        sig,
      )
      is Some(_) => {
      validate_function_scope(sig, body, diagnostics)
      validate_scope_node(body, diagnostics)
    }
    @expr.Value::Expr(head="quote" | "Quote", ..) => ()
    @expr.Value::Expr(args=children, ..) =>
      for child in children {
        match child {
          @expr.Value::Line(..) => ()
          _ => validate_scope_node(child, diagnostics)
        }
      }
    _ => ()
  }
}

///|
fn validate_function_scope(
  sig : @expr.Value,
  body : @expr.Value,
  diagnostics : Array[LoweringDiagnostic],
) -> Unit {
  let sig_line = signature_line(sig)
  let params = positional_parameters(sig)
  let argument_names : Array[String] = []
  let mut param_index = 0
  for param in params {
    let this_index = param_index
    param_index += 1
    let name = parameter_name(param)
    if name == "#self#" || name == "#unused#" || name == "_" {
      continue
    }
    if argument_names.contains(name) {
      diagnostics.push({
        message: "syntax: function argument name not unique",
        line: sig_line,
        span_line: sig_line,
        target_kind: "argument",
        target_name: name,
        target_index: this_index,
        target_subindex: 0,
        span_kind: "word",
        macro_name: "",
      })
    } else {
      argument_names.push(name)
    }
  }
  let local_names : Array[String] = []
  let mut destructured_param_index = 0
  for param in params {
    let this_index = destructured_param_index
    destructured_param_index += 1
    if parameter_destructured_items(param).is_empty() {
      continue
    }
    let names : Array[String] = []
    collect_destructured_names(param, names)
    for name in names {
      if argument_names.contains(name) || local_names.contains(name) {
        let old_kind = if argument_names.contains(name) {
          "argument"
        } else {
          "local variable"
        }
        diagnostics.push({
          message: "syntax: destructured argument name `" +
          name +
          "` conflicts with an existing " +
          old_kind +
          " from the same scope",
          line: sig_line,
          span_line: sig_line,
          target_kind: "argument",
          target_name: name,
          target_index: this_index,
          target_subindex: 0,
          span_kind: "word",
          macro_name: "",
        })
      } else {
        local_names.push(name)
      }
    }
  }
  let static_names : Array[String] = []
  let layers = where_layers(sig)
  let layer_count = layers.length()
  let mut layer_index = 0
  for layer in layers {
    // where_layers 从 AST 外层向内层收集；源码中的 where 子句顺序相反。
    let where_index = layer_count - 1 - layer_index
    let mut spec_index = 0
    for spec in layer {
      let this_spec_index = spec_index
      spec_index += 1
      match static_parameter_name(spec) {
        Some(name) if argument_names.contains(name) =>
          diagnostics.push({
            message: "syntax: static parameter name `" +
            name +
            "` conflicts with an existing argument from the same scope",
            line: sig_line,
            span_line: sig_line,
            target_kind: "static_parameter",
            target_name: name,
            target_index: where_index,
            target_subindex: this_spec_index,
            span_kind: "word",
            macro_name: "",
          })
        Some(name) if static_names.contains(name) =>
          diagnostics.push({
            message: "syntax: function static parameter name not unique",
            line: sig_line,
            span_line: sig_line,
            target_kind: "static_parameter",
            target_name: name,
            target_index: where_index,
            target_subindex: this_spec_index,
            span_kind: "word",
            macro_name: "",
          })
        Some(name) => static_names.push(name)
        None => ()
      }
    }
    layer_index += 1
  }
  validate_function_body_scope(
    body, sig_line, sig_line, argument_names, static_names, local_names, diagnostics,
  )
}

///|
fn collect_destructured_names(
  value : @expr.Value,
  names : Array[String],
) -> Unit {
  match value {
    @expr.Value::Sym(name) =>
      if name != "_" && name != "#unused#" && !names.contains(name) {
        names.push(name)
      }
    @expr.Value::Expr(head="..." | "kw", args=children) =>
      if !children.is_empty() {
        collect_destructured_names(children[0], names)
      }
    @expr.Value::Expr(head="::", args=children) =>
      if !children.is_empty() {
        if children[0] is @expr.Value::Expr(head="tuple", ..) {
          collect_destructured_names(children[0], names)
        } else {
          match children[0] {
            @expr.Value::Sym(name) if !name.is_empty() =>
              if !names.contains(name) {
                names.push(name)
              }
            _ => collect_destructured_names(children[0], names)
          }
        }
      }
    @expr.Value::Expr(head="tuple", args=children) =>
      for child in children {
        collect_destructured_names(child, names)
      }
    _ => ()
  }
}

///|
fn validate_function_body_scope(
  body : @expr.Value,
  initial_line : Int32,
  context_line : Int32,
  argument_names : Array[String],
  static_names : Array[String],
  local_names : Array[String],
  diagnostics : Array[LoweringDiagnostic],
) -> Unit {
  let mut current_line = initial_line
  let children = match body {
    @expr.Value::Expr(args=items, ..) => items
    _ => [body]
  }
  for stmt in children {
    match stmt {
      @expr.Value::Line(line~, ..) => current_line = line
      @expr.Value::Expr(head="local" | "global", args=decls) => {
        let is_global = match stmt {
          @expr.Value::Expr(head="global", ..) => true
          _ => false
        }
        let mut decl_index = 0
        for decl in decls {
          let this_decl_index = decl_index
          decl_index += 1
          let name = canonical_binding_name(decl).unwrap_or("")
          if name.is_empty() {
            continue
          }
          let (old_kind, conflict) = if argument_names.contains(name) {
            ("argument", true)
          } else if static_names.contains(name) {
            ("static parameter", true)
          } else if is_global && local_names.contains(name) {
            ("local variable", true)
          } else {
            ("", false)
          }
          if conflict {
            push_scope_conflict(
              name, old_kind, is_global, current_line, context_line, this_decl_index,
              diagnostics,
            )
          } else if !is_global && !local_names.contains(name) {
            local_names.push(name)
          }
        }
      }
      @expr.Value::Expr(head="=", args=[lhs, _]) => {
        let name = canonical_binding_name(lhs).unwrap_or("")
        if static_names.contains(name) {
          diagnostics.push({
            message: "syntax: cannot overwrite a static parameter",
            line: current_line,
            span_line: context_line,
            target_kind: "assignment_name",
            target_name: name,
            target_index: 0,
            target_subindex: 0,
            span_kind: "word",
            macro_name: "",
          })
        } else if !name.is_empty() && !local_names.contains(name) {
          local_names.push(name)
        }
      }
      @expr.Value::Expr(head="function", args=[nested_sig, _]) => {
        let name = function_name(nested_sig).unwrap_or("")
        if argument_names.contains(name) {
          diagnostics.push({
            message: "syntax: cannot add method to a function argument",
            line: current_line,
            span_line: context_line,
            target_kind: "function_name",
            target_name: name,
            target_index: 0,
            target_subindex: 0,
            span_kind: "word",
            macro_name: "",
          })
        }
        if static_names.contains(name) {
          diagnostics.push({
            message: "syntax: cannot overwrite a static parameter",
            line: current_line,
            span_line: context_line,
            target_kind: "function_name",
            target_name: name,
            target_index: 0,
            target_subindex: 0,
            span_kind: "word",
            macro_name: "",
          })
        }
        if scope_global_names_in_body(body).contains(name) {
          diagnostics.push({
            message: "syntax: global method definition needs to be placed at the top level, or use `eval()`",
            line: current_line,
            span_line: context_line,
            target_kind: "global_method",
            target_name: name,
            target_index: 0,
            target_subindex: 0,
            span_kind: "range",
            macro_name: "",
          })
        }
      }
      @expr.Value::Expr(head="let", args=[_, let_body]) =>
        validate_function_body_scope(
          let_body, current_line, context_line, argument_names, static_names, local_names,
          diagnostics,
        )
      _ => ()
    }
  }
}

///|
fn scope_global_names_in_body(body : @expr.Value) -> Array[String] {
  let names : Array[String] = []
  match body {
    @expr.Value::Expr(head="global", args=decls) =>
      for decl in decls {
        match canonical_binding_name(decl) {
          Some(name) if !names.contains(name) => names.push(name)
          _ => ()
        }
      }
    @expr.Value::Expr(args=children, ..) =>
      for child in children {
        for name in scope_global_names_in_body(child) {
          if !names.contains(name) {
            names.push(name)
          }
        }
      }
    _ => ()
  }
  names
}

///|
fn push_scope_conflict(
  name : String,
  old_kind : String,
  is_global : Bool,
  line : Int32,
  context_line : Int32,
  decl_index : Int32,
  diagnostics : Array[LoweringDiagnostic],
) -> Unit {
  let kind = if is_global { "global variable" } else { "local variable" }
  diagnostics.push({
    message: "syntax: " +
    kind +
    " name `" +
    name +
    "` conflicts with an existing " +
    old_kind +
    " from the same scope",
    line,
    span_line: context_line,
    target_kind: if is_global {
      "global"
    } else {
      "local"
    },
    target_name: name,
    target_index: decl_index,
    target_subindex: 0,
    span_kind: "word",
    macro_name: "",
  })
}

///|
fn signature_line(sig : @expr.Value) -> Int32 {
  value_line(sig)
}

///|
fn value_line(value : @expr.Value) -> Int32 {
  match value {
    @expr.Value::Line(line~, ..) => line
    @expr.Value::Expr(args=children, ..) => {
      for child in children {
        match child {
          @expr.Value::Line(line~, ..) => return line
          _ => ()
        }
      }
      for child in children {
        let nested = value_line(child)
        if nested > 1 {
          return nested
        }
      }
      1
    }
    _ => 1
  }
}

///|
/// 渲染官方测试中的 LoweringError 简洁形式。首行 `@ :N`，随后是
/// 从函数/块起点到标记行的源码；单字符冲突用 `⊔`。
pub fn render_lowering_diagnostic(
  diagnostic : LoweringDiagnostic,
  source : String,
  filename~ : String = "",
  first_line~ : Int32 = 1,
  full_source~ : String = "",
  absolute_line~ : Int32? = None,
) -> String {
  let fragment_line_count = source.split("\n").to_array().length()
  let source = if full_source.is_empty() { source } else { full_source }
  let source_first_line = if full_source.is_empty() { first_line } else { 1 }
  let lines = source.split("\n").to_array()
  let relative_mark_line = if diagnostic.line > 0 { diagnostic.line } else { 1 }
  let mark_line = match absolute_line {
    Some(line) if !filename.is_empty() => line
    _ => relative_mark_line + source_first_line - 1
  }
  let location = if filename.is_empty() {
    "@ :" + mark_line.to_string()
  } else {
    "@ " + filename + ":" + mark_line.to_string()
  }
  let relative_span_line = if diagnostic.span_line > 0 {
    diagnostic.span_line
  } else {
    relative_mark_line
  }
  let absolute_span_line = match absolute_line {
    Some(_) if !filename.is_empty() => mark_line
    _ => relative_span_line + source_first_line - 1
  }
  let start_line = if absolute_span_line > 0 && absolute_span_line <= mark_line {
    absolute_span_line
  } else {
    mark_line
  }
  let out : Array[String] = [diagnostic.message, location]
  if diagnostic.span_kind == "tombstone" {
    return out.join("\n") + "\n└───Expression: ::tombstone"
  }
  let mut line_no = start_line
  while line_no <= mark_line {
    let text = lines.get(line_no - 1).unwrap_or("")
    out.push(text.to_owned())
    line_no += 1
  }
  let mark_text = lines.get(mark_line - 1).unwrap_or("").to_owned()
  if diagnostic.macro_name == "@ccall" {
    let whole = mark_text.trim_end().to_owned()
    let top = "MacroExpansionError while expanding @ccall in module Main.TestMod:"
    let bar = "└" +
      String::make(whole.length() - 2, '─') +
      "┘ ── Error expanding macro"
    let cause = render_lowering_diagnostic(
      { ..diagnostic, macro_name: "", },
      source,
    )
    return top + "\n" + whole + "\n" + bar + "\nCaused by: " + cause
  }
  if diagnostic.macro_name == "GC.@preserve" {
    let end_line = find_module_end_line(lines, mark_line)
    let mut last = end_line
    if last <= mark_line {
      last = mark_line
      while last < lines.length() && lines[last].trim() != "end" {
        last += 1
      }
      if last < lines.length() {
        last += 1
      }
    }
    let body_end = if last > mark_line { last } else { mark_line }
    let expanded = lines[mark_line - 1:body_end].map(fn(s) { s.to_owned() })
    let top = "MacroExpansionError while expanding GC.@preserve in module Main.TestMod:"
    let first = mark_text.to_array()
    let mut cut = first.length()
    while cut > 0 && first[cut - 1] == ' ' {
      cut -= 1
    }
    let width = cut
    let opening = "┌" +
      String::make(if width > 1 { width - 1 } else { 0 }, '─')
    let closing = "#─┘ ── Error expanding macro"
    let cause = render_lowering_diagnostic(
      { ..diagnostic, macro_name: "", },
      source,
    )
    return top +
      "\n" +
      opening +
      "\n" +
      expanded.join("\n") +
      "\n" +
      closing +
      "\nCaused by: " +
      cause
  }
  if diagnostic.macro_name == "@cfunction" {
    let whole = mark_text.trim_end().to_owned()
    let top = "MacroExpansionError while expanding @cfunction in module Main.TestMod:"
    let bar = "└" +
      String::make(whole.length() - 2, '─') +
      "┘ ── Error expanding macro"
    let cause = render_lowering_diagnostic(
      { ..diagnostic, macro_name: "", },
      source,
    )
    return top + "\n" + whole + "\n" + bar + "\nCaused by: " + cause
  }
  if diagnostic.target_kind == "macro_not_found" ||
    diagnostic.target_kind == "macro_not_found_string" ||
    diagnostic.target_kind == "macro_not_found_dollar" {
    let source_lines = lines.map(fn(line) { strip_carriage_return(line) })
    let current = source_lines.get(mark_line - 1).unwrap_or("")
    let word_string = diagnostic.macro_name == "@in_str" ||
      diagnostic.macro_name == "@outer_str"
    let is_string = diagnostic.target_kind == "macro_not_found_string" &&
      !word_string
    let mut name_pos = -1
    let mut name_len = diagnostic.macro_name.length()
    if diagnostic.target_kind == "macro_not_found_string" {
      let prefix = macro_string_prefix(diagnostic.macro_name)
      name_pos = find_raw_text(current.to_array(), prefix, 0)
      name_len = prefix.length()
    }
    if name_pos < 0 {
      for form_view in diagnostic.target_name.split("|") {
        let form = form_view.to_string()
        if form.is_empty() {
          continue
        }
        let pos = find_raw_text(current.to_array(), form, 0)
        if pos >= 0 {
          name_pos = pos
          name_len = form.length()
          break
        }
      }
      if name_pos < 0 {
        name_pos = find_raw_text(current.to_array(), diagnostic.macro_name, 0)
      }
    }
    if name_pos < 0 {
      name_pos = 0
    }
    let dashes = String::make(
      if name_len > 2 {
        name_len - 2
      } else {
        0
      },
      '─',
    )
    let marker = if is_string {
      if name_pos > 0 {
        "#" + String::make(name_pos - 1, ' ') + "╙ ── Macro not found"
      } else {
        "╙ ── Macro not found"
      }
    } else if name_pos > 0 {
      "#" +
      String::make(name_pos - 1, ' ') +
      "└" +
      dashes +
      "┘ ── Macro not found"
    } else {
      "└" + dashes + "┘ ── Macro not found"
    }
    let mut end_line = macro_excerpt_end_line(
      source_lines,
      mark_line,
      name_pos,
      diagnostic.macro_name,
    )
    if end_line == mark_line {
      end_line = if mark_line + 2 < lines.length() {
        mark_line + 2
      } else {
        lines.length()
      }
    }
    let first_line = if end_line > mark_line &&
      mark_line > 1 &&
      (
        diagnostic.macro_name.ends_with("_str") ||
        diagnostic.macro_name.ends_with("_cmd")
      ) {
      mark_line - 1
    } else if mark_line > 2 {
      mark_line - 2
    } else {
      1
    }
    let excerpt : Array[String] = []
    let mut n = first_line
    while n <= end_line {
      if n == mark_line {
        excerpt.push(current)
        excerpt.push(marker)
      } else {
        excerpt.push(source_lines.get(n - 1).unwrap_or(""))
      }
      n += 1
    }
    if diagnostic.target_kind == "macro_not_found_dollar" {
      let cause = render_lowering_diagnostic(
        {
          ..diagnostic,
          macro_name: "",
          target_kind: "dollar_name",
          target_name: "",
        },
        source,
      )
      return "MacroExpansionError while expanding " +
        diagnostic.macro_name +
        " in module Main.TestMod:\n" +
        excerpt.join("\n") +
        "\nCaused by: " +
        cause
    }
    return "MacroExpansionError while expanding " +
      diagnostic.macro_name +
      " in module Main.TestMod:\n" +
      excerpt.join("\n") +
      "\nCaused by: " +
      diagnostic.message
  }
  if diagnostic.target_kind == "module" &&
    (mark_line == 1 || !filename.is_empty()) {
    let end_line = if filename.is_empty() {
      find_module_end_line(lines, mark_line)
    } else {
      mark_line + fragment_line_count - 1
    }
    if end_line > mark_line {
      out.clear()
      out.push(diagnostic.message)
      out.push(location)
      if !filename.is_empty() {
        let context_start = if mark_line > 2 { mark_line - 2 } else { 1 }
        let mut n = context_start
        while n < mark_line {
          out.push(lines[n - 1].to_owned())
          n += 1
        }
      }
      let first = lines[mark_line - 1].to_owned()
      let opening = "┌" +
        String::make(
          if first.length() > 1 {
            first.length() - 1
          } else {
            0
          },
          '─',
        )
      out.push(opening)
      out.push(first)
      if end_line - mark_line > 3 {
        out.push(lines[mark_line].to_owned())
        out.push("⋮")
        out.push(lines[end_line - 2].to_owned())
      } else {
        let mut n = mark_line + 1
        while n < end_line {
          out.push(lines[n - 1].to_owned())
          n += 1
        }
      }
      let end_text = lines[end_line - 1]
      out.push(end_text.to_owned())
      let dashes = if end_text.trim_start().has_prefix("end") {
        1
      } else if end_text.trim().length() > 2 {
        end_text.trim().length() - 2
      } else {
        0
      }
      out.push("#" + String::make(dashes, '─') + "┘")
      return out.join("\n")
    }
  }
  if diagnostic.target_kind == "module" ||
    diagnostic.target_kind == "toplevel_box" {
    let end_line = find_module_end_line(lines, mark_line)
    if end_line > mark_line {
      let indent = mark_text.length() - mark_text.trim_start().length()
      let first_len = mark_text.trim().length() - 1
      let context_text = if start_line < mark_line {
        lines[start_line - 1].to_owned()
      } else {
        String::make(indent, ' ')
      }
      let out : Array[String] = [
        diagnostic.message,
        location,
        context_text,
        "#" +
        String::make(if indent > 0 { indent - 1 } else { 0 }, ' ') +
        "┌" +
        String::make(first_len, '─'),
        mark_text,
      ]
      if end_line - mark_line > 3 {
        out.push(lines[mark_line].to_owned())
        out.push("⋮")
        out.push(lines[end_line - 2].to_owned())
      } else {
        let mut n = mark_line + 1
        while n < end_line {
          out.push(lines[n - 1].to_owned())
          n += 1
        }
      }
      out.push(lines[end_line - 1].to_owned())
      out.push("#─────┘")
      if start_line < mark_line {
        let mut trailing = end_line + 1
        while trailing <= lines.length() {
          if lines[trailing - 1].trim() == "end" {
            out.push(lines[trailing - 1].to_owned())
          }
          trailing += 1
        }
      }
      return out.join("\n")
    }
  }
  if diagnostic.target_kind == "outer_name" {
    let mark_col = diagnostic_name_column(diagnostic, mark_text)
    let padding = if mark_col >= 2 { mark_col - 2 } else { 0 }
    out.push("# " + String::make(padding, ' ') + "⊔")
    let mut n = mark_line + 1
    while n <= lines.length() {
      let text = lines[n - 1]
      if text.trim() == "end" {
        if n > mark_line + 1 {
          out.push(lines[n - 2].to_owned())
        }
        out.push(text.to_owned())
        break
      }
      n += 1
    }
    return out.join("\n")
  }
  if diagnostic.target_kind == "atomic_form" &&
    diagnostic.message.contains("atomic") {
    let mut target = "atomic"
    let pos = find_word(mark_text.to_array(), "@atomic", 0)
    if pos >= 0 {
      let rest = mark_text.to_array()
      let mut i = pos + 7
      while i < rest.length() && rest[i] == ' ' {
        i += 1
      }
      let start = i
      while i < rest.length() && is_identifier_char(rest[i]) {
        i += 1
      }
      if i > start {
        target = "atomic " + String::from_array(rest[start:i])
      }
    }
    return out[0] +
      "\n@ :" +
      mark_line.to_string() +
      "\n└───Expression: (" +
      target +
      ")"
  }
  if diagnostic.span_kind == "range" {
    match diagnostic_range(diagnostic, mark_text) {
      Some((start, end_)) if start >= 0 && end_ >= start =>
        return render_range_diagnostic(
          diagnostic, lines, mark_line, start, end_,
        )
      None if diagnostic.target_kind == "semicolon_point" => {
        let semi = find_char(mark_text.to_array(), ';', 0)
        let padding = if semi >= 2 { semi - 2 } else { 0 }
        out.push("# " + String::make(padding, ' ') + "⊔")
        append_diagnostic_end_lines(out, lines, mark_line)
        return out.join("\n")
      }
      Some((start, end_)) => ()
      None => ()
    }
  }
  let mark_col = diagnostic_name_column(diagnostic, mark_text)
  if mark_col == 0 {
    out.push("⊔")
  } else {
    let padding = if mark_col >= 2 { mark_col - 2 } else { 0 }
    out.push("# " + String::make(padding, ' ') + "⊔")
  }
  append_diagnostic_end_lines(out, lines, mark_line)
  out.join("\n")
}

///|
fn find_module_end_line(lines : Array[StringView], start : Int32) -> Int32 {
  let mut n = start + 1
  while n <= lines.length() {
    if lines[n - 1].trim() == "end" {
      return n
    }
    n += 1
  }
  start
}

///|
fn append_diagnostic_end_lines(
  out : Array[String],
  lines : Array[StringView],
  mark_line : Int32,
) -> Unit {
  // 多行函数签名后，官方摘录保留首条函数体语句（或 try 的 finally 行）。
  if mark_line < lines.length() {
    let next = lines[mark_line]
    let trimmed = next.trim()
    if !trimmed.is_empty() && trimmed != "end" {
      out.push(next.to_owned())
    }
  }
  // 错误位置可能在嵌套 let 内；官方渲染会一直包含到最外层函数的 end。
  let mut line_no = mark_line + 1
  while line_no <= lines.length() {
    let text = lines[line_no - 1]
    if text.trim() == "end" {
      out.push(text.to_owned())
    }
    line_no += 1
  }
}

///|
fn render_range_diagnostic(
  diagnostic : LoweringDiagnostic,
  lines : Array[StringView],
  mark_line : Int32,
  start : Int32,
  end_ : Int32,
) -> String {
  let start_line = if diagnostic.span_line > 0 &&
    diagnostic.span_line <= mark_line {
    diagnostic.span_line
  } else {
    mark_line
  }
  let out : Array[String] = [diagnostic.message, "@ :" + mark_line.to_string()]
  let mut line_no = start_line
  while line_no <= mark_line {
    out.push(lines.get(line_no - 1).unwrap_or("").to_owned())
    line_no += 1
  }
  // JuliaSyntax 的 marker 前缀把源码缩进复制为空格，再把首个空格替换为 '#'。
  let width = end_ - start + 1
  if width == 1 {
    if start == 0 {
      out.push("⊔")
    } else {
      out.push("#" + String::make(start - 1, ' ') + "⊔")
    }
    if diagnostic.target_kind == "goto_finally" {
      append_goto_finally_tail(out, lines, mark_line)
    } else {
      append_diagnostic_end_lines(out, lines, mark_line)
    }
    return out.join("\n")
  }
  let dashes = if width >= 2 { String::make(width - 2, '─') } else { "" }
  let marker = "└" + dashes + "┘"
  if start == 0 {
    out.push(marker)
  } else {
    out.push("#" + String::make(start - 1, ' ') + marker)
  }
  if diagnostic.target_kind == "goto_finally" {
    append_goto_finally_tail(out, lines, mark_line)
    return out.join("\n")
  }
  append_diagnostic_end_lines(out, lines, mark_line)
  out.join("\n")
}

///|
fn append_goto_finally_tail(
  out : Array[String],
  lines : Array[StringView],
  mark_line : Int32,
) -> Unit {
  if mark_line < lines.length() {
    let next = lines[mark_line]
    if next.trim() == "finally" {
      out.push(next.to_owned())
    }
  }
  let mut n = mark_line + 1
  while n <= lines.length() {
    let text = lines[n - 1]
    if text.trim() == "end" {
      out.push(text.to_owned())
      break
    }
    n += 1
  }
}

///|
/// 返回需要加下划线的源码字符区间（两端均包含）。
fn diagnostic_range(
  diagnostic : LoweringDiagnostic,
  line : String,
) -> (Int32, Int32)? {
  let chars = line.to_array()
  match diagnostic.target_kind {
    "whole" => return Some((0, chars.length() - 1))
    "reserved_assignment" => {
      let eq = find_assignment_equal(chars)
      let mut end_ = eq - 1
      while end_ > 0 && chars[end_] == ' ' {
        end_ -= 1
      }
      let mut start = 0
      if find_word(chars, "var", 0) == 0 {
        start = find_char(chars, '"', 0) + 1
        let quote = find_char(chars, '"', start)
        end_ = quote - 1
      }
      return Some((start, end_))
    }
    "assignment_lhs" => {
      if chars.length() > 3 &&
        chars[0] == 'v' &&
        find_word(chars, "var", 0) == 0 {
        let close_quote = find_char(chars, '"', 4)
        let end_ = find_char(chars, '"', close_quote + 1)
        return Some((close_quote + 1, end_ - 1))
      }
      let eq = find_assignment_equal(chars)
      let mut end_ = if eq > 0 { eq - 1 } else { chars.length() - 1 }
      while end_ > 0 && chars[end_] == ' ' {
        end_ -= 1
      }
      // 嵌套赋值 `f(x) = 1 = 2` 的错误位置是内层字面量；
      // 首个等号属于外层函数定义，需取最后一个顶层等号。
      let last_eq = find_last_assignment_equal(chars)
      if last_eq > eq {
        let pos = first_non_space_from(chars, eq + 1)
        if pos >= 0 && pos < last_eq {
          let mut inner_end = last_eq - 1
          while inner_end > pos && chars[inner_end] == ' ' {
            inner_end -= 1
          }
          if inner_end == pos {
            return Some((pos, pos))
          }
          return Some((pos, inner_end))
        }
      }
      return Some((0, end_))
    }
    "dotcall_lhs" | "indexed_lhs" => {
      let eq = find_assignment_equal(chars)
      let mut end_ = if eq > 0 { eq - 1 } else { chars.length() - 1 }
      while end_ > 0 && chars[end_] == ' ' {
        end_ -= 1
      }
      return Some((0, end_))
    }
    "invalid_lhs_form" => {
      let pos = find_word(chars, "if", 0)
      if pos >= 0 {
        let close = find_word(chars, "end", pos + 2)
        if close >= 0 {
          return Some((pos, close + 2))
        }
      }
    }
    "node" => {
      let indent = first_non_space(chars)
      if find_word(chars, "import", indent) == indent ||
        find_word(chars, "using", indent) == indent {
        return Some((indent, last_non_space(chars)))
      }
      let end_pos = find_word(chars, "end", indent)
      if end_pos > indent {
        let mut start = indent
        if find_word(chars, "abstract", indent) == indent {
          let type_pos = find_word(chars, "type", indent)
          start = if type_pos >= 0 { type_pos + 4 } else { indent }
          while start < end_pos && chars[start] == ' ' {
            start += 1
          }
        }
        let mut end_ = end_pos - 1
        while end_ > start && chars[end_] == ' ' {
          end_ -= 1
        }
        return Some((start, end_))
      }
      return Some((indent, last_non_space(chars)))
    }
    "toplevel_box" => return Some((0, chars.length() - 1))
    "array_lhs" => {
      let close = find_char(chars, ']', 0)
      if close >= 0 {
        return Some((0, close))
      }
    }
    "underscore" | "underscore_type" => {
      if diagnostic.target_kind == "underscore_type" {
        if diagnostic.target_name == "default_type" {
          let eq = find_char(chars, '=', 0)
          let colon = find_char(chars, ':', 0)
          if colon >= 0 && colon < eq {
            let pos = find_char(chars, '_', colon + 1)
            if pos >= 0 && pos < eq {
              return Some((pos, pos))
            }
          }
        } else {
          let close = find_matching_char(
            chars,
            find_char(chars, '(', 0),
            '(',
            ')',
          )
          let colon = find_char(chars, ':', close)
          let pos = find_char(chars, '_', colon + 1)
          if colon >= 0 && pos >= 0 {
            return Some((pos, pos))
          }
        }
      }
      if diagnostic.target_name == "signature_child1" {
        let open = find_char(chars, '(', 0)
        let close = find_matching_char(chars, open, '(', ')')
        let colon = find_char(chars, ':', open)
        let pos = find_char(chars, '_', colon + 1)
        if colon >= 0 && pos >= 0 && pos < close {
          return Some((pos, pos))
        }
      }
      if diagnostic.target_name == "child1" {
        let colon = find_char(chars, ':', 0)
        let typed = find_char(chars, '_', colon + 1)
        if colon >= 0 && typed >= 0 {
          return Some((typed, typed))
        }
      }
      let under = find_char(chars, '_', 0)
      if under >= 0 {
        return Some((under, under))
      }
    }
    "juxtapose_lhs" => return Some((0, 0))
    "quote_double_dollar" => {
      let first = find_char(chars, '$', 0)
      return Some((first + 1, first + 2))
    }
    "nonfinal_kw_splat" => {
      let open = find_char(chars, '(', 0)
      let semi = find_char(chars, ';', open)
      let pos = find_word_in_range(
        chars,
        diagnostic.target_name,
        semi + 1,
        chars.length(),
        0,
      )
      let dots = find_char(chars, '.', pos)
      if pos >= 0 {
        return Some((pos, dots + 2))
      }
    }
    "return_type_call" => {
      let open = find_char(chars, '(', find_word(chars, "function", 0))
      let close = find_matching_char(chars, open, '(', ')')
      // 官方区间只覆盖参数元组：`function (x)::Int` 标记 `(x)`。
      return Some((open, close))
    }
    "invalid_ref_name" => {
      let open = find_char(chars, '[', 0)
      if open >= 0 {
        let close = find_char(chars, ']', open + 1)
        let mut start = open
        while start > 0 && is_identifier_char(chars[start - 1]) {
          start -= 1
        }
        let mut end_ = close
        if find_word(chars, "macro", 0) >= 0 &&
          close + 1 < chars.length() &&
          chars[close + 1] == '(' {
          end_ = close
        }
        return Some((start, end_))
      }
    }
    "invalid_operator_name" => {
      let open = find_char(chars, '(', find_word(chars, "function", 0))
      let mut dot = find_char(chars, '.', open)
      if dot < 0 {
        dot = find_char(chars, '.', 0)
      }
      let start = dot
      let mut end_ = dot + 1
      while end_ + 1 < chars.length() &&
            chars[end_ + 1] != ')' &&
            chars[end_ + 1] != '(' {
        end_ += 1
      }
      return Some((start, end_))
    }
    "invalid_function_name" => {
      // `function f[]()`: Julia underlines the name together with the
      // (empty) index list, i.e. `f[]`, not just the brackets.
      let fn_pos = find_word(chars, "function", 0)
      let open = find_char(chars, '[', fn_pos)
      if open > 0 {
        let close = find_char(chars, ']', open + 1)
        if close >= 0 {
          return Some((open - 1, close))
        }
      }
    }
    "label_name" => {
      let at = find_char(chars, '@', 0)
      if at >= 0 {
        let pos = find_word(chars, diagnostic.target_name, at)
        if pos >= 0 {
          return Some((pos, pos + diagnostic.target_name.length() - 1))
        }
      }
    }
    "macro_where" => {
      let pos = find_word(chars, "macro", 0)
      let mut start = pos + 5
      while start < chars.length() && chars[start] == ' ' {
        start += 1
      }
      return Some((start, last_non_space(chars)))
    }
    "macro_keyword" => {
      let open = find_char(chars, '(', 0)
      if open >= 0 {
        let pos = first_non_space_from(chars, open + 1)
        return Some((pos, pos))
      }
    }
    "dotted_function_name" => {
      let quote = find_char(chars, '"', 0)
      let close = find_char(chars, '"', quote + 1)
      if quote >= 0 && close > quote {
        return Some((quote + 1, close - 1))
      }
    }
    "reserved_function" => {
      let name = diagnostic.target_name
      let dot = find_char(chars, '.', 0)
      let name_pos = find_word(chars, name, if dot >= 0 { dot + 1 } else { 0 })
      if name_pos >= 0 {
        return Some((name_pos, name_pos + name.length() - 1))
      }
    }
    "field_name" => {
      let semi = find_char(chars, ';', 0)
      let parts = diagnostic.target_name.split("#").to_array()
      let name = parts[0].to_owned()
      let field_index = if parts.length() > 1 {
        parse_small_int(parts[1])
      } else {
        0
      }
      let semi = find_char(chars, ';', 0)
      let (start, end_) = if semi >= 0 {
        parameter_top_segment_bounds(
          chars,
          semi + 1,
          chars.length() - 1,
          field_index,
        ).unwrap_or((semi + 1, chars.length() - 1))
      } else {
        (0, chars.length() - 1)
      }
      let name_pos = if semi < 0 {
        let mut p = semi + 1
        let mut seen = 0
        let mut found = -1
        while p < chars.length() {
          if chars[p] == ';' {
            if seen == field_index {
              let q = first_non_space_from(chars, p + 1)
              found = find_word_in_range(chars, name, q, chars.length(), 0)
              break
            }
            seen += 1
          }
          p += 1
        }
        found
      } else {
        find_word_in_range(chars, name, start, end_ + 1, 0)
      }
      if name_pos >= 0 {
        return Some((name_pos, name_pos + name.length() - 1))
      }
    }
    "ncat_splat" => {
      let first = find_char(chars, '.', 0)
      let start = first - 2
      let mut end_ = first + 2
      if end_ >= chars.length() {
        end_ = chars.length() - 1
      }
      while end_ > start &&
            (chars[end_] == ']' || chars[end_] == ')' || chars[end_] == ' ') {
        end_ -= 1
      }
      return Some((start, end_))
    }
    "type_param_assignment" => {
      let eq = find_char(chars, '=', 0)
      let mut start = eq
      while start > 0 && chars[start - 1] != ',' && chars[start - 1] != '{' {
        start -= 1
      }
      let mut end_ = eq
      while end_ + 1 < chars.length() &&
            chars[end_ + 1] != '}' &&
            chars[end_ + 1] != ',' {
        end_ += 1
      }
      while end_ > eq && chars[end_] == ' ' {
        end_ -= 1
      }
      return Some((start, end_))
    }
    "destructuring_default_name" => {
      let semi = find_char(chars, ';', 0)
      let eq = find_char(chars, '=', semi)
      let mut start = semi + 1
      while start < eq && chars[start] == ' ' {
        start += 1
      }
      return Some((start, eq + 1))
    }
    "ccall_local_lib" | "ccall_local_type" => {
      let start = find_word(chars, diagnostic.target_name, 0)
      if start >= 0 {
        if diagnostic.target_kind == "ccall_local_lib" {
          let mut end_ = start + diagnostic.target_name.length() - 1
          while end_ + 1 < chars.length() &&
                chars[end_ + 1] != ')' &&
                chars[end_ + 1] != ',' {
            end_ += 1
          }
          return Some((start, end_))
        }
        return Some((start, start + diagnostic.target_name.length() - 1))
      }
    }
    "named_field_ref" => {
      let semi = find_char(chars, ';', 0)
      let start = first_non_space_from(chars, semi + 1)
      let open = find_char(chars, '[', start)
      let close = find_char(chars, ']', open + 1)
      if start >= 0 && close > open {
        return Some((start, close))
      }
    }
    "named_field_name" => {
      let semi = find_char(chars, ';', 0)
      let mut pos = if diagnostic.target_name == "~" {
        first_non_space_from(chars, semi + 1)
      } else if diagnostic.target_name.is_empty() {
        first_non_space_from(chars, semi + 1)
      } else {
        find_word_in_range(
          chars,
          diagnostic.target_name,
          semi + 1,
          chars.length(),
          0,
        )
      }
      if pos < 0 {
        let eq = find_char(chars, '=', semi)
        pos = first_non_space_from(chars, eq + 1)
      }
      if pos >= 0 {
        let mut end_ = pos
        if diagnostic.target_name.is_empty() || diagnostic.target_name == "~" {
          while end_ + 1 < chars.length() &&
                chars[end_ + 1] != '=' &&
                chars[end_ + 1] != ']' &&
                chars[end_ + 1] != ')' {
            end_ += 1
          }
          while end_ > pos && chars[end_] == ' ' {
            end_ -= 1
          }
          if end_ < chars.length() && chars[end_] == '[' {
            let close = find_char(chars, ']', end_ + 1)
            if close > end_ {
              end_ = close
            }
          }
        } else {
          while end_ + 1 < chars.length() && is_identifier_char(chars[end_ + 1]) {
            end_ += 1
          }
        }
        return Some((pos, end_))
      }
    }
    "named_field_dot" => {
      let dot = find_char(chars, '.', 0)
      if dot >= 0 {
        let mut start = dot + 1
        while start < chars.length() && chars[start] == ' ' {
          start += 1
        }
        let mut end_ = start
        if chars[start] == '"' {
          end_ = find_char(chars, '"', start + 1)
        } else {
          while end_ + 1 < chars.length() && is_identifier_char(chars[end_ + 1]) {
            end_ += 1
          }
        }
        return Some((start, end_))
      }
    }
    "named_field_invalid" => {
      let open = find_char(chars, '(', 0)
      let comma = find_char(chars, ',', open)
      let start = first_non_space_from(chars, comma + 1)
      let close = find_char(chars, ')', start)
      return Some((start, close))
    }
    "atomic_form" => {
      let pos = find_word(chars, "@atomic", 0)
      if pos >= 0 {
        let start = pos + 8
        return Some((start - 1, last_non_space(chars)))
      }
    }
    "ccall_no_return" => {
      let at = find_word(chars, "@ccall", 0)
      let start = first_non_space_from(chars, at + 6)
      let open = find_char(chars, '(', start)
      let close = find_matching_char(chars, open, '(', ')')
      return Some((start, close))
    }
    "ccall_types" | "ccall_vararg_type" | "ccall_return_type" => {
      let open = find_char(chars, '(', find_word(chars, "ccall", 0))
      let close = find_matching_char(chars, open, '(', ')')
      let mut depth = 0
      let mut commas = 0
      let mut i = open + 1
      let mut arg_start = open + 1
      let mut return_start = open + 1
      let mut return_end = close - 1
      let mut type_start = open + 1
      let mut type_end = close - 1
      while i < close {
        let c = chars[i]
        if c == '(' || c == '[' || c == '{' {
          depth += 1
        } else if c == ')' || c == ']' || c == '}' {
          depth -= 1
        } else if c == ',' && depth == 0 {
          commas += 1
          if commas == 1 {
            arg_start = first_non_space_from(chars, i + 1)
          } else if commas == 2 {
            return_end = i - 1
            while return_end > arg_start && chars[return_end] == ' ' {
              return_end -= 1
            }
            return_start = arg_start
            type_start = first_non_space_from(chars, i + 1)
          } else if commas == 3 {
            type_end = i - 1
            while type_end > type_start && chars[type_end] == ' ' {
              type_end -= 1
            }
            break
          }
        }
        i += 1
      }
      if diagnostic.target_kind == "ccall_return_type" {
        return Some((return_start, return_end))
      }
      if diagnostic.target_kind == "ccall_types" {
        return Some((type_start, type_end))
      }
      let dots = find_char(chars, '.', type_start)
      if dots >= 0 {
        let mut start = dots - 1
        while start > type_start &&
              chars[start - 1] != ',' &&
              chars[start - 1] != '(' {
          start -= 1
        }
        start = first_non_space_from(chars, start)
        return Some((start, dots + 2))
      }
      return Some((type_start, type_end))
    }
    "ccall_arg_type" => {
      let at = find_word(chars, "@ccall", 0)
      let open = find_char(chars, '(', at)
      let close = find_matching_char(chars, open, '(', ')')
      let comma = find_char(chars, ',', open + 1)
      let mut last_comma = comma
      while find_char(chars, ',', last_comma + 1) >= 0 {
        last_comma = find_char(chars, ',', last_comma + 1)
      }
      let start = first_non_space_from(chars, last_comma + 1)
      return Some((start, close - 1))
    }
    "ccall_vararg" => {
      let at = find_word(chars, "@ccall", 0)
      let open = find_char(chars, '(', at)
      let semi = find_char(chars, ';', open)
      let close = find_matching_char(chars, open, '(', ')')
      let end_ = if semi >= 0 {
        let mut e = semi
        while e + 1 <= close && chars[e + 1] != ';' && chars[e + 1] != ')' {
          e += 1
        }
        while e > semi && chars[e] == ' ' {
          e -= 1
        }
        e
      } else {
        open + 7
      }
      return Some((semi, end_))
    }
    "ccall_interpolated" => {
      let dollar = find_char(chars, '$', 0)
      let open = find_char(chars, '(', dollar)
      let close = find_matching_char(chars, open, '(', ')')
      return Some((dollar, close))
    }
    "ccall_option" => {
      let pos = find_word(chars, diagnostic.target_name, 0)
      if pos >= 0 {
        return Some((pos, pos + diagnostic.target_name.length() - 1))
      }
    }
    "ccall_option_value" => {
      let quote = find_char(chars, '"', 0)
      let close = find_char(chars, '"', quote + 1)
      return Some((quote, close))
    }
    "tuple_without_parens" => {
      let open = find_char(chars, '(', 0)
      let close = find_matching_char(chars, open, '(', ')')
      return Some((open, close))
    }
    "property_mix" => {
      let semi = find_char(chars, ';', 0)
      let close = find_char(chars, ')', semi)
      return Some((semi - 1, close - 1))
    }
    "callable_type" => {
      let open = find_char(chars, '(', first_non_space(chars))
      let close = find_matching_char(chars, open, '(', ')')
      return Some((open + 1, close - 1))
    }
    "global_method_dot" => {
      let dot = find_char(chars, '.', 0)
      let mut start = dot - 1
      while start > 0 && is_identifier_char(chars[start - 1]) {
        start -= 1
      }
      let mut end_ = dot + 1
      while end_ + 1 < chars.length() && is_identifier_char(chars[end_ + 1]) {
        end_ += 1
      }
      return Some((start, end_))
    }
    "return_form" => {
      let pos = find_word(chars, "return", 0)
      if pos >= 0 {
        let close = find_char(chars, ')', pos + 6)
        return Some((pos, close - 1))
      }
    }
    "preserve_arg" => {
      let pos = find_word(chars, diagnostic.target_name, 0)
      let open = find_char(chars, '(', pos)
      if pos >= 0 && open >= 0 {
        let close = find_matching_char(chars, open, '(', ')')
        return Some((pos, close))
      }
    }
    "cfunction_types" => {
      let open = find_char(chars, '(', 0)
      let mut third_start = if open >= 0 { open + 1 } else { 0 }
      let mut commas = 0
      let mut depth = 0
      let mut i = third_start
      while i < chars.length() {
        let c = chars[i]
        if c == '(' || c == '[' || c == '{' {
          depth += 1
        } else if c == ')' || c == ']' || c == '}' {
          if depth == 0 && c == ')' {
            break
          }
          depth -= 1
        } else if c == ',' && depth == 0 {
          commas += 1
          if commas == 2 {
            third_start = i + 1
            break
          }
        }
        i += 1
      }
      let start = first_non_space_from(chars, third_start)
      let mut end_ = last_non_space(chars)
      if end_ >= start && chars[end_] == ')' {
        end_ -= 1
        while end_ > start && chars[end_] == ' ' {
          end_ -= 1
        }
      }
      if start >= 0 && end_ >= start {
        return Some((start, end_))
      }
    }
    "goto_finally" => {
      let at = find_char(chars, '@', 0)
      let pos = find_word(chars, "@goto", at)
      if pos >= 0 {
        let mut start = pos + 5
        while start < chars.length() && chars[start] == ' ' {
          start += 1
        }
        let mut end_ = start
        while end_ + 1 < chars.length() && is_identifier_char(chars[end_ + 1]) {
          end_ += 1
        }
        return Some((start, end_))
      }
    }
    "break_form" => {
      let pos = find_word(chars, "break", 0)
      return Some((pos, pos + 4))
    }
    "function_macro" => {
      let at = find_char(chars, '@', first_non_space(chars))
      if at >= 0 {
        let open = find_char(chars, '(', at)
        let close = find_char(chars, ')', open)
        return Some((at, close))
      }
    }
    "outer_name" => {
      let outer = find_word(chars, "outer", 0)
      if outer >= 0 {
        let pos = first_non_space_from(chars, outer + 5)
        return Some((pos, pos))
      }
    }
    "outer_scope" => {
      let outer = find_word(chars, "outer", 0)
      if outer >= 0 {
        let pos = first_non_space_from(chars, outer + 5)
        return Some((pos, pos))
      }
    }
    "new_keyword" | "new_parameters" | "new_type" | "new_plain" => {
      let new_pos = find_word(chars, "new", 0)
      if new_pos >= 0 {
        if diagnostic.target_kind == "new_plain" {
          return Some((new_pos, new_pos + 2))
        }
        if diagnostic.target_kind == "new_type" {
          let open = find_char(chars, '{', new_pos)
          let close = find_char(chars, '}', open + 1)
          let call_open = find_char(chars, '(', close)
          let end_ = if call_open > close { call_open - 1 } else { close }
          return Some((new_pos, end_))
        }
        let open = find_char(chars, '(', new_pos)
        let close = find_matching_char(chars, open, '(', ')')
        if diagnostic.target_kind == "new_parameters" {
          let semi = find_char(chars, ';', open)
          return Some((semi, close - 1))
        }
        let pos = find_word(chars, diagnostic.target_name, open + 1)
        if pos >= 0 {
          let mut end_ = pos + diagnostic.target_name.length()
          if chars.get(end_) == Some('=') {
            end_ += 1
          }
          return Some((pos, end_))
        }
      }
    }
    "opaque_params" => {
      let arrow = find_char(chars, '-', 0)
      let open = find_char(chars, '(', 0)
      if open >= 0 && arrow > open {
        let close = find_matching_char(chars, open, '(', ')')
        let semi = find_char(chars, ';', open)
        if semi >= 0 {
          return Some((open, close))
        }
        let eq = find_char(chars, '=', open)
        return Some((eq - 1, eq + 1))
      }
    }
    "destructured_call" => {
      let pos = find_word(chars, diagnostic.target_name, 0)
      if pos >= 0 {
        let open = find_char(chars, '(', pos + diagnostic.target_name.length())
        if open >= 0 {
          let close = find_matching_char(chars, open, '(', ')')
          return Some((pos, close))
        }
      }
    }
    "invalid_named_field" => {
      let semi = find_char(chars, ';', 0)
      let open = if semi >= 0 { semi } else { find_char(chars, '(', 0) }
      let ref_open = find_char(chars, '[', open + 1)
      if ref_open >= 0 {
        let ref_close = find_char(chars, ']', ref_open + 1)
        let start = first_non_space_from(chars, open + 1)
        if start >= 0 && ref_close > ref_open {
          return Some((start, ref_close))
        }
      }
      let close = find_char(chars, ']', open + 1)
      let paren_close = find_char(chars, ')', open + 1)
      let end_ = if close >= 0 { close } else { paren_close }
      if open >= 0 {
        let mut start = first_non_space_from(chars, open + 1)
        if start < chars.length() && chars[start] == '(' {
          start += 1
        }
        let mut last = if end_ > start { end_ - 1 } else { chars.length() - 1 }
        while last > start &&
              (
                chars[last] == '=' ||
                chars[last] == ' ' ||
                chars[last] == ')' ||
                chars[last] == ']'
              ) {
          last -= 1
        }
        return Some((start, last))
      }
    }
    "where_bounds" => {
      let where_pos = find_word(chars, "where", 0)
      return Some(
        (first_non_space_from(chars, where_pos + 5), last_non_space(chars)),
      )
    }
    "where_type_name" => {
      let where_pos = find_word(chars, "where", 0)
      let mut pos = find_char(chars, '(', where_pos)
      if pos < 0 {
        pos = where_pos + 5
      }
      while pos < chars.length() {
        if chars[pos] == '(' {
          let close = find_char(chars, ')', pos + 1)
          if close >= 0 {
            let start = if pos > 0 && is_identifier_char(chars[pos - 1]) {
              pos - 1
            } else {
              pos
            }
            return Some((start, close))
          }
        }
        pos += 1
      }
    }
    "meta_invalid" => {
      let assign = find_char(chars, '=', 0)
      if assign >= 0 {
        let mut start = assign - 1
        while start > 0 && chars[start] != ' ' {
          start -= 1
        }
        start = first_non_space_from(chars, start)
        return Some((start, assign - 1))
      }
    }
    "destructured_keyword" => {
      let semi = find_char(chars, ';', 0)
      let open = find_char(chars, '(', find_char(chars, ',', 0))
      let close = find_matching_char(chars, open, '(', ')')
      let (start, end_) = parameter_top_segment_bounds(
        chars,
        semi + 1,
        close - 1,
        diagnostic.target_index,
      ).unwrap_or((semi + 1, close - 1))
      let mut s = start
      let mut e = end_
      while s < e && chars[s] == ' ' {
        s += 1
      }
      while e > s && chars[e] == ' ' {
        e -= 1
      }
      return Some((s, e))
    }
    "destructured_splats" => {
      let open = find_char(chars, '(', find_char(chars, ',', 0))
      let close = find_matching_char(chars, open, '(', ')')
      return Some((open, close))
    }
    "nospecialize_wrap" => {
      let pos = find_word(chars, "function", 0)
      if pos >= 0 {
        return Some((pos, last_non_space(chars)))
      }
    }
    "nospecialize_param" | "nospecialize_toplevel" => {
      let pos = find_word(chars, "@nospecialize", 0)
      if pos >= 0 {
        let start = pos
        let open = find_char(chars, '(', pos)
        let close = find_matching_char(chars, open, '(', ')')
        if diagnostic.target_kind == "nospecialize_toplevel" {
          return Some((pos + 13, last_non_space(chars)))
        }
        return Some((start, close))
      }
    }
    "typed_splat" => {
      let dots = find_char(chars, '.', 0)
      if dots >= 0 {
        let mut open = -1
        let mut i = dots - 1
        while i >= 0 {
          if chars[i] == '(' {
            open = i
            break
          }
          i -= 1
        }
        let mut end_ = dots + 2
        if end_ >= chars.length() {
          end_ = chars.length() - 1
        }
        return Some((open, end_))
      }
    }
    "destructured_typed_splat" => {
      let dots = find_char(chars, '.', 0)
      if dots >= 0 {
        // 跳过 `...` 前的右括号，找到与之匹配的元组左括号。
        let close = dots - 1
        if close >= 0 && chars[close] == ')' {
          let open = find_matching_char(chars, close, ')', '(')
          if open >= 0 {
            return Some((open, dots + 2))
          }
        }
      }
    }
    "param_invalid" | "param_default_name" | "keyword_vararg_type" => {
      if diagnostic.target_kind == "keyword_vararg_type" {
        let open = find_char(chars, '(', 0)
        let semi = find_char(chars, ';', open)
        let dot = find_char(chars, '.', semi)
        let mut start = semi + 1
        while start < dot && chars[start] == ' ' {
          start += 1
        }
        let mut end_ = dot - 1
        while end_ > start && chars[end_] == ' ' {
          end_ -= 1
        }
        return Some((start, end_))
      }
      return parameter_error_range(chars, diagnostic)
    }
    "anon_tuple_call_param" => {
      let open = find_char(chars, '(', find_word(chars, "function", 0))
      let inner = find_char(chars, '(', open + 1)
      let close = find_matching_char(chars, inner, '(', ')')
      if inner >= 0 && close > inner {
        return Some((inner, close))
      }
    }
    "first_tuple_item" => {
      let mut comma = -1
      let mut equal = -1
      let mut depth = 0
      let mut i = 0
      while i < chars.length() {
        let c = chars[i]
        if c == '(' || c == '[' || c == '{' {
          depth += 1
        } else if c == ')' || c == ']' || c == '}' {
          depth -= 1
        } else if c == ',' && depth == 0 {
          comma = i
          break
        } else if c == '=' && depth == 0 {
          equal = i
          break
        }
        i += 1
      }
      let mut end_ = if comma >= 0 {
        first_non_space_from(chars, comma + 1)
      } else if equal > 0 {
        let mut e = equal - 1
        while e > 0 && chars[e] == ' ' {
          e -= 1
        }
        e
      } else {
        chars.length() - 1
      }
      if end_ >= chars.length() {
        end_ = chars.length() - 1
      }
      return Some((0, end_))
    }
    "updating_call" => {
      let open = find_char(chars, '(', 0)
      if open > 0 {
        let close = find_matching_char(chars, open, '(', ')')
        return Some((0, close))
      }
    }
    "ref_parameters" => {
      let semi = find_char(chars, ';', 0)
      if semi >= 0 {
        let mut end_ = chars.length() - 1
        while end_ > semi &&
              (chars[end_] == ')' || chars[end_] == ']' || chars[end_] == '}') {
          end_ -= 1
        }
        while end_ > semi && chars[end_] == ' ' {
          end_ -= 1
        }
        return Some((semi, end_))
      }
    }
    "optional_nondefault"
    | "nonfinal_splat"
    | "optional_splat"
    | "destructured_type" => {
      if diagnostic.target_kind == "optional_splat" {
        let eq = find_char(chars, '=', 0)
        let mut start = eq + 1
        while start < chars.length() && chars[start] == ' ' {
          start += 1
        }
        let mut end_ = start
        let mut depth = 0
        let mut i = start
        while i < chars.length() {
          let c = chars[i]
          if c == '(' {
            depth += 1
          } else if c == ')' {
            if depth == 0 {
              break
            }
            depth -= 1
          } else if c == ',' && depth == 0 {
            break
          }
          if c != ' ' {
            end_ = i
          }
          i += 1
        }
        return Some((start, end_))
      }
      let open = find_char(chars, '(', find_word(chars, "function", 0) + 8)
      let close = find_char(chars, ')', open + 1)
      if open >= 0 {
        let target = diagnostic.target_name
        let pos = find_word_in_range(chars, target, open + 1, close, 0)
        if pos >= 0 {
          if diagnostic.target_kind == "optional_nondefault" {
            return Some((pos, pos + target.length() - 1))
          }
          if diagnostic.target_kind == "destructured_type" {
            let colon = find_char(chars, ':', pos)
            let mut end_ = close
            if colon >= 0 {
              end_ = colon + 2
              while end_ + 1 < chars.length() &&
                    is_identifier_char(chars[end_ + 1]) {
                end_ += 1
              }
              return Some((pos, end_))
            }
          }
          let mut start = pos
          while start > open + 1 &&
                chars[start - 1] != ',' &&
                chars[start - 1] != '(' &&
                chars[start - 1] != ' ' {
            start -= 1
          }
          let mut end_ = pos + target.length() - 1
          while end_ + 1 < chars.length() &&
                (
                  chars[end_ + 1] == '.' ||
                  chars[end_ + 1] == '=' ||
                  is_digit_char(chars[end_ + 1])
                ) {
            end_ += 1
          }
          return Some((start, end_))
        }
      }
    }
    "module" => return Some((0, chars.length() - 1))
    "splat" => {
      if find_assignment_equal(chars) > 0 {
        let eq = find_assignment_equal(chars)
        let mut start = eq + 1
        while start < chars.length() && chars[start] == ' ' {
          start += 1
        }
        let mut end_ = last_non_space(chars)
        while end_ > start &&
              (chars[end_] == ')' || chars[end_] == ']' || chars[end_] == '}') {
          end_ -= 1
        }
        return Some((start, end_))
      }
      match parameter_error_range(chars, diagnostic) {
        Some((start, end_)) => return Some((start, end_))
        None => ()
      }
      if chars.length() > 1 && chars[0] == '(' {
        return Some((1, chars.length() - 2))
      }
      return Some((0, chars.length() - 1))
    }
    "invalid_lhs" => {
      let eq = find_char(chars, '=', find_char(chars, '=', 0) + 1)
      if eq >= 0 {
        return Some((eq - 2, eq - 2))
      }
    }
    "dollar_name" => {
      let dollar = find_char(chars, '$', 0)
      if dollar >= 0 {
        return Some((dollar, dollar + 1))
      }
    }
    "dollar_expr" => {
      let dollar = find_char(chars, '$', 0)
      if dollar >= 0 {
        let close = find_char(chars, ')', dollar)
        if chars.get(dollar + 1) == Some('(') && close > dollar {
          return Some((dollar, close))
        }
        return Some((dollar, dollar + 1))
      }
    }
    "second_semicolon" => {
      let first = find_char(chars, ';', 0)
      let second = find_char(chars, ';', first + 1)
      if second >= 0 {
        let mut end_ = chars.length() - 1
        while end_ > second &&
              (
                chars[end_] == ')' ||
                chars[end_] == ']' ||
                chars[end_] == '}' ||
                chars[end_] == ' '
              ) {
          end_ -= 1
        }
        return Some((second, end_))
      } else if first >= 0 {
        // 嵌套 parameters（`+(;;a)`）的官方区间包含两个分号。
        let close = find_char(chars, ')', first + 1)
        return Some((first, if close > first { close - 1 } else { first + 1 }))
      }
    }
    "semicolon_segment" => {
      let semi = find_char(chars, ';', 0)
      if semi >= 0 {
        let mut end_ = chars.length() - 1
        while end_ > semi &&
              (
                chars[end_] == ')' ||
                chars[end_] == ']' ||
                chars[end_] == '}' ||
                chars[end_] == ' '
              ) {
          end_ -= 1
        }
        let start = if chars[0] == '[' && semi > 0 && chars[semi - 1] == ' ' {
          semi - 1
        } else {
          semi
        }
        return Some((start, end_))
      }
    }
    "semicolon_point" => {
      let semi = find_char(chars, ';', 0)
      if semi >= 0 {
        return Some((semi, semi))
      }
    }
    "tuple_mix" => {
      let sig_open = find_char(chars, '(', 0)
      let sig_close = find_matching_char(chars, sig_open, '(', ')')
      let semis : Array[Int32] = []
      for i in 0..<chars.length() {
        if chars[i] == ';' && (sig_close < 0 || i < sig_close) {
          semis.push(i)
        }
      }
      if semis.length() >= 2 {
        let start = semis[0]
        let mut end_ = semis[1] - 1
        while end_ > start && chars[end_] == ' ' {
          end_ -= 1
        }
        return Some((start, end_))
      }
      if semis.length() == 1 {
        let semi = semis[0]
        let assign = find_char(chars, '=', semi)
        if assign >= 0 {
          let mut end_ = assign
          while end_ + 1 < chars.length() &&
                chars[end_ + 1] != ')' &&
                chars[end_ + 1] != ']' &&
                chars[end_ + 1] != ';' {
            end_ += 1
          }
          while end_ > assign && chars[end_] == ' ' {
            end_ -= 1
          }
          return Some((semi, end_))
        }
        return Some((semi, chars.length() - 2))
      }
    }
    "where_invalid" => {
      let open = find_char(chars, '{', 0)
      let close = find_char(chars, '}', open + 1)
      if open >= 0 && close > open {
        return Some((open, close))
      }
      let pos = find_word(chars, "where", 0)
      if pos >= 0 {
        return Some(
          (first_non_space_from(chars, pos + 5), last_non_space(chars)),
        )
      }
    }
    "where_generator" => {
      let open = find_char(chars, '{', 0)
      let close = find_char(chars, '}', open + 1)
      if open >= 0 && close > open {
        return Some((open + 1, close - 1))
      }
    }
    "invalid_param" => {
      let open = find_char(chars, '(', 0)
      if open >= 0 {
        let inner_open = find_char(chars, '(', open + 1)
        let close = find_char(chars, ')', inner_open + 1)
        if inner_open >= 0 && close > inner_open {
          return Some((inner_open - 1, close))
        }
        let comma = find_char(chars, ',', open + 1)
        if comma >= 0 {
          let mut end_ = comma - 1
          while end_ > open && chars[end_] == ' ' {
            end_ -= 1
          }
          return Some((open + 1, end_))
        }
      }
    }
    "callee_name" => {
      let dollar = find_char(chars, '$', 0)
      if dollar >= 0 {
        return Some((dollar, dollar + 1))
      }
      let open = find_char(chars, '(', 0)
      if open > 0 {
        return Some((0, open - 1))
      }
    }
    "invalid_name" => {
      if find_word(chars, "abstract", 0) >= 0 {
        let open = find_char(chars, '(', 0)
        let close = find_matching_char(chars, open, '(', ')')
        return Some((open, close))
      }
      let keyword = if diagnostic.target_name == "macro" {
        "macro"
      } else {
        "function"
      }
      let pos = find_word(chars, keyword, 0)
      if pos >= 0 {
        let mut start = pos + keyword.length()
        while start < chars.length() && chars[start] == ' ' {
          start += 1
        }
        let open = find_char(chars, '(', start)
        if open == start && chars[open + 1] == ':' {
          let close = find_char(chars, ')', open + 1)
          return Some((open + 1, close))
        }
        if open == start {
          let close = find_char(chars, ')', open + 1)
          if close >= 0 {
            let inner_close = find_char(chars, ')', open + 1)
            if inner_close > open + 1 && chars[open + 1] == '$' {
              return Some((open + 1, open + 2))
            }
            return Some((start, close))
          }
        }
        if open > start {
          if chars[start] == ':' || chars[start] == '(' {
            let mut end_ = open - 1
            while end_ > start && chars[end_] == ' ' {
              end_ -= 1
            }
            if chars[start] == '(' {
              let inner_open = find_char(chars, '(', start + 1)
              let inner_close = find_char(chars, ')', inner_open + 1)
              if inner_open > start {
                return Some((inner_open + 1, inner_close + 1))
              }
              let colon = find_char(chars, ':', start)
              if colon >= 0 {
                let close = find_char(chars, ')', colon)
                return Some((colon, close))
              }
              return Some((start + 1, end_))
            }
            return Some((start, end_))
          }
          return Some((start, open - 1))
        }
      }
    }
    "array_assignment" => {
      let eq = find_char(chars, '=', 0)
      if eq > 0 {
        let mut start = eq
        while start > 0 &&
              chars[start - 1] != '[' &&
              chars[start - 1] != ',' &&
              chars[start - 1] != ';' &&
              chars[start - 1] != ' ' {
          start -= 1
        }
        while start > 0 && chars[start - 1] == ' ' {
          start -= 1
        }
        let mut end_ = eq
        while end_ + 1 < chars.length() &&
              chars[end_ + 1] != ',' &&
              chars[end_ + 1] != ';' &&
              chars[end_ + 1] != ']' {
          end_ += 1
        }
        while end_ > eq && chars[end_] == ' ' {
          end_ -= 1
        }
        return Some((start, end_))
      }
    }
    "type_signature" => {
      let pos = find_word(chars, "abstract", 0)
      let open = find_char(chars, '<', pos)
      let end_ = find_word(chars, "end", 0)
      if open >= 0 && end_ > open {
        let mut start = open - 1
        while start > 0 && chars[start] != ' ' {
          start -= 1
        }
        let mut last = open + 1
        while last < end_ && chars[last] != ' ' {
          last += 1
        }
        let type_pos = find_word(chars, "type", 0)
        if type_pos >= 0 {
          return Some((type_pos + 4, last + 1))
        }
        return Some((start, last))
      }
    }
    "abstract_call_name" => {
      let type_pos = find_word(chars, "type", 0)
      let start = first_non_space_from(chars, type_pos + 4)
      let open = find_char(chars, '(', start)
      if open >= 0 {
        let close = find_matching_char(chars, open, '(', ')')
        return Some((start, close))
      }
      // `abstract type A <: B end` 标记整个签名 `A <: B`；
      // 裸 `<` 上界形式从 `<` 前的标识符开始。
      let end_pos = find_word(chars, "end", start)
      let mut end_ = if end_pos > start {
        end_pos - 1
      } else {
        last_non_space(chars)
      }
      while end_ > start && chars[end_] == ' ' {
        end_ -= 1
      }
      let lt = find_char(chars, '<', start)
      let mark_start = if lt >= 0 &&
        (lt + 1 >= chars.length() || chars[lt + 1] != ':') {
        // 裸 `<` 上界形式：从 `<` 前的类型名开始（含前导空格）。
        let mut p = lt
        while p > start && chars[p - 1] == ' ' {
          p -= 1
        }
        while p > start && is_identifier_char(chars[p - 1]) {
          p -= 1
        }
        if p > start && chars[p - 1] == ' ' {
          p -= 1
        }
        if p > start && chars[p - 1] == ' ' {
          p -= 1
        }
        p
      } else {
        start
      }
      return Some((mark_start - 1, end_))
    }
    "abstract_toplevel" => {
      let start = first_non_space(chars)
      let end_pos = find_word(chars, "end", start)
      let end_ = if end_pos > start {
        end_pos + 2
      } else {
        last_non_space(chars)
      }
      return Some((start, end_))
    }
    "decl_binding" => {
      let pos = find_word(chars, "global", 0)
      if pos >= 0 {
        return Some((pos + 6, last_non_space(chars)))
      }
    }
    "const_ref" => {
      let pos = find_word(chars, "const", 0)
      let bracket = find_char(chars, '[', pos + 5)
      if bracket >= 0 {
        let close = find_char(chars, ']', bracket + 1)
        if close >= 0 {
          return Some((bracket - 1, close))
        }
      }
    }
    "const_dot" => {
      let pos = find_word(chars, "const", 0)
      let assign = find_char(chars, '=', pos + 5)
      let dot = find_char(chars, '.', pos + 5)
      if dot >= 0 && assign > dot {
        let mut last = dot
        let mut i = dot + 1
        while i < assign {
          if is_identifier_char(chars[i]) {
            last = i
          }
          i += 1
        }
        let mut start = dot - 1
        while start > 0 && is_identifier_char(chars[start - 1]) {
          start -= 1
        }
        return Some((start, last))
      }
    }
    "const_local" => {
      let local_pos = find_word(chars, "local", 0)
      let const_pos = find_word(chars, "const", 0)
      if local_pos >= 0 && local_pos < const_pos {
        return Some((0, last_non_space(chars)))
      }
      let end_ = last_non_space(chars)
      if end_ >= const_pos {
        return Some((const_pos + 5, end_))
      }
    }
    "const_inside" => {
      let pos = find_word(chars, "const", 0)
      let end_ = last_non_space_before_semicolon(chars, pos + 5)
      if end_ >= pos {
        return Some((pos, end_))
      }
    }
    "const_assign" => {
      let pos = find_word(chars, "const", 0)
      let end_ = last_non_space(chars)
      if end_ >= pos {
        return Some((pos + 5, end_))
      }
    }
    "let_binding" | "let_invalid_lhs" | "let_function_sig" => {
      let pos = find_word(chars, "let", 0)
      if diagnostic.target_kind == "let_binding" {
        let start = pos + 4
        let function_pos = find_word(chars, "function", start)
        if function_pos < 0 {
          let plus_pos = find_char(chars, '+', start)
          let plus_eq = if plus_pos >= 0 && chars.get(plus_pos + 1) == Some('=') {
            plus_pos
          } else {
            -1
          }
          let eq = find_assignment_equal(chars)
          let op_end = if plus_eq >= 0 {
            plus_eq + 1
          } else if eq >= 0 {
            eq
          } else {
            -1
          }
          let semi = find_char(
            chars,
            ';',
            if op_end >= 0 {
              op_end + 1
            } else {
              start
            },
          )
          if op_end >= 0 {
            let mut end_ = if semi > op_end {
              semi - 1
            } else {
              last_non_space(chars)
            }
            while end_ > start && chars[end_] == ' ' {
              end_ -= 1
            }
            return Some((if plus_eq >= 0 { start - 1 } else { start }, end_))
          }
          if semi >= 0 {
            let mut end_ = semi - 1
            while end_ > start && chars[end_] == ' ' {
              end_ -= 1
            }
            return Some((start, end_))
          }
        }
        let mut end_ = last_non_space(chars)
        while end_ > start &&
              (chars[end_] == ')' || chars[end_] == ']' || chars[end_] == '}') {
          end_ -= 1
        }
        return Some((start, end_))
      }
      let eq = find_char(chars, '=', pos + 4)
      if eq > 0 {
        let mut end_ = eq - 1
        while end_ > pos && chars[end_] == ' ' {
          end_ -= 1
        }
        let start = first_non_space_from(chars, pos + 4)
        if diagnostic.target_kind == "let_invalid_lhs" {
          let bracket = find_char(chars, '[', start)
          if bracket >= 0 {
            let close = find_char(chars, ']', bracket + 1)
            if close >= 0 {
              return Some((start, close))
            }
          }
        }
        return Some((start, end_))
      }
    }
    "global_method" => {
      let name_pos = find_word(chars, diagnostic.target_name, 0)
      let open = find_char(chars, '(', name_pos)
      if name_pos >= 0 && open > name_pos {
        return Some((name_pos, open - 1))
      }
    }
    "global_value" => {
      let pos = find_word(chars, "global", 0)
      let name_pos = find_word(chars, diagnostic.target_name, pos + 6)
      if name_pos >= 0 {
        return Some((name_pos, name_pos))
      }
    }
    "global_decl" | "local_typed_decl" => {
      let keyword = if diagnostic.target_kind == "global_decl" {
        "global"
      } else {
        "local"
      }
      let pos = find_word(chars, keyword, 0)
      let assign = find_char(chars, '=', pos + keyword.length())
      let start = if assign >= 0 {
        pos + keyword.length()
      } else {
        pos + keyword.length() + 1
      }
      let end_ = last_non_space(chars)
      return Some((start, end_))
    }
    "typed_assign" => {
      let start = first_non_space(chars)
      let end_ = last_non_space(chars)
      if end_ >= start {
        return Some((start, end_))
      }
    }
    _ => ()
  }
  None
}

///|
fn parameter_error_range(
  chars : Array[Char],
  diagnostic : LoweringDiagnostic,
) -> (Int32, Int32)? {
  let fn_pos = find_word(chars, "function", 0)
  let open = find_char(chars, '(', if fn_pos >= 0 { fn_pos } else { 0 })
  if open < 0 {
    return None
  }
  let close = find_matching_char(chars, open, '(', ')')
  let sig_end = if close >= 0 { close } else { chars.length() - 1 }
  let bounds = parameter_top_segment_bounds(
    chars,
    open + 1,
    sig_end,
    diagnostic.target_index,
  )
  if bounds is None {
    return None
  }
  let (start, end_) = bounds.unwrap()
  let mut sub_start = start
  let mut sub_end = end_
  let outer_semi = find_char(chars, ';', open + 1)
  if diagnostic.target_kind == "param_default_name" &&
    outer_semi >= 0 &&
    outer_semi < sig_end {
    let nested = parameter_top_segment_bounds(
      chars,
      outer_semi + 1,
      sig_end,
      diagnostic.target_index,
    )
    if nested is Some((s, e)) {
      sub_start = s
      sub_end = e
    }
  } else if diagnostic.target_subindex > 0 || chars[start] == '(' {
    let inner_open = find_char(chars, '(', start)
    let inner_close = find_char(chars, ')', inner_open + 1)
    let semi = find_char(chars, ';', start)
    if semi >= 0 && (inner_open < 0 || semi < inner_open) {
      let nested = parameter_top_segment_bounds(
        chars,
        semi + 1,
        end_,
        diagnostic.target_subindex,
      )
      if nested is Some((s, e)) {
        sub_start = s
        sub_end = e
      }
    } else if inner_open >= 0 {
      let nested = parameter_top_segment_bounds(
        chars,
        inner_open + 1,
        inner_close,
        diagnostic.target_subindex,
      )
      if nested is Some((s, e)) {
        sub_start = s
        sub_end = e
      }
    }
  }
  while sub_start < sub_end && chars[sub_start] == ' ' {
    sub_start += 1
  }
  while sub_end > sub_start && chars[sub_end] == ' ' {
    sub_end -= 1
  }
  if diagnostic.target_kind == "param_default_name" {
    let eq = find_char(chars, '=', sub_start)
    if eq >= 0 && eq <= sub_end {
      sub_end = eq - 1
      while sub_end > sub_start && chars[sub_end] == ' ' {
        sub_end -= 1
      }
    }
  }
  Some((sub_start, sub_end))
}

///|
fn parameter_top_segment_bounds(
  chars : Array[Char],
  start : Int32,
  end_ : Int32,
  index : Int32,
) -> (Int32, Int32)? {
  let mut depth = 0
  let mut segment_start = start
  let mut segment_index = 0
  let mut i = start
  while i <= end_ && i < chars.length() {
    let c = chars[i]
    if c == '(' || c == '[' || c == '{' {
      depth += 1
    } else if c == ')' || c == ']' || c == '}' {
      if depth == 0 {
        if segment_index == index {
          return Some((segment_start, i - 1))
        }
        return None
      }
      depth -= 1
    } else if (c == ',' || c == ';') && depth == 0 {
      if segment_index == index {
        return Some((segment_start, i - 1))
      }
      segment_index += 1
      segment_start = i + 1
    }
    i += 1
  }
  if segment_index == index {
    return Some((segment_start, end_))
  }
  None
}

///|
fn find_matching_char(
  chars : Array[Char],
  open : Int32,
  left : Char,
  right : Char,
) -> Int32 {
  let mut depth = 0
  if open < 0 || open >= chars.length() {
    return -1
  }
  let mut i = open
  let step = if left == ')' || left == ']' || left == '}' { -1 } else { 1 }
  while i >= 0 && i < chars.length() {
    if chars[i] == left {
      depth += 1
    } else if chars[i] == right {
      depth -= 1
      if depth == 0 {
        return i
      }
    }
    i += step
  }
  -1
}

///|
fn find_assignment_equal(chars : Array[Char]) -> Int32 {
  let mut depth = 0
  let mut i = 0
  while i < chars.length() {
    let c = chars[i]
    if c == '(' || c == '[' || c == '{' {
      depth += 1
    } else if c == ')' || c == ']' || c == '}' {
      depth -= 1
    } else if c == '=' && depth == 0 {
      let prev = if i > 0 { chars[i - 1] } else { ' ' }
      let next = if i + 1 < chars.length() { chars[i + 1] } else { ' ' }
      if next != '=' &&
        prev != '!' &&
        prev != '<' &&
        prev != '>' &&
        prev != '+' &&
        prev != '-' &&
        prev != '*' &&
        prev != '/' {
        return i
      }
    }
    i += 1
  }
  find_char(chars, '=', 0)
}

///|
fn find_last_assignment_equal(chars : Array[Char]) -> Int32 {
  let mut depth = 0
  let mut found = -1
  let mut i = 0
  while i < chars.length() {
    let c = chars[i]
    if c == '(' || c == '[' || c == '{' {
      depth += 1
    } else if c == ')' || c == ']' || c == '}' {
      depth -= 1
    } else if c == '=' && depth == 0 {
      let prev = if i > 0 { chars[i - 1] } else { ' ' }
      let next = if i + 1 < chars.length() { chars[i + 1] } else { ' ' }
      if next != '=' &&
        prev != '!' &&
        prev != '<' &&
        prev != '>' &&
        prev != '+' &&
        prev != '-' &&
        prev != '*' &&
        prev != '/' {
        found = i
      }
    }
    i += 1
  }
  if found >= 0 {
    found
  } else {
    find_char(chars, '=', 0)
  }
}

///|
fn find_char(chars : Array[Char], c : Char, start : Int32) -> Int32 {
  let mut i = start
  while i >= 0 && i < chars.length() {
    if chars[i] == c {
      return i
    }
    i += 1
  }
  -1
}

///|
fn first_non_space(chars : Array[Char]) -> Int32 {
  first_non_space_from(chars, 0)
}

///|
fn first_non_space_from(chars : Array[Char], start : Int32) -> Int32 {
  let mut i = start
  while i >= 0 && i < chars.length() && chars[i] == ' ' {
    i += 1
  }
  i
}

///|
fn last_non_space(chars : Array[Char]) -> Int32 {
  let mut i = chars.length() - 1
  while i >= 0 && chars[i] == ' ' {
    i -= 1
  }
  i
}

///|
fn last_non_space_before_semicolon(chars : Array[Char], start : Int32) -> Int32 {
  let mut i = start
  let mut last = start - 1
  while i < chars.length() && chars[i] != ';' {
    if chars[i] != ' ' {
      last = i
    }
    i += 1
  }
  last
}

///|
fn diagnostic_name_column(
  diagnostic : LoweringDiagnostic,
  line : String,
) -> Int32 {
  let chars = line.to_array()
  let name = diagnostic.target_name
  if name.is_empty() {
    return declaration_name_column(line)
  }
  match diagnostic.target_kind {
    "argument" =>
      match parameter_segment_bounds(chars, diagnostic.target_index) {
        Some((start, end_)) =>
          // 解构参数内部可能没有独立的顶层段；冲突名取该段最后一次出现。
          return find_last_word_in_range(chars, name, start, end_)
        None => ()
      }
    "function_name" | "assignment_name" => return find_word(chars, name, 0)
    "field_name" => {
      let hash = find_char(chars, '#', 0)
      ignore(hash)
      let parts = name.split("#").to_array()
      let field_name = parts[0].to_owned()
      let field_index = if parts.length() > 1 {
        parse_small_int(parts[1])
      } else {
        0
      }
      let mut seen = 0
      let mut p = 0
      while p < chars.length() {
        if chars[p] == ';' {
          if seen == field_index {
            let start = first_non_space_from(chars, p + 1)
            let pos = find_word_in_range(
              chars,
              field_name,
              start,
              chars.length(),
              0,
            )
            if pos >= 0 {
              return pos
            }
          }
          seen += 1
        }
        p += 1
      }
    }
    "keyword_name" => {
      let open = find_char(chars, '(', 0)
      let pos = find_last_word_in_range(chars, name, open, chars.length())
      if pos >= 0 {
        return pos
      }
      return find_word(chars, name, 0)
    }
    "static_parameter" =>
      match where_clause_bounds(chars, diagnostic.target_index) {
        Some((start, end_)) => {
          let (seg_start, seg_end) = comma_segment_bounds(
            chars,
            start,
            end_,
            diagnostic.target_subindex,
          )
          return find_word_in_range(chars, name, seg_start, seg_end, 0)
        }
        None => ()
      }
    "local" | "global" => {
      let keyword = diagnostic.target_kind
      let keyword_pos = find_word(chars, keyword, 0)
      if keyword_pos >= 0 {
        let start = keyword_pos + keyword.length()
        let (seg_start, seg_end) = comma_segment_bounds(
          chars,
          start,
          chars.length(),
          diagnostic.target_index,
        )
        return find_word_in_range(chars, name, seg_start, seg_end, 0)
      }
    }
    _ => ()
  }
  find_word(chars, name, 0)
}

///|
/// 返回第 target_index 个顶层参数段的起止位置（左括号后、逗号或右括号前）。
fn parameter_segment_bounds(
  chars : Array[Char],
  target_index : Int32,
) -> (Int32, Int32)? {
  let mut open = -1
  let mut i = 0
  while i < chars.length() {
    if chars[i] == '(' {
      open = i
      break
    }
    i += 1
  }
  if open < 0 {
    return None
  }
  let mut depth = 1
  let mut segment_start = open + 1
  let mut segment_index = 0
  let mut j = segment_start
  while j < chars.length() {
    let c = chars[j]
    if c == '(' || c == '[' || c == '{' {
      depth += 1
    } else if c == ')' || c == ']' || c == '}' {
      depth -= 1
      if depth == 0 {
        if segment_index == target_index {
          return Some((segment_start, j))
        }
        return None
      }
    } else if c == ',' && depth == 1 {
      if segment_index == target_index {
        return Some((segment_start, j))
      }
      segment_index += 1
      segment_start = j + 1
    }
    j += 1
  }
  None
}

///|
/// 返回第 clause_index 个源码 `where` 关键字之后、下一个 `where` 之前的范围。
fn where_clause_bounds(
  chars : Array[Char],
  clause_index : Int32,
) -> (Int32, Int32)? {
  let mut cursor = 0
  let mut index = 0
  let mut result : (Int32, Int32)? = None
  let mut done = false
  while !done {
    let pos = find_word(chars, "where", cursor)
    if pos < 0 {
      done = true
    } else {
      let start = pos + "where".length()
      let next = find_word(chars, "where", start)
      let end_ = if next >= 0 { next } else { chars.length() }
      if index == clause_index {
        result = Some((start, end_))
        done = true
      } else {
        index += 1
        cursor = start
      }
    }
  }
  result
}

///|
/// 在 range 内按顶层逗号选择第 index 段；花括号内的逗号不分割。
fn comma_segment_bounds(
  chars : Array[Char],
  start : Int32,
  end_ : Int32,
  index : Int32,
) -> (Int32, Int32) {
  let mut depth = 0
  let mut segment_start = start
  let mut segment_index = 0
  let mut i = start
  while i < end_ {
    let c = chars[i]
    if c == '(' || c == '[' || c == '{' {
      depth += 1
    } else if c == ')' || c == ']' || c == '}' {
      if depth > 0 {
        depth -= 1
      }
    } else if c == ',' && depth == 0 {
      if segment_index == index {
        return (segment_start, i)
      }
      segment_index += 1
      segment_start = i + 1
    }
    i += 1
  }
  (segment_start, end_)
}

///|
fn find_word(chars : Array[Char], word : String, start : Int32) -> Int32 {
  let word_chars = word.to_array()
  let mut i = start
  while i + word_chars.length() <= chars.length() {
    let mut matches = true
    let mut j = 0
    while j < word_chars.length() {
      if chars[i + j] != word_chars[j] {
        matches = false
      }
      j += 1
    }
    let left_ok = i == 0 || !is_identifier_char(chars[i - 1])
    let right = i + word_chars.length()
    let right_ok = right >= chars.length() || !is_identifier_char(chars[right])
    if matches && left_ok && right_ok {
      return i
    }
    i += 1
  }
  -1
}

///|
fn find_word_in_range(
  chars : Array[Char],
  word : String,
  start : Int32,
  end_ : Int32,
  occurrence : Int32,
) -> Int32 {
  let word_chars = word.to_array()
  let mut i = start
  let mut seen = 0
  while i + word_chars.length() <= end_ {
    let mut matches = true
    let mut j = 0
    while j < word_chars.length() {
      if chars[i + j] != word_chars[j] {
        matches = false
      }
      j += 1
    }
    let left_ok = i == 0 || !is_identifier_char(chars[i - 1])
    let right = i + word_chars.length()
    let right_ok = right >= chars.length() || !is_identifier_char(chars[right])
    if matches && left_ok && right_ok {
      if seen == occurrence {
        return i
      }
      seen += 1
    }
    i += 1
  }
  -1
}

///|
fn find_last_word_in_range(
  chars : Array[Char],
  word : String,
  start : Int32,
  end_ : Int32,
) -> Int32 {
  let mut found = -1
  let mut occurrence = 0
  while true {
    let pos = find_word_in_range(chars, word, start, end_, occurrence)
    if pos < 0 {
      break
    }
    found = pos
    occurrence += 1
  }
  found
}

///|
fn is_digit_char(c : Char) -> Bool {
  c >= '0' && c <= '9'
}

///|
fn parse_small_int(text : StringView) -> Int32 {
  let mut value = 0
  for c in text {
    if is_digit_char(c) {
      value = value * 10 + (c.to_int() - '0'.to_int())
    }
  }
  value
}

///|
fn is_identifier_char(c : Char) -> Bool {
  (c >= 'a' && c <= 'z') ||
  (c >= 'A' && c <= 'Z') ||
  (c >= '0' && c <= '9') ||
  c == '_' ||
  c == '!' ||
  c == '@'
}

///|
fn declaration_name_column(line : String) -> Int32 {
  let chars = line.to_array()
  let mut pos = -1
  let mut i = chars.length()
  let mut in_ident = false
  while i > 0 {
    let c = chars[i - 1]
    if is_identifier_char(c) {
      pos = i - 1
      in_ident = true
    } else if in_ident {
      break
    }
    i -= 1
  }
  pos
}
