///|
/// 宏定义在 desugaring 中等价于带 `__context__::Base.MacroContext`
/// 首参数的 `@name` 函数。对应 `expand_macro_def`。
fn macro_definition_signature(
  sig : @expr.Value,
  ctx : LoweringContext,
) -> @expr.Value {
  match sig {
    @expr.Value::Expr(head="call", args=call_args) if call_args.length() >= 1 => {
      let callee = call_args[0]
      let macro_callee = match callee {
        @expr.Value::Sym(name) => @expr.Value::Sym("@" + name)
        _ => callee
      }
      let injected : Array[@expr.Value] = if ctx.flisp_compat {
        [
          @expr.Value::Expr(head="::", args=[
            @expr.Value::Sym("__source__"),
            @expr.Value::Global(mod="Core", name="LineNumberNode"),
          ]),
          @expr.Value::Expr(head="::", args=[
            @expr.Value::Sym("__module__"),
            @expr.Value::Global(mod="Core", name="Module"),
          ]),
        ]
      } else {
        [
          @expr.Value::Expr(head="::", args=[
            @expr.Value::Sym("__context__"),
            @expr.Value::Global(mod="Base", name="MacroContext"),
          ]),
        ]
      }
      let args : Array[@expr.Value] = [macro_callee]
      for arg in injected {
        args.push(arg)
      }
      for arg in call_args[1:] {
        // flisp 兼容宏定义对所有用户参数施加 @nospecialize；注入的
        // __source__/__module__ 不在此列。
        let wrapped = if ctx.flisp_compat {
          @expr.Value::Expr(head="macrocall", args=[
            @expr.Value::Sym("@nospecialize"),
            arg,
          ])
        } else {
          arg
        }
        args.push(wrapped)
      }
      @expr.Value::Expr(head="call", args~)
    }
    _ => sig
  }
}

///|
fn compile_macro_definition(
  sig : @expr.Value,
  body : @expr.Value,
  source : @expr.Value,
  ctx : LoweringContext,
  ir : LinearIR,
  needs_value : Bool,
  in_tail_pos : Bool,
) -> SyntaxTree? {
  let macro_sig = macro_definition_signature(sig, ctx)
  let name = function_name(macro_sig).unwrap_or("@macro")
  let declaration = core_call("define_method", [
    SyntaxTree::leaf("value", value=ctx.module_name),
    symbol_node(name),
  ])
  ignore(emit_tmp(ctx, ir, declaration))
  ir.statements.push(SyntaxTree::leaf("latestworld"))
  ignore(
    compile_single_method(
      macro_sig,
      body,
      source,
      ctx,
      ir,
      false,
      false,
      true,
      None,
      false,
      source_location=Some(ctx.source_first_line),
    ),
  )
  ir.statements.push(SyntaxTree::leaf("latestworld"))
  compile_value(@expr.Value::Sym(name), ctx, ir, needs_value, in_tail_pos)
}

///|
/// 函数体中的 `@nospecialize` 由语法宏展开成 `[:meta :nospecialize ...]`。
fn compile_nospecialize_macro(
  args : Array[@expr.Value],
  ctx : LoweringContext,
  ir : LinearIR,
  needs_value : Bool,
  in_tail_pos : Bool,
) -> SyntaxTree? {
  let payload = macro_payload(args)
  let children : Array[SyntaxTree] = [
    SyntaxTree::leaf("symbol", value="nospecialize"),
  ]
  for arg in payload {
    let name = match arg {
      @expr.Value::Sym(name) => name
      _ => canonical_binding_name(arg).unwrap_or("")
    }
    if name.is_empty() {
      continue
    }
    match ctx.lookup_slot(name) {
      Some(id) => {
        ctx.mark_slot_nospecialize(id)
        children.push(ctx.slot_ref(name, id))
      }
      None => ()
    }
  }
  ir.statements.push(SyntaxTree::node("meta", children))
  if payload.is_empty() {
    // 空 @nospecialize 是函数体中唯一的语句，元数据之后返回 nothing。
    finish_value_expression(
      SyntaxTree::leaf("nothing"),
      ctx,
      ir,
      needs_value,
      in_tail_pos,
    )
  } else {
    None
  }
}

///|
/// `Base.Experimental.@overlay mt f() = ...` 把方法定义的 module/table
/// 操作数替换为 `mt`，并在定义后返回该表。
fn compile_overlay_macro(
  payload : Array[@expr.Value],
  ctx : LoweringContext,
  ir : LinearIR,
  needs_value : Bool,
  in_tail_pos : Bool,
) -> SyntaxTree? {
  let table = payload[0]
  let definition = payload[1]
  let (sig, body, source) = match definition {
    @expr.Value::Expr(head="=", args=[sig, body]) => (sig, body, definition)
    @expr.Value::Expr(head="function", args=[sig, body]) =>
      (sig, body, definition)
    _ => return None
  }
  let overlay_table = Some(
    global_node(
      ctx,
      match table {
        @expr.Value::Sym(name) => name
        _ => @expr.serialize(table)
      },
    ),
  )
  let result = compile_function_definition(
    sig,
    body,
    source,
    ctx,
    ir,
    needs_value,
    in_tail_pos,
    outer_ctx=Some(ctx),
    captured_boxes=true,
    overlay_table~,
  )
  result
}

///|
/// 宏定义中的 `@legacy_quote_to_syntax quote ... end` 在新语法层生成
/// syntaxinert 模板；`$ex` 对应 syntaxunquote，并把插值变量装入 svec。
fn compile_macro_quote(
  payload : Array[@expr.Value],
  ctx : LoweringContext,
  ir : LinearIR,
  needs_value : Bool,
  in_tail_pos : Bool,
) -> SyntaxTree? {
  let quoted = match payload.get(0) {
    Some(value) => value
    None => @expr.Value::Nothing
  }
  let unquoted : Array[@expr.Value] = []
  eval_unquote_values(quoted, unquoted)
  let interpolations : Array[SyntaxTree] = []
  for value in unquoted {
    let node = compile_value(value, ctx, ir, true, false).unwrap_or(
      SyntaxTree::leaf("nothing"),
    )
    if node.head == "globalref" || !is_valid_body_argument(ctx, node) {
      interpolations.push(emit_tmp(ctx, ir, node))
    } else {
      interpolations.push(node)
    }
  }
  let vals = emit_tmp(ctx, ir, core_call("svec", interpolations))
  let vals_outer = emit_tmp(ctx, ir, core_call("svec", [vals]))
  let template = eval_template(quoted)
  let call = SyntaxTree::node("call", [
    SyntaxTree::leaf("globalref", value="JuliaLowering.interpolate_syntax"),
    SyntaxTree::node("syntaxinert", [template]),
    vals_outer,
  ])
  if in_tail_pos {
    emit_return_value(ctx, ir, call)
    None
  } else {
    finish_value_expression(call, ctx, ir, needs_value, in_tail_pos)
  }
}

///|
/// 命令字符串字面量由 parser 保留为 `Base.@cmd` 宏调用；这里直接展开为
/// `Base.cmd_gen((tuple segments...))`，与 JuliaLowering 的字符串解析一致。
fn compile_cmd_macro(
  args : Array[@expr.Value],
  ctx : LoweringContext,
  ir : LinearIR,
  needs_value : Bool,
  in_tail_pos : Bool,
) -> SyntaxTree? {
  let payload = macro_payload(args)
  let text = match payload.get(0) {
    Some(@expr.Value::Str(text)) => text
    _ => ""
  }
  let source_segments = cmd_source_segments(ctx.source_text, text)
  // 被调用的全局函数先于参数物化，打印为无 % 编号的首行 globalref。
  let cmd_gen = emit_tmp(
    ctx,
    ir,
    SyntaxTree::leaf("globalref", value="Base.cmd_gen"),
  )
  let segment_nodes : Array[SyntaxTree] = []
  let force_empty_segment = text.is_empty() && ctx.source_text.trim() == "``"
  if !source_segments.is_empty() {
    for segment in source_segments {
      match segment {
        @expr.Value::Str(text) =>
          segment_nodes.push(SyntaxTree::leaf("value", value=json_quote(text)))
        _ =>
          match compile_value(segment, ctx, ir, true, false) {
            Some(node) => segment_nodes.push(node)
            None => ()
          }
      }
    }
  } else if !text.is_empty() {
    let segments = text.split(" ")
    for segment_view in segments {
      let segment = segment_view.to_owned()
      segment_nodes.push(SyntaxTree::leaf("value", value=json_quote(segment)))
    }
  }
  if force_empty_segment {
    segment_nodes.push(SyntaxTree::leaf("empty_cmd_segment"))
  }
  let tuple_nodes : Array[SyntaxTree] = []
  for node in segment_nodes {
    match node.head {
      "empty_cmd_segment" =>
        tuple_nodes.push(emit_tmp(ctx, ir, core_call("tuple", [])))
      "value" => tuple_nodes.push(emit_tmp(ctx, ir, core_call("tuple", [node])))
      _ => {
        let compiled = if node.head == "ssavalue" ||
          is_valid_body_argument(ctx, node) {
          node
        } else {
          emit_tmp(ctx, ir, node)
        }
        tuple_nodes.push(emit_tmp(ctx, ir, core_call("tuple", [compiled])))
      }
    }
  }
  let args_tuple = emit_tmp(ctx, ir, core_call("tuple", tuple_nodes))
  let call = SyntaxTree::node("call", [cmd_gen, args_tuple])
  finish_value_expression(call, ctx, ir, needs_value, in_tail_pos)
}

///|
/// 从原始源码的反引号片段恢复 `$expr` 插值。AST 中的命令字符串只保留
/// 展开前的完整文本，因此这里按 `$` 分段并复用 Julia parser 解析表达式。
fn cmd_source_segments(source : String, decoded : String) -> Array[@expr.Value] {
  let result : Array[@expr.Value] = []
  if source.is_empty() || !source.contains("`") {
    return result
  }
  let chars = source.to_array()
  let mut start = -1
  let mut i = 0
  while i < chars.length() {
    if chars[i] == '`' && !is_escaped_char(chars, i) {
      if start < 0 {
        if i + 2 < chars.length() && chars[i + 1] == '`' && chars[i + 2] == '`' {
          i += 2
          start = i + 1
        } else {
          start = i + 1
        }
      } else {
        let mut end_ = i
        if i + 2 < chars.length() && chars[i + 1] == '`' && chars[i + 2] == '`' {
          end_ = i
          i += 2
        }
        let raw = substring_chars(chars, start, end_)
        if raw.contains("$") && cmd_text_matches(raw, decoded) {
          return parse_cmd_interpolations(raw)
        }
        if !raw.contains("$") && !raw.is_empty() && decoded.contains(raw.trim()) {
          return cmd_literal_words(raw).map(fn(word) { @expr.Value::Str(word) })
        }
        start = -1
      }
    }
    i += 1
  }
  result
}

///|
/// Split a command literal into the static words of `Base.shell_parse`.
/// Quoted whitespace stays in its word and backslash quotes the next character.
fn cmd_literal_words(raw : String) -> Array[String] {
  let words : Array[String] = []
  let word : Array[Char] = []
  let mut quote : Char? = None
  let mut started = false
  let mut escaped = false
  for c in raw {
    if escaped {
      word.push(c)
      started = true
      escaped = false
      continue
    }
    if c == '\\' {
      escaped = true
      started = true
      continue
    }
    match quote {
      Some(q) => {
        if c == q {
          quote = None
        } else {
          word.push(c)
        }
        started = true
        continue
      }
      None => ()
    }
    if c == '\'' || c == '"' {
      quote = Some(c)
      started = true
      continue
    }
    if c == ' ' || c == '\t' || c == '\n' || c == '\r' {
      if started {
        words.push(chars_to_string(word))
        word.clear()
        started = false
      }
      continue
    }
    word.push(c)
    started = true
  }
  if escaped {
    word.push('\\')
  }
  if started {
    words.push(chars_to_string(word))
  }
  words
}

///|
fn cmd_text_matches(raw : String, decoded : String) -> Bool {
  if raw == decoded {
    return true
  }
  // 简单转义会改变 raw 与 decoded 的长度；至少要求非插值文本一致。
  let plain = raw.split("$").next().unwrap_or("")
  decoded.has_prefix(plain)
}

///|
fn is_escaped_char(chars : Array[Char], index : Int32) -> Bool {
  let mut backslashes = 0
  let mut i = index - 1
  while i >= 0 && chars[i] == '\\' {
    backslashes += 1
    i -= 1
  }
  backslashes % 2 == 1
}

///|
fn chars_to_string(chars : Array[Char]) -> String {
  let builder = StringBuilder::new()
  for c in chars {
    builder.write_char(c)
  }
  builder.to_string()
}

///|
fn substring_chars(chars : Array[Char], start : Int32, end_ : Int32) -> String {
  let out : Array[Char] = []
  let mut i = start
  while i < end_ {
    out.push(chars[i])
    i += 1
  }
  chars_to_string(out)
}

///|
fn parse_cmd_interpolations(raw : String) -> Array[@expr.Value] {
  let segments : Array[@expr.Value] = []
  let literal : Array[Char] = []
  let chars = raw.to_array()
  let mut i = 0
  while i < chars.length() {
    if chars[i] == '$' && i + 1 < chars.length() {
      if !literal.is_empty() {
        let text = chars_to_string(literal)
        if text.trim().is_empty() && segments.is_empty() {
          // 插值前的分隔空格属于命令参数边界，不进入第一个字符串片段。
        } else {
          segments.push(@expr.Value::Str(text.trim_end().to_owned()))
        }
        literal.clear()
      }
      let (expr_text, next) = cmd_interpolation_text(chars, i + 1)
      let parsed = parse_cmd_expr(expr_text)
      match parsed {
        Some(expr) => segments.push(expr)
        None => literal.push('$')
      }
      i = next
    } else {
      literal.push(chars[i])
      i += 1
    }
  }
  if !literal.is_empty() {
    segments.push(@expr.Value::Str(chars_to_string(literal)))
  }
  segments
}

///|
fn cmd_interpolation_text(
  chars : Array[Char],
  start : Int32,
) -> (String, Int32) {
  if chars[start] == '(' {
    let mut depth = 1
    let mut i = start + 1
    while i < chars.length() && depth > 0 {
      if chars[i] == '(' {
        depth += 1
      } else if chars[i] == ')' {
        depth -= 1
      }
      i += 1
    }
    if depth == 0 {
      return (substring_chars(chars, start + 1, i - 1), i)
    }
  }
  let mut i = start
  while i < chars.length() {
    let c = chars[i]
    let ident = (c >= 'a' && c <= 'z') ||
      (c >= 'A' && c <= 'Z') ||
      (c >= '0' && c <= '9') ||
      c == '_' ||
      c == '!'
    if i == start && !ident {
      break
    }
    if i > start && !ident {
      break
    }
    i += 1
  }
  (substring_chars(chars, start, i), i)
}

///|
fn parse_cmd_expr(text : String) -> @expr.Value? {
  match parse_source_value(text) {
    Some(@expr.Value::Expr(head="toplevel", args=children)) =>
      for child in children {
        match child {
          @expr.Value::Line(..) => ()
          _ => return Some(child)
        }
      }
    Some(value) => return Some(value)
    None => ()
  }
  None
}

///|
/// Base `@assert cond [msg]` 的内建展开：
/// `cond ? nothing : throw(AssertionError(msg))`。
fn compile_assert_macro(
  macro_args : Array[@expr.Value],
  ctx : LoweringContext,
  ir : LinearIR,
  needs_value : Bool,
  in_tail_pos : Bool,
) -> SyntaxTree? {
  let payload = macro_payload(macro_args)
  if payload.is_empty() {
    return None
  }
  let cond = payload[0]
  let message = if payload.length() > 1 {
    match payload[1] {
      @expr.Value::Str(text) => @expr.Value::Str(text)
      other => @expr.Value::Str(julia_assert_source(other))
    }
  } else {
    @expr.Value::Str(julia_assert_source(cond))
  }
  let assertion_error = @expr.Value::Sym("Base.AssertionError")
  let thrown = @expr.Value::Expr(head="call", args=[
    @expr.Value::Sym("Base.throw"),
    @expr.Value::Expr(head="call", args=[assertion_error, message]),
  ])
  let expansion = @expr.Value::Expr(head="if", args=[
    cond,
    @expr.Value::Expr(head="block", args=[]),
    thrown,
  ])
  compile_value(expansion, ctx, ir, needs_value, in_tail_pos)
}

///|
/// 断言消息使用表达式源码文本；这里覆盖 Base 中常见的比较、运算、
/// 属性访问与调用形式，空白按 Julia 风格归一化。
fn julia_assert_source(value : @expr.Value) -> String {
  match value {
    @expr.Value::Sym(name) => name
    @expr.Value::Str(text) => "\"" + text + "\""
    @expr.Value::Char(cp) => "'" + Char::from_int(cp.to_int()).to_string() + "'"
    @expr.Value::Bool(v) => if v { "true" } else { "false" }
    @expr.Value::Quote(inner) => ":" + julia_assert_source(inner)
    @expr.Value::Expr(head=".", args=[base, @expr.Value::Quote(name)]) =>
      julia_assert_source(base) + "." + julia_assert_source(name)
    @expr.Value::Expr(head=".", args=[base, name]) =>
      julia_assert_source(base) + "." + julia_assert_source(name)
    @expr.Value::Expr(head="call", args=[@expr.Value::Sym(op), lhs, rhs]) if op ==
      "≤" ||
      op == "≥" ||
      op == "===" ||
      op == "!==" ||
      op == "==" ||
      op == "!=" ||
      op == "<" ||
      op == ">" ||
      op == "<=" ||
      op == ">=" ||
      op == "+" ||
      op == "-" ||
      op == "*" ||
      op == "/" ||
      op == "÷" ||
      op == "%" ||
      op == "&&" ||
      op == "||" ||
      op == "|" ||
      op == "&" ||
      op == "⊻" ||
      op == "=>" ||
      op == ":" =>
      julia_assert_source(lhs) + " " + op + " " + julia_assert_source(rhs)
    @expr.Value::Expr(head=op, args=[lhs, rhs]) if op == "≤" ||
      op == "≥" ||
      op == "===" ||
      op == "!==" ||
      op == "==" ||
      op == "!=" ||
      op == "<" ||
      op == ">" ||
      op == "<=" ||
      op == ">=" ||
      op == "+" ||
      op == "-" ||
      op == "*" ||
      op == "/" ||
      op == "÷" ||
      op == "%" ||
      op == "&&" ||
      op == "||" ||
      op == "|" ||
      op == "&" ||
      op == "⊻" ||
      op == "=>" ||
      op == ":" =>
      julia_assert_source(lhs) + " " + op + " " + julia_assert_source(rhs)
    @expr.Value::Expr(head="call", args=[callee]) =>
      julia_assert_source(callee) + "()"
    @expr.Value::Expr(head="call", args=[callee, .. rest]) =>
      julia_assert_source(callee) +
      "(" +
      rest.map(julia_assert_source).join(", ") +
      ")"
    @expr.Value::Expr(head="ref", args=[base, .. indices]) =>
      julia_assert_source(base) +
      "[" +
      indices.map(julia_assert_source).join(", ") +
      "]"
    @expr.Value::Expr(head="tuple", args~) =>
      "(" + args.map(julia_assert_source).join(", ") + ")"
    _ => @expr.serialize(value)
  }
}
