///|
/// A portable representation of Julia `Core.Expr` values used for differential
/// testing and for consumers which need a language-neutral AST.  The JSON form
/// emitted by `to_json` mirrors tools/record_expr_tests.jl.
pub enum JExpr {
  ESymbol(String)
  EString(String)
  EBool(Bool)
  EInt(String, String) // textual value, Julia type
  EFloat(String, String) // repr, Julia type
  EChar(String)
  ENothing
  EQuote(JExpr)
  ELine(Int32, String?)
  EGlobalRef(String, String)
  EExpr(String, Array[JExpr])
  EUnknown(String)
}

///|
fn je_json_escape(text : String) -> String {
  let mut out = "\""
  for c in text {
    if c == '\\' {
      out += "\\\\"
    } else if c == '"' {
      out += "\\\""
    } else if c == '\n' {
      out += "\\n"
    } else if c == '\r' {
      out += "\\r"
    } else if c == '\t' {
      out += "\\t"
    } else if c.to_int() < 0x20 {
      let digits = "0123456789abcdef".to_array()
      let cp = c.to_int()
      out += "\\u00" + digits[cp >> 4].to_string() + digits[cp & 15].to_string()
    } else {
      out += c.to_string()
    }
  }
  out + "\""
}

///|
pub fn JExpr::to_json(self : JExpr) -> String {
  match self {
    ESymbol(s) => "[\"sym\"," + je_json_escape(s) + "]"
    EString(s) => "[\"string\"," + je_json_escape(s) + "]"
    EBool(b) => "[\"bool\"," + (if b { "true" } else { "false" }) + "]"
    EInt(v, ty) => "[\"int\"," + v + "," + je_json_escape(ty) + "]"
    EFloat(v, ty) =>
      "[\"float\"," + je_json_escape(v) + "," + je_json_escape(ty) + "]"
    EChar(c) => "[\"char\"," + je_json_escape(c) + "]"
    ENothing => "[\"nothing\"]"
    EQuote(v) => "[\"quotenode\"," + v.to_json() + "]"
    ELine(line, file) =>
      "[\"line\"," +
      line.to_string() +
      "," +
      (match file {
        Some(f) => je_json_escape(f)
        None => "null"
      }) +
      "]"
    EGlobalRef(m, n) =>
      "[\"globalref\"," + je_json_escape(m) + "," + je_json_escape(n) + "]"
    EExpr(h, args) => {
      let mut out = "[\"expr\"," + je_json_escape(h)
      for a in args {
        out += "," + a.to_json()
      }
      out + "]"
    }
    EUnknown(s) => "[\"unknown\"," + je_json_escape(s) + "]"
  }
}

///|
fn je_is_expr(e : JExpr, head : String) -> Bool {
  match e {
    EExpr(h, _) => h == head
    _ => false
  }
}

///|
fn je_expr_args(e : JExpr) -> Array[JExpr]? {
  match e {
    EExpr(_, args) => Some(args)
    _ => None
  }
}

///|
fn je_symbol_name(e : JExpr) -> String? {
  match e {
    ESymbol(s) => Some(s)
    _ => None
  }
}

///|
fn je_strip_parens(e : JExpr) -> JExpr {
  let mut cur = e
  let mut done = false
  while !done {
    match cur {
      EExpr(h, args) if h == "parens" && args.length() == 1 => cur = args[0]
      _ => done = true
    }
  }
  cur
}

///|
fn je_line_at(
  source : SourceBytes,
  byte : Int32,
  context~ : ExprContext,
) -> Int32 {
  let mut line = context.first_line
  let limit = if byte < source.length() { byte } else { source.length() }
  for i in 0..<limit {
    if source.byte(i) == 10 {
      line += 1
    }
  }
  line
}

///|
/// Source location options for Expr conversion (`filename`/`first_line`).
pub struct ExprContext {
  filename : String?
  first_line : Int32
}

///|
pub fn ExprContext::new(
  filename~ : String? = None,
  first_line~ : Int32 = 1,
) -> ExprContext {
  { filename, first_line, }
}

///|
pub fn syntax_node_to_expr(
  node : SyntaxNode,
  source : SourceBytes,
  context~ : ExprContext = ExprContext::{ filename: None, first_line: 1, },
) -> JExpr {
  let converted = je_node(node, source, context~)
  // build_tree(Expr) applies one final fixup with a synthetic wrapper head;
  // this strips grouping parentheses around the whole expression.
  let wrapper = SyntaxNode::{
    head: SyntaxHead::new(k_wrapper, flags=NON_TERMINAL_FLAG),
    start: node.start(),
    span: node.span(),
    orig_kind: k_none,
    val: None,
    children: None,
  }
  je_fixup_child(wrapper, converted, false)
}

///|
fn je_line_node(line : Int32, ctx : ExprContext) -> JExpr {
  ELine(line, ctx.filename)
}

///|
fn je_node(
  node : SyntaxNode,
  source : SourceBytes,
  in_error~ : Bool = false,
  context~ : ExprContext,
) -> JExpr {
  let k = node.kind()
  if node.is_leaf() {
    let leaf = je_leaf(node)
    if in_error &&
      !is_error_kind(k) &&
      !is_identifier_kind(k) &&
      !is_operator_kind(k) &&
      !is_keyword_kind(k) &&
      !is_literal_kind(k) {
      return EUnknown("✘")
    }
    if is_error_kind(k) {
      let error_text = node.val.unwrap_or("")
      if k == k_error {
        return EExpr("error", [])
      }
      let desc = token_error_description(
        SourceBytes::new(error_text),
        k,
        0,
        error_text.length(),
      )
      if desc.is_empty() {
        return EExpr("error", [])
      }
      return EExpr("error", [EString(desc + ": `" + error_text + "`")])
    }
    match leaf {
      EInt(_, ty) if ty == "Int128" || ty == "UInt128" || ty == "BigInt" => {
        let macname = if ty == "Int128" {
          "@int128_str"
        } else if ty == "UInt128" {
          "@uint128_str"
        } else {
          "@big_str"
        }
        let raw = node.val.unwrap_or("").replace(old="_", new="")
        return EExpr("macrocall", [
          EGlobalRef("Core", macname),
          je_line_node(je_line_at(source, node.start(), context~), context),
          EString(raw),
        ])
      }
      _ => return leaf
    }
  }
  let raw_args : Array[JExpr] = []
  match node.children {
    Some(cs) =>
      for child in cs {
        if child.kind() == k_tombstone {
          continue
        }
        raw_args.push(
          je_node(child, source, in_error=in_error || k == k_error, context~),
        )
      }
    None => ()
  }
  let args : Array[JExpr] = []
  for i in 0..<raw_args.length() {
    args.push(je_fixup_child(node, raw_args[i], i == 0))
  }
  let head = k.name()
  // String interpolation nodes are handled specially in Julia (adjacent
  // chunks are merged); the generic form is still an Expr(:string).
  if k == k_string_2 {
    // Concatenate adjacent literal chunks (triple-string indentation and
    // escaped newlines are trivia between chunks), matching _string_to_Expr.
    let merged_args : Array[JExpr] = []
    for a in args {
      match a {
        EString(s) =>
          match merged_args.pop() {
            Some(EString(prev)) => merged_args.push(EString(prev + s))
            Some(other) => {
              merged_args.push(other)
              merged_args.push(EString(s))
            }
            None => merged_args.push(EString(s))
          }
        _ => merged_args.push(a)
      }
    }
    if merged_args.length() == 1 && je_is_string_value(merged_args[0]) {
      return merged_args[0]
    }
    return EExpr("string", merged_args)
  }
  if k == k_cmdstring {
    let loc = je_line_node(je_line_at(source, node.start(), context~), context)
    let merged : Array[JExpr] = []
    for a in args {
      match a {
        EString(s) =>
          match merged.pop() {
            Some(EString(prev)) => merged.push(EString(prev + s))
            Some(other) => {
              merged.push(other)
              merged.push(EString(s))
            }
            None => merged.push(EString(s))
          }
        _ => merged.push(a)
      }
    }
    let body = if merged.length() == 1 && je_is_string_value(merged[0]) {
      merged[0]
    } else {
      EExpr("string", merged)
    }
    return EExpr("macrocall", [EGlobalRef("Core", "@cmd"), loc, body])
  }
  let loc = je_line_node(je_line_at(source, node.start(), context~), context)
  let flags = node.head.flags
  if k == k_block ||
    (k == k_toplevel && !has_flags(flags, TOPLEVEL_SEMICOLONS_FLAG)) {
    // Line numbers are computed from the original child byte ranges.
    let with_lines : Array[JExpr] = []
    match node.children {
      Some(cs) =>
        for child in cs {
          if child.kind() == k_tombstone {
            continue
          }
          with_lines.push(
            je_line_node(je_line_at(source, child.start(), context~), context),
          )
          with_lines.push(
            je_fixup_child(
              node,
              je_node(
                child,
                source,
                in_error=in_error || k == k_error,
                context~,
              ),
              false,
            ),
          )
        }
      None => ()
    }
    if with_lines.is_empty() {
      with_lines.push(loc)
    }
    if k == k_block && has_flags(flags, PARENS_FLAG) && !with_lines.is_empty() {
      with_lines.remove(0) |> ignore
    }
    return EExpr(head, with_lines)
  }
  je_fixup_node(
    node,
    source,
    loc,
    args,
    in_error=in_error || k == k_error,
    context~,
  )
}

///|
/// Julia `lower_identifier_name(name, k)`: eager lowering performed by the
/// flisp-compatible parser for macro-name kinds.
pub fn lower_identifier_name(name : String, k : Kind) -> String {
  if k == k_macro_name {
    if name == "." {
      "@__dot__"
    } else {
      "@" + name
    }
  } else if k == k_str_macro_name {
    "@" + name + "_str"
  } else if k == k_cmd_macro_name {
    "@" + name + "_cmd"
  } else {
    name
  }
}

///|
fn je_leaf(node : SyntaxNode) -> JExpr {
  let text = node.val.unwrap_or("")
  let k = node.kind()
  if k == k_identifier ||
    is_keyword_kind(k) ||
    is_operator_kind(k) ||
    k == k_str_macro_name ||
    k == k_cmd_macro_name {
    let mut name = normalize_identifier(text)
    if k == k_sym_u2d || text == "−" {
      name = "-"
    }
    if k == k_str_macro_name || k == k_cmd_macro_name {
      name = lower_identifier_name(name, k)
    }
    if has_flags(node.head.flags, RAW_STRING_FLAG) {
      name = decode_julia_escapes(name, raw=true)
    }
    return ESymbol(name)
  }
  if k == k_bool {
    return EBool(text == "true")
  }
  if k == k_integer || k == k_bin_int || k == k_hex_int || k == k_oct_int {
    let v = parse_integer_literal(text, k)
    match v {
      IntegerValue(value, ty) => return EInt(value, ty)
      _ => return EUnknown(text)
    }
  }
  if k == k_float || k == k_float32 {
    let normalized = normalize_float_literal(text, k == k_float32)
    return EFloat(
      normalized,
      if k == k_float32 {
        "Float32"
      } else {
        "Float64"
      },
    )
  }
  if k == k_char || k == k_string || k == k_cmd_string {
    if k == k_cmd_string {
      return EString(decode_julia_escapes(text, raw=true, cmd=true))
    }
    let source = SourceBytes::new(text)
    let decoded = unescape_julia_bytes(source, 0, source.length()).text
    if k == k_char {
      return EChar(decoded)
    }
    return EString(decoded)
  }
  if k == k_placeholder {
    return ESymbol("_")
  }
  if k == k_none || k == k_end_marker {
    return ENothing
  }
  ESymbol(text)
}

///|
fn je_fixup_child(parent : SyntaxNode, arg : JExpr, first : Bool) -> JExpr {
  let k = parent.kind()
  let eq_to_kw_in_call = (
      (k == k_call || k == k_dotcall) && is_prefix_call_flags(parent.head.flags)
    ) ||
    k == k_ref
  let eq_to_kw_in_params = k != k_vect &&
    k != k_curly &&
    k != k_braces &&
    k != k_ref
  let was_parens = je_is_expr(arg, "parens")
  let stripped = je_strip_parens(arg)
  if k == k_string_2 && was_parens && je_is_string_value(stripped) {
    return EExpr("string", [stripped])
  }
  let coalesce_dot = k == k_call ||
    k == k_dotcall ||
    k == k_curly ||
    (k == k_quote && has_flags(parent.head.flags, COLON_QUOTE))
  if je_is_expr(stripped, ".") {
    match je_expr_args(stripped) {
      Some(da) if da.length() == 1 =>
        match da[0] {
          ESymbol(op) =>
            if (!was_parens && coalesce_dot && first) ||
              is_syntactic_operator_name(op) {
              return ESymbol("." + op)
            }
          _ => ()
        }
      _ => ()
    }
  }
  if je_is_expr(stripped, "=") && eq_to_kw_in_call && !first {
    match je_expr_args(stripped) {
      Some(a) => return EExpr("kw", a)
      None => ()
    }
  } else if je_is_expr(stripped, "parameters") && eq_to_kw_in_params {
    match je_expr_args(stripped) {
      Some(pargs) => {
        let new_args : Array[JExpr] = []
        for pj in pargs {
          if je_is_expr(pj, "=") {
            match je_expr_args(pj) {
              Some(a) => new_args.push(EExpr("kw", a))
              None => new_args.push(pj)
            }
          } else {
            new_args.push(pj)
          }
        }
        return EExpr("parameters", new_args)
      }
      None => ()
    }
  }
  let _ = was_parens
  stripped
}

///|
fn je_fixup_node(
  node : SyntaxNode,
  source : SourceBytes,
  loc : JExpr,
  args : Array[JExpr],
  in_error~ : Bool = false,
  context~ : ExprContext,
) -> JExpr {
  let k = node.kind()
  let flags = node.head.flags
  let head = k.name()
  let mut ex = EExpr(head, args)
  if in_error && k != k_error {
    // Tokens nested inside an error node keep their source structure; `var`
    // is not unwrapped and punctuation becomes ErrorVal (✘).
    if k == k_var {
      return EExpr("var", args)
    }
    if !is_identifier_kind(k) &&
      !is_operator_kind(k) &&
      !is_keyword_kind(k) &&
      !is_literal_kind(k) {
      return EUnknown("✘")
    }
  }
  if (k == k_var || k == k_char_2) && args.length() == 1 && !in_error {
    return args[0]
  }
  if k == k_macro_name && args.length() > 0 {
    match args[0] {
      ESymbol(s) => return ESymbol(if s == "." { "@__dot__" } else { "@" + s })
      other => return other
    }
  }
  if k == k_sym_u3f {
    match ex {
      EExpr(_, a) => ex = EExpr("if", a)
      _ => ()
    }
  } else if k == k_dots_identifier {
    let n = numeric_flags(flags)
    return ESymbol(if n == 2 { ".." } else { "..." })
  } else if k == k_sym_o_p_u3d {
    if args.length() == 3 {
      let lhs = args[0]
      let op = args[1]
      let rhs = args[2]
      let op_name = je_symbol_name(op).unwrap_or("")
      ex = EExpr(op_name + "=", [lhs, rhs])
    } else if args.length() == 1 {
      return ESymbol(je_symbol_name(args[0]).unwrap_or("") + "=")
    }
  } else if k == k_sym_u2e_o_p_u3d {
    if args.length() == 3 {
      let lhs = args[0]
      let op = args[1]
      let rhs = args[2]
      let op_name = je_symbol_name(op).unwrap_or("")
      ex = EExpr("." + op_name + "=", [lhs, rhs])
    } else if args.length() == 1 {
      return ESymbol("." + je_symbol_name(args[0]).unwrap_or("") + "=")
    }
  } else if k == k_macrocall {
    let a = args
    if a.length() >= 2 &&
      first_child_orig_kind(node, 0) == k_cmd_macro_name &&
      je_is_expr(a[1], "macrocall") {
      match je_expr_args(a[1]) {
        Some(ca) if ca.length() >= 3 => a[1] = ca[2]
        _ => ()
      }
    }
    let do_lambda = je_extract_do(a)
    je_reorder_parameters(a, 2)
    a.insert(1, loc)
    if do_lambda is Some(dl) {
      return EExpr("do", [EExpr("macrocall", a), dl])
    }
    ex = EExpr("macrocall", a)
  } else if k == k_doc {
    let a : Array[JExpr] = [EGlobalRef("Core", "@doc"), loc]
    for x in args {
      a.push(x)
    }
    ex = EExpr("macrocall", a)
  } else if k == k_call || k == k_dotcall {
    let a = args
    if is_infix_op_call_flags(flags) ||
      (is_postfix_op_call_flags(flags) && a.length() >= 2) {
      let tmp = a[0]
      a[0] = a[1]
      a[1] = tmp
    }
    let do_lambda = je_extract_do(a)
    je_reorder_parameters(a, 2)
    if is_postfix_op_call_flags(flags) &&
      a.length() > 0 &&
      je_symbol_name(a[0]) == Some("'") {
      a.remove(0) |> ignore
      ex = EExpr("'", a)
    } else if k == k_dotcall {
      if is_prefix_call_flags(flags) && a.length() > 0 {
        let fname = a[0]
        let tuple_args : Array[JExpr] = []
        for i in 1..<a.length() {
          tuple_args.push(a[i])
        }
        ex = EExpr(".", [fname, EExpr("tuple", tuple_args)])
      } else {
        if a.length() > 0 {
          match a[0] {
            ESymbol(s) => a[0] = ESymbol("." + s)
            _ => ()
          }
        }
        ex = EExpr("call", a)
      }
    } else {
      ex = EExpr("call", a)
    }
    match do_lambda {
      Some(dl) => return EExpr("do", [ex, dl])
      None => ()
    }
  } else if k == k_sym_u2e {
    if !in_error && args.length() == 2 {
      let a2 = args[1]
      if !je_is_expr(a2, "quote") && !je_is_quotenode(a2) {
        args[1] = EQuote(a2)
      }
    }
    ex = EExpr(".", args)
  } else if k == k_ref || k == k_curly {
    je_reorder_parameters(args, 2)
    ex = EExpr(head, args)
  } else if k == k_parens {
    if node_has_error_child(node) {
      ex = EExpr("block", args)
    } else {
      ex = EExpr("parens", args)
    }
  } else if k == k_tuple || k == k_vect || k == k_braces {
    je_reorder_parameters(args, 1)
    ex = EExpr(head, args)
  } else if k == k_where {
    if args.length() == 2 && je_is_expr(args[1], "braces") {
      match je_expr_args(args[1]) {
        Some(braces) => {
          je_reorder_parameters(braces, 2)
          let a : Array[JExpr] = [args[0]]
          for x in braces {
            a.push(x)
          }
          ex = EExpr("where", a)
        }
        None => ()
      }
    }
  } else if k == k_catch {
    if args.length() > 0 && je_is_placeholder(args[0]) {
      args[0] = EBool(false)
    }
    ex = EExpr("catch", args)
  } else if k == k_try {
    ex = je_try_expr(args)
  } else if k == k_generator {
    if args.length() >= 2 {
      let mut gen = args[0]
      let mut j = args.length() - 1
      while j >= 1 {
        let ga : Array[JExpr] = [gen]
        je_append_iterspec(ga, args[j])
        gen = EExpr("generator", ga)
        if j < args.length() - 1 {
          gen = EExpr("flatten", [gen])
        }
        j -= 1
      }
      return gen
    }
  } else if k == k_filter {
    if args.length() == 2 {
      let a : Array[JExpr] = [args[1]]
      je_append_iterspec(a, args[0])
      ex = EExpr("filter", a)
    }
  } else if k == k_nrow || k == k_ncat {
    args.insert(0, EInt(numeric_flags(flags).to_string(), "Int64"))
    ex = EExpr(head, args)
  } else if k == k_typed_ncat {
    args.insert(1, EInt(numeric_flags(flags).to_string(), "Int64"))
    ex = EExpr("typed_ncat", args)
  } else if k == k_elseif {
    if args.length() > 0 {
      args[0] = EExpr("block", [loc, args[0]])
    }
    ex = EExpr("elseif", args)
  } else if k == k_sym_u2d_u3e {
    if args.length() == 2 {
      let a1 = args[0]
      if je_is_expr(a1, "tuple") {
        match je_expr_args(a1) {
          Some(targs) if targs.length() >= 2 &&
            je_is_expr(targs[0], "parameters") =>
            match je_expr_args(targs[0]) {
              Some(pa) if pa.length() <= 1 => {
                let posarg = targs[targs.length() - 1]
                if je_is_expr(posarg, "...") {
                  ()
                } else if pa.is_empty() {
                  args[0] = EExpr("block", [posarg])
                } else {
                  let mut assign = pa[0]
                  if je_is_expr(assign, "kw") {
                    match je_expr_args(assign) {
                      Some(aa) => assign = EExpr("=", aa)
                      None => ()
                    }
                  }
                  let argloc = je_line_node(
                    je_line_at(source, node.start(), context~),
                    context,
                  )
                  args[0] = EExpr("block", [posarg, argloc, assign])
                }
              }
              _ => ()
            }
          Some(targs) =>
            if targs.length() == 1 &&
              (
                !has_flags(first_child_flags(node, 0), PARENS_FLAG) ||
                !has_flags(first_child_flags(node, 0), TRAILING_COMMA_FLAG)
              ) &&
              !je_is_expr(targs[0], "parameters") {
              args[0] = targs[0]
            }
          None => ()
        }
      }
      let a2 = args[1]
      if je_is_expr(a2, "block") {
        match je_expr_args(a2) {
          Some(ba) => {
            ba.insert(0, loc)
            args[1] = EExpr("block", ba)
          }
          None => ()
        }
      } else {
        args[1] = EExpr("block", [loc, a2])
      }
    }
    ex = EExpr("->", args)
  } else if k == k_function {
    if args.length() > 1 {
      if has_flags(flags, SHORT_FORM_FUNCTION_FLAG) {
        let a2 = args[1]
        let a1 = args[0]
        if !je_is_expr(a2, "block") && !je_is_expr(a1, "'") {
          args[1] = EExpr("block", [a2])
        }
        if je_is_expr(args[1], "block") {
          je_block_push_first(args[1], loc)
        }
        ex = EExpr("=", args)
      } else {
        let a1 = args[0]
        if je_is_expr(a1, "tuple") &&
          !has_flags(first_child_flags(node, 0), TRAILING_COMMA_FLAG) {
          match je_expr_args(a1) {
            Some(ta) if ta.length() == 1 && je_is_expr(ta[0], "...") =>
              args[0] = ta[0]
            _ => ()
          }
        }
        let a2 = args[1]
        if je_is_expr(a2, "block") {
          je_block_push_first(args[1], loc)
        }
        ex = EExpr("function", args)
      }
    }
  } else if k == k_macro {
    if args.length() > 1 {
      je_block_push_first(args[1], loc)
    }
    ex = EExpr("macro", args)
  } else if k == k_module {
    args.insert(0, EBool(!has_flags(flags, BARE_MODULE_FLAG)))
    if args.length() > 1 {
      je_block_push_first(args[args.length() - 1], loc)
    }
    ex = EExpr("module", args)
  } else if k == k_for || k == k_while {
    let endloc = je_line_node(
      je_line_at(source, node.start() + node.span - 1, context~),
      context,
    )
    if k == k_for && args.length() >= 2 {
      // iteration spec is normalized below
      je_append_iterspec_to_first(args)
    }
    if args.length() >= 2 {
      je_block_push_last(args[1], endloc)
    }
    ex = EExpr(head, args)
  } else if k == k_quote {
    if args.length() == 1 {
      match args[0] {
        EExpr(_, _) | EQuote(_) | EBool(_) => ()
        simple => return EQuote(simple)
      }
    }
    ex = EExpr("quote", args)
  } else if k == k_do {
    ex = EExpr("do_lambda", args)
  } else if k == k_let {
    if args.length() > 0 && je_is_expr(args[0], "block") {
      match je_expr_args(args[0]) {
        Some(aa) => {
          let filtered = aa.filter(fn(x) { !je_is_line(x) })
          args[0] = EExpr("block", filtered)
          if filtered.length() == 1 {
            let a = filtered[0]
            if je_is_symbol(a) || je_is_expr(a, "=") || je_is_expr(a, "::") {
              args[0] = a
            }
          }
        }
        None => ()
      }
    }
    ex = EExpr("let", args)
  } else if k == k_local || k == k_global {
    if args.length() == 1 {
      if je_is_expr(args[0], "const") {
        match je_expr_args(args[0]) {
          Some(ca) => ex = EExpr("const", [EExpr(head, ca)])
          None => ()
        }
      } else if je_is_expr(args[0], "tuple") {
        match je_expr_args(args[0]) {
          Some(ta) => ex = EExpr(head, ta)
          None => ()
        }
      } else {
        ex = EExpr(head, args)
      }
    } else {
      ex = EExpr(head, args)
    }
  } else if k == k_return && args.is_empty() {
    ex = EExpr("return", [ENothing])
  } else if k == k_juxtapose {
    let a : Array[JExpr] = [ESymbol("*")]
    for x in args {
      a.push(x)
    }
    ex = EExpr("call", a)
  } else if k == k_struct {
    if args.length() >= 2 {
      match args[1] {
        EExpr(fh, fields) if fh == "block" => {
          let expanded : Array[JExpr] = []
          for field in fields {
            match field {
              EExpr(mh, ma) if mh == "macrocall" &&
                ma.length() >= 4 &&
                je_is_doc_globalref(ma[0]) => {
                expanded.push(ma[2])
                expanded.push(ma[3])
              }
              _ => expanded.push(field)
            }
          }
          args[1] = EExpr("block", expanded)
        }
        _ => ()
      }
      args.insert(0, EBool(has_flags(flags, MUTABLE_FLAG)))
      ex = EExpr("struct", args)
    }
  } else if k == k_importpath {
    for i in 0..<args.length() {
      match args[i] {
        EQuote(v) => args[i] = v
        _ => ()
      }
    }
    ex = EExpr(".", args)
  } else if k == k_comparison {
    let mut i = 1
    while i < args.length() {
      if je_is_expr(args[i], ".") {
        match je_expr_args(args[i]) {
          Some(da) if da.length() == 1 =>
            match da[0] {
              ESymbol(op) => args[i] = ESymbol("." + op)
              _ => ()
            }
          _ => ()
        }
      }
      i += 2
    }
    ex = EExpr("comparison", args)
  } else if k == k_wrapper {
    ex = EExpr("block", args)
  }
  let _ = source
  ex
}

///|
fn node_has_error_child(node : SyntaxNode) -> Bool {
  match node.children {
    Some(cs) =>
      for c in cs {
        if is_error_kind(c.kind()) || node_has_error_child(c) {
          return true
        }
      }
    None => ()
  }
  false
}

///|
fn first_child_orig_kind(node : SyntaxNode, index : Int32) -> Kind {
  match node.children {
    Some(cs) => {
      let mut seen = 0
      for c in cs {
        if c.kind() == k_tombstone || is_trivia_flags(c.head.flags) {
          continue
        }
        if seen == index {
          return first_leaf_orig_kind(c)
        }
        seen += 1
      }
      k_none
    }
    None => node.orig_kind
  }
}

///|
fn first_leaf_orig_kind(node : SyntaxNode) -> Kind {
  if node.is_leaf() {
    // String/cmd macro names are produced by remapping an identifier leaf;
    // the emitted kind carries the macro-name category.
    if node.kind() == k_cmd_macro_name || node.kind() == k_str_macro_name {
      return node.kind()
    }
    return node.orig_kind
  }
  match node.children {
    Some(cs) =>
      for c in cs {
        if c.kind() != k_tombstone && !is_trivia_flags(c.head.flags) {
          return first_leaf_orig_kind(c)
        }
      }
    None => ()
  }
  k_none
}

///|
fn first_child_flags(node : SyntaxNode, index : Int32) -> Int32 {
  match node.children {
    Some(cs) => {
      let mut seen = 0
      for c in cs {
        if c.kind() == k_tombstone || is_trivia_flags(c.head.flags) {
          continue
        }
        if seen == index {
          return c.head.flags
        }
        seen += 1
      }
      0
    }
    None => 0
  }
}

///|
fn je_block_push_first(e : JExpr, loc : JExpr) -> Unit {
  match e {
    EExpr(h, a) if h == "block" => a.insert(0, loc)
    _ => ()
  }
}

///|
fn je_block_push_last(e : JExpr, loc : JExpr) -> Unit {
  match e {
    EExpr(h, a) if h == "block" => a.push(loc)
    _ => ()
  }
}

///|
fn je_append_iterspec_to_first(args : Array[JExpr]) -> Unit {
  if args.is_empty() {
    return
  }
  let first = args[0]
  let iters : Array[JExpr] = []
  je_append_iterspec(iters, first)
  if iters.length() == 1 {
    args[0] = iters[0]
  } else {
    args[0] = EExpr("block", iters)
  }
}

///|
fn is_syntactic_operator_name(op : String) -> Bool {
  op == "<:" ||
  op == ">:" ||
  op == "::" ||
  op == "." ||
  op == "..." ||
  op == "->" ||
  op == "=" ||
  op == ":=" ||
  op == "||" ||
  op == "&&"
}

///|
fn je_is_doc_globalref(e : JExpr) -> Bool {
  match e {
    EGlobalRef(m, n) => m == "Core" && n == "@doc"
    _ => false
  }
}

///|
fn je_is_string_value(e : JExpr) -> Bool {
  match e {
    EString(_) => true
    _ => false
  }
}

///|
fn je_is_quotenode(e : JExpr) -> Bool {
  match e {
    EQuote(_) => true
    _ => false
  }
}

///|
fn je_is_placeholder(e : JExpr) -> Bool {
  match e {
    ESymbol("_") => true
    _ => false
  }
}

///|
fn je_is_line(e : JExpr) -> Bool {
  match e {
    ELine(_, _) => true
    _ => false
  }
}

///|
fn je_is_symbol(e : JExpr) -> Bool {
  match e {
    ESymbol(_) => true
    _ => false
  }
}

///|
fn je_extract_do(args : Array[JExpr]) -> JExpr? {
  if args.length() > 1 {
    let last = args[args.length() - 1]
    if je_is_expr(last, "do_lambda") {
      args.pop() |> ignore
      match je_expr_args(last) {
        Some(a) if a.length() == 2 => return Some(EExpr("->", a))
        _ => return None
      }
    }
  }
  None
}

///|
fn je_reorder_parameters(args : Array[JExpr], pos : Int32) -> Unit {
  // Find the first of a trailing run of `parameters` nodes.
  let mut p = args.length()
  while p > 0 && je_is_expr(args[p - 1], "parameters") {
    p -= 1
  }
  if p == args.length() {
    return
  }
  // Nest frankentuples parameter sections: pop the trailing group and insert
  // the whole group expression at the front of the previous group.
  while args.length() > p + 1 {
    let extra = args.pop().unwrap()
    let target = args[p]
    match target {
      EExpr(_, ta) => ta.insert(0, extra)
      _ => ()
    }
  }
  // Move the merged parameters node from `p` to `pos`.  Julia's `insert!`
  // uses 1-based insertion positions; MoonBit arrays are 0-based.
  let params = args.remove(p)
  let target = pos - 1
  let insert_at = if target > args.length() {
    args.length()
  } else if target < 0 {
    0
  } else {
    target
  }
  args.insert(insert_at, params)
}

///|
fn je_append_iterspec(out : Array[JExpr], ex : JExpr) -> Unit {
  if je_is_expr(ex, "iteration") {
    match je_expr_args(ex) {
      Some(iter) =>
        for it in iter {
          match je_expr_args(it) {
            Some(a) => out.push(EExpr("=", a))
            None => out.push(it)
          }
        }
      None => out.push(ex)
    }
  } else {
    out.push(ex)
  }
}

///|
fn je_try_expr(args : Array[JExpr]) -> JExpr {
  let try_ = if args.length() > 0 { args[0] } else { ENothing }
  let mut catch_var = EBool(false)
  let mut catch_ = EBool(false)
  let mut else_ : JExpr? = None
  let mut finally_ : JExpr? = None
  for i in 1..<args.length() {
    let a = args[i]
    if je_is_expr(a, "catch") {
      match je_expr_args(a) {
        Some(ca) => {
          if ca.length() > 0 {
            catch_var = ca[0]
          }
          if ca.length() > 1 {
            catch_ = ca[1]
          }
        }
        None => ()
      }
    } else if je_is_expr(a, "else") {
      match je_expr_args(a) {
        Some(ea) if ea.length() > 0 => else_ = Some(ea[0])
        _ => ()
      }
    } else if je_is_expr(a, "finally") {
      match je_expr_args(a) {
        Some(fa) if fa.length() > 0 => finally_ = Some(fa[0])
        _ => ()
      }
    } else if je_is_expr(a, "error") {
      finally_ = Some(EExpr("block", [a]))
    }
  }
  let out = [try_, catch_var, catch_]
  match finally_ {
    Some(f) => {
      out.push(f)
      match else_ {
        Some(e) => out.push(e)
        None => ()
      }
    }
    None =>
      match else_ {
        Some(e) => {
          out.push(EBool(false))
          out.push(e)
        }
        None => ()
      }
  }
  EExpr("try", out)
}
