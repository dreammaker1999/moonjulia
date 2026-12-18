///|
fn json_escape_for_cli(text : String) -> String {
  let mut out = ""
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
      out += "\\u00" +
        digits[c.to_int() >> 4].to_string() +
        digits[c.to_int() & 15].to_string()
    } else {
      out += c.to_string()
    }
  }
  out
}

///|
fn decode_b64_field(field : StringView) -> String {
  let bytes = @base64.decode(field) catch { _ => b"" }
  @utf8.decode_lossy(bytes)
}

///|
/// Last meaningful source expression; keeps a nested toplevel wrapper so
/// lowering can distinguish `a` from `a;`.
fn last_source_expr(value : @expr.Value) -> @expr.Value {
  match value {
    @expr.Value::Expr(head="toplevel", args~) => {
      let mut result = @expr.Value::Nothing
      for arg in args {
        match arg {
          @expr.Value::Line(..) => ()
          _ => result = arg
        }
      }
      match result {
        @expr.Value::Expr(head="toplevel", ..) => value
        _ => result
      }
    }
    other => other
  }
}

///|
fn validation_statements(value : @expr.Value) -> Array[@expr.Value] {
  match value {
    @expr.Value::Expr(head="toplevel", args=children) =>
      children.filter(fn(child) {
        match child {
          @expr.Value::Line(..) => false
          @expr.Value::Expr(head="error", ..) => false
          _ => true
        }
      })
    _ => []
  }
}

///|
/// Multi-line definitions may leave a trailing parser error node; validate
/// the full statement sequence when needed instead of only the last node.
fn preferred_validation_expr(
  value : @expr.Value,
  expr : @expr.Value,
) -> @expr.Value {
  match value {
    @expr.Value::Expr(head="toplevel", args=children) => {
      let meaningful = children.filter(fn(child) {
        match child {
          @expr.Value::Line(..) => false
          @expr.Value::Expr(head="error", ..) => false
          _ => true
        }
      })
      let has_error = children.any(fn(child) {
        child is @expr.Value::Expr(head="error", ..)
      })
      if meaningful.length() > 1 || (has_error && meaningful.length() > 0) {
        @expr.Value::Expr(head="toplevel", args=children)
      } else {
        expr
      }
    }
    _ => expr
  }
}

///|
fn format_lowered_codeinfo(
  ir : @julia_lowering.LinearIR,
  verify~ : Bool,
  dominance~ : Bool,
  case_label : String,
) -> String {
  let ci = @julia_compiler.code_info_from_linear(ir)
  if verify || dominance {
    emit_codeinfo_validation(ci, case_label, dominance~)
  }
  if verify {
    ignore(@julia_compiler.infer_code_info(ci, @julia_compiler.compute_cfg(ci)))
  }
  let mut out = @julia_compiler.format_code_info(ci)
  let nested = collect_codeinfo_irs(ir)
  for child in nested {
    let child_ci = @julia_compiler.code_info_from_linear(child)
    if verify || dominance {
      emit_codeinfo_validation(child_ci, case_label + ":nested", dominance~)
    }
    if verify {
      ignore(
        @julia_compiler.infer_code_info(
          child_ci,
          @julia_compiler.compute_cfg(child_ci),
        ),
      )
    }
    out += "\nNESTED BEGIN\n"
    out += @julia_compiler.format_code_info(child_ci)
    out += "NESTED END\n"
  }
  out
}

///|
fn format_lowered_inference(
  ir : @julia_lowering.LinearIR,
  argument_types : Array[@julia_compiler.IRType],
  environment : @julia_compiler.MethodEnvironment,
) -> String {
  let nested = collect_codeinfo_irs(ir)
  if nested.is_empty() {
    let ci = @julia_compiler.code_info_from_linear(ir)
    let cfg = @julia_compiler.compute_cfg(ci)
    let result = @julia_compiler.infer_code_info_with_environment(
      ci, cfg, argument_types, environment,
    )
    return @julia_compiler.format_inference_result(ci, result)
  }
  let mut out = ""
  for child in nested {
    let ci = @julia_compiler.code_info_from_linear(child)
    let cfg = @julia_compiler.compute_cfg(ci)
    let result = @julia_compiler.infer_code_info_with_environment(
      ci, cfg, argument_types, environment,
    )
    out += "METHOD BEGIN\n"
    out += @julia_compiler.format_inference_result(ci, result)
    out += "METHOD END\n"
  }
  out
}

///|
fn format_lowered_ircode(
  ir : @julia_lowering.LinearIR,
  argument_types : Array[@julia_compiler.IRType],
) -> String {
  let nested = collect_codeinfo_irs(ir)
  let children = if nested.is_empty() { [ir] } else { nested }
  let mut out = ""
  for child in children {
    let ci = @julia_compiler.code_info_from_linear(child)
    let cfg = @julia_compiler.compute_cfg(ci)
    let inference = @julia_compiler.infer_code_info_with_arguments(
      ci, cfg, argument_types,
    )
    out += "METHOD BEGIN\n"
    match
      @julia_compiler.convert_slot_to_ssa_with_inference(
        ci,
        cfg,
        Some(inference),
      ) {
      Some(ircode) => out += @julia_compiler.format_ircode(ci, ircode)
      None => out += "UNSUPPORTED\n"
    }
    out += "METHOD END\n"
  }
  out
}

///|
fn lower_child_ircode(
  child : @julia_lowering.LinearIR,
  argument_types : Array[@julia_compiler.IRType],
) -> @julia_compiler.IRCode? {
  let ci = @julia_compiler.code_info_from_linear(child)
  let cfg = @julia_compiler.compute_cfg(ci)
  let inference = @julia_compiler.infer_code_info_with_arguments(
    ci, cfg, argument_types,
  )
  @julia_compiler.convert_slot_to_ssa_with_inference(ci, cfg, Some(inference))
}

///|
fn format_lowered_llvm(
  ir : @julia_lowering.LinearIR,
  argument_types : Array[@julia_compiler.IRType],
  case_id : String,
) -> String {
  let children = collect_codeinfo_irs(ir)
  if children.is_empty() {
    return "LLVM_ERROR: no method CodeInfo"
  }
  let mut out = ""
  for index, child in children {
    match lower_child_ircode(child, argument_types) {
      Some(ircode) =>
        match
          @julia_compiler.ircode_to_llvm(
            ircode,
            function_name="julia_case_\{case_id}_\{index + 1}",
          ) {
          Ok(llvm) => out += llvm
          Err(message) => return "LLVM_ERROR: " + message
        }
      None => return "LLVM_ERROR: unsupported IRCode construction"
    }
  }
  out
}

///|
fn compile_source_file_llvm(
  source : String,
  filename : String,
  version : (Int32, Int32),
) -> Result[String, String] {
  match @julia_lowering.parse_source_value(source, filename~, version~) {
    None => Err("parse failed")
    Some(value) => {
      let statement = last_source_expr(value)
      let diags = @julia_lowering.validate_lowering(statement)
      if !diags.is_empty() {
        return Err(diags[0].message())
      }
      let lowered = @julia_lowering.lower_expr_with_source_info(
        statement,
        source,
        filename~,
        flisp_compat=false,
      )
      if !lowered.errors().is_empty() {
        return Err(lowered.errors()[0])
      }
      let children = collect_codeinfo_irs(lowered)
      if children.is_empty() {
        return Err(
          "no method CodeInfo; compile-file currently expects a function definition",
        )
      }
      let argument_types : Array[@julia_compiler.IRType] = []
      let mut out = ""
      for index, child in children {
        match lower_child_ircode(child, argument_types) {
          Some(ircode) =>
            match
              @julia_compiler.ircode_to_llvm(
                ircode,
                function_name="julia_\{index + 1}",
              ) {
              Ok(llvm) => out += llvm
              Err(message) => return Err(message)
            }
          None => return Err("unsupported IRCode construction")
        }
      }
      Ok(out)
    }
  }
}

///|
fn register_method_codeinfos(
  tree : @julia_lowering.SyntaxTree,
  environment : @julia_compiler.MethodEnvironment,
) -> Unit {
  match tree.code_info_value() {
    Some(ir) => {
      for statement in ir.statements() {
        register_method_codeinfos(statement, environment)
      }
      return
    }
    None => ()
  }
  let children = tree.children()
  let is_define = tree.head() == "define_method" ||
    (
      tree.head() == "call" &&
      children.length() >= 4 &&
      children[0].head() == "core" &&
      children[0].value_option() == "define_method"
    )
  if is_define && children.length() >= 3 {
    let name_index = if tree.head() == "define_method" { 0 } else { 2 }
    let name_tree = children[name_index]
    let raw_name = name_tree.value_option()
    let name = if raw_name.has_prefix(":") {
      raw_name[1:].to_owned()
    } else {
      raw_name
    }
    match children[children.length() - 1].code_info_value() {
      Some(method_ir) if !name.is_empty() =>
        environment.register(
          name,
          @julia_compiler.code_info_from_linear(method_ir),
        )
      _ => ()
    }
  }
  for child in tree.children() {
    register_method_codeinfos(child, environment)
  }
}

///|
fn emit_codeinfo_validation(
  ci : @julia_compiler.CodeInfo,
  case_label : String,
  dominance~ : Bool,
) -> Unit {
  let issues = @julia_compiler.validate_code_info(ci)
  if dominance {
    let cfg = @julia_compiler.compute_cfg(ci)
    issues.append(
      @julia_compiler.validate_ssa_dominance(
        ci,
        cfg,
        @julia_compiler.compute_dominators(cfg),
      ),
    )
  }
  if !issues.is_empty() {
    eprintln("CODEINFO VALIDATION FAILED \{case_label}")
    for issue in issues {
      eprintln("inst=\{issue.inst} \{issue.code}: \{issue.message}")
    }
  }
}

///|
fn collect_nested_codeinfo_irs(
  tree : @julia_lowering.SyntaxTree,
  result : Array[@julia_lowering.LinearIR],
) -> Unit {
  match tree.code_info_value() {
    Some(ir) => {
      result.push(ir)
      // 一个 SyntaxTree 节点持有完整嵌套 IR；不要再遍历其打印子树，
      // 否则同一 CodeInfo 会被收集多次。
      return
    }
    None => ()
  }
  for child in tree.children() {
    collect_nested_codeinfo_irs(child, result)
  }
}

///|
fn collect_codeinfo_irs(
  ir : @julia_lowering.LinearIR,
) -> Array[@julia_lowering.LinearIR] {
  let result : Array[@julia_lowering.LinearIR] = []
  for statement in ir.statements() {
    collect_nested_codeinfo_irs(statement, result)
  }
  result
}

///|
fn main {
  let args = @env.args()
  if args.length() < 2 {
    println("usage: julia_syntax parse|stmt|atom|tokens <file>")
    return
  }
  let mut command = ""
  let mut command_index = -1
  for i in 0..<args.length() {
    if args[i] == "parse" ||
      args[i] == "stmt" ||
      args[i] == "atom" ||
      args[i] == "tokens" ||
      args[i] == "raw" ||
      args[i] == "production" ||
      args[i] == "rawparse" ||
      args[i] == "kinds" ||
      args[i] == "token-cases" ||
      args[i] == "diag-cases" ||
      args[i] == "expr-cases" ||
      args[i] == "lower-ir" ||
      args[i] == "codeinfo-ir" ||
      args[i] == "infer-ir" ||
      args[i] == "ircode-ir" ||
      args[i] == "llvm-ir" ||
      args[i] == "compile-file" ||
      args[i] == "lsp" ||
      args[i] == "test" ||
      args[i] == "lint" ||
      args[i] == "lint-json" ||
      args[i] == "lint-fast" ||
      args[i] == "parse-fast" ||
      args[i] == "fmt" ||
      args[i] == "norm-cases" ||
      args[i] == "diag-show" ||
      args[i] == "bench" ||
      args[i] == "bench-tokens" ||
      args[i] == "bench-green" ||
      args[i] == "bench-rawparse" ||
      args[i] == "bench-lint" ||
      args[i] == "bench-lint-fast" ||
      args[i] == "bench-fast-tree" ||
      args[i] == "bench-full-tree" ||
      args[i] == "count-nodes" ||
      args[i] == "bench-reparse" ||
      args[i] == "bench-encode" {
      command = args[i]
      command_index = i
    }
  }
  if command == "lsp" {
    @julia_lsp.run_stdio_server(@julia_lsp.LanguageServer::new())
    return
  }
  let stdin_format = command == "fmt" && args.any(fn(arg) { arg == "--stdin" })
  if !stdin_format && (command_index < 0 || command_index >= args.length() - 1) {
    println("usage: julia_syntax parse|stmt|atom|tokens|production <file>")
    return
  }
  let path = if stdin_format { "" } else { args[args.length() - 1] }
  let mut version = (1, 6)
  for i in 0..<args.length() {
    if args[i] == "--version" && i + 1 < args.length() {
      let v = args[i + 1]
      let dash = v.find("-")
      match dash {
        Some(j) => {
          let major = @string.parse_int(v[0:j].to_owned()) catch { _ => 1 }
          let minor = @string.parse_int(v[j + 1:v.length()].to_owned()) catch {
            _ => 15
          }
          version = (major, minor)
        }
        None => ()
      }
    }
  }
  let text = @fs.read_file_to_string(path) catch {
    _e => {
      eprintln("failed to read input")
      return
    }
  }
  let mut keep_parens = false
  for arg in args {
    if arg == "--keep-parens" {
      keep_parens = true
    }
  }
  match command {
    "test" => {
      // MoonBit 原生测试执行器：直接解释 Julia 测试子集，绕过 Julia JIT。
      let start = @env.now()
      let result = @jtest.run_source(text)
      let elapsed = (@env.now() - start).to_double()
      for f in result.failures {
        eprintln(f)
      }
      if result.failed > 0 {
        println(
          "FAILED: \{result.failed} passed: \{result.passed}  (\{elapsed} ms)",
        )
      } else {
        println("PASSED: \{result.passed}  (\{elapsed} ms)")
      }
    }
    "parse" => {
      let stream = @jl.ParseStream::new(text, version~)
      ignore(@jl.parse_bang(stream, rule="all"))
      let tree = @jl.build_syntax_tree(stream, keep_parens~)
      println(tree.to_sexpr())
      for d in stream.diagnostics() {
        eprintln("diag \{d.first_byte()}:\{d.last_byte()} \{d.message()}")
      }
    }
    "production" => {
      let production = args[command_index + 1]
      println(
        @jl.parse_production_syntax(text, production, version~).to_sexpr(),
      )
    }
    "raw" => {
      let stream = @jl.parse_all_stream(text)
      for i, node in stream.output_nodes() {
        println(
          "\{i}\t\{node.kind().name()}\tspan=\{node.byte_span}\tdesc=\{node.node_span()}\tflags=\{node.flags()}\tterm=\{node.is_terminal()}",
        )
      }
    }
    "kinds" => println(@jl.parse_all_syntax(text).to_sexpr(show_kind=true))
    "stmt" => println(@jl.parse_statement_syntax(text).to_sexpr())
    "atom" => println(@jl.parse_atom_syntax(text).to_sexpr())
    "tokens" => {
      let source = @jl.SourceBytes::new(text)
      for token in @jl.tokenize_bytes(source) {
        let body = if token.kind == @jl.k_end_marker {
          ""
        } else {
          source.slice(token.start, token.end)
        }
        let escaped = body
          .replace(old="\\", new="\\\\")
          .replace(old="\n", new="\\n")
          .replace(old="\r", new="\\r")
          .replace(old="\t", new="\\t")
        println(
          "\{token.start}\t\{token.end}\t\{token.kind.name()}\t\{token.precedence}\t\{escaped}",
        )
      }
    }
    "token-cases" =>
      // Batch differential mode: one recorded JSON object per line; emit one
      // compact JSON array of actual tokens per input line.
      for line in text.split("\n") {
        if line.trim().is_empty() {
          continue
        }
        let parsed = @json.parse(line) catch { _ => continue }
        guard parsed is @json.Json::Object(obj) else { continue }
        let input = match obj.get("input") {
          Some(@json.Json::String(s)) => s
          _ => continue
        }
        let actual = @jl.tokenize(input)
        let mut out = "["
        for i, token in actual {
          if i > 0 {
            out += ","
          }
          out += "[\{token.start},\{token.end},\{token.kind.to_int()},\{token.precedence}]"
        }
        println(out + "]")
      }
    "diag-cases" =>
      for line in text.split("\n") {
        if line.trim().is_empty() {
          continue
        }
        let parsed = @json.parse(line) catch { _ => continue }
        guard parsed is @json.Json::Object(obj) else { continue }
        let input = match obj.get("input") {
          Some(@json.Json::String(s)) => s
          _ => continue
        }
        let rule = match obj.get("rule") {
          Some(@json.Json::String(s)) => s
          _ => "all"
        }
        let version = match obj.get("version") {
          Some(@json.Json::Array(a)) if a.length() == 2 =>
            match (a[0], a[1]) {
              (@json.Json::Number(ma, ..), @json.Json::Number(mi, ..)) =>
                (ma.to_int(), mi.to_int())
              _ => (1, 6)
            }
          _ => (1, 6)
        }
        let stream = @jl.ParseStream::new(input, version~)
        ignore(@jl.parse_bang(stream, rule~))
        let only_first = match obj.get("only_first") {
          Some(@json.Json::True) => true
          _ => false
        }
        let mut out = "["
        for i, d in stream.diagnostics() {
          if only_first && i > 0 {
            break
          }
          if i > 0 {
            out += ","
          }
          let msg = json_escape_for_cli(d.message())
          let level = if d.is_error() { "error" } else { "warning" }
          out += "[\{d.first_byte()},\{d.last_byte()},\"\{level}\",\"\{msg}\"]"
        }
        println(out + "]")
      }
    "expr-cases" =>
      for line in text.split("\n") {
        if line.trim().is_empty() {
          continue
        }
        let parsed = @json.parse(line) catch { _ => continue }
        guard parsed is @json.Json::Object(obj) else { continue }
        let input = match obj.get("input") {
          Some(@json.Json::String(s)) => s
          _ => continue
        }
        let rule = match obj.get("rule") {
          Some(@json.Json::String(s)) => s
          _ => "parseall"
        }
        let version = match obj.get("version") {
          Some(@json.Json::Array(a)) if a.length() == 2 =>
            match (a[0], a[1]) {
              (@json.Json::Number(ma, ..), @json.Json::Number(mi, ..)) =>
                (ma.to_int(), mi.to_int())
              _ => (1, 6)
            }
          _ => (1, 6)
        }
        let stream = @jl.ParseStream::new(input, version~)
        let parse_rule = if rule == "parseatom" {
          "atom"
        } else if rule == "parsestmt" {
          "statement"
        } else {
          "all"
        }
        ignore(@jl.parse_bang(stream, rule=parse_rule))
        let tree = @jl.build_expr_syntax_tree(stream)
        let source = stream.text_bytes()
        println(@jl.syntax_node_to_expr(tree, source).to_json())
      }
    "lower-ir" | "codeinfo-ir" | "infer-ir" | "ircode-ir" | "llvm-ir" => {
      let verify_codeinfo = args.any(fn(arg) { arg == "--verify" })
      let dominance_codeinfo = args.any(fn(arg) { arg == "--dominance" })
      // Batch lowering baseline: one recorded TSV case per line (see
      // tools/record_lowering_cases.jl). Emits one base64 IR/status per line,
      // in the same order, so the Python runner can diff without splitting.
      let mut current_case_file = ""
      let mut current_source_group = ""
      let mut current_case_index = 0
      for line in text.split("\n") {
        if line.trim().is_empty() {
          continue
        }
        let fields = line.split("\t").to_array()
        if fields.length() < 8 {
          println(@base64.encode(@utf8.encode("BAD_TSV")))
          continue
        }
        if fields[0] != current_case_file {
          current_case_file = fields[0].to_owned()
          // 官方黄金用例每个 `file` 都使用新的 TestMod；整文件录制只有
          // 一个跨所有文件共享的 TestMod（第 10 列存在），模块唯一编号
          // 在整批录制中持续递增，因此只在进程开始时清零。
          let source_group = if fields.length() > 9 {
            "__whole_file_session__"
          } else {
            current_case_file
          }
          if source_group != current_source_group {
            current_source_group = source_group
            @julia_lowering.reset_lowering_counters()
          }
        }
        let input = decode_b64_field(fields[6])
        let preamble = decode_b64_field(fields[5])
        let start_line = if fields.length() > 8 {
          @string.parse_int(fields[8]) catch {
            _ => 1
          }
        } else {
          1
        }
        let filename = if fields.length() > 9 {
          fields[9].to_owned().trim_end().to_owned()
        } else {
          ""
        }
        match
          @julia_lowering.parse_source_value(
            input,
            filename~,
            first_line=start_line,
            version~,
          ) {
          None => println(@base64.encode(@utf8.encode("PARSE_ERROR")))
          Some(value) => {
            let static_macros = @julia_lowering.StaticMacroEnvironment::new()
            if !preamble.is_empty() {
              match @julia_lowering.parse_source_value(preamble, version~) {
                Some(pre) => static_macros.collect_preamble(pre)
                None => ()
              }
            }
            let value = static_macros.expand(value)
            let statement = last_source_expr(value)
            let validation_expr = preferred_validation_expr(value, statement)
            let mut diags = @julia_lowering.validate_lowering(validation_expr)
            if diags.is_empty() {
              for child in validation_statements(value) {
                let nested = @julia_lowering.validate_lowering(child)
                if !nested.is_empty() {
                  diags = nested
                  break
                }
              }
            }
            let argument_types : Array[@julia_compiler.IRType] = []
            if (
                command == "infer-ir" ||
                command == "ircode-ir" ||
                command == "llvm-ir"
              ) &&
              fields.length() > 10 {
              if !fields[10].trim().is_empty() {
                for name in fields[10].split(",").to_array() {
                  argument_types.push(
                    @julia_compiler.ir_type_from_name(name.trim().to_owned()),
                  )
                }
              }
            }
            let rendered = if diags.is_empty() {
              let lowered = @julia_lowering.lower_expr_with_source_info(
                statement,
                input,
                first_line=start_line,
                filename~,
                flisp_compat=fields.length() > 9,
              )
              if !lowered.errors().is_empty() {
                "LOWER_ERROR: " + lowered.errors().join("\n")
              } else if command == "codeinfo-ir" {
                current_case_index += 1
                let case_label = "\{current_case_file}#\{fields[1]}@\{current_case_index}"
                format_lowered_codeinfo(
                  lowered,
                  verify=verify_codeinfo,
                  dominance=dominance_codeinfo,
                  case_label,
                )
              } else if command == "infer-ir" {
                let environment = @julia_compiler.MethodEnvironment::new()
                if !preamble.is_empty() {
                  match @julia_lowering.parse_source_value(preamble, version~) {
                    Some(pre) => {
                      let expanded_pre = static_macros.expand(pre)
                      let mut pre_statements = validation_statements(
                        expanded_pre,
                      )
                      if pre_statements.is_empty() {
                        pre_statements = [last_source_expr(expanded_pre)]
                      }
                      for pre_statement in pre_statements {
                        let preamble_ir = @julia_lowering.lower_expr_with_source_info(
                          pre_statement,
                          preamble,
                          filename="",
                          flisp_compat=false,
                        )
                        for statement in preamble_ir.statements() {
                          register_method_codeinfos(statement, environment)
                        }
                      }
                    }
                    None => ()
                  }
                }
                for statement in lowered.statements() {
                  register_method_codeinfos(statement, environment)
                }
                format_lowered_inference(lowered, argument_types, environment)
              } else if command == "ircode-ir" {
                format_lowered_ircode(lowered, argument_types)
              } else if command == "llvm-ir" {
                format_lowered_llvm(
                  lowered,
                  argument_types,
                  fields[1].to_owned(),
                )
              } else {
                @julia_lowering.print_ir(
                  lowered,
                  method_filter=decode_b64_field(fields[3]),
                )
              }
            } else {
              let full_source = if filename.is_empty() {
                ""
              } else {
                @fs.read_file_to_string(filename) catch {
                  _ => ""
                }
              }
              let diagnostic_absolute_line = if fields.length() > 9 &&
                diags[0].target_kind() == "module" {
                Some(start_line)
              } else {
                None
              }
              let rendered = @julia_lowering.render_lowering_diagnostic(
                diags[0],
                input,
                filename~,
                first_line=start_line,
                full_source~,
                absolute_line=diagnostic_absolute_line,
              )
              // 整文件录制器捕获 lower() 异常并加 `LOWER_ERROR: ` 前缀；
              // 官方黄金用例则直接比较诊断渲染文本。
              if fields.length() > 9 {
                "LOWER_ERROR: " + rendered
              } else {
                rendered
              }
            }
            println(@base64.encode(@utf8.encode(rendered)))
          }
        }
      }
    }
    "lsp" => @julia_lsp.run_stdio_server(@julia_lsp.LanguageServer::new())
    "lint" | "lint-json" => {
      let select : Array[String] = []
      let extend_select : Array[String] = []
      let ignore : Array[String] = []
      for i in 0..<args.length() {
        if (
            args[i] == "--select" ||
            args[i] == "--extend-select" ||
            args[i] == "--ignore"
          ) &&
          i + 1 < args.length() {
          for item in args[i + 1].split(",") {
            let id = item.trim().to_owned()
            if !id.is_empty() {
              if args[i] == "--select" {
                select.push(id)
              } else if args[i] == "--extend-select" {
                extend_select.push(id)
              } else {
                ignore.push(id)
              }
            }
          }
        }
      }
      let settings : @julia_lint.LintSettings = {
        select,
        extend_select,
        ignore,
      }
      let output = @julia_lint.lint_source(text, filename=path, settings~)
      if command == "lint-json" {
        let mut findings_json = ""
        for i in 0..<output.findings.length() {
          let finding = output.findings[i]
          if i > 0 {
            findings_json += ","
          }
          findings_json += "{\"code\":\"\{finding.rule}\",\"severity\":\"\{finding.severity.as_str()}\",\"start\":\{finding.start},\"end\":\{finding.end},\"message\":\"\{json_escape_for_cli(finding.message)}\"}"
        }
        println(
          "{\"findings\":[\{findings_json}],\"parse_failed\":\{if output.parse_failed { "true" } else { "false" }}}",
        )
      } else {
        if output.parse_failed {
          for diagnostic in output.parse_errors {
            eprintln(
              "\{diagnostic.first_byte()}:\{diagnostic.last_byte()} \{diagnostic.message()}",
            )
          }
          @env.exit(1)
        }
        for finding in output.findings {
          let severity = finding.severity.as_str()
          let (line, column) = @julia_lsp.diagnostic_position(
            text,
            finding.start,
          )
          println(
            "\{path}:\{line}:\{column}: \{severity} [\{finding.rule}] \{finding.message}",
          )
        }
      }
      if !output.findings.is_empty() {
        @env.exit(1)
      }
    }
    "lint-fast" => {
      let fast = @jl.build_fast_tree(text)
      // fall back to the full parser when the fast builder is not confident
      let root = if fast.ok {
        fast.root
      } else {
        Some(@jl.build_expr_syntax_tree(@jl.parse_all_stream(text)))
      }
      match root {
        Some(root) => {
          let findings = @julia_lint.lint_tree(text, root)
          for finding in findings {
            let severity = finding.severity.as_str()
            let (line, column) = @julia_lsp.diagnostic_position(
              text,
              finding.start,
            )
            println(
              "\{line}:\{column}: \{severity} [\{finding.rule}] \{finding.message}",
            )
          }
          if !findings.is_empty() {
            @env.exit(1)
          }
        }
        None => {
          eprintln("fast tree empty")
          @env.exit(2)
        }
      }
    }
    "count-nodes" => {
      println("fast_nodes=\{@jl.fast_tree_node_count(text)}")
      let full = @jl.build_expr_syntax_tree(@jl.parse_all_stream(text))
      fn cnt(n : @jl.SyntaxNode) -> Int32 {
        match n.children() {
          Some(cs) => {
            let mut t = 1
            for c in cs {
              t = t + cnt(c)
            }
            t
          }
          None => 1
        }
      }
      println("full_nodes=\{cnt(full)}")
    }
    "parse-fast" =>
      match @jl.build_fast_tree(text).root {
        Some(root) => println(root.to_sexpr())
        None => println("failed")
      }
    "fmt" => {
      let formatted = @julia_lsp.format_source(text)
      if args.any(fn(arg) { arg == "--check" }) {
        if formatted != text {
          eprintln("would reformat \{path}")
          @env.exit(1)
        }
      } else if args.any(fn(arg) { arg == "--stdin" }) {
        println(formatted)
      } else {
        @fs.write_string_to_file(path, formatted) catch {
          _ => {
            eprintln("failed to write \{path}")
            @env.exit(1)
          }
        }
      }
    }
    "compile-file" => {
      let emit_llvm = args.any(fn(arg) { arg == "--emit=llvm" || arg == "llvm" })
      if !emit_llvm {
        eprintln("usage: julia_syntax compile-file --emit=llvm <file.jl>")
        return
      }
      match compile_source_file_llvm(text, path, version) {
        Ok(llvm) => println(llvm)
        Err(message) => {
          eprintln(message)
          @env.exit(1)
        }
      }
    }
    "norm-cases" =>
      for line in text.split("\n") {
        if line.trim().is_empty() {
          continue
        }
        let parsed = @json.parse(line) catch { _ => continue }
        guard parsed is @json.Json::Object(obj) else { continue }
        match obj.get("input") {
          Some(@json.Json::String(s)) => println(@jl.normalize_identifier(s))
          _ => ()
        }
      }
    "diag-show" => {
      let sf = @jl.SourceFile::new(text)
      let stream = @jl.parse_all_stream(text)
      println(@jl.show_diagnostics(sf, stream.diagnostics()))
    }
    "bench"
    | "bench-tokens"
    | "bench-green"
    | "bench-rawparse"
    | "bench-lint"
    | "bench-lint-fast"
    | "bench-fast-tree"
    | "bench-full-tree"
    | "bench-reparse"
    | "bench-encode" => {
      // `bench [iterations] <file>`: the file is the last argument unless it
      // is a bare iteration count.
      let mut iterations = 20
      let mut path = args[args.length() - 1]
      let last_n = @string.parse_int(path) catch { _ => -1 }
      if last_n >= 0 && args.length() >= 2 {
        iterations = last_n
        path = args[args.length() - 2]
      }
      for i in (command_index + 1)..<args.length() {
        let n = @string.parse_int(args[i]) catch { _ => -1 }
        if n >= 0 && args[i] != path {
          iterations = n
        }
      }
      let bench_text = @fs.read_file_to_string(args[args.length() - 1]) catch {
        _ => {
          println("failed to read input: \{args[args.length() - 1]}")
          return
        }
      }
      if command == "bench-reparse" {
        let old = @jl.parse_all_stream(bench_text)
        let bytes = @jl.SourceBytes::new(bench_text)
        let mut edit_start = -1
        let mut pos = 0
        for node in old.output_nodes() {
          if node.is_terminal() && node.kind() != @jl.k_tombstone {
            let end = pos + node.byte_span
            if edit_start < 0 &&
              node.kind() == @jl.k_comment &&
              pos + 2 <= end &&
              bytes.byte(pos) == 35 &&
              bytes.byte(pos + 1) != 61 {
              edit_start = pos + 2
            }
            pos = end
          }
        }
        if edit_start < 0 {
          pos = 0
          for node in old.output_nodes() {
            if node.is_terminal() && node.kind() != @jl.k_tombstone {
              let end = pos + node.byte_span
              if edit_start < 0 && node.kind() == @jl.k_whitespace && end > pos {
                edit_start = pos
              }
              pos = end
            }
          }
        }
        if edit_start < 0 {
          println("bench-reparse: no reusable trivia leaf found")
          return
        }
        let replacement = " "
        let new_text = bytes.slice(0, edit_start) +
          replacement +
          bytes.slice(edit_start, bytes.length())
        let fresh = @jl.parse_all_stream(new_text)
        let candidate = @jl.reparse_single_trivia_edit(
          old, new_text, edit_start, edit_start,
        )
        match candidate {
          None => {
            println("bench-reparse: selected edit did not hit")
            return
          }
          Some(stream) =>
            if @jl.parse_output_fingerprint(stream) !=
              @jl.parse_output_fingerprint(fresh) {
              println("bench-reparse: candidate fingerprint mismatch")
              return
            }
        }
        let full_once = fn() -> Int32 {
          let stream = @jl.parse_all_stream(new_text)
          stream.output_nodes().length()
        }
        let incremental_once = fn() -> Int32 {
          match
            @jl.reparse_single_trivia_edit(
              old, new_text, edit_start, edit_start,
            ) {
            Some(stream) => stream.output_nodes().length()
            None => 0
          }
        }
        let mut checksum = 0
        for _ in 0..<3 {
          checksum += full_once() + incremental_once()
        }
        let full_start = @env.now()
        for _ in 0..<iterations {
          checksum += full_once()
        }
        let full_ms = (@env.now() - full_start).to_double()
        let incremental_start = @env.now()
        for _ in 0..<iterations {
          checksum += incremental_once()
        }
        let incremental_ms = (@env.now() - incremental_start).to_double()
        println(
          "iterations=\{iterations} bytes=\{bytes.length()} edit_start=\{edit_start} full_total_ms=\{full_ms.to_string()} incremental_total_ms=\{incremental_ms.to_string()} checksum=\{checksum}",
        )
        return
      }
      // Warm up both lexer and parser code paths.
      let mut checksum = 0
      let bench_once = fn() -> Int32 {
        if command == "bench-encode" {
          @jl.SourceBytes::new(bench_text).length()
        } else if command == "bench-tokens" {
          let toks = @jl.tokenize_bytes(@jl.SourceBytes::new(bench_text))
          toks.length()
        } else if command == "bench-rawparse" {
          let stream = @jl.ParseStream::new(bench_text)
          let ps = @jl.ParseState::new(stream)
          @jl.parse_toplevel(ps)
          stream.output_nodes().length()
        } else if command == "bench-lint" {
          let ids : Array[String] = []
          for arg in args {
            if arg.has_prefix("--rule=") {
              ids.push(arg[7:].to_owned())
            }
          }
          let settings = if ids.is_empty() {
            @julia_lint.LintSettings::new()
          } else {
            { select: ids, extend_select: [], ignore: [], }
          }
          @julia_lint.lint_source(bench_text, settings~).findings.length()
        } else if command == "bench-lint-fast" {
          let fast = @jl.build_fast_tree(bench_text)
          let root = if fast.ok {
            fast.root
          } else {
            Some(@jl.build_expr_syntax_tree(@jl.parse_all_stream(bench_text)))
          }
          match root {
            Some(r) => @julia_lint.lint_tree(bench_text, r).length()
            None => 0
          }
        } else if command == "bench-fast-tree" {
          match @jl.build_fast_tree(bench_text).root {
            Some(_) => 1
            None => 0
          }
        } else if command == "bench-full-tree" {
          @jl.build_expr_syntax_tree(@jl.parse_all_stream(bench_text)).numchildren()
        } else {
          let stream = @jl.parse_all_stream(bench_text)
          if command == "bench-green" {
            checksum += @jl.build_green_tree(stream).numchildren()
          }
          stream.output_nodes().length()
        }
      }
      for _ in 0..<3 {
        checksum += bench_once()
      }
      let start = @env.now()
      for _ in 0..<iterations {
        checksum += bench_once()
      }
      let elapsed_ms = (@env.now() - start).to_double()
      let bytes = @jl.SourceBytes::new(bench_text).length()
      println(
        "iterations=\{iterations} bytes=\{bytes} total_ms=\{elapsed_ms.to_string()} checksum=\{checksum}",
      )
    }
    _ => println("unknown command: \{args[0]}")
  }
}
