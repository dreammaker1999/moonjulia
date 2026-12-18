///|
/// Decode one Base64 TSV field into UTF-8 text.
fn corpus_decode_b64(field : StringView) -> String {
  let bytes = @base64.decode(field) catch { _ => b"" }
  @utf8.decode_lossy(bytes)
}

///|
/// Mirrors `last_source_expr` in `cmd/main`: keep the toplevel wrapper when a
/// single statement is itself a toplevel node, otherwise lower only the last
/// meaningful statement.
fn corpus_last_source_expr(value : @expr.Value) -> @expr.Value {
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
fn corpus_validation_statements(value : @expr.Value) -> Array[@expr.Value] {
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
fn corpus_preferred_validation_expr(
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
/// Run one recorded golden case through the same pipeline as `main lower-ir`
/// with Julia version 1.14 fixed.
fn corpus_lower_case(
  input : String,
  preamble : String,
  method_filter : String,
) -> String {
  match
    @julia_lowering.parse_source_value(
      input,
      filename="",
      first_line=1,
      version=(1, 14),
    ) {
    None => "PARSE_ERROR"
    Some(parsed) => {
      let static_macros = @julia_lowering.StaticMacroEnvironment::new()
      if !preamble.is_empty() {
        match @julia_lowering.parse_source_value(preamble, version=(1, 14)) {
          Some(pre) => static_macros.collect_preamble(pre)
          None => ()
        }
      }
      let value = static_macros.expand(parsed)
      let statement = corpus_last_source_expr(value)
      let validation_expr = corpus_preferred_validation_expr(value, statement)
      let mut diags = @julia_lowering.validate_lowering(validation_expr)
      if diags.is_empty() {
        for child in corpus_validation_statements(value) {
          let nested = @julia_lowering.validate_lowering(child)
          if !nested.is_empty() {
            diags = nested
            break
          }
        }
      }
      if diags.is_empty() {
        let lowered = @julia_lowering.lower_expr_with_source_info(
          statement,
          input,
          first_line=1,
          filename="",
          flisp_compat=false,
        )
        if !lowered.errors().is_empty() {
          "LOWER_ERROR: " + lowered.errors().join("; ")
        } else {
          @julia_lowering.print_ir(lowered, method_filter~)
        }
      } else {
        @julia_lowering.render_lowering_diagnostic(
          diags[0],
          input,
          filename="",
          first_line=1,
          full_source="",
          absolute_line=None,
        )
      }
    }
  }
}

///|
/// Full differential corpus recorded from JuliaLowering/test/*_ir.jl.
///
/// The TSV has one Base64 record per line. `b` in the flags column marks
/// upstream FIXME cases: they are executed and reported, but pinned as a known
/// count instead of being asserted, so that a change in their status is still
/// visible. Every other case must match exactly.
test "official JuliaLowering IR corpus" {
  let path = "testdata/lowering/official_ir_cases.tsv"
  let text = @fs.read_file_to_string(path) catch {
    _ => fail("missing lowering corpus: \{path} (run from moonbit module root)")
  }
  let mut current_file = ""
  let mut case_count = 0
  let mut passed = 0
  let mut failed = 0
  let mut known_broken = 0
  let failure_log : Array[String] = []
  let broken_log : Array[String] = []
  for line in text.split("\n") {
    if line.trim().is_empty() {
      continue
    }
    let fields = line.split("\t").to_array()
    if fields.length() < 8 {
      failed += 1
      failure_log.push("malformed TSV record #\{case_count + 1}")
      continue
    }
    case_count += 1
    let file = fields[0].to_owned()
    if file != current_file {
      current_file = file
      @julia_lowering.reset_lowering_counters()
    }
    let input = corpus_decode_b64(fields[6])
    let preamble = corpus_decode_b64(fields[5])
    let expected = corpus_decode_b64(fields[7]).trim()
    let actual = corpus_lower_case(
      input,
      preamble,
      corpus_decode_b64(fields[3]),
    )
    let is_broken = fields[2]
      .split(",")
      .to_array()
      .any(fn(flag) { flag == "b" })
    if actual.trim() == expected {
      passed += 1
    } else if is_broken {
      known_broken += 1
      if broken_log.length() < 6 {
        broken_log.push("\{file}#\{fields[1]} (upstream FIXME): input=\{input}")
      }
    } else {
      failed += 1
      if failure_log.length() < 30 {
        failure_log.push("\{file}#\{fields[1]}: input=\{input}")
        failure_log.push("  expected=\{expected}")
        failure_log.push("  actual  =\{actual.trim()}")
      }
    }
  }
  println(
    "lowering corpus: \{case_count} cases, \{passed} passed, \{failed} failed, \{known_broken} upstream-FIXME mismatches",
  )
  for item in failure_log {
    eprintln(item)
  }
  for item in broken_log {
    eprintln(item)
  }
  assert_eq(failed, 0, msg="lowering corpus failures")
  assert_eq(
    known_broken,
    6,
    msg="upstream FIXME mismatch count changed; review official_ir_cases.tsv",
  )
}
