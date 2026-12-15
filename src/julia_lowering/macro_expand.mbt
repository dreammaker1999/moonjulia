///|
/// Small static expander for pure test-preamble macros.  It is intentionally
/// limited to string construction and quoted syntax templates; unknown macro
/// definitions are left for the regular lowering fallback.
pub struct StaticMacroEnvironment {
  definitions : Map[String, Array[StaticMacro]]
}

///|
struct StaticMacro {
  module_path : String
  params : Array[String]
  required_count : Int32
  defaults : Map[String, @expr.Value]
  body : @expr.Value
}

///|
pub fn StaticMacroEnvironment::new() -> StaticMacroEnvironment {
  { definitions: Map([]), }
}

///|
pub fn StaticMacroEnvironment::collect_preamble(
  self : StaticMacroEnvironment,
  value : @expr.Value,
) -> Unit {
  self.collect(value, "")
}

///|
fn StaticMacroEnvironment::collect(
  self : StaticMacroEnvironment,
  value : @expr.Value,
  module_path : String,
) -> Unit {
  match value {
    @expr.Value::Expr(head="module", args=children) if children.length() >= 3 => {
      let name = match children[1] {
        @expr.Value::Sym(name) => name
        _ => ""
      }
      let next_path = if module_path.is_empty() {
        name
      } else {
        module_path + "." + name
      }
      match children[2] {
        @expr.Value::Expr(head="block", args=body) =>
          for child in body {
            self.collect(child, next_path)
          }
        _ => ()
      }
    }
    @expr.Value::Expr(head="macro", args=[signature, body]) => {
      let name = static_macro_name(signature)
      if !name.is_empty() {
        let (params, defaults, required_count) = static_macro_params(signature)
        let target_name = static_macro_target_name(signature)
        let qualified_name = if target_name.contains(".") ||
          module_path.is_empty() {
          target_name
        } else {
          module_path + "." + target_name
        }
        let entry = { module_path, params, required_count, defaults, body, }
        match self.definitions.get(qualified_name) {
          Some(entries) => entries.push(entry)
          None => self.definitions.set(qualified_name, [entry])
        }
        if !module_path.is_empty() {
          match self.definitions.get(name) {
            Some(entries) => entries.push(entry)
            None => self.definitions.set(name, [entry])
          }
        }
      }
    }
    @expr.Value::Expr(head="toplevel" | "block", args=children) =>
      for child in children {
        self.collect(child, module_path)
      }
    _ => ()
  }
}

///|
pub fn StaticMacroEnvironment::expand(
  self : StaticMacroEnvironment,
  value : @expr.Value,
) -> @expr.Value {
  match value {
    @expr.Value::Line(..) => value
    @expr.Value::Expr(head="macrocall", args~) => {
      let expanded_args = args.map(fn(arg) { self.expand(arg) })
      let name = static_call_name(expanded_args[0])
      let call_count = macro_call_payload(expanded_args).length()
      let candidates = self.definitions.get(name).unwrap_or([])
      let mut expanded : @expr.Value? = None
      for definition in candidates {
        let required = definition.required_count
        if call_count >= required && call_count <= definition.params.length() {
          match self.expand_call(definition, expanded_args) {
            Some(value) => {
              expanded = Some(value)
              break
            }
            None => ()
          }
        }
      }
      match expanded {
        Some(value) => self.expand(value)
        None => @expr.Value::Expr(head="macrocall", args=expanded_args)
      }
    }
    @expr.Value::Expr(head="quote" | "inert" | "syntaxinert", ..) => value
    @expr.Value::Expr(head~, args=children) =>
      @expr.Value::Expr(
        head~,
        args=children.map(fn(child) { self.expand(child) }),
      )
    _ => value
  }
}

///|
fn StaticMacroEnvironment::expand_call(
  self : StaticMacroEnvironment,
  definition : StaticMacro,
  args : Array[@expr.Value],
) -> @expr.Value? {
  let values : Map[String, @expr.Value] = Map([])
  let payload = macro_call_payload(args)
  for index in 0..<definition.params.length() {
    let param = definition.params[index]
    match payload.get(index) {
      Some(value) => values.set(param, value)
      None =>
        match definition.defaults.get(param) {
          Some(@expr.Value::Sym("nothing")) =>
            values.set(param, @expr.Value::Nothing)
          Some(default) => values.set(param, default)
          None => return None
        }
    }
  }
  let result = self.eval_body(definition.body, values, definition.module_path)
  let result = match result {
    Some(@expr.Value::Expr(head="$", args=[inner])) => Some(inner)
    other => other
  }
  match result {
    Some(@expr.Value::Expr(head="quote", args=[quoted])) => {
      let template = match quoted {
        @expr.Value::Expr(head="block", args=children) => {
          let meaningful = children.filter(fn(child) {
            match child {
              @expr.Value::Line(..) => false
              _ => true
            }
          })
          if meaningful.length() == 1 {
            meaningful[0]
          } else {
            quoted
          }
        }
        _ => quoted
      }
      Some(self.substitute_quote(template, values, definition.module_path))
    }
    Some(other) => Some(other)
    None => None
  }
}

///|
fn StaticMacroEnvironment::eval_body(
  self : StaticMacroEnvironment,
  body : @expr.Value,
  values : Map[String, @expr.Value],
  module_path : String,
) -> @expr.Value? {
  match body {
    @expr.Value::Expr(head="block", args=children) => {
      let mut result : @expr.Value = @expr.Value::Nothing
      for child in children {
        match child {
          @expr.Value::Line(..) => continue
          _ => ()
        }
        match self.eval_statement(child, values, module_path) {
          Some(value) => result = value
          None => return None
        }
      }
      Some(result)
    }
    other => self.eval_statement(other, values, module_path)
  }
}

///|
fn StaticMacroEnvironment::eval_statement(
  self : StaticMacroEnvironment,
  value : @expr.Value,
  values : Map[String, @expr.Value],
  module_path : String,
) -> @expr.Value? {
  match value {
    @expr.Value::Line(..) => Some(@expr.Value::Nothing)
    @expr.Value::Expr(head="=", args=[@expr.Value::Sym(name), rhs]) =>
      match self.eval_pure(rhs, values) {
        Some(evaluated) => {
          values.set(name, evaluated)
          Some(evaluated)
        }
        None => None
      }
    @expr.Value::Expr(head="if", args=[condition, then_body]) =>
      match self.eval_pure(condition, values) {
        Some(@expr.Value::Bool(true)) =>
          self.eval_body(then_body, values, module_path)
        Some(@expr.Value::Bool(false)) => Some(@expr.Value::Nothing)
        _ => None
      }
    @expr.Value::Expr(head="macrocall", args~) if static_call_name(args[0]).ends_with(
        "@legacy_quote_to_syntax",
      ) =>
      match macro_call_payload(args).get(0) {
        Some(quoted) => Some(quoted)
        None => None
      }
    other => self.eval_pure(other, values)
  }
}

///|
fn StaticMacroEnvironment::eval_pure(
  self : StaticMacroEnvironment,
  value : @expr.Value,
  values : Map[String, @expr.Value],
) -> @expr.Value? {
  match value {
    @expr.Value::Line(..) => Some(@expr.Value::Nothing)
    @expr.Value::Str(_) | @expr.Value::Bool(_) | @expr.Value::Nothing =>
      Some(value)
    @expr.Value::Sym("nothing") => Some(@expr.Value::Nothing)
    @expr.Value::Sym(name) => values.get(name)
    @expr.Value::Expr(head=".", args=[base, @expr.Value::Quote(field)]) =>
      match (self.eval_pure(base, values), field) {
        (Some(@expr.Value::Str(text)), @expr.Value::Sym("value")) =>
          Some(@expr.Value::Str(text))
        (Some(@expr.Value::Sym(text)), @expr.Value::Sym("value")) =>
          Some(@expr.Value::Sym(text))
        (Some(@expr.Value::Int64(number)), @expr.Value::Sym("value")) =>
          Some(@expr.Value::Int64(number))
        _ => None
      }
    @expr.Value::Expr(head="string", args=children) => {
      let out = StringBuilder::new()
      for child in children {
        match self.eval_pure(child, values) {
          Some(@expr.Value::Str(text)) => out.write_string(text)
          Some(@expr.Value::Sym(name)) => out.write_string(name)
          Some(@expr.Value::Int64(number)) =>
            out.write_string(number.to_string())
          _ => return None
        }
      }
      Some(@expr.Value::Str(out.to_string()))
    }
    @expr.Value::Expr(head="call", args=[callee, arg]) if static_call_name(
        callee,
      ) ==
      "isnothing" =>
      match self.eval_pure(arg, values) {
        Some(@expr.Value::Nothing) => Some(@expr.Value::Bool(true))
        Some(_) => Some(@expr.Value::Bool(false))
        None => None
      }
    @expr.Value::Expr(head="call", args=[callee, arg]) if static_call_name(
        callee,
      ) ==
      "!" =>
      match self.eval_pure(arg, values) {
        Some(@expr.Value::Bool(value)) => Some(@expr.Value::Bool(!value))
        _ => None
      }
    _ => None
  }
}

///|
fn StaticMacroEnvironment::substitute_quote(
  self : StaticMacroEnvironment,
  value : @expr.Value,
  values : Map[String, @expr.Value],
  module_path : String,
) -> @expr.Value {
  match value {
    @expr.Value::Line(..) => value
    @expr.Value::Expr(head="$", args=[inner]) =>
      self.eval_pure(inner, values).unwrap_or(@expr.Value::Nothing)
    @expr.Value::Sym(name) if !module_path.is_empty() =>
      @expr.Value::Global(mod=module_path, name~)
    @expr.Value::Expr(head~, args=children) =>
      @expr.Value::Expr(
        head~,
        args=children.map(fn(child) {
          self.substitute_quote(child, values, module_path)
        }),
      )
    _ => value
  }
}

///|
fn static_macro_name(signature : @expr.Value) -> String {
  let callee = match signature {
    @expr.Value::Expr(head="call", args~) if !args.is_empty() => args[0]
    _ => signature
  }
  match callee {
    @expr.Value::Sym(name) =>
      if name.starts_with("@") {
        name
      } else {
        "@" + name
      }
    @expr.Value::Expr(head=".", args=[_, @expr.Value::Quote(name)]) =>
      static_macro_name(name)
    @expr.Value::Quote(name) => static_macro_name(name)
    _ => ""
  }
}

///|
fn static_macro_target_name(signature : @expr.Value) -> String {
  let callee = match signature {
    @expr.Value::Expr(head="call", args~) if !args.is_empty() => args[0]
    _ => signature
  }
  match callee {
    @expr.Value::Expr(head=".", args=[base, @expr.Value::Quote(name)]) =>
      static_call_name(base) + "." + static_macro_name(name)
    _ => static_macro_name(callee)
  }
}

///|
fn static_macro_params(
  signature : @expr.Value,
) -> (Array[String], Map[String, @expr.Value], Int32) {
  let params : Array[String] = []
  let defaults : Map[String, @expr.Value] = Map([])
  let args = match signature {
    @expr.Value::Expr(head="call", args=call_args) => call_args[1:]
    _ => []
  }
  let mut required_count = 0
  for arg in args {
    match arg {
      @expr.Value::Sym(name) => {
        params.push(name)
        required_count += 1
      }
      @expr.Value::Expr(head="kw" | "=", args=[@expr.Value::Sym(name), value]) => {
        params.push(name)
        defaults.set(name, value)
      }
      _ => ()
    }
  }
  (params, defaults, required_count)
}

///|
fn static_call_name(value : @expr.Value) -> String {
  match value {
    @expr.Value::Sym(name) | @expr.Value::Global(name~, ..) => name
    @expr.Value::Expr(head=".", args=[base, @expr.Value::Quote(name)]) =>
      static_call_name(base) + "." + static_call_name(name)
    @expr.Value::Quote(name) => static_call_name(name)
    _ => ""
  }
}

///|
fn macro_call_payload(args : Array[@expr.Value]) -> Array[@expr.Value] {
  let payload : Array[@expr.Value] = []
  for arg in args[1:] {
    match arg {
      @expr.Value::Line(..) => ()
      _ => payload.push(arg)
    }
  }
  payload
}
