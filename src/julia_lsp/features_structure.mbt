///|
/// Construct a single-document session value for structure-only callers.
pub fn structure_document(
  uri : String,
  text : String,
  version : Int32,
) -> Document {
  make_document(uri, text, version)
}

///|
pub fn structure_text_position(line : Int32, character : Int32) -> TextPosition {
  { line, character, }
}

///|
pub fn structure_source_range(start : Int32, end : Int32) -> SourceRange {
  { start, end, }
}

///|
/// Best-effort structural LSP features. The scanner deliberately treats strings
/// and comments as opaque spans and only closes blocks at matching nesting
/// depth, so malformed constructs are omitted rather than guessed.
priv struct StructureToken {
  start : Int32
  end : Int32
  kind : String
  text : String
}

///|
priv struct StructureRange {
  first : Int32
  last : Int32
}

///|
priv struct StructureAnalysis {
  tokens : Array[StructureToken]
  blocks : Array[StructureRange]
  pairs : Array[StructureRange]
}

///|
priv struct BlockOpen {
  start : Int32
  square_depth : Int32
  paren_depth : Int32
}

///|
priv struct DelimiterOpen {
  start : Int32
  expected : Int32
}

///|
priv struct CallContext {
  name : String
  mut commas : Int32
  paren_depth : Int32
  square_depth : Int32
  curly_depth : Int32
}

///|
priv struct BuiltinSignature {
  label : String
  parameters : Array[String]
  documentation : String
}

///|
fn is_ascii_letter(value : Int32) -> Bool {
  (value >= 65 && value <= 90) || (value >= 97 && value <= 122)
}

///|
fn is_ascii_digit(value : Int32) -> Bool {
  value >= 48 && value <= 57
}

///|
fn is_structure_ident_start(value : Int32) -> Bool {
  is_ascii_letter(value) || value == 95 || value >= 128
}

///|
fn is_structure_ident_continue(value : Int32) -> Bool {
  is_structure_ident_start(value) || is_ascii_digit(value) || value == 33
}

///|
fn is_structure_keyword(word : String) -> Bool {
  match word {
    "function"
    | "macro"
    | "module"
    | "baremodule"
    | "struct"
    | "mutable"
    | "abstract"
    | "primitive"
    | "type"
    | "if"
    | "elseif"
    | "else"
    | "for"
    | "while"
    | "let"
    | "begin"
    | "quote"
    | "try"
    | "catch"
    | "finally"
    | "return"
    | "local"
    | "global"
    | "const"
    | "do"
    | "end"
    | "using"
    | "import"
    | "export"
    | "public"
    | "where"
    | "in"
    | "isa"
    | "true"
    | "false"
    | "nothing"
    | "missing" => true
    _ => false
  }
}

///|
fn scan_quoted(bytes : Bytes, start : Int32) -> Int32 {
  let quote = bytes[start]
  let triple = start + 2 < bytes.length() &&
    bytes[start + 1] == quote &&
    bytes[start + 2] == quote
  let delimiter_length : Int32 = if triple { 3 } else { 1 }
  let mut i = start + delimiter_length
  while i < bytes.length() {
    if bytes[i] == 92 {
      i += 2
      continue
    }
    if triple {
      if i + 2 < bytes.length() &&
        bytes[i] == quote &&
        bytes[i + 1] == quote &&
        bytes[i + 2] == quote {
        return i + 3
      }
    } else if bytes[i] == quote {
      return i + 1
    } else if quote != 39 && bytes[i] == 10 {
      // An unterminated single-line string should not hide the rest of a
      // partially typed document.
      return i
    } else if quote == 39 && bytes[i] == 10 {
      return i
    }
    i += utf8_char_width(bytes[i])
  }
  bytes.length()
}

///|
fn scan_block_comment(bytes : Bytes, start : Int32) -> Int32 {
  let mut depth = 1
  let mut i = start + 2
  while i + 1 < bytes.length() && depth > 0 {
    if bytes[i] == 35 && bytes[i + 1] == 61 {
      depth += 1
      i += 2
    } else if bytes[i] == 61 && bytes[i + 1] == 35 {
      depth -= 1
      i += 2
    } else {
      i += 1
    }
  }
  i
}

///|
fn previous_token_is_adjoint(
  tokens : Array[StructureToken],
  offset : Int32,
) -> Bool {
  if tokens.is_empty() {
    return false
  }
  let previous = tokens[tokens.length() - 1]
  if previous.end != offset {
    return false
  }
  if previous.kind == "identifier" || previous.kind == "number" {
    return true
  }
  previous.text == ")" ||
  previous.text == "]" ||
  previous.text == "}" ||
  previous.kind == "string"
}

///|
fn lex_structure(doc : Document) -> Array[StructureToken] {
  let bytes = doc.map.bytes
  let tokens : Array[StructureToken] = []
  let mut i : Int32 = 0
  while i < bytes.length() {
    let b = bytes[i].to_int()
    if b == 32 || b == 9 || b == 10 || b == 13 || b < 32 {
      i += 1
      continue
    }
    if b == 35 {
      let start = i
      if i + 1 < bytes.length() && bytes[i + 1] == 61 {
        i = scan_block_comment(bytes, i)
      } else {
        while i < bytes.length() && bytes[i] != 10 {
          i += 1
        }
      }
      tokens.push({
        start,
        end: i,
        kind: "comment",
        text: @utf8.decode_lossy(bytes[start:i]),
      })
      continue
    }
    if b == 34 || b == 96 {
      let start = i
      i = scan_quoted(bytes, i)
      tokens.push({
        start,
        end: i,
        kind: "string",
        text: @utf8.decode_lossy(bytes[start:i]),
      })
      continue
    }
    if b == 39 {
      let start = i
      if previous_token_is_adjoint(tokens, i) {
        i += 1
        tokens.push({ start, end: i, kind: "symbol", text: "'", })
      } else {
        let end = scan_quoted(bytes, i)
        if end <= i + 1 && end < bytes.length() && bytes[end] != 39 {
          i += 1
          tokens.push({ start, end: i, kind: "symbol", text: "'", })
        } else {
          i = end
          tokens.push({
            start,
            end: i,
            kind: "string",
            text: @utf8.decode_lossy(bytes[start:i]),
          })
        }
      }
      continue
    }
    if is_ascii_digit(b) ||
      (
        b == 46 &&
        i + 1 < bytes.length() &&
        is_ascii_digit(bytes[i + 1].to_int())
      ) {
      let start = i
      i += 1
      while i < bytes.length() {
        let n = bytes[i].to_int()
        if is_ascii_letter(n) || is_ascii_digit(n) || n == 95 || n == 46 {
          i += 1
        } else if (n == 43 || n == 45) && i > start {
          let previous = bytes[i - 1].to_int()
          if previous == 101 ||
            previous == 69 ||
            previous == 112 ||
            previous == 80 {
            i += 1
          } else {
            break
          }
        } else {
          break
        }
      }
      tokens.push({
        start,
        end: i,
        kind: "number",
        text: @utf8.decode_lossy(bytes[start:i]),
      })
      continue
    }
    if is_structure_ident_start(b) || b == 64 {
      let start = i
      if b == 64 {
        i += 1
      }
      while i < bytes.length() {
        let n = bytes[i].to_int()
        if is_structure_ident_continue(n) {
          i += utf8_char_width(bytes[i])
        } else {
          break
        }
      }
      if i == start || (i == start + 1 && bytes[start] == 64) {
        i = start + 1
        tokens.push({ start, end: i, kind: "symbol", text: "@", })
        continue
      }
      // Julia string macros accept arbitrary prefixes: r"...", raw"...",
      // foo"...". Include the prefix in the string span.
      if i < bytes.length() && bytes[i] == 34 {
        i = scan_quoted(bytes, i)
        tokens.push({
          start,
          end: i,
          kind: "string",
          text: @utf8.decode_lossy(bytes[start:i]),
        })
        continue
      }
      let word = @utf8.decode_lossy(bytes[start:i])
      tokens.push({
        start,
        end: i,
        kind: if is_structure_keyword(word) {
          "keyword"
        } else {
          "identifier"
        },
        text: word,
      })
      continue
    }
    let start = i
    i += 1
    let text = @utf8.decode_lossy(bytes[start:i])
    tokens.push({ start, end: i, kind: "symbol", text, })
  }
  tokens
}

///|
fn analyze_structure(doc : Document) -> StructureAnalysis {
  let tokens = lex_structure(doc)
  let blocks : Array[StructureRange] = []
  let pairs : Array[StructureRange] = []
  let block_stack : Array[BlockOpen] = []
  let delimiter_stack : Array[DelimiterOpen] = []
  let mut square_depth = 0
  let mut paren_depth = 0
  let mut curly_depth = 0
  for token in tokens {
    match token.text {
      "(" | "[" | "{" => {
        let expected = if token.text == "(" {
          41
        } else if token.text == "[" {
          93
        } else {
          125
        }
        delimiter_stack.push({ start: token.start, expected, })
        if token.text == "[" {
          square_depth += 1
        } else if token.text == "(" {
          paren_depth += 1
        } else {
          curly_depth += 1
        }
      }
      ")" | "]" | "}" => {
        let expected = if token.text == ")" {
          41
        } else if token.text == "]" {
          93
        } else {
          125
        }
        let mut matched = false
        if !delimiter_stack.is_empty() {
          let open = delimiter_stack[delimiter_stack.length() - 1]
          if open.expected == expected {
            ignore(delimiter_stack.pop())
            pairs.push({ first: open.start, last: token.end, })
            matched = true
          }
        }
        if matched {
          if token.text == "]" && square_depth > 0 {
            square_depth -= 1
          } else if token.text == ")" && paren_depth > 0 {
            paren_depth -= 1
          } else if token.text == "}" && curly_depth > 0 {
            curly_depth -= 1
          }
        }
      }
      "end" =>
        if !block_stack.is_empty() {
          let open = block_stack[block_stack.length() - 1]
          if open.square_depth == square_depth &&
            open.paren_depth == paren_depth {
            ignore(block_stack.pop())
            blocks.push({ first: open.start, last: token.end, })
          }
        }
      "function"
      | "macro"
      | "module"
      | "baremodule"
      | "struct"
      | "while"
      | "let"
      | "quote"
      | "try"
      | "do" =>
        block_stack.push({ start: token.start, square_depth, paren_depth, })
      "abstract" | "primitive" =>
        // Only abstract/primitive type declarations have an `end`.
        if tokens.any(fn(other) {
            other.start > token.start && other.text == "type"
          }) {
          block_stack.push({ start: token.start, square_depth, paren_depth, })
        }
      "for" =>
        // `for` in a generator/comprehension has no terminating `end`.
        if square_depth == 0 && paren_depth == 0 {
          block_stack.push({ start: token.start, square_depth, paren_depth, })
        }
      "begin" =>
        // `begin` is also the first-index keyword in `a[begin:end]`.
        if square_depth == 0 {
          block_stack.push({ start: token.start, square_depth, paren_depth, })
        }
      "if" =>
        // Comprehension filters such as `x for x in xs if p` have no `end`.
        // Skip ambiguous parenthesized filters rather than consuming a later
        // unrelated `end`.
        if square_depth == 0 && paren_depth == 0 {
          block_stack.push({ start: token.start, square_depth, paren_depth, })
        }
      _ => ()
    }
  }
  { tokens, blocks, pairs, }
}

///|
fn structure_range_json(map : SourceMap, range : StructureRange) -> @json.Json {
  range_json(map, { start: range.first, end: range.last, })
}

///|
pub fn folding_range_result(doc : Document) -> @json.Json {
  let analysis = analyze_structure(doc)
  let map = doc.map
  let result : Array[@json.Json] = []
  let emit = fn(range : StructureRange) {
    let start_line = map.position(range.first).line
    let end_line = map.position(range.last).line
    if end_line > start_line {
      result.push(
        object([
          ("startLine", json_number(start_line)),
          ("endLine", json_number(end_line)),
        ]),
      )
    }
  }
  for range in analysis.blocks {
    emit(range)
  }
  for range in analysis.pairs {
    emit(range)
  }
  @json.Json::array(result)
}

///|
fn range_length(range : StructureRange) -> Int32 {
  range.last - range.first
}

///|
pub fn selection_range_result(
  doc : Document,
  positions : Array[TextPosition],
) -> @json.Json {
  let analysis = analyze_structure(doc)
  let map = doc.map
  let output : Array[@json.Json] = []
  for position in positions {
    let offset = map.offset(position)
    let candidates : Array[StructureRange] = []
    for token in analysis.tokens {
      if (token.start < offset && offset <= token.end) ||
        (token.start == offset && offset < token.end) {
        candidates.push({ first: token.start, last: token.end, })
        break
      }
    }
    for range in analysis.blocks {
      if range.first <= offset && offset <= range.last {
        candidates.push(range)
      }
    }
    for range in analysis.pairs {
      if range.first <= offset && offset <= range.last {
        candidates.push(range)
      }
    }
    candidates.push({ first: 0, last: map.bytes.length(), })

    // Sort by span length. Well-formed matched ranges are nested or disjoint,
    // and the containment check below discards crossing/malformed candidates.
    for i in 1..<candidates.length() {
      let value = candidates[i]
      let mut j = i
      while j > 0 && range_length(candidates[j - 1]) > range_length(value) {
        candidates[j] = candidates[j - 1]
        j -= 1
      }
      candidates[j] = value
    }
    let chain : Array[StructureRange] = []
    for candidate in candidates {
      if candidate.first < 0 ||
        candidate.last > map.bytes.length() ||
        candidate.last < candidate.first {
        continue
      }
      match chain.last() {
        Some(inner) => {
          let contains = candidate.first <= inner.first &&
            candidate.last >= inner.last
          let grows = candidate.first < inner.first ||
            candidate.last > inner.last
          if contains && grows {
            chain.push(candidate)
          }
        }
        None => chain.push(candidate)
      }
    }
    let mut parent : @json.Json? = None
    let mut index = chain.length() - 1
    while index >= 0 {
      let range = chain[index]
      let fields : Array[(String, @json.Json)] = [
        ("range", structure_range_json(map, range)),
      ]
      match parent {
        Some(parent_json) => fields.push(("parent", parent_json))
        None => ()
      }
      let current = object(fields)
      parent = Some(current)
      index -= 1
    }
    match parent {
      Some(value) => output.push(value)
      None =>
        output.push(
          object([("range", range_json(map, { start: offset, end: offset, }))]),
        )
    }
  }
  @json.Json::array(output)
}

///|
pub fn semantic_token_legend() -> Array[String] {
  [
    "namespace", "type", "function", "variable", "keyword", "string", "number", "comment",
  ]
}

///|
fn semantic_token_type(tokens : Array[StructureToken], index : Int32) -> Int32 {
  let token = tokens[index]
  match token.kind {
    "keyword" => 4
    "string" => 5
    "number" => 6
    "comment" => 7
    "identifier" => {
      let previous = if index > 0 { Some(tokens[index - 1]) } else { None }
      let next = if index + 1 < tokens.length() {
        Some(tokens[index + 1])
      } else {
        None
      }
      match previous {
        Some(previous) if previous.text == "module" ||
          previous.text == "baremodule" => 0
        Some(previous) if previous.text == "struct" => 1
        Some(previous) if previous.text == "::" || previous.text == "<:" => 1
        Some(previous) if previous.text == "function" ||
          previous.text == "macro" => 2
        _ =>
          match next {
            Some(next) if next.text == "." => 0
            Some(next) if next.text == "(" => 2
            Some(next) if next.text == "{" => 1
            _ => {
              let first = token.text[0]
              if first.to_int() >= 65 && first.to_int() <= 90 {
                1
              } else {
                3
              }
            }
          }
      }
    }
    _ => -1
  }
}

///|
fn push_semantic_fragment(
  data : Array[Int32],
  map : SourceMap,
  start : Int32,
  end : Int32,
  token_type : Int32,
  previous_line : Int32,
  previous_character : Int32,
) -> (Int32, Int32) {
  let start_position = map.position(start)
  let end_position = map.position(end)
  let length = end_position.character - start_position.character
  if length <= 0 {
    return (previous_line, previous_character)
  }
  let delta_line = start_position.line - previous_line
  let delta_character = if delta_line == 0 {
    start_position.character - previous_character
  } else {
    start_position.character
  }
  data.push(delta_line)
  data.push(delta_character)
  data.push(length)
  data.push(token_type)
  data.push(0)
  (start_position.line, start_position.character)
}

///|
pub fn semantic_tokens_result(doc : Document) -> @json.Json {
  let analysis = analyze_structure(doc)
  let map = doc.map
  let data : Array[Int32] = []
  let mut previous_line : Int32 = 0
  let mut previous_character : Int32 = 0
  for index in 0..<analysis.tokens.length() {
    let token = analysis.tokens[index]
    let token_type = semantic_token_type(analysis.tokens, index)
    if token_type < 0 {
      continue
    }
    let mut fragment_start = token.start
    while fragment_start < token.end {
      let mut fragment_end = fragment_start
      let mut newline : Int32 = -1
      while fragment_end < token.end {
        if map.bytes[fragment_end] == 10 {
          newline = fragment_end
          break
        }
        fragment_end += 1
      }
      if newline >= 0 {
        fragment_end = newline
      } else {
        fragment_end = token.end
      }
      if fragment_end > fragment_start && map.bytes[fragment_end - 1] == 13 {
        fragment_end -= 1
      }
      if fragment_end > fragment_start {
        let (line, character) = push_semantic_fragment(
          data, map, fragment_start, fragment_end, token_type, previous_line, previous_character,
        )
        previous_line = line
        previous_character = character
      }
      if newline < 0 {
        break
      }
      fragment_start = newline + 1
    }
  }
  object([("data", @json.Json::array(data.map(json_number)))])
}

///|
fn builtin_signature(name : String) -> BuiltinSignature? {
  match name {
    "println" =>
      Some({
        label: "println([io], xs...)",
        parameters: ["[io]", "xs..."],
        documentation: "Print values followed by a newline.",
      })
    "print" =>
      Some({
        label: "print([io], xs...)",
        parameters: ["[io]", "xs..."],
        documentation: "Print values without adding a newline.",
      })
    "length" =>
      Some({
        label: "length(collection)",
        parameters: ["collection"],
        documentation: "Return the number of elements in a collection.",
      })
    "size" =>
      Some({
        label: "size(A[, dims...])",
        parameters: ["A", "dims..."],
        documentation: "Return the dimensions of an array.",
      })
    "first" =>
      Some({
        label: "first(collection[, n])",
        parameters: ["collection", "n"],
        documentation: "Return the first element or first n elements.",
      })
    "last" =>
      Some({
        label: "last(collection[, n])",
        parameters: ["collection", "n"],
        documentation: "Return the last element or last n elements.",
      })
    "push!" =>
      Some({
        label: "push!(collection, items...)",
        parameters: ["collection", "items..."],
        documentation: "Append items to a collection in place.",
      })
    "pop!" =>
      Some({
        label: "pop!(collection[, key[, default]])",
        parameters: ["collection", "key", "default"],
        documentation: "Remove and return an item.",
      })
    "map" =>
      Some({
        label: "map(f, iterables...)",
        parameters: ["f", "iterables..."],
        documentation: "Apply f to corresponding elements of the iterables.",
      })
    "filter" =>
      Some({
        label: "filter(f, collection)",
        parameters: ["f", "collection"],
        documentation: "Keep elements for which f returns true.",
      })
    "reduce" =>
      Some({
        label: "reduce(op, itr; init)",
        parameters: ["op", "itr", "init"],
        documentation: "Reduce a collection with a binary operator.",
      })
    "sum" =>
      Some({
        label: "sum(f, itr)",
        parameters: ["f", "itr"],
        documentation: "Sum the elements or mapped values.",
      })
    "any" =>
      Some({
        label: "any(p, itr)",
        parameters: ["p", "itr"],
        documentation: "Test whether any element satisfies p.",
      })
    "all" =>
      Some({
        label: "all(p, itr)",
        parameters: ["p", "itr"],
        documentation: "Test whether all elements satisfy p.",
      })
    "sort" =>
      Some({
        label: "sort(v; alg, lt, by, rev, order)",
        parameters: ["v", "alg", "lt", "by", "rev", "order"],
        documentation: "Return a sorted copy of v.",
      })
    "typeof" =>
      Some({
        label: "typeof(x)",
        parameters: ["x"],
        documentation: "Return the concrete type of x.",
      })
    "isdefined" =>
      Some({
        label: "isdefined(object, index)",
        parameters: ["object", "index"],
        documentation: "Test whether a binding or field is defined.",
      })
    "error" =>
      Some({
        label: "error(message...)",
        parameters: ["message..."],
        documentation: "Throw an ErrorException.",
      })
    "throw" =>
      Some({
        label: "throw(exception)",
        parameters: ["exception"],
        documentation: "Throw an exception object.",
      })
    _ => None
  }
}

///|
pub fn signature_help_result(doc : Document, offset : Int32) -> @json.Json? {
  let tokens = lex_structure(doc)
  let contexts : Array[CallContext] = []
  let mut paren_depth = 0
  let mut square_depth = 0
  let mut curly_depth = 0
  for index in 0..<tokens.length() {
    let token = tokens[index]
    if token.start >= offset {
      break
    }
    match token.text {
      "(" => {
        let mut name = ""
        if index > 0 && tokens[index - 1].kind == "identifier" {
          name = tokens[index - 1].text
          // Do not offer help for a function/macro definition's parameter list.
          if index >= 2 &&
            (
              tokens[index - 2].text == "function" ||
              tokens[index - 2].text == "macro"
            ) {
            name = ""
          }
        } else if index >= 2 &&
          tokens[index - 1].text == "." &&
          tokens[index - 2].kind == "identifier" {
          name = tokens[index - 2].text
        }
        contexts.push({
          name,
          commas: 0,
          paren_depth,
          square_depth,
          curly_depth,
        })
        paren_depth += 1
      }
      ")" => {
        if !contexts.is_empty() {
          ignore(contexts.pop())
        }
        if paren_depth > 0 {
          paren_depth -= 1
        }
      }
      "[" => square_depth += 1
      "]" => if square_depth > 0 { square_depth -= 1 }
      "{" => curly_depth += 1
      "}" => if curly_depth > 0 { curly_depth -= 1 }
      "," =>
        if !contexts.is_empty() {
          let context = contexts[contexts.length() - 1]
          if context.paren_depth == paren_depth - 1 &&
            context.square_depth == square_depth &&
            context.curly_depth == curly_depth {
            context.commas += 1
          }
        }
      _ => ()
    }
  }
  let mut active : CallContext? = None
  for context in contexts {
    if !context.name.is_empty() {
      active = Some(context)
    }
  }
  let context = match active {
    Some(context) => context
    None => return None
  }
  let signature = match builtin_signature(context.name) {
    Some(signature) => signature
    None => return None
  }
  let parameter_count = signature.parameters.length()
  if parameter_count == 0 {
    return None
  }
  let active_parameter = Int32::max(
    0,
    Int32::min(context.commas, parameter_count - 1),
  )
  let parameter_json : Array[@json.Json] = []
  for parameter in signature.parameters {
    parameter_json.push(object([("label", json_string(parameter))]))
  }
  let signature_json = object([
    ("label", json_string(signature.label)),
    (
      "documentation",
      object([
        ("kind", json_string("markdown")),
        ("value", json_string(signature.documentation)),
      ]),
    ),
    ("parameters", @json.Json::array(parameter_json)),
  ])
  Some(
    object([
      ("signatures", @json.Json::array([signature_json])),
      ("activeSignature", json_number(0)),
      ("activeParameter", json_number(active_parameter)),
    ]),
  )
}

///|
pub fn code_action_result(
  doc : Document,
  range : SourceRange,
  diagnostics : @json.Json?,
) -> @json.Json {
  ignore(diagnostics)
  let parsed = doc.parsed()
  let findings = match doc.cached_lint {
    Some(findings) => findings
    None =>
      match parsed.root {
        Some(root) => {
          let findings = @julia_lint.lint_tree(doc.text, root)
          doc.cached_lint = Some(findings)
          findings
        }
        None => []
      }
  }
  let actions : Array[@json.Json] = []
  for finding in findings {
    let overlaps = finding.start <= range.end && range.start <= finding.end
    if !overlaps {
      continue
    }
    match finding.fix {
      Some(edit) => {
        let safe = edit.applicability == @julia_lint.FixApplicability::Safe
        let title = if edit.description.is_empty() {
          "Apply fix for \{finding.rule}"
        } else {
          edit.description
        }
        let title = if safe { title } else { "(unsafe) " + title }
        let text_edit = object([
          ("range", range_json(doc.map, { start: edit.start, end: edit.end, })),
          ("newText", json_string(edit.replacement)),
        ])
        let changes : Map[String, @json.Json] = Map([])
        changes.set(doc.uri, @json.Json::array([text_edit]))
        actions.push(
          object([
            ("title", json_string(title)),
            ("kind", json_string("quickfix")),
            ("isPreferred", @json.Json::boolean(safe)),
            ("edit", object([("changes", @json.Json::object(changes))])),
          ]),
        )
      }
      None => ()
    }
  }
  @json.Json::array(actions)
}

///|
pub fn pull_diagnostics_result(
  doc : Document,
  lint_enabled~ : Bool = true,
) -> @json.Json {
  let published = publish_diagnostics(doc, lint_enabled~)
  let params = field(Some(published), "params")
  let diagnostics = field(params, "diagnostics").unwrap_or(
    @json.Json::array([]),
  )
  object([("kind", json_string("full")), ("items", diagnostics)])
}
