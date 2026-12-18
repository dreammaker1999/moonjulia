///|
/// Syntax-derived document facts used by outline, navigation, completion and
/// rename. Names are indexed as CST identifier leaves; strings and comments
/// are deliberately absent so a rename cannot rewrite prose or docstrings.
#derive(Eq, Debug)
priv struct DocumentSymbols {
  definitions : Array[DocDefinition]
  references : Array[SymbolReference]
}

///|
#derive(Eq, Debug)
priv struct SymbolReference {
  name : String
  start : Int32
  end : Int32
  is_definition : Bool
}

///|
#derive(Eq, Debug)
priv enum SymbolKind {
  Function
  Macro
  Struct
  Module
  Variable
}

///|
fn SymbolKind::to_int(self : SymbolKind) -> Int32 {
  symbol_kind_to_int(self)
}

///|
fn symbol_kind_lsp(kind : SymbolKind) -> Int32 {
  match kind {
    Function => 12
    Macro => 12
    Struct => 23
    Module => 2
    Variable => 13
  }
}

///|
fn index_syntax_symbols(
  text : String,
  root : @julia_syntax.SyntaxNode,
) -> DocumentSymbols {
  let result : DocumentSymbols = { definitions: [], references: [], }
  walk_docs(root, None, fn(node, parent) {
    let kind = node.kind()
    if kind == @julia_syntax.k_function || kind == @julia_syntax.k_macro {
      let kids = children_node(node)
      if !kids.is_empty() {
        let signature = kids[0]
        let name = definition_name(text, signature)
        let selection = declaration_selection(text, signature)
        if !name.is_empty() {
          let start = node_start(signature)
          let end = node_end(signature)
          result.definitions.push({
            name,
            kind: if kind == @julia_syntax.k_macro {
              Macro
            } else {
              Function
            },
            signature: source_slice(text, signature),
            documentation: attached_docstring(text, parent),
            start,
            end,
            selection_start: selection.start,
            selection_end: selection.end,
          })
          ignore(selection)
        }
      }
    } else if kind == @julia_syntax.k_struct ||
      kind == @julia_syntax.k_module ||
      kind == @julia_syntax.k_baremodule {
      let name = simple_declaration_name(text, node)
      let selection = simple_declaration_selection(text, node)
      if !name.is_empty() {
        result.definitions.push({
          name,
          kind: if kind == @julia_syntax.k_struct {
            Struct
          } else {
            Module
          },
          signature: source_slice(text, node),
          documentation: attached_docstring(text, parent),
          start: node_start(node),
          end: node_end(node),
          selection_start: selection.start,
          selection_end: selection.end,
        })
        ignore(selection)
      }
    }
  })
  collect_identifier_references(text, root, result)
  result
}

///|
/// Resolve only CST identifier leaves. Textual occurrences in comments and
/// strings must not become rename/navigation targets even when identifier_at
/// can find the same bytes without parser context.
fn identifier_reference_at(doc : Document, offset : Int32) -> SourceRange? {
  let target = match identifier_at(doc.text, offset) {
    Some(range) => range
    None => return None
  }
  for reference in doc.analysis.symbols(doc).references {
    if reference.start == target.start && reference.end == target.end {
      return Some(target)
    }
  }
  None
}

///|
fn collect_identifier_references(
  text : String,
  node : @julia_syntax.SyntaxNode,
  result : DocumentSymbols,
) -> Unit {
  if node.is_leaf() && @julia_syntax.is_identifier_kind(node.kind()) {
    let start = node.start()
    let end = start + node.span()
    if start >= 0 && end <= @utf8.encode(text).length() && end > start {
      let name = source_slice(text, node)
      if !name.is_empty() {
        let mut is_definition = false
        for definition in result.definitions {
          if definition.selection_start == start &&
            definition.selection_end == end {
            is_definition = true
            break
          }
        }
        result.references.push({ name, start, end, is_definition, })
      }
    }
    return
  }
  for child in children_node(node) {
    collect_identifier_references(text, child, result)
  }
}

///|
fn declaration_selection(
  text : String,
  node : @julia_syntax.SyntaxNode,
) -> SourceRange {
  let mut current = node
  let mut depth = 0
  while depth < 12 {
    if current.is_leaf() && @julia_syntax.is_identifier_kind(current.kind()) {
      let start = current.start()
      return { start, end: start + current.span(), }
    }
    let kids = children_node(current)
    if kids.is_empty() {
      break
    }
    current = kids[0]
    depth += 1
  }
  let start = node_start(node)
  { start, end: start + source_slice(text, node).length(), }
}

///|
fn simple_declaration_selection(
  text : String,
  node : @julia_syntax.SyntaxNode,
) -> SourceRange {
  for child in children_node(node) {
    if child.is_leaf() && @julia_syntax.is_identifier_kind(child.kind()) {
      let start = child.start()
      return { start, end: start + child.span(), }
    }
    if child.kind() == @julia_syntax.k_curly {
      for nested in children_node(child) {
        if nested.is_leaf() && @julia_syntax.is_identifier_kind(nested.kind()) {
          let start = nested.start()
          return { start, end: start + nested.span(), }
        }
      }
    }
  }
  let start = node_start(node)
  { start, end: start + source_slice(text, node).length(), }
}
