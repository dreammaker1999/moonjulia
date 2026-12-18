///|
/// Syntax-derived document facts used by outline, navigation, completion and
/// rename. Names are indexed as CST identifier leaves; strings and comments
/// are deliberately absent so a rename cannot rewrite prose or docstrings.
#warnings("-unused_value")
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

///|
/// Recognize `@enum Name ... end` macrocalls and index the enum type name as a
/// Struct-like definition. Julia's `@enum` is a macrocall in the CST, so without
/// this the enum type name stays invisible to outline / hover / definition /
/// references even though it is a first-class type declaration.
fn enum_definition_from_macrocall(
  text : String,
  node : @julia_syntax.SyntaxNode,
  parent : @julia_syntax.SyntaxNode?,
) -> DocDefinition? {
  let kids = children_node(node)
  if kids.length() < 2 {
    return None
  }
  // `(macrocall (macro_name enum) ErrorKind (block ...))`
  let macro_name_node = kids[0]
  if macro_name_node.kind() != @julia_syntax.k_macro_name {
    return None
  }
  let macro_kids = children_node(macro_name_node)
  let macro_leaf = if macro_kids.is_empty() {
    macro_name_node
  } else {
    macro_kids[0]
  }
  if source_slice(text, macro_leaf) != "enum" {
    return None
  }
  // The enum type name is the second child of the macrocall and is an
  // identifier leaf in both `@enum Name begin ... end` and `@enum Name a b`.
  let name_node = kids[1]
  if !name_node.is_leaf() || !@julia_syntax.is_identifier_kind(name_node.kind()) {
    return None
  }
  let name = source_slice(text, name_node)
  if name.is_empty() {
    return None
  }
  let selection = {
    start: name_node.start(),
    end: name_node.start() + name_node.span(),
  }
  Some({
    name,
    kind: Struct,
    signature: "@enum " + name,
    documentation: attached_docstring(text, parent),
    start: node_start(node),
    end: node_end(node),
    selection_start: selection.start,
    selection_end: selection.end,
  })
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
            signature: source_slice_own_span(text, signature),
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
        // Show only the declaration header (`struct Foo <: Bar`) instead of
        // the whole body, so hover/signatureHelp stay concise. The body is
        // still navigable via the full node range below.
        let header_kind = if kind == @julia_syntax.k_struct {
          "struct "
        } else if kind == @julia_syntax.k_module {
          "module "
        } else {
          "baremodule "
        }
        let header_kids = children_node(node)
        let signature = if header_kids.is_empty() {
          header_kind + name
        } else {
          header_kind + source_slice(text, header_kids[0])
        }
        result.definitions.push({
          name,
          kind: if kind == @julia_syntax.k_struct {
            Struct
          } else {
            Module
          },
          signature,
          documentation: attached_docstring(text, parent),
          start: node_start(node),
          end: node_end(node),
          selection_start: selection.start,
          selection_end: selection.end,
        })
        ignore(selection)
      }
    } else if kind == @julia_syntax.k_macrocall {
      match enum_definition_from_macrocall(text, node, parent) {
        Some(definition) => result.definitions.push(definition)
        None => ()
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
  match callee_name_node(node) {
    Some(leaf) => {
      let start = leaf.start()
      { start, end: start + leaf.span(), }
    }
    None => {
      let start = node_start(node)
      { start, end: start + source_slice(text, node).length(), }
    }
  }
}

///|
fn simple_declaration_selection(
  text : String,
  node : @julia_syntax.SyntaxNode,
) -> SourceRange {
  match first_identifier_leaf(node) {
    Some(leaf) => {
      let start = leaf.start()
      { start, end: start + leaf.span(), }
    }
    None => {
      let start = node_start(node)
      { start, end: start + source_slice(text, node).length(), }
    }
  }
}
