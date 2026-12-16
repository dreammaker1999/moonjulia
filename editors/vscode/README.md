# JuliaSyntax for VS Code

Julia language support backed by the JuliaSyntax MoonBit parser, linter and
language server. It does not require a running Julia process for parsing,
linting or language-server features.

## Features

- Julia `.jl` language association and TextMate syntax highlighting.
- Diagnostics from the lossless parser and the Julia lint rules implemented in
  this repository.
- Document formatting (currently trailing-whitespace and final-newline
  normalization), range formatting and format-on-save.
- Completion, hover, current-document definitions/references/rename,
  document and workspace symbols.
- Commands to restart the language server, lint a file and emit LLVM IR for the
  currently supported scalar subset.

## Configuration

- `juliaToolchain.executablePath`: path to `julia_syntax`. Leave empty to use a
  bundled binary, a development build, or `julia_syntax` on `PATH`.
- `juliaToolchain.lint.enabled`: enable lint diagnostics.
- `juliaToolchain.format.formatOnSave`: format before saving.
- `juliaToolchain.trace.server`: language-server tracing level.

## Development

```powershell
npm install
npm run compile
```

Build the native CLI from the repository's `moonbit` directory:

```powershell
moon -C moonbit build --target native src/cmd/main
```

Press F5 in VS Code to launch an Extension Development Host. For a standalone
VSIX, place the native executable in `bin/julia_syntax.exe` (Windows) or
`bin/julia_syntax` (other platforms), then run `npx vsce package`.

The LLVM command is deliberately limited to the compiler's verified scalar
integer/CFG subset. Dynamic Julia calls, objects, exceptions and Phi nodes are
reported as unsupported rather than emitted as incomplete LLVM IR.
