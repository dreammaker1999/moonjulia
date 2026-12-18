import { spawn } from 'child_process';
import * as fs from 'fs';
import * as path from 'path';
import * as vscode from 'vscode';
import {
  LanguageClient,
  LanguageClientOptions,
  ServerOptions,
  TransportKind,
} from 'vscode-languageclient/node';

const CONFIGURATION_SECTION = 'juliaToolchain';
const EXECUTABLE_SETTING = 'executablePath';
const DEFAULT_EXECUTABLE = 'julia_syntax';

let client: LanguageClient | undefined;
let clientStart: Promise<void> | undefined;
let diagnosticOutput: vscode.OutputChannel;
let cliOutput: vscode.OutputChannel;
let extensionRoot = '';

interface CliResult {
  code: number;
  stdout: string;
  stderr: string;
}

interface LspTextEdit {
  range: {
    start: { line: number; character: number };
    end: { line: number; character: number };
  };
  newText: string;
}

function executablePath(): string {
  const configured = vscode.workspace
    .getConfiguration(CONFIGURATION_SECTION)
    .get<string>(EXECUTABLE_SETTING)
    ?.trim();
  if (configured) {
    return configured;
  }
  const executableName = process.platform === 'win32' ? 'julia_syntax.exe' : 'julia_syntax';
  const candidates = [
    path.join(extensionRoot, 'bin', executableName),
    path.join(extensionRoot, '..', '..', '_build', 'native', 'debug', 'build', 'cmd', 'main', 'main.exe'),
    path.join(extensionRoot, '..', '..', '..', '_build', 'native', 'debug', 'build', 'cmd', 'main', 'main.exe'),
  ];
  for (const candidate of candidates) {
    if (fs.existsSync(candidate)) {
      return candidate;
    }
  }
  return DEFAULT_EXECUTABLE;
}

function startLanguageClient(): Promise<void> {
  if (clientStart) {
    return clientStart;
  }

  const serverOptions: ServerOptions = {
    command: executablePath(),
    args: ['lsp'],
    transport: TransportKind.stdio,
  };
  const clientOptions: LanguageClientOptions = {
    documentSelector: [
      { scheme: 'file', language: 'julia' },
      { scheme: 'untitled', language: 'julia' },
    ],
    synchronize: {
      fileEvents: vscode.workspace.createFileSystemWatcher('**/*.jl'),
    },
    outputChannel: diagnosticOutput,
  };

  const languageClient = new LanguageClient(
    'juliaSyntax',
    'Julia Syntax Language Server',
    serverOptions,
    clientOptions,
  );
  client = languageClient;

  clientStart = languageClient.start().then(
    () => undefined,
    (error: unknown) => {
      if (client === languageClient) {
        client = undefined;
      }
      throw error;
    },
  ).finally(() => {
    clientStart = undefined;
  });

  return clientStart;
}

async function restartLanguageServer(): Promise<void> {
  if (clientStart) {
    await clientStart.catch(() => undefined);
  }

  const previous = client;
  client = undefined;
  if (previous) {
    try {
      await previous.stop();
    } finally {
      previous.dispose();
    }
  }

  await startLanguageClient();
  vscode.window.showInformationMessage('Julia language server restarted.');
}

/// Ask the Julia language server directly for formatting edits. We deliberately
/// do NOT use `vscode.executeFormatDocumentProvider`: that command dispatches to
/// every registered formatter for the language, and the official Julia
/// extension also registers one, so the request can be swallowed or return an
/// empty result. Sending `textDocument/formatting` straight to our own LSP makes
/// this deterministic regardless of which other Julia extensions are installed.
async function formatViaLsp(
  document: vscode.TextDocument,
  tabSize: number,
  insertSpaces: boolean,
): Promise<vscode.TextEdit[]> {
  const trace = (m: string) => cliOutput.appendLine(`[format] ${m}`);
  trace(`start uri=${document.uri.toString()} lang=${document.languageId}`);
  if (!client) {
    trace('client missing, starting...');
    await startLanguageClient();
  }
  trace('awaiting clientStart');
  await clientStart;
  const active = client;
  if (!active) {
    trace('ERROR: client is not running');
    throw new Error('Julia language server is not running.');
  }
  trace(`client state=${active.state}, sending textDocument/formatting`);

  const lspEdits = await active.sendRequest<LspTextEdit[] | null>(
    'textDocument/formatting',
    {
      textDocument: { uri: document.uri.toString() },
      options: { tabSize, insertSpaces },
    },
  );
  trace(`got response: ${lspEdits ? lspEdits.length : 'null'} edits`);
  if (!lspEdits || lspEdits.length === 0) {
    return [];
  }
  return lspEdits.map((edit) => new vscode.TextEdit(
    new vscode.Range(
      edit.range.start.line,
      edit.range.start.character,
      edit.range.end.line,
      edit.range.end.character,
    ),
    edit.newText,
  ));
}

async function formatDocument(): Promise<void> {
  cliOutput.appendLine('[format] juliaToolchain.format command invoked');
  const editor = vscode.window.activeTextEditor;
  if (!editor || editor.document.languageId !== 'julia') {
    cliOutput.appendLine(`[format] no active julia editor (lang=${editor?.document.languageId})`);
    vscode.window.showWarningMessage('Open a Julia file to format it.');
    return;
  }

  const document = editor.document;
  const configuredTabSize = editor.options.tabSize;
  const configuredInsertSpaces = editor.options.insertSpaces;
  const tabSize = typeof configuredTabSize === 'number' ? configuredTabSize : 4;
  const insertSpaces = typeof configuredInsertSpaces === 'boolean'
    ? configuredInsertSpaces
    : true;

  const edits = await formatViaLsp(document, tabSize, insertSpaces);
  if (edits.length === 0) {
    vscode.window.showInformationMessage('Julia document is already formatted.');
    return;
  }

  const workspaceEdit = new vscode.WorkspaceEdit();
  workspaceEdit.set(document.uri, edits);
  await vscode.workspace.applyEdit(workspaceEdit);
}

async function savedJuliaFile(): Promise<vscode.TextDocument | undefined> {
  const editor = vscode.window.activeTextEditor;
  if (!editor || editor.document.languageId !== 'julia') {
    vscode.window.showWarningMessage('Open a Julia file first.');
    return undefined;
  }

  const document = editor.document;
  if (document.uri.scheme !== 'file') {
    vscode.window.showWarningMessage('Save the Julia file to disk before running this command.');
    return undefined;
  }
  if (document.isDirty && !(await document.save())) {
    return undefined;
  }
  return document;
}

function workingDirectory(document: vscode.TextDocument): string {
  return vscode.workspace.getWorkspaceFolder(document.uri)?.uri.fsPath
    ?? path.dirname(document.uri.fsPath);
}

function runCli(args: string[], cwd: string): Promise<CliResult> {
  const executable = executablePath();

  return new Promise<CliResult>((resolve, reject) => {
    const child = spawn(executable, args, {
      cwd,
      windowsHide: true,
    });
    let stdout = '';
    let stderr = '';

    child.stdout.setEncoding('utf8');
    child.stderr.setEncoding('utf8');
    child.stdout.on('data', (chunk: string) => {
      stdout += chunk;
    });
    child.stderr.on('data', (chunk: string) => {
      stderr += chunk;
    });
    child.once('error', (error: Error) => {
      reject(new Error(`Unable to start ${executable}: ${error.message}`));
    });
    child.once('close', (code: number | null) => {
      resolve({ code: code ?? 1, stdout, stderr });
    });
  });
}

function showCliOutput(args: string[], result: CliResult): void {
  cliOutput.clear();
  cliOutput.appendLine(`julia_syntax ${args.join(' ')}`);
  if (result.stdout) {
    cliOutput.append(result.stdout);
  }
  if (result.stderr) {
    if (result.stdout) {
      cliOutput.appendLine('');
    }
    cliOutput.append(result.stderr);
  }
  cliOutput.show(true);
}

async function lintFile(): Promise<void> {
  const document = await savedJuliaFile();
  if (!document) {
    return;
  }

  const result = await runCli(
    ['lint', document.uri.fsPath],
    workingDirectory(document),
  );
  showCliOutput(['lint', document.uri.fsPath], result);

  if (result.code === 0) {
    vscode.window.showInformationMessage('Julia lint passed.');
  } else {
    vscode.window.showWarningMessage('Julia lint reported findings; see the output panel.');
  }
}

async function compileLlvm(): Promise<void> {
  const document = await savedJuliaFile();
  if (!document) {
    return;
  }

  const result = await runCli(
    ['compile-file', '--emit=llvm', document.uri.fsPath],
    workingDirectory(document),
  );

  if (result.code !== 0) {
    showCliOutput(['compile-file', '--emit=llvm', document.uri.fsPath], result);
    vscode.window.showErrorMessage('LLVM compilation failed; see the output panel.');
    return;
  }
  if (!result.stdout.trim()) {
    vscode.window.showWarningMessage('The compiler returned no LLVM IR.');
    return;
  }

  const llvmDocument = await vscode.workspace.openTextDocument({
    language: 'llvm',
    content: result.stdout,
  });
  await vscode.window.showTextDocument(llvmDocument, { preview: false });
}

function reportError(action: string, error: unknown): void {
  const message = error instanceof Error ? error.message : String(error);
  cliOutput.appendLine(`${action}: ${message}`);
  cliOutput.show(true);
  void vscode.window.showErrorMessage(`${action}: ${message}`);
}

export function activate(context: vscode.ExtensionContext): void {
  extensionRoot = context.extensionPath;
  diagnosticOutput = vscode.window.createOutputChannel('Julia Language Server');
  cliOutput = vscode.window.createOutputChannel('Julia Toolchain');
  context.subscriptions.push(diagnosticOutput, cliOutput);

  context.subscriptions.push(
    vscode.workspace.onWillSaveTextDocument((event) => {
      const configuration = vscode.workspace.getConfiguration(
        CONFIGURATION_SECTION,
        event.document.uri,
      );
      if (event.document.languageId !== 'julia' ||
          !configuration.get<boolean>('format.formatOnSave', false)) {
        return;
      }
      event.waitUntil(formatViaLsp(event.document, 4, true));
    }),
  );

  context.subscriptions.push(
    vscode.commands.registerCommand('juliaToolchain.restartServer', async () => {
      try {
        await restartLanguageServer();
      } catch (error) {
        reportError('Failed to restart Julia language server', error);
      }
    }),
    vscode.commands.registerCommand('juliaToolchain.format', async () => {
      try {
        await formatDocument();
      } catch (error) {
        reportError('Failed to format Julia document', error);
      }
    }),
    vscode.commands.registerCommand('juliaToolchain.lint', async () => {
      try {
        await lintFile();
      } catch (error) {
        reportError('Failed to lint Julia file', error);
      }
    }),
    vscode.commands.registerCommand('juliaToolchain.compileLLVM', async () => {
      try {
        await compileLlvm();
      } catch (error) {
        reportError('Failed to compile Julia file to LLVM', error);
      }
    }),
  );

  void startLanguageClient().catch((error: unknown) => {
    reportError('Failed to start Julia language server', error);
  });
}

export async function deactivate(): Promise<void> {
  await clientStart?.catch(() => undefined);
  if (client) {
    await client.stop();
    client = undefined;
  }
}
