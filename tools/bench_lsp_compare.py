#!/usr/bin/env python3
"""Compare JuliaSyntax MoonBit and fatou on identical lint/LSP workloads.

This is a local measurement harness, not a correctness oracle. Lint findings
are counted separately because the implementations do not yet share every
semantic rule.
"""

import argparse
import json
import os
import statistics
import subprocess
import sys
import tempfile
import threading
import time
from pathlib import Path


def bench_lint(moonbit, fatou, source, runs, warmups):
    results = {}
    for name, command in (
        ("moonbit", [str(moonbit), "lint-json", str(source)]),
        (
            "fatou",
            [
                str(fatou),
                "--no-config",
                "lint",
                "--output",
                "json",
                str(source),
            ],
        ),
    ):
        samples = []
        counts = []
        for i in range(warmups + runs):
            started = time.perf_counter_ns()
            proc = subprocess.run(
                command,
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                check=False,
            )
            elapsed = (time.perf_counter_ns() - started) / 1e6
            if i >= warmups:
                if proc.returncode not in (0, 1):
                    raise RuntimeError(
                        f"{name} failed ({proc.returncode}): "
                        f"{proc.stderr.decode('utf-8', 'replace')[:1000]}"
                    )
                samples.append(elapsed)
                if name == "moonbit":
                    payload = json.loads(proc.stdout.decode("utf-8"))
                    counts.append(len(payload["findings"]))
                else:
                    try:
                        payload = json.loads(proc.stdout.decode("utf-8"))
                        counts.append(len(payload))
                    except json.JSONDecodeError:
                        counts.append(-1)
        results[name] = {
            "median_ms": statistics.median(samples),
            "p95_ms": sorted(samples)[max(0, int(len(samples) * 0.95) - 1)],
            "min_ms": min(samples),
            "findings": sorted(set(counts)),
            "runs": len(samples),
        }
    return results


class LspClient:
    def __init__(self, executable, cwd):
        self.proc = subprocess.Popen(
            [str(executable), "lsp"],
            cwd=cwd,
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
        )
        self.messages = []
        self.raw_stdout = b""
        self.condition = threading.Condition()
        self.next_id = 1
        self.reader = threading.Thread(target=self._read_loop, daemon=True)
        self.reader.start()
        self.stderr_tail = b""
        self.stderr_reader = threading.Thread(target=self._read_stderr, daemon=True)
        self.stderr_reader.start()

    def _read_stderr(self):
        while True:
            chunk = self.proc.stderr.read(4096)
            if not chunk:
                break
            self.stderr_tail = (self.stderr_tail + chunk)[-8192:]

    def _read_loop(self):
        stream = self.proc.stdout
        while True:
            headers = {}
            line = stream.readline()
            if not line:
                break
            while line not in (b"\r\n", b"\n", b""):
                key, _, value = line.decode("ascii", "replace").partition(":")
                headers[key.lower()] = value.strip()
                line = stream.readline()
            length = int(headers.get("content-length", "0"))
            if length == 0:
                continue
            body = stream.read(length)
            with self.condition:
                self.raw_stdout += body
            try:
                message = json.loads(body)
            except json.JSONDecodeError:
                continue
            with self.condition:
                self.messages.append(message)
                self.condition.notify_all()

    def send(self, message):
        body = json.dumps(message, separators=(",", ":")).encode("utf-8")
        header = f"Content-Length: {len(body)}\r\n\r\n".encode("ascii")
        self.proc.stdin.write(header + body)
        self.proc.stdin.flush()

    def request(self, method, params, timeout=60):
        request_id = self.next_id
        self.next_id += 1
        self.send(
            {"jsonrpc": "2.0", "id": request_id, "method": method, "params": params}
        )
        deadline = time.monotonic() + timeout
        with self.condition:
            while time.monotonic() < deadline:
                for message in self.messages:
                    if message.get("id") == request_id:
                        return message
                self.condition.wait(min(0.05, deadline - time.monotonic()))
        raise TimeoutError(
            f"{method}; alive={self.proc.poll()}; "
            f"stderr={self.stderr_tail.decode('utf-8', 'replace')[-2000:]}; "
            f"messages={len(self.messages)}; "
            f"stdout={self.raw_stdout[:500]!r}"
        )

    def notify(self, method, params):
        self.send({"jsonrpc": "2.0", "method": method, "params": params})

    def wait_for_id(self, request_id, timeout=60, after_index=0):
        deadline = time.monotonic() + timeout
        with self.condition:
            while time.monotonic() < deadline:
                for index in range(after_index, len(self.messages)):
                    if self.messages[index].get("id") == request_id:
                        return self.messages[index], len(self.messages)
                self.condition.wait(min(0.05, deadline - time.monotonic()))
        raise TimeoutError(f"response {request_id}")

    def wait_diagnostics(self, uri, version, timeout=60, after_index=0):
        deadline = time.monotonic() + timeout
        with self.condition:
            while time.monotonic() < deadline:
                for message in self.messages[after_index:]:
                    params = message.get("params") or {}
                    if (
                        message.get("method") == "textDocument/publishDiagnostics"
                        and params.get("uri") == uri
                        and params.get("version") == version
                    ):
                        return params.get("diagnostics", []), len(self.messages)
                self.condition.wait(min(0.05, deadline - time.monotonic()))
        raise TimeoutError(f"diagnostics v{version}")

    def close(self):
        try:
            self.request("shutdown", {}, timeout=5)
            self.notify("exit", {})
            self.proc.wait(timeout=5)
        except Exception:
            self.proc.kill()
            self.proc.wait(timeout=5)


def position_at(text, offset):
    prefix = text[:offset]
    line = prefix.count("\n")
    line_start = prefix.rfind("\n") + 1
    character = len(prefix[line_start:].encode("utf-16-le")) // 2
    return {"line": line, "character": character}


def bench_lsp(moonbit, fatou, source, runs, warmups, timeout):
    results = {}
    for name, executable in (("moonbit", moonbit), ("fatou", fatou)):
        with tempfile.TemporaryDirectory(prefix=f"lsp-bench-{name}-") as directory:
            root = Path(directory)
            uri = (root / "workload.jl").as_uri()
            client = LspClient(executable, root)
            try:
                reply = client.request(
                    "initialize",
                    {
                        "processId": os.getpid(),
                        "rootUri": root.as_uri(),
                        "capabilities": {},
                        "workspaceFolders": [
                            {"uri": root.as_uri(), "name": "bench"}
                        ],
                    },
                    timeout,
                )
                if "error" in reply:
                    raise RuntimeError(f"{name} initialize: {reply['error']}")
                client.notify("initialized", {})
                client.notify(
                    "textDocument/didOpen",
                    {
                        "textDocument": {
                            "uri": uri,
                            "languageId": "julia",
                            "version": 1,
                            "text": source,
                        }
                    },
                )
                _, message_cursor = client.wait_diagnostics(uri, 1, timeout)
                needle = "total += value"
                anchor = source.index(needle) + len(needle)
                position = position_at(source, anchor)
                samples = []
                document_version = 1
                for iteration in range(warmups + runs):
                    document_version += 1
                    version = document_version
                    replacement = " " if iteration % 2 == 0 else ""
                    started = time.perf_counter_ns()
                    client.notify(
                        "textDocument/didChange",
                        {
                            "textDocument": {"uri": uri, "version": version},
                            "contentChanges": [
                                {
                                    "range": {
                                        "start": position,
                                        "end": position,
                                    },
                                    "text": replacement,
                                }
                            ],
                        },
                    )
                    diagnostics, message_cursor = client.wait_diagnostics(
                        uri, version, timeout, message_cursor
                    )
                    # Measure the actual edit request, not notification
                    # scheduling. Completion is a request round trip on the
                    # edited document and forces synchronous feature work.
                    request_id = client.next_id
                    client.next_id += 1
                    client.send({
                        "jsonrpc": "2.0",
                        "id": request_id,
                        "method": "textDocument/completion",
                        "params": {
                            "textDocument": {"uri": uri},
                            "position": position,
                            "context": {"triggerKind": 1},
                        },
                    })
                    _, message_cursor = client.wait_for_id(
                        request_id, timeout, message_cursor
                    )
                    elapsed = (time.perf_counter_ns() - started) / 1e6
                    if iteration >= warmups:
                        samples.append(elapsed)
                    # Remove the inserted space at the same logical position.
                    document_version += 1
                    version = document_version
                    client.notify(
                        "textDocument/didChange",
                        {
                            "textDocument": {"uri": uri, "version": version},
                            "contentChanges": [
                                {
                                    "range": {
                                        "start": position,
                                        "end": {
                                            "line": position["line"],
                                            "character": position["character"]
                                            + len(replacement),
                                        },
                                    },
                                    "text": "",
                                }
                            ],
                        },
                    )
                    _, message_cursor = client.wait_diagnostics(
                        uri, version, timeout, message_cursor
                    )
                results[name] = {
                    "median_ms": statistics.median(samples),
                    "p95_ms": sorted(samples)[
                        max(0, int(len(samples) * 0.95) - 1)
                    ],
                    "min_ms": min(samples),
                    "last_diagnostic_count": len(diagnostics),
                    "runs": len(samples),
                }
            finally:
                client.close()
    return results


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--moonbit", type=Path, required=True)
    parser.add_argument("--fatou", type=Path, required=True)
    parser.add_argument("--source", type=Path, required=True)
    parser.add_argument("--runs", type=int, default=10)
    parser.add_argument("--warmups", type=int, default=2)
    parser.add_argument("--timeout", type=float, default=120)
    parser.add_argument("--mode", choices=("all", "lint", "lsp"), default="all")
    args = parser.parse_args()
    source = args.source.read_text(encoding="utf-8")
    output = {"source": str(args.source), "bytes": len(source.encode("utf-8"))}
    if args.mode in ("all", "lint"):
        output["lint_cli"] = bench_lint(
            args.moonbit, args.fatou, args.source, args.runs, args.warmups
        )
    if args.mode in ("all", "lsp"):
        output["lsp_edit_diagnostics"] = bench_lsp(
            args.moonbit,
            args.fatou,
            source,
            args.runs,
            args.warmups,
            args.timeout,
        )
    json.dump(output, sys.stdout, indent=2)
    print()


if __name__ == "__main__":
    main()
