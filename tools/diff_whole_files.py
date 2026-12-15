"""Differential check: parse whole Julia files with parseall and compare
JuliaSyntax's SyntaxNode sexpr against the MoonBit `parse` command.

Usage: python tools/diff_whole_files.py file1.jl [file2.jl ...]
Set MOON_CLI to the MoonBit executable.
"""
from __future__ import annotations

import os
from pathlib import Path
import subprocess
import sys
import tempfile

import json


def julia_oracle(files: list[str], out_path: Path) -> None:
    program = r"""
using JuliaSyntax
for path in ARGS
    code = read(path, String)
    try
        stream = JuliaSyntax.ParseStream(code; version=v"1.6")
        JuliaSyntax.parse!(stream; rule=:all)
        JuliaSyntax.validate_tokens(stream)
        tree = JuliaSyntax.build_tree(SyntaxNode, stream; keep_parens=true)
        println(stdout, JSON_JSON_MARKER)
        println(stdout, sprint(io -> show(io, MIME("text/x.sexpression"), tree)))
    catch exc
        println(stdout, "ERROR ", typeof(exc))
    end
end
"""
    # Avoid a JSON dependency: delimit records with a unique marker and encode
    # the sexpr as base64 to survive arbitrary newlines.
    program = program.replace("JSON_JSON_MARKER", '"__JL_SEXPR__"')
    program = program.replace(
        'println(stdout, sprint(io -> show(io, MIME("text/x.sexpression"), tree)))',
        'println(stdout, base64encode(sprint(io -> show(io, MIME("text/x.sexpression"), tree))))',
    )
    full = "using Base64\n" + program
    proc = subprocess.run(["julia", "--project=.", "-e", full, *files],
                          capture_output=True, text=True, encoding="utf-8",
                          errors="replace")
    if proc.returncode:
        print(proc.stdout[-2000:], proc.stderr[-3000:])
        raise RuntimeError("Julia oracle failed")
    out_path.write_text(proc.stdout, encoding="utf-8")


def main() -> int:
    files = sys.argv[1:]
    exe = os.environ["MOON_CLI"]
    with tempfile.TemporaryDirectory() as td:
        oracle = Path(td) / "oracle.txt"
        julia_oracle(files, oracle)
        lines = oracle.read_text(encoding="utf-8").splitlines()
    failed = 0
    for i, path in enumerate(files):
        marker = f"__JL_SEXPR__"
        if i * 2 + 1 >= len(lines):
            print("oracle output truncated")
            return 2
        status = lines[i * 2]
        payload = lines[i * 2 + 1]
        if status.startswith("ERROR"):
            print(f"SKIP {path}: {status}")
            continue
        import base64
        expected = base64.b64decode(payload).decode("utf-8").replace("\r\n", "\n").strip()
        tmp = Path(os.environ.get("TEMP", ".")) / "moon_whole_input.jl"
        tmp.write_bytes(Path(path).read_bytes())
        proc = subprocess.run([exe, "parse", "--keep-parens", "--version", "1-6", str(tmp)], capture_output=True,
                              text=True, encoding="utf-8", errors="replace")
        actual = proc.stdout.replace("\r\n", "\n").strip()
        if actual == expected:
            print(f"PASS {path} ({len(expected)} chars)")
        else:
            failed += 1
            print(f"FAIL {path}: expected {len(expected)} actual {len(actual)}")
            # first divergence
            n = min(len(expected), len(actual))
            j = next((k for k in range(n) if expected[k] != actual[k]), n)
            print("  ...E:", expected[max(0, j-120):j+200])
            print("  ...A:", actual[max(0, j-120):j+200])
    print(f"whole-file failures={failed}/{len(files)}")
    return 1 if failed else 0


if __name__ == "__main__":
    raise SystemExit(main())
