"""Differential parser tests against JuliaSyntax SyntaxNode S-expressions."""
from __future__ import annotations

import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
MOON_ROOT = ROOT / "moonbit"


def run_julia(rule: str, path: Path) -> str:
    p = subprocess.run(
        ["julia", "--project=.", "moonbit/tools/oracle_parse.jl", rule, str(path)],
        cwd=ROOT, text=True, encoding="utf-8", errors="replace", capture_output=True,
    )
    if p.returncode:
        raise RuntimeError(p.stdout[-2000:] + p.stderr[-3000:])
    return p.stdout.strip()


def run_moon(rule: str, path: Path) -> str:
    exe = os.environ.get("MOON_CLI")
    if exe:
        cmd = [exe, rule, str(path)]
        cwd = None
    else:
        cmd = ["moon", "run", "--target", "native", "-q", "src/cmd/main", "--", rule, str(path)]
        cwd = MOON_ROOT
    p = subprocess.run(cmd, cwd=cwd, text=True, encoding="utf-8", errors="replace",
                       capture_output=True, timeout=20)
    if p.returncode:
        raise RuntimeError(f"exit={p.returncode}\n{p.stderr[-2000:]}")
    return p.stdout.strip().splitlines()[0] if p.stdout.strip() else ""


def compare_text(rule: str, text: str, keep: bool = False) -> tuple[bool, str]:
    with tempfile.NamedTemporaryFile("w", suffix=".jl", encoding="utf-8", delete=False) as f:
        f.write(text)
        path = Path(f.name)
    try:
        expected = run_julia(rule, path)
        actual = run_moon("parse" if rule == "all" else rule, path)
        return expected == actual, f"EXPECTED {expected}\nACTUAL   {actual}"
    finally:
        path.unlink(missing_ok=True)


CASES = [
    "", " ", "\n", "x", "1", "1.0", '"abc"', "'c'", "`cmd`",
    "x + y", "x + y + z", "x * y + z ^ 2", "x - y - z", "x // y // z",
    "x == y < z", "x && y || z", "x ? y : z", "x => y", "x -> x + 1",
    "x:y", "1:2:3", "x...", "2x", "x' ", "f(x)", "f(x, y)", "f(x; y=1)",
    "x[1, 2]", "x.a", "x.:+", "x.(y)", "x{a, b}", "(x)", "(x,)", "(x, y)",
    "(; a=1)", "[x]", "[x, y]", "[x y]", "[x; y]", "{x, y}",
    "@m x y", "@m(x, y)", 'r"x"', '"a $x b"', '"a $(x + 1) b"',
    "begin x; y end", "if x y else z end", "if x y elseif z w end",
    "while x y end", "for x in xs y end", "function f(x) y end",
    "f(x) = y", "struct A x::Int end", "mutable struct A x end",
    "module M x end", "try x catch e y finally z end", "let x=1; y end",
    "return x", "local x", "global x", "const x = 1", "import A: x, y",
    "using A, B", "export x, y", "abstract type A <: B end",
    "primitive type A 64 end", "f(x) do y; x + y end",
]


def main() -> int:
    failures = []
    for text in CASES:
        try:
            ok, detail = compare_text("all", text)
        except Exception as e:
            ok, detail = False, str(e)
        if not ok:
            failures.append((text, detail))
            print(f"FAIL {text!r}\n{detail}")
    print(f"cases={len(CASES)} passed={len(CASES)-len(failures)} failed={len(failures)}")
    return 1 if failures else 0


if __name__ == "__main__":
    raise SystemExit(main())
