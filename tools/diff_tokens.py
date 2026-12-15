"""Compare MoonBit token output with JuliaSyntax's raw tokenizer.

Run from any directory: python moonbit/tools/diff_tokens.py file.jl [...]
Set MOON_CLI to a prebuilt executable to avoid repeated `moon run` startup.
"""
from __future__ import annotations

import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
MOON_ROOT = ROOT / "moonbit"


def run_julia(path: Path) -> list[str]:
    p = subprocess.run(
        ["julia", "--project=.", "moonbit/tools/oracle_tokens.jl", str(path)],
        cwd=ROOT, text=True, encoding="utf-8", errors="surrogateescape",
        capture_output=True,
    )
    if p.returncode:
        print(p.stdout, p.stderr)
        raise RuntimeError(f"Julia oracle failed for {path}")
    return p.stdout.splitlines()


def run_moon(path: Path) -> list[str]:
    exe = os.environ.get("MOON_CLI")
    if exe:
        cmd = [exe, "tokens", str(path)]
        cwd = None
    else:
        cmd = ["moon", "run", "-q", "src/cmd/main", "--", "tokens", str(path)]
        cwd = MOON_ROOT
    p = subprocess.run(cmd, cwd=cwd, text=True, encoding="utf-8",
                       errors="surrogateescape", capture_output=True)
    if p.returncode:
        print(p.stdout[-4000:], p.stderr[-4000:])
        raise RuntimeError(f"MoonBit tokenizer failed for {path}")
    return p.stdout.splitlines()


def compare(path: Path) -> tuple[int, str | None]:
    expected = run_julia(path)
    actual = run_moon(path)
    for i, (a, b) in enumerate(zip(expected, actual)):
        # Kind/precedence/span are authoritative; display text is only a help.
        af = a.split("\t")
        bf = b.split("\t")
        if af[:4] != bf[:4]:
            lo = max(0, i - 3)
            hi = min(len(expected), i + 4)
            details = [f"token #{i}: EXPECTED {a!r} ACTUAL {b!r}"]
            for j in range(lo, hi):
                details.append(f"  {j:5} E {expected[j] if j < len(expected) else '<missing>'}")
                details.append(f"       A {actual[j] if j < len(actual) else '<missing>'}")
            return 1, "\n".join(details)
    if len(expected) != len(actual):
        i = min(len(expected), len(actual))
        return 1, (f"token count expected={len(expected)} actual={len(actual)} at #{i}\n"
                   f"E {expected[i] if i < len(expected) else '<missing>'}\n"
                   f"A {actual[i] if i < len(actual) else '<missing>'}")
    return 0, None


def main() -> int:
    paths = [Path(p).resolve() for p in sys.argv[1:]]
    if not paths:
        paths = [ROOT / "test" / "tokenize.jl"]
    failed = 0
    for path in paths:
        try:
            rc, detail = compare(path)
        except Exception as e:
            rc, detail = 1, str(e)
        if rc:
            failed += 1
            print(f"FAIL {path}\n{detail}")
        else:
            print(f"PASS {path}")
    print(f"files={len(paths)} failed={failed}")
    return 1 if failed else 0


if __name__ == "__main__":
    raise SystemExit(main())
