"""Run recorded JuliaSyntax parser cases against the MoonBit CLI.

The JSONL file is produced by record_parser_tests.jl. Each process handles one
case because malformed inputs must never terminate a batch.
"""
from __future__ import annotations

from collections import Counter
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
MOON = ROOT / "moonbit"
EXE = os.environ.get("MOON_CLI")
if not EXE:
    EXE = str(MOON / "_build/native/debug/build/cmd/main/main.exe")


def run(case: dict, tmp: Path) -> tuple[bool, str]:
    text = case["input"]
    # Write bytes directly: Path.write_text with newline=None would translate
    # every LF to CRLF on Windows, corrupting string-literal test inputs.
    tmp.write_bytes(text.encode("utf-8"))
    production = case["production"]
    cmd = [EXE, "production", production]
    v = case.get("version") or [1, 6]
    cmd += ["--version", f"{v[0]}-{v[1]}"]
    cmd += [str(tmp)]
    p = subprocess.run(cmd, text=True, encoding="utf-8", errors="replace",
                       capture_output=True, timeout=2)
    if p.returncode != 0:
        return False, f"exit={p.returncode} stderr={p.stderr[-600:]}"
    actual = p.stdout.strip().splitlines()[0] if p.stdout.strip() else ""
    # Normalize the CRLF that Windows text-mode capture can introduce.
    actual = actual.replace("\r", "")
    expected = case["expected"]
    if expected is None:
        # Version-gated cases with no expected string were recorded from
        # non-matching methods; treat a successful parse as incomparable.
        return True, "NO_EXPECTED"
    if case.get("regex"):
        import re
        return re.search(expected, actual) is not None, f"REGEX {expected!r}\nACTUAL {actual}"
    # The production-specific oracle may be stricter; initially compare the
    # full parseall shape for top-level productions and direct shape otherwise.
    return actual == expected, f"EXPECTED {expected}\nACTUAL   {actual}"


def main() -> int:
    path = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(os.environ.get("CASES", ""))
    limit = int(os.environ.get("LIMIT", "0"))
    only = os.environ.get("PRODUCTION")
    failures = []
    counts = Counter()
    passed = Counter()
    with tempfile.NamedTemporaryFile("w", suffix=".jl", delete=False) as f:
        tmp = Path(f.name)
    try:
        for line_no, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
            if not line.strip():
                continue
            case = json.loads(line)
            if only and case["production"] != only:
                continue
            if limit and sum(counts.values()) >= limit:
                break
            prod = case["production"]
            counts[prod] += 1
            try:
                ok, detail = run(case, tmp)
            except subprocess.TimeoutExpired as e:
                ok, detail = False, f"TIMEOUT {e}"
            except Exception as e:
                ok, detail = False, f"EXCEPTION {e}"
            if ok:
                passed[prod] += 1
            else:
                failures.append((line_no, case, detail))
    finally:
        tmp.unlink(missing_ok=True)
    for prod, n in counts.most_common():
        print(f"{prod:28} {passed[prod]:4}/{n:4}  fail={n-passed[prod]}")
    print(f"TOTAL {sum(passed.values())}/{sum(counts.values())} failed={len(failures)}")
    out = Path(os.environ.get("FAILURE_OUT", ROOT / "moonbit" / "test" / "recorded_failures.txt"))
    out.parent.mkdir(parents=True, exist_ok=True)
    with out.open("w", encoding="utf-8") as f:
        for line_no, case, detail in failures:
            f.write(f"LINE {line_no} {case['production']} INPUT {case['input']!r}\n{detail}\n\n")
    print(f"failure details: {out}")
    for line_no, case, detail in failures[:int(os.environ.get("SHOW", "12"))]:
        print(f"FAIL L{line_no} {case['production']} {case['input']!r}\n{detail}")
    return 0 if not failures else 1


if __name__ == "__main__":
    raise SystemExit(main())
