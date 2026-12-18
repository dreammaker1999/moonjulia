"""Diff MoonBit lowering IR against official JuliaLowering golden cases.

Usage:
    python moonbit/tools/diff_lowering_cases.py <cases.tsv> <actual.b64lines> [--limit N]

cases.tsv is produced by record_lowering_cases.jl; actual output is one
base64-encoded IR/status line per case from `main.exe lower-ir`.
"""
from __future__ import annotations

import base64
import collections
import sys
from pathlib import Path


def read_cases(path: Path):
    cases = []
    for line in path.read_text(encoding="utf-8").splitlines():
        if not line.strip():
            continue
        f = line.split("\t")
        if len(f) < 8:
            continue
        dec = lambda s: base64.b64decode(s).decode("utf-8", "replace")
        cases.append({
            "file": f[0], "index": int(f[1]), "flags": f[2],
            "method_filter": dec(f[3]), "description": dec(f[4]),
            "preamble": dec(f[5]), "input": dec(f[6]), "expected": dec(f[7]),
        })
    return cases


def main() -> int:
    cases_path = Path(sys.argv[1])
    actual_path = Path(sys.argv[2])
    limit = None
    if "--limit" in sys.argv:
        limit = int(sys.argv[sys.argv.index("--limit") + 1])
    file_filter = None
    if "--file" in sys.argv:
        file_filter = sys.argv[sys.argv.index("--file") + 1]
    cases = read_cases(cases_path)
    raw = actual_path.read_bytes()
    # PowerShell 7 redirection may write native stdout as UTF-16LE.
    if raw.startswith(b"\xff\xfe") or (len(raw) > 2 and raw[1:2] == b"\x00"):
        text = raw.decode("utf-16")
    else:
        text = raw.decode("utf-8", "replace")
    raw_lines = text.splitlines()
    # Drop only the trailing empty line caused by the final newline; empty
    # base64 payloads are real records and MUST keep their position.
    if raw_lines and raw_lines[-1] == "":
        raw_lines.pop()
    actual = [base64.b64decode(x.strip() or "").decode("utf-8", "replace").rstrip()
              for x in raw_lines]
    if len(actual) != len(cases):
        print(f"line count mismatch: cases={len(cases)} actual={len(actual)}")
    n = min(len(cases), len(actual))
    stats = collections.defaultdict(lambda: [0, 0, 0])  # total, pass, parse/error
    failed = []
    for i in range(n):
        c = cases[i]
        a = actual[i].strip()
        e = c["expected"].strip()
        is_broken = "b" in c["flags"].split(",")
        if is_broken:
            continue
        st = stats[c["file"]]
        st[0] += 1
        if a == e:
            st[1] += 1
        elif a in ("PARSE_ERROR", "BAD_TSV") or a.startswith("Error"):
            st[2] += 1
            failed.append((i, c, a, "parse/error"))
        else:
            failed.append((i, c, a, "diff"))
    total = sum(v[0] for v in stats.values())
    passed = sum(v[1] for v in stats.values())
    errored = sum(v[2] for v in stats.values())
    print(f"TOTAL {passed}/{total} exact IR match; {errored} parse/error; "
          f"{total - passed - errored} IR diffs; failed cases={len(failed)}")
    for fn in sorted(stats):
        t, p, err = stats[fn]
        print(f"  {fn:28s} {p:3d}/{t:3d} pass  err={err}")
    show = [x for x in failed if file_filter is None or x[1]["file"] == file_filter]
    if limit is not None:
        show = show[:limit]
    for i, c, a, kind in show:
        print("=" * 78)
        print(f"[{kind}] {c['file']} #{c['index']} {c['description'][:100]}")
        print("INPUT:")
        print(c["input"][:600])
        e, aa = c["expected"], a
        j = next((k for k in range(min(len(e), len(aa))) if e[k] != aa[k]),
                 min(len(e), len(aa)))
        print(f"--- expected (len {len(e)}) vs actual (len {len(aa)}), first diff @{j}")
        print("E:", e[max(0, j - 200):j + 500])
        print("A:", aa[max(0, j - 200):j + 500])
    return 1 if failed else 0


if __name__ == "__main__":
    raise SystemExit(main())
