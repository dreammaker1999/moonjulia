"""Diff unoptimized inferred SSA/return types against Julia's Compiler.

Usage:
  python moonbit/tools/diff_inference_cases.py cases.tsv expected.b64 actual.b64
         [--limit N] [--file NAME] [--show N]

The TSV is the lowering-compatible layout; column 11 contains comma-separated
argument types excluding #self#. Expected/actual files contain one base64
payload per case, as produced by record_inference_cases.jl and `infer-ir`.
"""
from __future__ import annotations

import argparse
import base64
import collections
from pathlib import Path


def b64decode(text: str) -> str:
    return base64.b64decode(text + "=" * (-len(text) % 4)).decode("utf-8", "replace")


def read_b64_lines(path: Path) -> list[str]:
    raw = path.read_bytes()
    if raw.startswith(b"\xff\xfe") or (len(raw) > 2 and raw[1:2] == b"\x00"):
        text = raw.decode("utf-16")
    else:
        text = raw.decode("utf-8", "replace")
    return [b64decode(line.strip()) for line in text.splitlines()]


def read_cases(path: Path):
    result = []
    for line in path.read_text(encoding="utf-8").splitlines():
        if not line.strip():
            continue
        fields = line.split("\t")
        if len(fields) < 11:
            continue
        result.append({
            "file": fields[0],
            "index": int(fields[1]),
            "description": b64decode(fields[4]),
            "input": b64decode(fields[6]),
            "argtypes": fields[10],
        })
    return result


def first_diff(expected: str, actual: str) -> tuple[int, str, str]:
    el = expected.splitlines()
    al = actual.splitlines()
    for i in range(min(len(el), len(al))):
        if el[i] != al[i]:
            return i + 1, el[i], al[i]
    if len(el) != len(al):
        i = min(len(el), len(al))
        return i + 1, el[i] if i < len(el) else "<missing>", al[i] if i < len(al) else "<missing>"
    return 0, "", ""


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("cases", type=Path)
    parser.add_argument("expected", type=Path)
    parser.add_argument("actual", type=Path)
    parser.add_argument("--limit", type=int, default=0)
    parser.add_argument("--file")
    parser.add_argument("--show", type=int, default=5)
    args = parser.parse_args()

    cases = read_cases(args.cases)
    expected = read_b64_lines(args.expected)
    actual = read_b64_lines(args.actual)
    count = min(len(cases), len(expected), len(actual))
    stats = collections.Counter()
    by_file = collections.defaultdict(lambda: [0, 0])
    failures = []

    for i in range(count):
        case = cases[i]
        if args.file and case["file"] != args.file:
            continue
        exp = expected[i].strip()
        if exp.startswith("ORACLE_ERROR"):
            stats["oracle_error"] += 1
            continue
        stats["total"] += 1
        act = actual[i].strip()
        if exp == act:
            stats["exact"] += 1
            by_file[case["file"]][1] += 1
            by_file[case["file"]][0] += 1
            continue
        line, el, al = first_diff(exp, act)
        stats["diff"] += 1
        by_file[case["file"]][0] += 1
        failures.append((i, case, line, el, al, exp, act))

    print(f"INFER exact={stats['exact']}/{stats['total']} diff={stats['diff']} "
          f"oracle_error={stats['oracle_error']} "
          f"line_counts={len(cases)}/{len(expected)}/{len(actual)}")
    for filename in sorted(by_file):
        total, passed = by_file[filename]
        print(f"  {filename:28s} {passed:3d}/{total:3d}")
    shown = failures[:args.limit] if args.limit else failures
    for i, case, line, el, al, exp, act in shown[:args.show]:
        print("=" * 78)
        print(f"{case['file']} #{case['index']} case_line={i + 1} first_diff_line={line}")
        print(case["description"][:160].replace("\n", " "))
        print("INPUT:")
        print(case["input"][:800])
        print("ARGTYPES:", case["argtypes"])
        print("E:", el[:1000])
        print("A:", al[:1000])
        if el == al:
            pos = next((k for k in range(min(len(exp), len(act))) if exp[k] != act[k]), 0)
            print("CONTEXT E:", exp[max(0, pos - 250):pos + 700])
            print("CONTEXT A:", act[max(0, pos - 250):pos + 700])
    return 1 if stats["diff"] else 0


if __name__ == "__main__":
    raise SystemExit(main())
