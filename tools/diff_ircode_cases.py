"""Diff MoonBit slot-to-SSA IRCode against Julia CC: SLOT2REG.

Usage:
  python moonbit/tools/diff_ircode_cases.py cases.tsv expected.b64 actual.b64
         [--show N] [--limit N]

`UNSUPPORTED` means MoonBit intentionally does not handle the shape yet.
It is reported separately from exact matches and real diffs.
"""
from __future__ import annotations

import argparse
import base64
import collections
from pathlib import Path


def decode(text: str) -> str:
    return base64.b64decode(text + "=" * (-len(text) % 4)).decode("utf-8", "replace")


def read_lines(path: Path) -> list[str]:
    raw = path.read_bytes()
    if raw.startswith(b"\xff\xfe") or (len(raw) > 2 and raw[1:2] == b"\x00"):
        text = raw.decode("utf-16")
    else:
        text = raw.decode("utf-8", "replace")
    return [decode(line.strip()) for line in text.splitlines()]


def read_cases(path: Path):
    cases = []
    for line in path.read_text(encoding="utf-8").splitlines():
        if not line.strip():
            continue
        f = line.split("\t")
        cases.append({
            "file": f[0], "index": f[1],
            "description": decode(f[4]) if len(f) > 4 else "",
            "input": decode(f[6]) if len(f) > 6 else "",
        })
    return cases


def normalize(text: str) -> str:
    # Oracle modules are unique per recorded case; MoonBit uses the lowering
    # session's TestMod. Module identity is not part of this IR-stage diff.
    import re
    text = re.sub(r"\bIRCodeCase_\d+\.", "TestMod.", text)
    return text.strip()


def first_diff(expected: str, actual: str):
    el, al = expected.splitlines(), actual.splitlines()
    for i in range(min(len(el), len(al))):
        if el[i] != al[i]:
            return i + 1, el[i], al[i]
    if len(el) != len(al):
        i = min(len(el), len(al))
        return i + 1, el[i] if i < len(el) else "<missing>", al[i] if i < len(al) else "<missing>"
    return 0, "", ""


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("cases", type=Path)
    ap.add_argument("expected", type=Path)
    ap.add_argument("actual", type=Path)
    ap.add_argument("--show", type=int, default=5)
    ap.add_argument("--limit", type=int, default=0)
    args = ap.parse_args()

    cases = read_cases(args.cases)
    expected = read_lines(args.expected)
    actual = read_lines(args.actual)
    count = min(len(cases), len(expected), len(actual))
    stats = collections.Counter()
    failures = []
    for i in range(count):
        exp, act = normalize(expected[i]), normalize(actual[i])
        if exp.startswith("ORACLE_ERROR"):
            stats["oracle_error"] += 1
            continue
        if "UNSUPPORTED" in act:
            stats["unsupported"] += 1
            continue
        stats["total"] += 1
        if exp == act:
            stats["exact"] += 1
            continue
        line, el, al = first_diff(exp, act)
        stats["diff"] += 1
        failures.append((i, cases[i], line, el, al, exp, act))

    print(f"IRCODE exact={stats['exact']}/{stats['total']} diff={stats['diff']} "
          f"unsupported={stats['unsupported']} oracle_error={stats['oracle_error']} "
          f"line_counts={len(cases)}/{len(expected)}/{len(actual)}")
    shown = failures[:args.limit] if args.limit else failures
    for i, case, line, el, al, exp, act in shown[:args.show]:
        print("=" * 78)
        print(f"{case['file']} #{case['index']} case_line={i + 1} first_diff_line={line}")
        print(case["description"][:160])
        print("INPUT:")
        print(case["input"][:800])
        print("E:", el[:1200])
        print("A:", al[:1200])
    return 1 if stats["diff"] else 0


if __name__ == "__main__":
    raise SystemExit(main())
