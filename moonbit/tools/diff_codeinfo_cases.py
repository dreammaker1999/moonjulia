"""Diff field-normalized CodeInfo/CFG/def-use against JuliaLowering.

Usage:
  python moonbit/tools/diff_codeinfo_cases.py cases.tsv expected.b64 actual.b64
         [--limit N] [--file NAME] [--show N] [--strict-debug]

Expected/actual files have one base64 payload per TSV case. Empty expected
payloads mean that the case produced no CodeInfo. ORACLE_ERROR records are
reported separately and never counted as MoonBit failures.
"""
from __future__ import annotations

import argparse
import base64
import collections
import re
from pathlib import Path


def read_b64_lines(path: Path) -> list[str]:
    raw = path.read_bytes()
    if raw.startswith(b"\xff\xfe") or (len(raw) > 2 and raw[1:2] == b"\x00"):
        text = raw.decode("utf-16")
    else:
        text = raw.decode("utf-8", "replace")
    # Do not drop a final empty line: it is a valid base64 payload for the
    # last TSV record. An additional terminator produces an extra empty line
    # and is harmless because comparison is bounded by the number of cases.
    lines = text.splitlines()
    return [base64.b64decode(x.strip() or "").decode("utf-8", "replace") for x in lines]


def read_cases(path: Path):
    result = []
    for line in path.read_text(encoding="utf-8").splitlines():
        if not line.strip():
            continue
        f = line.split("\t")
        if len(f) < 8:
            continue
        dec = lambda s: base64.b64decode(s + "=" * (-len(s) % 4)).decode("utf-8", "replace")
        result.append({
            "file": f[0], "index": int(f[1]), "flags": f[2],
            "description": dec(f[4]), "input": dec(f[6]),
        })
    return result


def normalize(text: str, strict_debug: bool) -> str:
    text = text.replace("\r\n", "\n").strip()
    if not strict_debug:
        # Source file/span compression is intentionally a later milestone.
        text = re.sub(r'Opaque\(LineNumberNode,"(?:[^"\\]|\\.)*"\)',
                      'Opaque(LineNumberNode,"*")', text)
        # SyntaxContext's source-list identity contains a per-process random
        # object id. Keep module/source structure and normalize only that id.
        text = re.sub(r'(Opaque\(SyntaxContext,"\[SL\([^,]+,,)[^,\)]+(\),\]"\))',
                      r'\1*\2', text)
    return text


def split_codeinfo_sections(text: str) -> list[str]:
    """Split flat/nested output at each CODEINFO marker, ignoring wrappers."""
    sections: list[list[str]] = []
    current: list[str] | None = None
    for line in text.splitlines():
        if line.startswith("CODEINFO "):
            if current is not None:
                sections.append(current)
            current = [line]
        elif current is not None and line not in ("NESTED BEGIN", "NESTED END"):
            current.append(line)
    if current is not None:
        sections.append(current)
    return ["\n".join(x).strip() for x in sections]


def compare_sections(e: str, a: str, normalized: bool = False):
    if not normalized:
        e, a = normalize(e, False), normalize(a, False)
    es, ass = split_codeinfo_sections(e), split_codeinfo_sections(a)
    for i in range(min(len(es), len(ass))):
        if es[i] == ass[i]:
            continue
        line, el, al = first_diff(es[i], ass[i])
        return i, line, el, al, es[i], ass[i]
    if len(es) != len(ass):
        i = min(len(es), len(ass))
        return i, 0, f"expected {len(es)} sections", f"actual {len(ass)} sections", "", ""
    return None


def first_diff(a: str, b: str) -> tuple[int, str, str]:
    al, bl = a.splitlines(), b.splitlines()
    for i in range(min(len(al), len(bl))):
        if al[i] != bl[i]:
            return i + 1, al[i], bl[i]
    if len(al) != len(bl):
        i = min(len(al), len(bl))
        return i + 1, al[i] if i < len(al) else "<missing>", bl[i] if i < len(bl) else "<missing>"
    return 0, "", ""


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("cases", type=Path)
    ap.add_argument("expected", type=Path)
    ap.add_argument("actual", type=Path)
    ap.add_argument("--limit", type=int, default=0)
    ap.add_argument("--file")
    ap.add_argument("--show", type=int, default=5)
    ap.add_argument("--strict-debug", action="store_true")
    args = ap.parse_args()

    cases = read_cases(args.cases)
    expected = read_b64_lines(args.expected)
    actual = read_b64_lines(args.actual)
    n = min(len(cases), len(expected), len(actual))
    stats = collections.Counter()
    by_file = collections.defaultdict(lambda: [0, 0])
    failures = []
    for i in range(n):
        c = cases[i]
        if args.file and c["file"] != args.file:
            continue
        e = expected[i].strip()
        if not e:
            # Empty payloads include broken cases, expected lowering errors,
            # and forms which do not produce a standalone CodeInfo.
            stats["no_codeinfo"] += 1
            continue
        if e.startswith("ORACLE_ERROR"):
            stats["oracle_error"] += 1
            continue
        stats["oracle_total"] += 1
        a = normalize(actual[i], args.strict_debug)
        en = normalize(e, args.strict_debug)
        by_file[c["file"]][0] += 1
        comparison = compare_sections(en, a)
        if comparison is None:
            stats["exact"] += 1
            by_file[c["file"]][1] += 1
            continue
        section, line, el, al, es, ass = comparison
        stats["diff"] += 1
        failures.append((i, c, section, line, el, al, es, ass))

    print(f"CODEINFO exact={stats['exact']}/{stats['oracle_total']} "
          f"diff={stats['diff']} oracle_error={stats['oracle_error']} "
          f"no_codeinfo={stats['no_codeinfo']} "
          f"line_counts={len(cases)}/{len(expected)}/{len(actual)}")
    for fn in sorted(by_file):
        total, passed = by_file[fn]
        print(f"  {fn:28s} {passed:3d}/{total:3d}")
    if args.limit:
        failures = failures[:args.limit]
    for i, c, section, line, el, al, e, a in failures[:args.show]:
        print("=" * 78)
        print(f"{c['file']} #{c['index']} case_line={i + 1} section={section} first_diff_line={line}")
        print(c["description"][:160].replace("\n", " "))
        print("INPUT:")
        print(c["input"][:500])
        print("E:", el[:1000])
        print("A:", al[:1000])
        if el == al:
            pos = next((k for k in range(min(len(e), len(a))) if e[k] != a[k]), 0)
            print("CONTEXT E:", e[max(0, pos - 250):pos + 700])
            print("CONTEXT A:", a[max(0, pos - 250):pos + 700])
    return 1 if stats["diff"] else 0


if __name__ == "__main__":
    raise SystemExit(main())
