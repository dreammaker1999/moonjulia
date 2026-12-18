"""Compare recorded raw-token cases against the MoonBit tokenizer.

Usage:
  $env:MOON_CLI = path/to/main.exe
  python moonbit/tools/run_recorded_tokens.py [token_cases.jsonl]

The JSONL is produced by tools/record_tokenize_tests.jl.  Each record has
{"input": str, "tokens": [[start, end, kind, prec], ...]} in Julia field
order (the recorder stores objects; this runner normalizes both forms).
"""
from __future__ import annotations

import json
import os
import re
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
KINDS_MBT = ROOT / "moonbit" / "src" / "kinds_generated.mbt"


def load_kind_ids() -> dict[str, int]:
    """Map Julia kind names to MoonBit numeric ids via the generated table."""
    ids: dict[str, int] = {}
    in_name = False
    for line in KINDS_MBT.read_text(encoding="utf-8").splitlines():
        if line.startswith("pub fn Kind::name"):
            in_name = True
            continue
        if in_name:
            m = re.match(r'\s*(\d+) => "(.*)"\s*$', line)
            if m:
                # The generated file escapes backslashes and quotes in MoonBit
                # syntax; decode the handful of relevant escape sequences.
                name = m.group(2).replace(r'\\', '\\').replace(r'\"', '"')
                ids[name] = int(m.group(1))
            elif line.strip() == "}":
                break
    return ids


KIND_IDS = load_kind_ids()


def normalize_expected(rec: dict) -> list[list]:
    out = []
    for t in rec["tokens"]:
        if isinstance(t, dict):
            out.append([t["start"], t["end"], KIND_IDS.get(t["kind"], -1), t["prec"]])
        else:
            out.append(list(t))
    return out


def main() -> int:
    path = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(os.environ["TOKEN_CASES"])
    records = [json.loads(line) for line in path.read_text(encoding="utf-8").splitlines() if line.strip()]
    exe = os.environ["MOON_CLI"]
    proc = subprocess.run(
        [exe, "token-cases", str(path)],
        capture_output=True, text=True, encoding="utf-8", errors="replace",
    )
    if proc.returncode:
        print(proc.stdout[-4000:], proc.stderr[-4000:])
        raise RuntimeError("MoonBit token-cases failed")
    lines = [ln for ln in proc.stdout.replace("\r\n", "\n").split("\n") if ln.strip()]
    if len(lines) != len(records):
        print(f"line count mismatch expected={len(records)} actual={len(lines)}")
        print(proc.stderr[-2000:])
        return 1

    limit = int(os.environ.get("LIMIT", "0"))
    show = int(os.environ.get("SHOW", "20"))
    failure_out = os.environ.get("FAILURE_OUT")
    failures: list[str] = []
    passed = 0
    for i, (rec, line) in enumerate(zip(records, lines)):
        if limit and i >= limit:
            break
        expected = normalize_expected(rec)
        try:
            actual = json.loads(line)
        except json.JSONDecodeError:
            actual = None
        if actual == expected:
            passed += 1
            continue
        detail = [f"LINE {i + 1} INPUT {rec['input']!r}"]
        if not isinstance(actual, list):
            detail.append(f"  BAD OUTPUT {line[:500]!r}")
        else:
            for j in range(max(len(expected), len(actual))):
                e = expected[j] if j < len(expected) else "<missing>"
                a = actual[j] if j < len(actual) else "<missing>"
                if e != a:
                    detail.append(f"  token #{j} EXPECTED {e} ACTUAL {a}")
                    lo, hi = max(0, j - 2), min(max(len(expected), len(actual)), j + 3)
                    for k in range(lo, hi):
                        detail.append(f"    {k:4} E {expected[k] if k < len(expected) else '<missing>'}")
                        detail.append(f"         A {actual[k] if k < len(actual) else '<missing>'}")
                    break
        failures.append("\n".join(detail))
        if len(failures) <= show:
            print(failures[-1])

    total = limit if limit else len(records)
    print(f"TOTAL {passed}/{total} failed={total - passed}")
    if failure_out:
        Path(failure_out).write_text("\n\n".join(failures), encoding="utf-8")
        print("failure details:", failure_out)
    return 1 if failures else 0


if __name__ == "__main__":
    raise SystemExit(main())
