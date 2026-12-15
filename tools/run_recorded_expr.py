"""Compare recorded Julia Expr JSON with MoonBit's JExpr serialization."""
from __future__ import annotations

import json
import os
from pathlib import Path
import subprocess
import sys


def main() -> int:
    path = Path(sys.argv[1])
    records = [json.loads(line) for line in path.read_text(encoding="utf-8").splitlines() if line.strip()]
    exe = os.environ["MOON_CLI"]
    proc = subprocess.run([exe, "expr-cases", str(path)], capture_output=True,
                          text=True, encoding="utf-8", errors="replace")
    if proc.returncode:
        print(proc.stdout[-3000:], proc.stderr[-3000:])
        raise RuntimeError("MoonBit expr-cases failed")
    lines = [ln for ln in proc.stdout.replace("\r\n", "\n").split("\n") if ln.strip()]
    if len(lines) != len(records):
        print(f"line count mismatch expected={len(records)} actual={len(lines)}")
        print(proc.stderr[-2000:])
        return 1

    show = int(os.environ.get("SHOW", "20"))
    failures = []
    passed = 0
    for i, (rec, line) in enumerate(zip(records, lines)):
        expected = rec["expr"]
        try:
            actual = json.loads(line)
        except json.JSONDecodeError:
            actual = None
        if actual == expected:
            passed += 1
            continue
        detail = [f"CASE {i + 1} {rec['rule']} {rec['input']!r}"]
        if not isinstance(actual, list):
            detail.append(f"  BAD {line[:500]!r}")
        else:
            # Locate the first differing subtree path.
            def diff(a, b, path=""):
                if type(a) != type(b) or (isinstance(a, list) and len(a) != len(b)):
                    return f"{path}: E {a!r} A {b!r}"
                if isinstance(a, list):
                    for j, (x, y) in enumerate(zip(a, b)):
                        d = diff(x, y, f"{path}[{j}]")
                        if d:
                            return d
                    return None
                return None if a == b else f"{path}: E {a!r} A {b!r}"
            detail.append("  " + diff(expected, actual))
        failures.append("\n".join(detail))
        if len(failures) <= show:
            print(failures[-1])

    print(f"TOTAL {passed}/{len(records)} failed={len(failures)}")
    out = os.environ.get("FAILURE_OUT")
    if out:
        Path(out).write_text("\n\n".join(failures), encoding="utf-8")
    return 1 if failures else 0


if __name__ == "__main__":
    raise SystemExit(main())
