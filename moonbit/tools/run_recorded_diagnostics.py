"""Compare recorded Julia diagnostics (byte ranges + messages) with MoonBit."""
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
    proc = subprocess.run([exe, "diag-cases", str(path)], capture_output=True,
                          text=True, encoding="utf-8", errors="replace")
    if proc.returncode:
        print(proc.stdout[-3000:], proc.stderr[-3000:])
        raise RuntimeError("MoonBit diag-cases failed")
    lines = [ln for ln in proc.stdout.replace("\r\n", "\n").split("\n") if ln.strip()]
    if len(lines) != len(records):
        print(f"line count mismatch expected={len(records)} actual={len(lines)}")
        print(proc.stderr[-2000:])
        return 1

    show = int(os.environ.get("SHOW", "20"))
    failures: list[str] = []
    passed = 0
    for i, (rec, line) in enumerate(zip(records, lines)):
        # Julia diagnostic ranges are 1-based inclusive; MoonBit stores
        # 0-based inclusive byte offsets internally.
        expected = [[d["first"] - 1, d["last"] - 1, d["level"], d["message"]]
                    for d in rec["diagnostics"]]
        try:
            actual = json.loads(line)
        except json.JSONDecodeError:
            actual = None
        if actual == expected:
            passed += 1
            continue
        detail = [f"CASE {i + 1} {rec['rule']} {rec['input']!r}"]
        if not isinstance(actual, list):
            detail.append(f"  BAD {line[:400]!r}")
        else:
            for j in range(max(len(expected), len(actual))):
                e = expected[j] if j < len(expected) else "<missing>"
                a = actual[j] if j < len(actual) else "<missing>"
                if e != a:
                    detail.append(f"  diag #{j}\n    E {e!r}\n    A {a!r}")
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
