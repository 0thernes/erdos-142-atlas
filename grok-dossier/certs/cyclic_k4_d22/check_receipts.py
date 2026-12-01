#!/usr/bin/env python3
"""Validate committed cyclic k=4 D=22 receipts (no LRAT replay)."""
from __future__ import annotations

import json
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
PATH = HERE / "results.jsonl"
EXPECTED = list(range(23, 49))


def load(path: Path = PATH) -> list[dict]:
    recs = [json.loads(line) for line in path.read_text(encoding="utf-8").splitlines() if line.strip()]
    return recs


def check(recs: list[dict]) -> list[str]:
    errs = []
    periods = [r.get("P") if isinstance(r, dict) else None for r in recs]
    if periods != EXPECTED:
        errs.append(f"periods {periods} != {EXPECTED}")
    for r in recs:
        if not isinstance(r, dict) or type(r.get("P")) is not int:
            errs.append("expected an object with an integer period")
            continue
        p = r.get("P")
        want_w = (11 * p) // 27 + 1
        if any(type(r.get(field)) is not int for field in ("k", "D", "w", "cadical_exit")):
            errs.append(f"P={p}: non-integer instance field or exit status")
        if r.get("k") != 4 or r.get("D") != 22:
            errs.append(f"P={p}: expected k=4 D=22")
        if r.get("w") != want_w:
            errs.append(f"P={p}: w={r.get('w')} != {want_w}")
        if r.get("cadical") != "UNSATISFIABLE" or r.get("cadical_exit") != 20:
            errs.append(f"P={p}: cadical={r.get('cadical')} exit={r.get('cadical_exit')}")
        if r.get("cake_lpr") != "s VERIFIED UNSAT":
            errs.append(f"P={p}: cake_lpr={r.get('cake_lpr')!r}")
        if "cake_exit" in r and (type(r["cake_exit"]) is not int or r["cake_exit"] != 0):
            errs.append(f"P={p}: cake_exit={r['cake_exit']!r}")
        for field in ("cnf_sha256", "lrat_sha256"):
            if not isinstance(r.get(field), str) or not re.fullmatch(r"[0-9a-f]{64}", r[field]):
                errs.append(f"P={p}: invalid {field}")
        for field in ("cnf_bytes", "lrat_bytes", "vars", "clauses"):
            if type(r.get(field)) is not int or r[field] <= 0:
                errs.append(f"P={p}: invalid {field}")
    return errs


def main() -> int:
    if not PATH.exists():
        print(f"missing {PATH}", file=sys.stderr)
        return 1
    errs = check(load())
    if errs:
        print("CYCLIC_RECEIPTS_FAIL:", *errs, sep="\n", file=sys.stderr)
        return 1
    print(f"CYCLIC_RECEIPTS_OK: {len(EXPECTED)} periods 23-48, all cake_lpr s VERIFIED UNSAT")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
