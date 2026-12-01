#!/usr/bin/env python3
"""Validate committed cyclic k=4 D=22 receipts (no LRAT replay)."""
from __future__ import annotations

import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
PATH = HERE / "results.jsonl"
EXPECTED = list(range(23, 49))


def load(path: Path = PATH) -> list[dict]:
    recs = [json.loads(line) for line in path.read_text().splitlines() if line.strip()]
    return recs


def check(recs: list[dict]) -> list[str]:
    errs = []
    periods = [r.get("P") for r in recs]
    if periods != EXPECTED:
        errs.append(f"periods {periods} != {EXPECTED}")
    for r in recs:
        p = r.get("P")
        want_w = (11 * p) // 27 + 1
        if r.get("k") != 4 or r.get("D") != 22:
            errs.append(f"P={p}: expected k=4 D=22")
        if r.get("w") != want_w:
            errs.append(f"P={p}: w={r.get('w')} != {want_w}")
        if r.get("cadical") != "UNSATISFIABLE" or r.get("cadical_exit") != 20:
            errs.append(f"P={p}: cadical={r.get('cadical')} exit={r.get('cadical_exit')}")
        if r.get("cake_lpr") != "s VERIFIED UNSAT":
            errs.append(f"P={p}: cake_lpr={r.get('cake_lpr')!r}")
        if not (isinstance(r.get("cnf_sha256"), str) and len(r["cnf_sha256"]) == 64):
            errs.append(f"P={p}: missing cnf_sha256")
        if not (isinstance(r.get("lrat_sha256"), str) and len(r["lrat_sha256"]) == 64):
            errs.append(f"P={p}: missing lrat_sha256")
        if not (isinstance(r.get("lrat_bytes"), int) and r["lrat_bytes"] > 0):
            errs.append(f"P={p}: lrat_bytes={r.get('lrat_bytes')}")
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
