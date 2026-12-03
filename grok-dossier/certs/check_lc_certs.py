#!/usr/bin/env python3
"""Certify the r₃ values and arithmetic used by the log-concavity failure table.

Checks:
  * papers/suite/data/lc_table.json r₃(N) equals opus-dossier/data/b003002.txt
  * FAIL iff c_{r-1}^2 < c_{r-2} * c_r, and the FAIL rows are exactly
    N = 58, 59, 63, 64, 65, 74
  * for each of those N, the k=3 cake_lpr receipt claims the same r₃ and
    is s VERIFIED UNSAT at threshold r₃+1 (an upper bound, not a witness)
  * GrokLogConcave.lean coefficient tuples match the table
"""
from __future__ import annotations

import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
LC = ROOT / "papers/suite/data/lc_table.json"
OEIS = ROOT / "opus-dossier/data/b003002.txt"
SAT = ROOT / "grok-dossier/lab/verified_sat/results.jsonl"
LEAN = ROOT / "grok-dossier/lean-ci/proofs/GrokLogConcave.lean"
EXPECTED_FAIL_SAT = (58, 59, 63, 64, 65, 74)
EXPECTED_FAIL_EXT = (104,)
EXPECTED_FAIL = EXPECTED_FAIL_SAT + EXPECTED_FAIL_EXT


def oeis() -> dict[int, int]:
    out: dict[int, int] = {}
    for line in OEIS.read_text(encoding="utf-8").splitlines():
        fields = line.split()
        if len(fields) == 2 and fields[0].lstrip("-").isdigit():
            out[int(fields[0])] = int(fields[1])
    return out


def sat_r3() -> dict[int, dict]:
    recs = [json.loads(line) for line in SAT.read_text(encoding="utf-8").splitlines() if line.strip()]
    return {r["N"]: r for r in recs if r.get("k") == 3}


def lean_coeffs() -> list[tuple[int, int, int, int, int]]:
    text = LEAN.read_text(encoding="utf-8")
    match = re.search(r"def coeffs : List .*?:=\s*\[(.*?)\]", text, re.S)
    if not match:
        raise SystemExit(f"{LEAN}: could not find def coeffs")
    nums = [int(x) for x in re.findall(r"\d+", match.group(1))]
    if len(nums) % 5:
        raise SystemExit(f"{LEAN}: coeffs length {len(nums)} is not a multiple of 5")
    return [tuple(nums[i:i + 5]) for i in range(0, len(nums), 5)]  # type: ignore[misc]


def main() -> int:
    exact = oeis()
    sat = sat_r3()
    rows = json.loads(LC.read_text(encoding="utf-8"))
    fails: list[int] = []
    errors: list[str] = []
    for row in rows:
        n, r3, a, b, c, _ratio, status = row[0], row[1], row[2], row[3], row[4], row[5], row[6]
        if exact.get(n) != r3:
            errors.append(f"N={n}: lc r3={r3} oeis={exact.get(n)}")
        arith_fail = b * b < a * c
        if status == "FAIL":
            fails.append(n)
            if not arith_fail:
                errors.append(f"N={n}: labelled FAIL but {b}^2={b*b} >= {a}*{c}={a*c}")
        elif arith_fail:
            errors.append(f"N={n}: arithmetic fails but status={status}")
    if tuple(fails) != EXPECTED_FAIL:
        errors.append(f"FAIL rows {fails} != {list(EXPECTED_FAIL)}")
    lean = lean_coeffs()
    table_fail_sat = {(row[0], row[1], row[2], row[3], row[4]) for row in rows if row[6] == "FAIL" and row[0] in EXPECTED_FAIL_SAT}
    if set(lean) != table_fail_sat:
        errors.append(f"Lean coeffs {lean} != table SAT-range FAIL rows {sorted(table_fail_sat)}")
    for n in EXPECTED_FAIL_SAT:
        rec = sat.get(n)
        if rec is None:
            errors.append(f"N={n}: no k=3 cake_lpr receipt")
            continue
        if rec.get("claimed_r") != exact.get(n):
            errors.append(f"N={n}: SAT claimed_r={rec.get('claimed_r')} oeis={exact.get(n)}")
        if rec.get("threshold") != exact.get(n, -1) + 1:
            errors.append(f"N={n}: SAT threshold={rec.get('threshold')} expected {exact.get(n)}+1")
        if rec.get("cake_lpr") != "s VERIFIED UNSAT" or rec.get("drat_trim") != "VERIFIED":
            errors.append(f"N={n}: SAT not fully verified: {rec.get('cake_lpr')} {rec.get('drat_trim')}")
    if errors:
        print("\n".join(errors), file=sys.stderr)
        return 1
    print(
        f"LC_CERTS_OK {len(EXPECTED_FAIL)} failures ({len(EXPECTED_FAIL_SAT)} cake_lpr + "
        f"{len(EXPECTED_FAIL_EXT)} extended N=104); r3 matches OEIS and exact arithmetic"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
