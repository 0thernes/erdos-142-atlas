# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Head-to-head: exact alpha_{3,F} vs the existing bounded-period classification.

Question: is the existing list of "maximal higher-density families" (families for which a
period <= 14 witness of density > 4/9 exists) also the list of families whose EXACT
limiting density exceeds 4/9?  The two notions coincide only if every family with
alpha > 4/9 admits a witness of period <= 14.
"""
import json
import sys
from fractions import Fraction
from pathlib import Path
sys.path.insert(0, str(Path(__file__).parent))
sys.path.insert(0, str(Path(__file__).parent / "reference"))
# the pre-existing implementation, vendored under reference/ for side-by-side comparison
import finite_range as FR

HERE = Path(__file__).resolve().parent
TABLE = json.loads((HERE / "results" / "frontier.json").read_text())["parts"]["family_table_3_8"]
CODEX = json.loads((HERE / "reference" / "constraint_cores.json").read_text())

dens = {}
for key, rec in TABLE.items():
    steps = tuple(int(x) for x in key.split(",")) if key else ()
    dens[sum(1 << (d - 1) for d in steps)] = Fraction(rec["density"])

TARGET = Fraction(4, 9)

def dec(mask):
    return tuple(d for d in range(1, 9) if mask & (1 << (d - 1)))

codex_lower = [tuple(r["steps"]) for r in CODEX["maximal_higher_density_families"]]
codex_lower_masks = [sum(1 << (d - 1) for d in s) for s in codex_lower]

print("== exact alpha vs the existing bounded-period witness for each listed family ==")
for s, m in zip(codex_lower, codex_lower_masks):
    a = dens[m]
    word = next(r["periodic_word"] for r in CODEX["maximal_higher_density_families"]
                if tuple(r["steps"]) == s)
    wdens = Fraction(word.count("1"), len(word))
    flag = "OK " if a == wdens else "DIFF"
    print(f"  {flag} F={str(s):26s} exact alpha={str(a):>8s}  witness={wdens} ({len(word)}-periodic)")

print()
print("== families whose exact density exceeds 4/9 but which the existing cover misses ==")
missed = []
for mask in range(256):
    if dens[mask] <= TARGET:
        continue
    if not any(mask & ~c == 0 for c in codex_lower_masks):
        missed.append(mask)
print("  count:", len(missed))
for mask in missed[:20]:
    print("   ", dec(mask), "exact alpha =", dens[mask])

print()
print("== exact alpha of the two families that decide the issue ==")
for s in [(1, 2, 4, 5, 6), (1, 2, 4, 5, 6, 7), (1, 2, 4, 5, 6, 8), (1, 2, 4, 6, 7)]:
    m = sum(1 << (d - 1) for d in s)
    mine = dens[m]
    try:
        rec = FR.compute(3, max(s), tuple(s))
        theirs_val: Fraction | str = Fraction(rec["density"])
        cross = "AGREE" if mine == theirs_val else "DISAGREE"
    except Exception as exc:
        theirs_val, cross = str(exc), "ERROR"
    print(f"  F={str(s):26s} independent={str(mine):>8s}  finite_range={theirs_val}  {cross}")

print()
print("== the 13 minimal families: independent vs existing ==")
mine_min = sorted(dec(m) for m in range(256)
                  if dens[m] == TARGET
                  and all(dens[m & ~(1 << (j - 1))] != TARGET
                          for j in range(1, 9) if m & (1 << (j - 1))))
theirs_min = sorted(tuple(r["steps"]) for r in CODEX["minimal_upper_bound_families"])
print("  identical:", mine_min == theirs_min)
