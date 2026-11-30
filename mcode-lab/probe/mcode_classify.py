# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Corrected frontier classification + witness-improvement analysis."""
import json
import sys
from fractions import Fraction
from pathlib import Path
sys.path.insert(0, str(Path(__file__).parent))

HERE = Path(__file__).resolve().parent
TABLE = json.loads((HERE / "results" / "frontier.json").read_text())["parts"]["family_table_3_8"]
CODEX = json.loads((HERE / "reference" / "constraint_cores.json").read_text())

dens, wit = {}, {}
for key, rec in TABLE.items():
    steps = tuple(int(x) for x in key.split(",")) if key else ()
    m = sum(1 << (d - 1) for d in steps)
    dens[m] = Fraction(rec["density"])
    wit[m] = rec["witness"]

def dec(mask):
    return tuple(d for d in range(1, 9) if mask & (1 << (d - 1)))

TARGET = Fraction(4, 9)
minimal, maximal_above = [], []
for m in range(256):
    d = dens[m]
    if d > TARGET:
        # maximal above 4/9 <=> every PROPER superset has density <= 4/9
        if all(dens[m | (1 << (j - 1))] <= TARGET
               for j in range(1, 9) if not m & (1 << (j - 1))):
            maximal_above.append(m)
    elif d == TARGET:
        if all(dens[m & ~(1 << (j - 1))] != TARGET
               for j in range(1, 9) if m & (1 << (j - 1))):
            minimal.append(m)

mine_min = sorted(dec(m) for m in minimal)
mine_max = sorted(dec(m) for m in maximal_above)
theirs_min = sorted(tuple(r["steps"]) for r in CODEX["minimal_upper_bound_families"])
theirs_max = sorted(tuple(r["steps"]) for r in CODEX["maximal_higher_density_families"])

print("counts: at 4/9 =", sum(1 for v in dens.values() if v == TARGET),
      " above =", sum(1 for v in dens.values() if v > TARGET),
      " below =", sum(1 for v in dens.values() if v < TARGET))
print("minimal-at-4/9  identical to existing:", mine_min == theirs_min, f"({len(mine_min)} families)")
print("maximal-above-4/9 identical to existing:", mine_max == theirs_max, f"({len(mine_max)} families)")
if mine_max != theirs_max:
    print("  only mine :", [x for x in mine_max if x not in theirs_max])
    print("  only theirs:", [x for x in theirs_max if x not in mine_max])

print()
print("== witness upgrade table for the 19 higher-density families ==")
rows = []
for r in CODEX["maximal_higher_density_families"]:
    s = tuple(r["steps"])
    m = sum(1 << (d - 1) for d in s)
    old = r["periodic_word"]
    oldd = Fraction(old.count("1"), len(old))
    new = wit[m]
    newd = Fraction(new.count("1"), len(new))
    better = newd > oldd
    rows.append({"steps": list(s), "exact_alpha": str(dens[m]),
                 "existing_witness": old, "existing_density": str(oldd),
                 "existing_period": len(old),
                 "optimal_witness": new, "optimal_density": str(newd),
                 "optimal_period": len(new), "improved": better})
    print(f"  {str(s):26s} alpha={str(dens[m]):>7s} | existing {old} ({oldd}, p={len(old)})"
          f" | optimal {new} ({newd}, p={len(new)}) {'  <-- IMPROVED' if better else ''}")

(HERE / "results" / "frontier_classification.json").write_text(
    json.dumps({"target": str(TARGET),
                "counts": {"at_4_9": sum(1 for v in dens.values() if v == TARGET),
                           "above_4_9": sum(1 for v in dens.values() if v > TARGET),
                           "below_4_9": sum(1 for v in dens.values() if v < TARGET)},
                "minimal_at_4_9": [list(x) for x in mine_min],
                "maximal_above_4_9": [list(x) for x in mine_max],
                "agrees_with_existing": {"minimal": mine_min == theirs_min,
                                         "maximal": mine_max == theirs_max},
                "witness_upgrades": rows,
                "full_table": {",".join(map(str, dec(m))): str(dens[m]) for m in range(256)}},
               indent=2) + chr(10), encoding="utf-8", newline="\n")
print()
print("wrote results/frontier_classification.json")
