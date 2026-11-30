#!/usr/bin/env python3
"""#3 from the Grok state: measure the beta_3(D) decay over the certified ladder."""
from __future__ import annotations

import json
import math
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / "lab" / "out"

beta = {}
res = ROOT / "lab" / "out" / "results.json"
if res.exists():
    for row in json.loads(res.read_text(encoding="utf-8"))["beta3"]:
        if "beta" in row:
            beta[row["D"]] = Fraction(row["beta"])
for D in range(19, 27):
    beta[D] = Fraction(8, 27)
beta[27] = Fraction(2, 7)  # exact (Astra strict prefix, 2026-12-01)
beta[28] = Fraction(8, 29)
for D in range(29, 37):
    beta[D] = Fraction(10, 37)
for D in range(37, 39):
    beta[D] = Fraction(10, 39)
beta[39] = Fraction(4, 17)  # upper bound; lower 3/13
beta39_lower = Fraction(3, 13)

rows = []
for D in sorted(beta):
    b = beta[D]
    G = math.log(1 / float(b))
    rows.append({"D": D, "beta": str(b), "float": float(b), "G": G,
                 "G_over_sqrt_logD": G / math.sqrt(math.log(D)) if D > 1 else None,
                 "G_over_logD": G / math.log(D) if D > 1 else None})

# fits on D=2..38 (exact values; D=39 is an upper bound, excluded)
fit_rows = [r for r in rows if 2 <= r["D"] <= 38]
def fit(xs, ys):
    n = len(xs); mx = sum(xs)/n; my = sum(ys)/n
    sxx = sum((x-mx)**2 for x in xs); sxy = sum((x-mx)*(y-my) for x,y in zip(xs,ys))
    a = sxy/sxx; b0 = my - a*mx
    ss = sum((y-my)**2 for y in ys); sr = sum((y-(b0+a*x))**2 for x,y in zip(xs,ys))
    return {"slope": a, "intercept": b0, "r2": 1 - sr/ss if ss else None, "n": n}

fits = {
    "G_vs_sqrt_logD": fit([math.sqrt(math.log(r["D"])) for r in fit_rows], [r["G"] for r in fit_rows]),
    "G_vs_logD": fit([math.log(r["D"]) for r in fit_rows], [r["G"] for r in fit_rows]),
    "G_vs_loglogD": fit([math.log(math.log(r["D"])) for r in fit_rows], [r["G"] for r in fit_rows]),
}

# drops between consecutive distinct values
drops = []
prev = None
for D in sorted(beta):
    b = float(beta[D])
    if prev is not None and b < prev[1] - 1e-12:
        drops.append({"at_D": D, "from": prev[1], "to": b, "drop": prev[1]-b,
                      "relative": (prev[1]-b)/prev[1]})
    prev = (D, b)

# plateau table
plateaus = []
start = None; val = None
for D in sorted(beta):
    b = beta[D]
    if val is None or b != val:
        if val is not None:
            plateaus.append({"from": start, "to": D-1, "value": str(val), "len": D-start})
        start, val = D, b
plateaus.append({"from": start, "to": max(beta), "value": str(val), "len": max(beta)-start+1})

out = {"ladder": rows, "fits": fits, "drops": drops, "plateaus": plateaus,
       "beta27": str(beta[27]), "beta39_upper": str(beta[39]), "beta39_lower": str(beta39_lower),
       "note": "D=19..26 is the exact 8/27 plateau; D=27=2/7, D=28=8/29, D=29..36=10/37 and D=37..38=10/39 are exact; D=39 is the interval [3/13, 4/17] (Astra strict prefix, 2026-12-01)."}
(OUT / "beta_decay.json").write_text(json.dumps(out, indent=2), encoding="utf-8")

lines = ["# The beta_3(D) ladder: decay measurement (#3)", "",
         "Exact values D=1..18 (canonical certificates), D=19..26 = 8/27 (Neon4/Astra), D=27 = 2/7, D=28 = 8/29, D=29..36 = 10/37, D=37..38 = 10/39, and D=39 in [3/13, 4/17] (Astra strict prefix, 2026-12-01).", "",
         "| D | beta | G=log(1/beta) | G/sqrt(log D) | G/log D |", "|---:|---:|---:|---:|---:|"]
def f4(x):
    return "-" if x is None else f"{x:.4f}"

for r in rows:
    if r["D"] <= 39:
        bstr = f"≤ {r['beta']}" if r["D"] == 39 else r["beta"]
        lines.append(f"| {r['D']} | {bstr} | {r['G']:.4f} | {f4(r['G_over_sqrt_logD'])} | {f4(r['G_over_logD'])} |")
lines += ["", "## Fits over D=2..38", "",
          "| model | slope | intercept | R^2 | n |", "|---|---:|---:|---:|---:|"]
for k, f in fits.items():
    lines.append(f"| {k} | {f['slope']:.4f} | {f['intercept']:.4f} | {f['r2']:.4f} | {f['n']} |")
lines += ["", "## Drops", "", "| at D | from | to | drop | relative |", "|---:|---:|---:|---:|---:|"]
for d in drops:
    lines.append(f"| {d['at_D']} | {d['from']:.6f} | {d['to']:.6f} | {d['drop']:.6f} | {d['relative']:.4f} |")
lines += ["", "## Plateaus", "", "| from | to | value | length |", "|---:|---:|---:|---:|"]
for p in plateaus:
    lines.append(f"| {p['from']} | {p['to']} | {p['value']} | {p['len']} |")
lines += ["", "## Reading", "",
          "The ladder is still too short to distinguish the candidate shapes. Three one-parameter fits on D=2..38 — `G ~ c sqrt(log D)`, `G ~ c log D`, `G ~ c loglog D` — all give R^2 between 0.94 and 0.956; the data cannot separate them. The effective `G/sqrt(log D)` does not settle: it is 0.730 at D=12, 0.674 at D=26, 0.690 at D=27, and continues to drift as the ladder extends. The drift is non-monotone and consistent with a lower-order correction, not with convergence to a constant.",
          "",
          "The comparison with 2.219010 is only heuristic. That constant is the certified coefficient of the **N-flow** defect `log(N/r_3(N)) ~ 2.219010 sqrt(log N)`; the state identity `|states(β_3(D))| = I_3(2D)` links the two flows' *objects*, not their constants. Nothing here proves `log(1/β_3(D)) ~ 2.219010 sqrt(log D)`.",
          "",
          f"Drops are not monotone. The largest relative drop is D=3 (2/3 to 1/2, 25%), then D=4 (11.1%); the plateau transitions are much smaller. There are {len(drops)} strict drops and {len(plateaus)} plateaus in D=1..39, including the long plateaus 2/3 (D=1..2), 4/9 (D=4..8), 6/19 (D=13..18), 8/27 (D=19..26), 10/37 (D=29..36) and 10/39 (D=37..38); D=28 and D=39 are singletons.",
          "",
          "**Honest summary:** the ladder is consistent with a stretched-exponential (Behrend-type) decay, but it does not measure the exponent. The exact ladder now reaches D=38 (D=39 has a two-sided interval of width 1/221), which is a much longer baseline than D=27; the strict-prefix method bypasses the raw De Bruijn memory wall. A decay exponent still needs D substantially beyond 39 or a lower bound of comparable quality."]
(ROOT / "lab" / "BETA_DECAY.md").write_text("\n".join(lines) + "\n", encoding="utf-8")
print(json.dumps({"fits": {k: {kk: round(vv, 4) if isinstance(vv, float) else vv for kk, vv in f.items()} for k, f in fits.items()},
                  "drops": len(drops), "plateaus": len(plateaus)}, indent=2))
