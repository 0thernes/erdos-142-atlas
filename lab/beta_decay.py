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
for D in range(39, 52):
    beta[D] = Fraction(3, 13)

assert set(beta) == set(range(1, 52))

rows = []
for D in sorted(beta):
    b = beta[D]
    G = math.log(1 / float(b))
    rows.append({"D": D, "beta": str(b), "float": float(b), "G": G,
                 "G_over_sqrt_logD": G / math.sqrt(math.log(D)) if D > 1 else None,
                 "G_over_logD": G / math.log(D) if D > 1 else None})

# Fit with an intercept on all exact cutoffs above one.
fit_rows = [r for r in rows if r["D"] >= 2]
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
       "beta27": str(beta[27]), "beta39_upper": str(beta[39]), "beta39_lower": str(beta[39]),
       "note": "D=19..26 is the exact 8/27 plateau; D=27=2/7, D=28=8/29, D=29..36=10/37 and D=37..38=10/39 are exact; D=39..51 are exact at 3/13 (lab/astra_prefix_crosscheck/cutoff39.md)."}
(OUT / "beta_decay.json").write_text(json.dumps(out, indent=2), encoding="utf-8")

lines = ["# The beta_3(D) ladder: decay measurement (#3)", "",
         "Exact values D=1..18 (canonical certificates), D=19..26 = 8/27 (Neon4/Astra), D=27 = 2/7, D=28 = 8/29, D=29..36 = 10/37, D=37..38 = 10/39, and D=39..51 = 3/13. [Upper and lower proofs](astra_prefix_crosscheck/cutoff39.md)", "",
         "| D | beta | G=log(1/beta) | G/sqrt(log D) | G/log D |", "|---:|---:|---:|---:|---:|"]
def f4(x):
    return "-" if x is None else f"{x:.4f}"

for r in rows:
    bstr = r["beta"]
    lines.append(f"| {r['D']} | {bstr} | {r['G']:.4f} | {f4(r['G_over_sqrt_logD'])} | {f4(r['G_over_logD'])} |")
lines += ["", "## Descriptive fits over D=2..51", "",
          "| model | slope | intercept | R^2 | n |", "|---|---:|---:|---:|---:|"]
for k, f in fits.items():
    lines.append(f"| {k} | {f['slope']:.4f} | {f['intercept']:.4f} | {f['r2']:.4f} | {f['n']} |")
lines += ["", "## Drops", "", "| at D | from | to | drop | relative |", "|---:|---:|---:|---:|---:|"]
for d in drops:
    lines.append(f"| {d['at_D']} | {d['from']:.6f} | {d['to']:.6f} | {d['drop']:.6f} | {d['relative']:.4f} |")
lines += ["", "## Plateaus", "", "| from | to | value | length |", "|---:|---:|---:|---:|"]
for p in plateaus:
    lines.append(f"| {p['from']} | {p['to']} | {p['value']} | {p['len']} |")
lines += ["", "## Interpretation", "",
          "The fits above have a free slope and intercept, with one observation per cutoff. Several consecutive cutoffs represent the very same extremal value. They are deterministic, strongly dependent data. The table measures the historical ladder and supplies no estimate of an asymptotic exponent or uncertainty interval.", "",
          "The number 2 sqrt(log(250/73)) occurs in a construction for the unrestricted interval problem. It bounds the upper asymptotic size of the unrestricted defect after normalization by sqrt(log N). Equality of that defect with the construction coefficient remains open.", "",
          f"The exact range 1 through 51 has {len(drops)} strict decreases and {len(plateaus)} constant runs. The last observed run begins at 39. Its right endpoint beyond 51 is undetermined."]
(ROOT / "lab" / "BETA_DECAY.md").write_text("\n".join(lines) + "\n", encoding="utf-8")
print(json.dumps({"fits": {k: {kk: round(vv, 4) if isinstance(vv, float) else vv for kk, vv in f.items()} for k, f in fits.items()},
                  "drops": len(drops), "plateaus": len(plateaus)}, indent=2))
