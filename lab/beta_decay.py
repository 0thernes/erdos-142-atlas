#!/usr/bin/env python3
"""#3 from the Grok state: measure the beta_3(D) decay over the certified ladder."""
from __future__ import annotations

import json
import math
import re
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

# Exact upper checkpoints and matching periodic lower constructions.
# Atlas BOUND_ZOO.csv rows NW11B1, NW14B1, NW14B2.
for first, last, value in [(52, 64, "14/65"), (65, 68, "14/69"), (69, 84, "1/5")]:
    for d in range(first, last + 1):
        beta[d] = Fraction(value)

if set(beta) != set(range(1, 85)) or any(
    not 0 < beta[d] <= beta[d-1] for d in range(2, 85)
):
    raise ValueError("Incomplete or inconsistent density ladder")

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

# Retain the earlier cutoff-52 sanity checks independently of the later equality.
receipt = ROOT / "neon4-dossier/tsotchke-bridge/results/beta3_D52_strict_drop.txt"
log = receipt.read_text(encoding="utf-8")
witness = re.search(r"^  NEW BEST D=52 LOWER: P=65 ones=14 .* word=([01]+)$", log, re.M)
if witness is None:
    raise ValueError("Missing period-65 lower witness")
word = witness.group(1)
if len(word) != 65 or word.count("1") != 14:
    raise ValueError("Invalid period or cardinality in lower witness")
for step in range(1, len(word)):
    if any(all(word[(a + j * step) % len(word)] == "1" for j in range(3))
           for a in range(len(word))):
        raise ValueError(f"Lower witness admits a triple at step {step}")
upper_bounds = [Fraction(s) for s in re.findall(
    r"^FLAT_UPPER D=52 ([0-9]+/[0-9]+) \([^)]*\) \| UPPER_PROVED! \|", log, re.M)]
if not upper_bounds:
    raise ValueError("Missing proved upper bound at cutoff 52")
lower52 = Fraction(word.count("1"), len(word))
upper52 = min(upper_bounds)
if not 0 < lower52 <= upper52 < beta[51]:
    raise ValueError("Invalid bounds for the strict drop at 52")

if lower52 != beta[52] or beta[52] > upper52:
    raise ValueError("The later cutoff-52 value contradicts the historical evidence")

# AG21B8 supplies two-sided bounds at cutoffs 85..90. No extrapolation.
bounds = {d: (b, b) for d, b in beta.items()}
for d in range(85, 91):
    bounds[d] = (Fraction(17, 91), Fraction(5, 26))

doubling = []
for d in range(1, max(bounds) // 2 + 1):
    low, high = bounds[2 * d]
    if not 0 < low <= high <= beta[d]:
        raise ValueError(f"Invalid doubling bounds at {d}")
    doubling.append({"D": d, "beta_D": str(beta[d]), "ratio_lower": str(low / beta[d]),
                     "ratio_upper": str(high / beta[d]), "exact": low == high})

out = {"ladder": rows, "fits": fits, "drops": drops, "plateaus": plateaus,
       "doubling": doubling,
       "beta27": str(beta[27]), "beta39_upper": str(beta[39]), "beta39_lower": str(beta[39]),
       "note": "D=19..26 is the exact 8/27 plateau; D=27=2/7, D=28=8/29, D=29..36=10/37 and D=37..38=10/39 are exact; D=39..51 are exact at 3/13. For D=52..84 see NW11B1, NW14B1, NW14B2. The three doubling intervals use AG21B8."}
(OUT / "beta_decay.json").write_text(json.dumps(out, indent=2), encoding="utf-8", newline="\n")

lines = ["# The beta_3(D) ladder: decay measurement (#3)", "",
         "Exact values D=1..18 (canonical certificates), D=19..26 = 8/27 (Neon4/Astra), D=27 = 2/7, D=28 = 8/29, D=29..36 = 10/37, D=37..38 = 10/39, D=39..51 = 3/13, D=52..64 = 14/65, D=65..68 = 14/69 and D=69..84 = 1/5. [Earlier proofs](astra_prefix_crosscheck/cutoff39.md) · [Certificate references](../BOUND_ZOO.csv)", "",
         "| D | beta | G=log(1/beta) | G/sqrt(log D) | G/log D |", "|---:|---:|---:|---:|---:|"]
def f4(x):
    return "-" if x is None else f"{x:.4f}"

for r in rows:
    bstr = r["beta"]
    lines.append(f"| {r['D']} | {bstr} | {r['G']:.4f} | {f4(r['G_over_sqrt_logD'])} | {f4(r['G_over_logD'])} |")
lines += ["", "## Descriptive fits over D=2..84", "",
          "| model | slope | intercept | R^2 | n |", "|---|---:|---:|---:|---:|"]
for k, f in fits.items():
    lines.append(f"| {k} | {f['slope']:.4f} | {f['intercept']:.4f} | {f['r2']:.4f} | {f['n']} |")
lines += ["", "## Drops", "", "| at D | from | to | drop | relative |", "|---:|---:|---:|---:|---:|"]
for d in drops:
    lines.append(f"| {d['at_D']} | {d['from']:.6f} | {d['to']:.6f} | {d['drop']:.6f} | {d['relative']:.4f} |")
lines += ["", "## Plateaus", "", "| from | to | value | length |", "|---:|---:|---:|---:|"]
for p in plateaus:
    lines.append(f"| {p['from']} | {p['to']} | {p['value']} | {p['len']} |")
lines += ["", "## Doubling the cutoff (P2)", "",
          "Each ratio Q(D) = β₃(2D)/β₃(D) is exact through D = 42. "
          "The final three intervals use AG21B8. All divisions use rational arithmetic. "
          "[Checks and proofs](angle23/README.md)", "",
          "| D | β₃(D) | β₃(2D) | Q(D) |", "|---:|---:|---:|---:|"]
for entry in doubling:
    d = entry["D"]
    num = str(beta[2*d]) if entry["exact"] else "[17/91, 5/26]"
    ratio = entry["ratio_lower"] if entry["exact"] else "[{ratio_lower}, {ratio_upper}]".format(**entry)
    lines.append(f"| {d} | {beta[d]} | {num} | {ratio} |")
lines += ["", "The six copies of 81/104 at D = 20 through 25 come from one pair of plateaus. "
          "At 26 the ratio drops to 189/260. At 42 it reaches 13/15, "
          "followed by a drop of at least 1/30 at 43. "
          "[Dilation criterion and exceptional scales](../seats/astra-cutoff-doubling.md)"]
lines += ["", "## Interpretation", "",
          "The fits above have a free slope and intercept, with one observation per cutoff. Several consecutive cutoffs represent the very same extremal value. They are deterministic, strongly dependent data. The table measures the historical ladder and supplies no estimate of an asymptotic exponent or uncertainty interval.", "",
          "The number 2 sqrt(log(250/73)) occurs in a construction for the unrestricted interval problem. It bounds the upper asymptotic size of the unrestricted defect after normalization by sqrt(log N). Equality of that defect with the construction coefficient remains open.", "",
          f"The exact range 1 through 84 has {len(drops)} strict decreases and {len(plateaus)} constant runs. "
          "The last run ends at 84 because β₃(85) ≤ 5/26 < 1/5 (AG21B8)."]
(ROOT / "lab" / "BETA_DECAY.md").write_text("\n".join(lines) + "\n", encoding="utf-8", newline="\n")
print(json.dumps({"fits": {k: {kk: round(vv, 4) if isinstance(vv, float) else vv for kk, vv in f.items()} for k, f in fits.items()},
                  "drops": len(drops), "plateaus": len(plateaus)}, indent=2))
