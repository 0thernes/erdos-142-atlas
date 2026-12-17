#!/usr/bin/env python3
"""Canonical lab for the Erdős #142 atlas.

Computes:
  * exact-value statistics from the OEIS b-files (A003002-A003005);
  * the defect G_k(N) = log(N/r_k(N)) and pre-asymptotic slopes;
  * dyadic defect identities and adjacent-k ratios;
  * the bounded-difference table beta_3(D), D=1..13, by re-running the
    verified codex finite_range.py certificates;
  * a two-limit Salem-Spencer counting model;
  * a dedupe case study on the 54/202 finite-range lattice.

Outputs: lab/out/results.json, lab/out/beta3.csv, lab/out/summary.md
"""
from __future__ import annotations

import json
import math
import subprocess
import sys
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DATA = ROOT / "opus-dossier" / "data"
OUT = ROOT / "lab" / "out"
OUT.mkdir(parents=True, exist_ok=True)

# ---------------------------------------------------------------------------
# helpers
# ---------------------------------------------------------------------------
def load_b(path: Path) -> list[tuple[int, int]]:
    rows = []
    for line in path.read_text(encoding="utf-8").splitlines():
        line = line.strip()
        if not line or line.startswith("#"):
            continue
        parts = line.split()
        if len(parts) >= 2 and parts[0].isdigit() and parts[1].isdigit():
            rows.append((int(parts[0]), int(parts[1])))
    rows.sort()
    return rows


def plateaus(vals: list[int], ns: list[int]) -> list[dict]:
    runs = []
    start = 0
    for i in range(1, len(vals) + 1):
        if i == len(vals) or vals[i] != vals[start]:
            runs.append({"start_N": ns[start], "end_N": ns[i - 1], "value": vals[start], "length": i - start})
            start = i
    return runs


def records(vals: list[int], ns: list[int]) -> list[dict]:
    out = []
    mx = -1
    for i, v in enumerate(vals):
        if v > mx:
            mx = v
            out.append({"N": ns[i], "value": v})
    return out


def linfit(xs: list[float], ys: list[float]) -> dict:
    n = len(xs)
    mx = sum(xs) / n
    my = sum(ys) / n
    sxx = sum((x - mx) ** 2 for x in xs)
    sxy = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    slope = sxy / sxx if sxx else 0.0
    intercept = my - slope * mx
    ss_tot = sum((y - my) ** 2 for y in ys)
    ss_res = sum((y - (intercept + slope * x)) ** 2 for x, y in zip(xs, ys))
    r2 = 1 - ss_res / ss_tot if ss_tot else 0.0
    return {"slope": slope, "intercept": intercept, "r2": r2, "n": n}


def defect(n: int, r: int) -> float:
    return math.log(n / r)

# ---------------------------------------------------------------------------
# exact values
# ---------------------------------------------------------------------------
files = {3: "b003002.txt", 4: "b003003.txt", 5: "b003004.txt", 6: "b003005.txt"}
exact = {}
for k, name in files.items():
    rows = load_b(DATA / name)
    vals = [v for _, v in rows]
    ns = [n for n, _ in rows]
    exact[k] = {
        "last_N": rows[-1][0],
        "last_value": rows[-1][1],
        "count": len(rows),
        "records": records(vals, ns),
        "plateaus": sorted(plateaus(vals, ns), key=lambda d: -d["length"])[:8],
        "values_tail": rows[-12:],
    }

# defect table for k=3
r3 = load_b(DATA / files[3])
d3 = []
for n, r in r3:
    if n >= 2:
        g = defect(n, r)
        d3.append({
            "N": n, "r": r, "density": r / n, "G": g,
            "G_over_sqrt_logN": g / math.sqrt(math.log(n)),
            "G_over_logN_1_6": g / (math.log(n) ** (1 / 6)),
            "G_over_logN_1_2": g / (math.log(n) ** 0.5),
        })

# pre-asymptotic selected rows
pre = []
for n in [16, 32, 64, 128, 211]:
    r = dict(r3)[n]
    g = defect(n, r)
    pre.append({
        "N": n, "r3": r, "G": g,
        "sqrt_lnN": math.sqrt(math.log(n)),
        "lnN_1_6": math.log(n) ** (1 / 6),
        "G_over_sqrt_lnN": g / math.sqrt(math.log(n)),
    })

# dyadic identity: prod_{j<J} r(2^j)/r(2^{j+1}) = 1/r(2^J)
dyadic = []
for J in range(1, 9):
    if 2 ** J not in dict(r3):
        continue
    prod = Fraction(1, 1)
    for j in range(J):
        a = dict(r3).get(2 ** j)
        b = dict(r3).get(2 ** (j + 1))
        if a and b:
            prod *= Fraction(a, b)
    rhs = Fraction(1, dict(r3)[2 ** J])
    dyadic.append({"J": J, "product": str(prod), "1_over_r": str(rhs), "holds": prod == rhs})

# adjacent-k ratios
ratios = {}
for a, b in [(3, 4), (4, 5), (5, 6)]:
    da = dict(load_b(DATA / files[a]))
    db = dict(load_b(DATA / files[b]))
    ns = sorted(set(da) & set(db))
    samples = []
    for n in [20, 40, 60, 80, 100, 120, 140]:
        if n in da and n in db:
            samples.append({"N": n, "ratio": da[n] / db[n]})
    ratios[f"r{a}/r{b}"] = {
        "N_max": max(ns), "value_at_N_max": da[max(ns)] / db[max(ns)],
        "samples": samples,
    }

# two-limit Salem-Spencer counting model
alpha = math.log(2) / math.log(3)
salem = {
    "alpha": alpha,
    "ratio_at_3^t": 1.0,
    "ratio_at_2*3^t": 2 ** (1 - alpha),
    "note": "count(N)/N^alpha equals 1 at N=3^t and 2^(1-alpha) at N=2*3^t for every t; no constant C gives count(N) ~ C N^alpha.",
}

# ---------------------------------------------------------------------------
# bounded-difference table (re-run the verified codex certificates)
# ---------------------------------------------------------------------------
codex = ROOT / "erdos142-codex-computation" / "finite_range.py"
beta_rows = []
for D in range(1, 21):
    cached = OUT / f"beta3_D{D}.json"
    if cached.exists():
        try:
            obj = json.loads(cached.read_text(encoding="utf-8"))
            if obj.get("k") == 3 and obj.get("cutoff") == D:
                if obj.get("status") == "failed":
                    beta_rows.append({"D": D, "error": obj["error"],
                                      "diagnostic": obj["diagnostic"],
                                      "independent_bound": obj["independent_bound"]})
                    continue
                frac = Fraction(obj["density"])
                beta_rows.append({
                    "D": D, "beta": str(frac), "beta_float": float(frac),
                    "period": len(obj["periodic_word"]), "vertices": obj.get("vertices"),
                    "edges": obj.get("edges"),
                    "first_progression_step": obj.get("first_progression", {}).get("positive_step"),
                    "source": "cached certificate",
                })
                continue
        except Exception:
            pass
    if D <= 13 and codex.exists():
        cp = subprocess.run(
            [sys.executable, "-B", str(codex), "case", "--k", "3", "--cutoff", str(D)],
            cwd=str(codex.parent), capture_output=True, text=True, timeout=300,
        )
        if cp.returncode != 0:
            beta_rows.append({"D": D, "error": cp.stderr[-500:]})
            continue
        obj = json.loads(cp.stdout)
        frac = Fraction(obj["density"])
        beta_rows.append({
            "D": D, "beta": str(frac), "beta_float": float(frac),
            "period": len(obj["periodic_word"]), "vertices": obj.get("vertices"),
            "edges": obj.get("edges"),
            "first_progression_step": obj.get("first_progression", {}).get("positive_step"),
            "source": "fresh certificate",
        })
    else:
        beta_rows.append({"D": D, "error": "pending or failed (see beta_extension.log)"})

# Neon4's independent Rust/C++ result: the 8/27 plateau at D=19..26
# (source: lab/neon_plateau_replay/README.md; C++ verifier 14,273,328 vertices,
#  19,925,242 edges, 129 relaxation rounds; period-27 word
#  000001011010001000010000011, first progression at step 27).
neon_plateau = [
    {"D": D, "beta": "8/27", "beta_float": 8 / 27, "source": "Neon4 Rust solver + independent Rust verifier + C++ replay (lab/neon_plateau_replay)"}
    for D in range(19, 27)
]

# slow-variation ratios beta(2D)/beta(D)
by_D = {row["D"]: row for row in beta_rows if "beta" in row}
slow_variation = []
for D in range(1, 9):
    if D in by_D and 2 * D in by_D:
        ratio = Fraction(by_D[2 * D]["beta"]) / Fraction(by_D[D]["beta"])
        slow_variation.append({"D": D, "beta_D": by_D[D]["beta"], "beta_2D": by_D[2 * D]["beta"],
                               "ratio": str(ratio), "ratio_float": float(ratio)})

# state-space identity: |states(beta_3(D))| = I_3(2D)
state_identity = []
entropy_path = OUT / "entropy.json"
entropy_by_n = {}
if entropy_path.exists():
    try:
        entropy_by_n = {row["n"]: row["I3"] for row in json.loads(entropy_path.read_text(encoding="utf-8"))["rows"]}
    except Exception:
        entropy_by_n = {}
for row in beta_rows:
    if "beta" not in row:
        continue
    entry = {"D": row["D"], "automaton_states": row.get("vertices"), "I3_of_2D_claim": None}
    if entropy_by_n.get(2 * row["D"]) is not None:
        entry["I3_DFS"] = entropy_by_n[2 * row["D"]]
        entry["match"] = entropy_by_n[2 * row["D"]] == row.get("vertices")
    state_identity.append(entry)

# fits of log(1/beta) vs (log D)^p
fits = {}
fit_rows = [row for row in beta_rows if "beta_float" in row]
if len(fit_rows) >= 2:
    for p, label in [(1.0, "logD"), (0.5, "sqrt_logD"), (1/3, "logD_1_3"), (1/6, "logD_1_6")]:
        xs = [(math.log(row["D"])) ** p for row in fit_rows if row["D"] >= 2]
        ys = [math.log(1 / row["beta_float"]) for row in fit_rows if row["D"] >= 2]
        fits[label] = linfit(xs, ys)

# ---------------------------------------------------------------------------
# dedupe case study: 13 minimal sufficient families at density 4/9
# ---------------------------------------------------------------------------
minimal_sufficient = [
    (1, 2, 3, 4), (2, 4, 6, 8), (1, 3, 4, 5, 6), (1, 3, 4, 5, 7),
    (2, 3, 4, 5, 7), (1, 3, 4, 6, 7), (2, 3, 4, 6, 7), (1, 4, 5, 6, 7),
    (1, 2, 3, 5, 8), (2, 3, 5, 6, 8), (1, 2, 3, 7, 8), (2, 3, 5, 7, 8),
    (1, 2, 6, 7, 8),
]
maximal_insufficient = [
    (1, 2, 4, 5, 6), (2, 3, 4, 5, 6), (1, 2, 4, 6, 7), (2, 4, 5, 6, 7),
    (1, 3, 4, 5, 8), (2, 3, 4, 5, 8), (1, 2, 3, 6, 8), (1, 3, 4, 6, 8),
    (1, 2, 5, 6, 8), (1, 4, 5, 6, 8), (1, 3, 4, 7, 8), (2, 3, 4, 7, 8),
    (2, 3, 6, 7, 8), (1, 4, 6, 7, 8), (2, 5, 6, 7, 8), (1, 2, 3, 5, 6, 7),
    (1, 2, 4, 5, 7, 8), (1, 3, 5, 6, 7, 8), (3, 4, 5, 6, 7, 8),
]
dedupe = {
    "value": "4/9",
    "minimal_sufficient_count": len(minimal_sufficient),
    "maximal_insufficient_count": len(maximal_insufficient),
    "minimal_sufficient": [list(x) for x in minimal_sufficient],
    "maximal_insufficient": [list(x) for x in maximal_insufficient],
    "naive_merge_by_value": {
        "result": "one node '4/9'",
        "lost": f"{len(minimal_sufficient)} distinct minimal constraint families and their witnesses",
    },
    "correct_merge": {
        "key": "(host group, length regime, forbidden steps, normalization, error guarantee, witness/proof dependencies)",
        "result": f"{len(minimal_sufficient)} distinct claims sharing the value 4/9",
    },
    "dilates": [((1, 2, 3, 4), (2, 4, 6, 8))],
    "rule": "merge on identity of continuation, not on the number alone",
}

# ---------------------------------------------------------------------------
# write
# ---------------------------------------------------------------------------
results = {
    "generated_utc": "2026-11-29",
    "exact": exact,
    "defect_k3_selected": pre,
    "defect_k3_full": d3,
    "dyadic_identity": dyadic,
    "adjacent_k_ratios": ratios,
    "salem_spencer": salem,
    "beta3": beta_rows,
    "neon_plateau": neon_plateau,
    "beta3_fits": fits,
    "slow_variation": slow_variation,
    "state_identity": state_identity,
    "dedupe": dedupe,
}
(OUT / "results.json").write_text(json.dumps(results, indent=2), encoding="utf-8", newline="\n")

with (OUT / "beta3.csv").open("w", encoding="utf-8", newline="\n") as f:
    f.write("D,beta,beta_float,period,vertices,edges,first_progression_step\n")
    for row in beta_rows:
        if "beta" in row:
            f.write(f"{row['D']},{row['beta']},{row['beta_float']:.12f},{row['period']},{row.get('vertices')},{row.get('edges')},{row.get('first_progression_step')}\n")

lines = []
lines.append("# Lab summary — Erdős #142\n")
lines.append("Generated by `lab/analysis.py` on 2026-11-29.\n")
lines.append("## Exact values\n")
for k in [3, 4, 5, 6]:
    e = exact[k]
    lines.append(f"- k={k}: last N={e['last_N']}, r={e['last_value']}, {e['count']} terms; "
                 f"longest plateau {e['plateaus'][0]['start_N']}..{e['plateaus'][0]['start_N'] + e['plateaus'][0]['length'] - 1} "
                 f"(value {e['plateaus'][0]['value']}, {e['plateaus'][0]['length']} terms).")
lines.append("\n## Defect at selected N (k=3)\n")
lines.append("| N | r_3 | G=log(N/r) | G/sqrt(log N) | G/(log N)^(1/6) |")
lines.append("|---:|---:|---:|---:|---:|")
for row in pre:
    lines.append(f"| {row['N']} | {row['r3']} | {row['G']:.4f} | {row['G_over_sqrt_lnN']:.4f} | {row['G'] / (math.log(row['N']) ** (1/6)):.4f} |")
lines.append("\n## Adjacent-k ratios\n")
for key, val in ratios.items():
    lines.append(f"- {key}: value at N={val['N_max']} is {val['value_at_N_max']:.6f}; samples {val['samples']}.")
lines.append("\n## Two-limit Salem-Spencer model\n")
lines.append(f"- alpha=log_3 2={salem['alpha']:.6f}; ratio 1 at N=3^t, {salem['ratio_at_2*3^t']:.6f} at N=2*3^t; no single constant C.")
lines.append("\n## Bounded differences beta_3(D)\n")
lines.append("| D | beta | float | period | vertices | edges | first step |")
lines.append("|---:|---|---:|---:|---:|---:|---:|")
for row in beta_rows:
    if "beta" in row:
        lines.append(f"| {row['D']} | {row['beta']} | {row['beta_float']:.6f} | {row['period']} | {row.get('vertices')} | {row.get('edges')} | {row.get('first_progression_step')} |")
if fits:
    lines.append("\n### Fits of log(1/beta) vs (log D)^p\n")
    for label, fit in fits.items():
        lines.append(f"- {label}: slope={fit['slope']:.4f}, intercept={fit['intercept']:.4f}, R^2={fit['r2']:.4f} (n={fit['n']}).")
lines.append("\n## Dedupe case study\n")
lines.append(f"- {dedupe['minimal_sufficient_count']} minimal sufficient families share density 4/9; {dedupe['maximal_insufficient_count']} maximal insufficient families admit higher density.")
lines.append("- Naive merge by value collapses 13 distinct constraint families into one node; the correct key retains forbidden steps, witness, range, and proof dependencies.")
lines.append(f"- Dilates: {dedupe['dilates']}.")
lines.append("\n## Caveat\n")
lines.append("The exact values are a finite-size regime; they cannot discriminate between Behrend-type and Kelley–Meka-type growth. The D-flow fit is small-D only (D≤13) and is a signpost, not a proof.")
(OUT / "summary.md").write_text("\n".join(lines) + "\n", encoding="utf-8", newline="\n")

print(json.dumps({"exact": {str(k): {"last_N": exact[k]["last_N"], "last_value": exact[k]["last_value"]} for k in exact},
                  "pre": pre, "dyadic": dyadic, "ratios": ratios, "salem": salem,
                  "beta3": beta_rows, "fits": fits, "dedupe_counts": [len(minimal_sufficient), len(maximal_insufficient)]}, indent=2))
