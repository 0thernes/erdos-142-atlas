#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Grok seat: rigorous beta_3(D)-r_3 inequalities checked on the exact ladder, and plateau-only decay fits.
Inputs: grok-dossier/beta_ladder/ladder.json (D<=38, with max scores M), lab/BETA_DECAY.md values D=39..51 = 3/13
(Astra), opus-dossier/data/b003002.txt (r_3(n), n<=211).  Standard library only."""
import json, math
from fractions import Fraction as F
from pathlib import Path
R = Path(__file__).resolve().parents[1] if (Path(__file__).resolve().parents[1] / "AGENTS.md").exists() else Path(".")
rows = json.loads((R / "grok-dossier/beta_ladder/ladder.json").read_text())["rows"]
beta = {r["D"]: F(r["beta"]) for r in rows}; M = {r["D"]: r["max_score"] for r in rows}
for D in range(39, 52): beta[D] = F(3, 13)          # Astra 104d037/4ed208d, not re-certified here
r3 = {}
for ln in (R / "opus-dossier/data/b003002.txt").read_text().split("\n"):
    p = ln.split()
    if len(p) == 2 and p[0].isdigit(): r3[int(p[0])] = int(p[1])
out = {"sandwich": [], "finite_cert": [], "fits": {}}
# (I) sandwich  max_n r3(n)/(n+D) <= beta_3(D) <= min_{m<=2D+1} r3(m)/m
for D in sorted(beta):
    lo = max(F(r3[n], n + D) for n in range(1, 212))
    hi = min(F(r3[m], m) for m in range(1, 2 * D + 2))
    assert lo <= beta[D] <= hi, D
    out["sandwich"].append({"D": D, "lower": str(lo), "beta": str(beta[D]), "upper": str(hi),
                            "lower_tight": lo == beta[D], "upper_tight": hi == beta[D]})
# (II) finite certificate  r3(n) <= floor((p n + M)/q)  for all n; record where it is tight
for D in sorted(M):
    p, q = beta[D].numerator, beta[D].denominator
    tight = [n for n in range(1, 212) if (p * n + M[D]) // q == r3[n]]
    assert all((p * n + M[D]) // q >= r3[n] for n in range(1, 212))
    out["finite_cert"].append({"D": D, "p/q": f"{p}/{q}", "M": M[D], "tight_n": tight[:12], "n_tight": len(tight)})
# (III) fits on plateau starts only (one point per distinct value): G = log(1/beta) = c*(log D)^g + b
pts = []; prev = None
for D in sorted(beta):
    if beta[D] != prev and D >= 2: pts.append((D, math.log(1 / beta[D])))
    prev = beta[D]
def lsq(xs, ys):
    n = len(xs); mx = sum(xs) / n; my = sum(ys) / n
    sxx = sum((x - mx) ** 2 for x in xs); sxy = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    c = sxy / sxx; b = my - c * mx; rss = sum((y - c * x - b) ** 2 for x, y in zip(xs, ys))
    return c, b, rss
ys = [g for _, g in pts]
for name, f in [("sqrt(log D) [Behrend shape]", lambda D: math.sqrt(math.log(D))),
                ("log D [power law]", math.log), ("(log D)^(1/6) [Raghavan upper shape]", lambda D: math.log(D) ** (1 / 6)),
                ("loglog D", lambda D: math.log(math.log(D)) if D > 2 else float("nan"))]:
    P = [(f(D), g) for D, g in pts if not math.isnan(f(D))]
    c, b, rss = lsq([x for x, _ in P], [y for _, y in P])
    out["fits"][name] = {"c": round(c, 4), "b": round(b, 4), "rss": round(rss, 5), "n": len(P)}
best = min(((rss, g) for g in [i / 100 for i in range(5, 151)]
            for rss in [lsq([math.log(D) ** g for D, _ in pts], ys)[2]]))
out["fits"]["free exponent g in (log D)^g"] = {"g_best": best[1], "rss": round(best[0], 5), "n": len(pts)}
out["plateau_points"] = [(D, round(g, 4)) for D, g in pts]
print(json.dumps(out, indent=1))
