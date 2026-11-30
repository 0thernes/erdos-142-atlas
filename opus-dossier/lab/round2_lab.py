"""Round-2 lab: natural-density no-go for the sparse-defect theorem (DOSSIER O1 / N02).

The ramp countermodel of RESEARCH_ROUTES.md / ATLAS.md sec. 9:
    Phi(t) = a((1+t)^g - 1) + b * sum_{i>=1} min(1, max(0, t - 2^i)),   U(n) = ceil(n exp(-Phi(log n)))
We check (numerical_approximation, float64):
  R1  monotone, increments <= 1 for n <= NMAX; subadditivity on all pairs m,n <= PAIR and on random pairs;
  R2  the eps-bad doubling set B = {n : U(2n) <= (2-eps) U(n)} has
        - logarithmic density -> 0  (consistent with the sparse-defect theorem, which only uses
          subadditivity and the deficit bound), but
        - UPPER NATURAL DENSITY bounded away from 0 (approx 0.65 at X ~ 1.96 e^{2^i}).
  So "log density zero" in O1 cannot be upgraded to "natural density zero" from the elementary
  properties alone.
Run:  uv run --no-project --with numpy python round2_lab.py
"""

from __future__ import annotations

import json
import math
from pathlib import Path

import numpy as np

A, G, B = 0.3, 0.5, 0.5          # a*g + b = 0.65 < 1
EPS = 0.3
HERE = Path(__file__).resolve().parent


def phi(t):
    t = np.asarray(t, dtype=np.float64)
    out = A * ((1.0 + t) ** G - 1.0)
    i = 1
    while 2 ** i < 40:
        out = out + B * np.clip(t - 2 ** i, 0.0, 1.0)
        i += 1
    return out


def U(n):
    n = np.asarray(n, dtype=np.float64)
    return np.ceil(n * np.exp(-phi(np.log(n)))).astype(np.int64)


def r1_elementary(nmax=4_000_000, pair=2500, random_pairs=2_000_000, seed=1):
    n = np.arange(1, nmax + 1)
    u = U(n)
    inc = np.diff(u)
    mono_ok = bool((inc >= 0).all() and (inc <= 1).all())
    # all pairs m <= n <= pair with m + n <= nmax
    uu = np.concatenate([[0], u])
    worst = 0
    for m in range(1, pair + 1):
        nn = np.arange(m, pair + 1)
        viol = uu[m + nn] - uu[m] - uu[nn]
        worst = max(worst, int(viol.max()))
    rng = np.random.default_rng(seed)
    m = rng.integers(1, nmax // 2, random_pairs)
    k = rng.integers(1, nmax // 2, random_pairs)
    rviol = int((uu[m + k] - uu[m] - uu[k]).max())
    return {"monotone_and_increments_le_1": mono_ok, "n_checked": nmax,
            "max_subadditivity_violation_all_pairs<=%d" % pair: worst,
            "max_subadditivity_violation_random_pairs": rviol}


def r2_densities():
    rows = []
    for i in (3, 4):                      # ramps at t = 8 (n ~ 3e3) and t = 16 (n ~ 9e6)
        for x_factor in (0.5, 1.0, 1.96, 3.0, 8.0):
            X = int(x_factor * math.exp(2 ** i))
            n = np.arange(1, X + 1)
            bad = U(2 * n) <= (2 - EPS) * U(n)
            nat = float(bad.mean())
            w = 1.0 / n
            logd = float((w * bad).sum() / w.sum())
            rows.append({"ramp_t": 2 ** i, "X": X, "X/e^{2^i}": x_factor,
                         "natural_density_of_bad": round(nat, 4),
                         "log_density_of_bad": round(logd, 4)})
    return rows


def predicted_upper_natural_density():
    # bad iff overlap of [t, t+ln2] with the ramp [2^i, 2^i+1] >= ln(1/(1-eps/2))/b (large t)
    need = math.log(1 / (1 - EPS / 2)) / B
    lo = -(math.log(2) - need)          # t - 2^i >= lo
    hi = 1 - need                        # t - 2^i <= hi
    return {"overlap_needed": need, "t_window_rel": [lo, hi],
            "n_window_rel": [math.exp(lo), math.exp(hi)],
            "upper_natural_density_pred": 1 - math.exp(lo) / math.exp(hi)}


def main():
    res = {"params": {"a": A, "gamma": G, "b": B, "eps": EPS},
           "R1_elementary_properties": r1_elementary(),
           "R2_bad_set_densities": r2_densities(),
           "R2_prediction": predicted_upper_natural_density(),
           "label": "numerical_approximation (float64); analytic prediction in DOSSIER_ROUND2 N02"}
    (HERE / "round2_results.json").write_text(json.dumps(res, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(res, indent=2))


if __name__ == "__main__":
    main()
