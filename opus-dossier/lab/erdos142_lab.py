"""Erdos #142 independent computational lab (opus-dossier).

Every computation here is EXACT integer / Fraction arithmetic unless a function
name ends in `_numerical`, in which case it is a float64 numerical_approximation.

Experiments
  E1  independent exact solver for r_k(N) (bitmask branch & bound) vs OEIS b-files
  E2  subadditivity r(M+N) <= r(M)+r(N) on all OEIS data (sanity / data audit)
  E3  doubling ratios r(2N)/r(N) and doubling defects
  E4  exact dyadic telescoping identity  prod_{j<J} 2 r(2^j)/r(2^{j+1}) = 2^J / r(2^J)
  E5  log-density of "eps-bad doubling" N in the data range
  E6  Salem-Spencer / greedy (base-3 digits {0,1}) set: log-periodic oscillation
  E7  consecutive-k ratios r_k(N)/r_{k+1}(N) in the data range
  E8  Behrend construction sizes, optimised over integer parameters (numerical)
  E9  pre-asymptotic blindspot: what N=211 data can and cannot discriminate

Run:  uv run --no-project --with numpy python erdos142_lab.py
"""

from __future__ import annotations

import json
import math
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
DATA = HERE.parent / "data"
OUT = HERE / "lab_results.json"


# ----------------------------------------------------------------------------
# data loading
# ----------------------------------------------------------------------------
def load_bfile(name: str) -> dict[int, int]:
    table = {}
    for line in (DATA / name).read_text(encoding="utf-8").splitlines():
        line = line.strip()
        if not line or line.startswith("#"):
            continue
        n, a = line.split()[:2]
        table[int(n)] = int(a)
    table.setdefault(0, 0)
    return table


OEIS = {
    3: load_bfile("b003002.txt"),
    4: load_bfile("b003003.txt"),
    5: load_bfile("b003004.txt"),
    6: load_bfile("b003005.txt"),
}


# ----------------------------------------------------------------------------
# E1  independent exact solver
# ----------------------------------------------------------------------------
def exact_r(k: int, n: int, caps: dict[int, int]) -> int:
    """Max |A|, A subset of {0..n-1}, no nontrivial k-AP.

    Elements are added in increasing order; when x is added we only need to
    check progressions whose LARGEST term is x.  Pruning uses r(len) for every
    shorter suffix (translation invariance), computed earlier and passed in.
    """
    best = 0
    # for each x, list of masks of the k-1 earlier terms of an AP ending at x
    pred = [
        [sum(1 << (x - i * d) for i in range(1, k)) for d in range(1, x // (k - 1) + 1)]
        for x in range(n)
    ]

    def rec(mask: int, x: int, size: int) -> None:
        nonlocal best
        if size > best:
            best = size
        for site in range(x, n):
            if size + caps[n - site] <= best:
                return
            if all(mask & p != p for p in pred[site]):
                rec(mask | (1 << site), site + 1, size + 1)

    rec(0, 0, 0)
    return best


def e1_independent_oracle(limits=None):
    limits = limits or {3: 58, 4: 40, 5: 34, 6: 30}
    report = {}
    for k, nmax in limits.items():
        caps = {0: 0}
        mismatches = []
        for n in range(1, nmax + 1):
            caps[n] = n  # provisional trivial cap for the root itself
            caps[n] = exact_r(k, n, caps)
            if OEIS[k].get(n) is not None and OEIS[k][n] != caps[n]:
                mismatches.append((n, caps[n], OEIS[k][n]))
        report[k] = {"checked_up_to": nmax, "mismatches": mismatches,
                     "values": [caps[n] for n in range(1, nmax + 1)]}
    return report


# ----------------------------------------------------------------------------
# E2  subadditivity audit
# ----------------------------------------------------------------------------
def e2_subadditivity():
    out = {}
    for k, r in OEIS.items():
        top = max(r)
        violations = [(m, n) for m in range(1, top + 1) for n in range(m, top + 1 - m)
                      if r[m + n] > r[m] + r[n]]
        lipschitz = [n for n in range(1, top + 1) if not (0 <= r[n] - r[n - 1] <= 1)]
        out[k] = {"N_max": top, "subadditivity_violations": violations[:10],
                  "n_violations": len(violations), "lipschitz_violations": lipschitz}
    return out


# ----------------------------------------------------------------------------
# E3  doubling ratios
# ----------------------------------------------------------------------------
def e3_doubling():
    out = {}
    for k, r in OEIS.items():
        top = max(r) // 2
        ratios = [(n, Fraction(r[2 * n], r[n])) for n in range(1, top + 1) if r[n] > 0]
        exact_double = [n for n, q in ratios if q == 2]
        worst = min(ratios, key=lambda t: t[1])
        tail = ratios[len(ratios) // 2:]
        out[k] = {
            "N_range": [1, top],
            "count_exact_doubling": len(exact_double),
            "exact_doubling_N": exact_double,
            "min_ratio": [worst[0], str(worst[1]), float(worst[1])],
            "min_ratio_upper_half": [min(tail, key=lambda t: t[1])[0],
                                     float(min(tail, key=lambda t: t[1])[1])],
            "mean_ratio_upper_half": float(sum(q for _, q in tail) / len(tail)),
            "max_ratio_ever": float(max(q for _, q in ratios)),
        }
    return out


# ----------------------------------------------------------------------------
# E4  exact dyadic telescoping identity
# ----------------------------------------------------------------------------
def e4_dyadic_identity():
    out = {}
    for k, r in OEIS.items():
        J = int(math.log2(max(r)))
        prod = Fraction(1)
        rows = []
        for j in range(J):
            factor = Fraction(2 * r[2 ** j], r[2 ** (j + 1)])
            assert factor >= 1, "subadditivity would be violated"
            prod *= factor
            rows.append({"j": j, "r(2^j)": r[2 ** j], "r(2^{j+1})": r[2 ** (j + 1)],
                         "defect_factor": str(factor),
                         "defect_log": math.log(factor)})
        rhs = Fraction(2 ** J, r[2 ** J])
        out[k] = {"J": J, "identity_holds_exactly": prod == rhs, "product": str(prod),
                  "rhs_2^J_over_r": str(rhs), "theta=log(2^J/r(2^J))": math.log(rhs),
                  "rows": rows}
    return out


# ----------------------------------------------------------------------------
# E5  log-density of eps-bad doubling
# ----------------------------------------------------------------------------
def e5_bad_log_density():
    out = {}
    for k, r in OEIS.items():
        top = max(r) // 2
        res = {}
        H = sum(Fraction(1, n) for n in range(1, top + 1))
        for eps in (Fraction(1, 2), Fraction(1, 4), Fraction(1, 10)):
            bad = [n for n in range(1, top + 1) if r[2 * n] <= (2 - eps) * r[n]]
            res[str(eps)] = {"n_bad": len(bad),
                             "log_density": float(sum(Fraction(1, n) for n in bad) / H),
                             "largest_bad_N": max(bad) if bad else None}
        out[k] = res
    return out


# ----------------------------------------------------------------------------
# E6  greedy / Salem-Spencer base-3 set: no asymptotic formula C*N^alpha
# ----------------------------------------------------------------------------
def count_digits01_below(n: int) -> int:
    """#{0 <= m < n : base-3 digits of m all in {0,1}}  (exact, digit DP)."""
    digits = []
    while n:
        digits.append(n % 3)
        n //= 3
    digits.reverse()
    total, L = 0, len(digits)
    for i, dgt in enumerate(digits):
        rest = L - i - 1
        if dgt == 0:
            continue
        total += 2 ** rest  # choose 0 here, anything in {0,1} after
        if dgt == 1:
            continue
        total += 2 ** rest  # choose 1 here (dgt == 2)
        return total
    return total


def e6_salem_spencer_oscillation_numerical():
    alpha = math.log(2) / math.log(3)
    pts = []
    for j in range(8, 22):
        for frac in [x / 40 for x in range(41)]:
            n = int(round(3 ** (j + frac)))
            pts.append((j + frac, count_digits01_below(n) / n ** alpha))
    vals = [v for _, v in pts]
    # exact witnesses of the two accumulation values
    j = 30
    exact_low = Fraction(count_digits01_below(3 ** j), 2 ** j)               # = 1
    exact_high = Fraction(count_digits01_below(2 * 3 ** j), 2 ** (j + 1))    # = 1
    return {
        "alpha=log3(2)": alpha,
        "liminf_estimate": min(vals), "limsup_estimate": max(vals),
        "exact_check_count(3^30)=2^30": exact_low == 1,
        "exact_check_count(2*3^30)=2^31": exact_high == 1,
        "closed_form_ratio_at_2*3^j": 2 ** (1 - alpha),
        "note": "count(N)/N^alpha equals exactly 1 at N=3^j and exactly 2^(1-alpha)~1.2915 "
                "at N=2*3^j for every j (two distinct subsequential limits), so no constant "
                "C gives count(N) ~ C N^alpha. The grid limsup (~1.54) is larger still.",
    }


# ----------------------------------------------------------------------------
# E7  consecutive-k ratios
# ----------------------------------------------------------------------------
def e7_k_ratios():
    out = {}
    for k in (3, 4, 5):
        a, b = OEIS[k], OEIS[k + 1]
        top = min(max(a), max(b))
        series = [(n, a[n] / b[n]) for n in range(1, top + 1)]
        out[f"r{k}/r{k+1}"] = {"N_max": top,
                               "value_at_N_max": series[-1][1],
                               "min": min(v for _, v in series),
                               "samples": [(n, round(v, 4)) for n, v in series if n % 20 == 0]}
    return out


# ----------------------------------------------------------------------------
# E8  Behrend construction (numerical_approximation)
# ----------------------------------------------------------------------------
def e8_behrend_numerical(log10_max=10.0, max_degree=1_500_000):
    import numpy as np

    best_for = {}  # (d, m) -> max sphere count
    for d in range(2, 16):
        m = 2
        while True:
            span = (2 * m - 1) ** d
            if span > 10 ** log10_max or d * (m - 1) ** 2 > max_degree:
                break
            base = np.zeros((m - 1) ** 2 + 1)
            base[[x * x for x in range(m)]] = 1.0
            poly = np.array([1.0])
            for _ in range(d):
                size = len(poly) + len(base) - 1
                nfft = 1 << (size - 1).bit_length()
                poly = np.fft.irfft(np.fft.rfft(poly, nfft) * np.fft.rfft(base, nfft), nfft)[:size]
            best_for[(d, m)] = (span, float(np.rint(poly).max()))
            m += 1 if m < 40 else max(1, m // 20)
    grid = [10 ** (3 + 7 * i / 140) for i in range(141)]
    rows = []
    c0 = 2 * math.sqrt(2 * math.log(2))
    for N in grid:
        cands = [(cnt, d, m) for (d, m), (span, cnt) in best_for.items() if span <= N]
        cnt, d, m = max(cands)
        norm = cnt / (N * math.exp(-c0 * math.sqrt(math.log(N))))
        rows.append({"log10N": round(math.log10(N), 3), "B(N)": cnt, "d": d, "m": m,
                     "B/N": cnt / N, "B / (N exp(-2sqrt(2ln2) sqrt(lnN)))": norm})
    norms = [r["B / (N exp(-2sqrt(2ln2) sqrt(lnN)))"] for r in rows]
    local_max = sum(1 for i in range(1, len(norms) - 1) if norms[i] > norms[i - 1] and norms[i] > norms[i + 1])
    return {"label": "numerical_approximation (float64 FFT sphere counts)",
            "parameter_pairs_scanned": len(best_for),
            "normalised_min": min(norms), "normalised_max": max(norms),
            "local_maxima_in_normalised_curve": local_max,
            "rows_every_10th": rows[::10]}


# ----------------------------------------------------------------------------
# E9  pre-asymptotic blindspot
# ----------------------------------------------------------------------------
def e9_preasymptotic_numerical():
    r = OEIS[3]
    out = []
    for n in (16, 32, 64, 128, 211):
        theta = math.log(n / r[n])
        out.append({"N": n, "r3": r[n], "theta=ln(N/r)": theta,
                    "sqrt(lnN)": math.sqrt(math.log(n)),
                    "(lnN)^(1/6)": math.log(n) ** (1 / 6),
                    "theta/sqrt(lnN)": theta / math.sqrt(math.log(n))})
    return {"rows": out,
            "comment": "At N<=211, sqrt(lnN) ranges over [1.66, 2.31] and (lnN)^(1/6) over "
                       "[1.18, 1.32]; any exponent in (0,1) fits after choosing a constant. "
                       "Exact small-N data cannot discriminate between Behrend-type and "
                       "Kelley-Meka-type growth."}


def e10_step_bounded_sandwich():
    """Check  r_k(D)/(2D) <= max_M r_k(M)/(M+D) <= delta_k(D) <= r_k((k-1)D+1)/((k-1)D+1)
    against the 24 Codex certificates (delta_k(D) = exact max density of an infinite
    word with no k-AP of step <= D).  Proof of the sandwich is in DOSSIER section 7.
    """
    cert = json.loads((HERE.parents[1] / "erdos142-codex-computation" / "certificates.json")
                      .read_text(encoding="utf-8"))
    rows, ok = [], True
    for c in cert:
        k, D, delta = c["k"], c["cutoff"], Fraction(c["density"])
        r = OEIS[k]
        L = (k - 1) * D + 1
        lower_simple = Fraction(r[D], 2 * D)
        lower_best = max(Fraction(r[M], M + D) for M in range(1, max(r) + 1))
        upper = Fraction(r[L], L)
        good = lower_simple <= lower_best <= delta <= upper
        ok &= good
        rows.append({"k": k, "D": D, "delta": str(delta), "lower_simple": str(lower_simple),
                     "lower_best_M": str(lower_best), "upper": str(upper), "holds": good})
    return {"all_hold": ok, "rows": rows}


def main():
    results = {
        "E1_independent_oracle": e1_independent_oracle(),
        "E2_subadditivity": e2_subadditivity(),
        "E3_doubling": e3_doubling(),
        "E4_dyadic_identity": e4_dyadic_identity(),
        "E5_bad_log_density": e5_bad_log_density(),
        "E6_salem_spencer_numerical": e6_salem_spencer_oscillation_numerical(),
        "E7_k_ratios": e7_k_ratios(),
        "E8_behrend_numerical": e8_behrend_numerical(),
        "E9_preasymptotic_numerical": e9_preasymptotic_numerical(),
        "E10_step_bounded_sandwich": e10_step_bounded_sandwich(),
    }
    OUT.write_text(json.dumps(results, indent=2, default=str) + "\n", encoding="utf-8")
    for key, val in results.items():
        print("=" * 30, key)
        s = json.dumps(val, default=str)
        print(s[:1500] + (" ..." if len(s) > 1500 else ""))


if __name__ == "__main__":
    main()
