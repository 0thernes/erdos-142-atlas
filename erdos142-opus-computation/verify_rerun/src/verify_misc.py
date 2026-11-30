"""verify_misc.py (verifier-written): independent recomputation of the inductive fits, the
structure statistics and the uncanny-valley numbers, from the b-files and from scratch.
"""
import csv
import json
import math
import os

import mpmath as mp
import numpy as np
from scipy.optimize import curve_fit

HERE = os.path.dirname(os.path.abspath(__file__))
VR = os.path.dirname(HERE)
ROOT = os.path.dirname(VR)
RES = os.path.join(ROOT, "results")
OEIS = os.path.join(ROOT, "data", "oeis")
OUT = os.path.join(VR, "out")
out = {}


def bf(fn):
    d = {}
    for line in open(os.path.join(OEIS, fn)):
        p = line.split()
        if len(p) == 2:
            d[int(p[0])] = int(p[1])
    d[0] = 0
    return d


R = {3: bf("b003002.txt"), 4: bf("b003003.txt"), 5: bf("b003004.txt"), 6: bf("b003005.txt")}

# ---------- inductive: my own fits ----------
fits = {}
for k in (3, 4, 5):
    r = R[k]
    N = np.array([n for n in sorted(r) if n >= 10], float)
    rv = np.array([r[int(n)] for n in N], float)
    x = np.log(N)
    L = np.log(N / rv)
    f = {}
    basis = {"sqrt": np.sqrt(x), "loglog": np.log(x), "ln19": x ** (1 / 9), "ln": x}
    f["corr"] = {a + "|" + b: round(float(np.corrcoef(basis[a], basis[b])[0, 1]), 6)
                 for a in basis for b in basis if a < b}
    XA = np.column_stack([np.sqrt(x), np.log(x), np.ones_like(x)])
    f["condA"] = float(np.linalg.cond(XA))

    def lin(X, y):
        b = np.linalg.lstsq(X, y, rcond=None)[0]
        return b, float(np.sqrt(np.mean((y - X @ b) ** 2)))
    models = {
        "A": lambda xx: np.column_stack([np.sqrt(xx), np.log(xx), np.ones_like(xx)]),
        "A0": lambda xx: np.column_stack([np.sqrt(xx), np.ones_like(xx)]),
        "C": lambda xx: np.column_stack([xx, np.ones_like(xx)]),
        "K": lambda xx: np.column_stack([xx ** (1 / 9), np.ones_like(xx)]),
        "R": lambda xx: np.column_stack([np.log(xx), np.ones_like(xx)]),
    }
    tr = N <= 10 + 0.8 * (N.max() - 10)
    te = ~tr
    for name, mk in models.items():
        b, rms = lin(mk(x), L)
        bt, _ = lin(mk(x[tr]), L[tr])
        err = L[te] - mk(x[te]) @ bt
        f[name] = {"params": [round(float(v), 4) for v in b], "rms": round(rms, 4),
                   "oos_rmse": round(float(np.sqrt(np.mean(err ** 2))), 4), "oos_bias": round(float(err.mean()), 4)}
    p, _ = curve_fit(lambda xx, a, th: a * xx ** th, x, L, p0=[0.5, 0.5], maxfev=20000)
    pt, _ = curve_fit(lambda xx, a, th: a * xx ** th, x[tr], L[tr], p0=[0.5, 0.5], maxfev=20000)
    err = L[te] - pt[0] * x[te] ** pt[1]
    f["B"] = {"params": [round(float(v), 4) for v in p], "rms": round(float(np.sqrt(np.mean((L - p[0] * x ** p[1]) ** 2))), 4),
              "oos_rmse": round(float(np.sqrt(np.mean(err ** 2))), 4), "oos_bias": round(float(err.mean()), 4)}
    SZ = 1 - math.log(2) / math.log(3)
    bb = float(np.mean(L - SZ * x))
    btr = float(np.mean(L[tr] - SZ * x[tr]))
    err = L[te] - (SZ * x[te] + btr)
    f["C3"] = {"params": [round(bb, 4)], "rms": round(float(np.sqrt(np.mean((L - SZ * x - bb) ** 2))), 4),
               "oos_rmse": round(float(np.sqrt(np.mean(err ** 2))), 4), "oos_bias": round(float(err.mean()), 4)}
    # extrapolation of model B and R/K vs constructions
    f["B_L_at_1e12"] = round(float(p[0] * (12 * math.log(10)) ** p[1]), 3)
    f["B_log10r_at_1e10000"] = round(float((10000 * math.log(10) - p[0] * (10000 * math.log(10)) ** p[1]) / math.log(10)), 1)
    # lnL/lnlnN sign change and first N with L>1
    allN = sorted(n for n in r if n >= 3)
    neg = [n for n in allN if math.log(n / r[n]) < 1]
    f["last_N_with_L<1"] = max(neg) if neg else None
    f["first_N_with_L>1"] = min((n for n in allN if math.log(n / r[n]) > 1), default=None)
    f["L_over_sqrtlnN_at_10_and_max"] = [round(math.log(10 / r[10]) / math.sqrt(math.log(10)), 4),
                                         round(math.log(max(r) / r[max(r)]) / math.sqrt(math.log(max(r))), 4)]
    fits[k] = f
out["fits_independent"] = fits
# local exponent spread (model C over windows) -> exponent 1 - a
t3 = {}
for row in csv.DictReader(open(os.path.join(RES, "k3_inductive_table.csv"))):
    n = int(row["N"])
    if n in (10, 14, 41, 100, 122, 150, 193, 211):
        t3[n] = {kk: (round(float(v), 4) if v not in ("",) else v) for kk, v in row.items()}
out["k3_table_rows"] = t3

# ---------- structure, from scratch ----------
st = {}
for k in (3, 4, 5):
    r = R[k]
    nmax = max(r)
    pairs = 0
    viol = 0
    hist = {}
    tight2 = []
    for n in range(2, nmax + 1):
        t = False
        for m in range(1, n // 2 + 1):
            s = r[m] + r[n - m] - r[n]
            pairs += 1
            viol += s < 0
            hist[s] = hist.get(s, 0) + 1
            if s == 0 and m >= 2:
                t = True
        if t:
            tight2.append(n)
    mode = max(hist, key=lambda s: hist[s])
    tot = sum(hist.values())
    c = 0
    med = None
    for s in sorted(hist):
        c += hist[s]
        if c >= tot / 2:
            med = s
            break
    st[k] = {"pairs": pairs, "violations": viol, "slack_mode": mode, "slack_median": med, "tight0": hist.get(0),
             "slack_max": max(hist), "tight_split_m>=2": tight2 if k == 3 else len(tight2),
             "doubling_exact": [n for n in range(1, nmax // 2 + 1) if r[2 * n] == 2 * r[n]],
             "max_doubling_defect": max(2 * r[n] - r[2 * n] for n in range(1, nmax // 2 + 1))}
    if k == 5:
        st[k]["r5_50"] = r[50]
        st[k]["r5_94"] = r[94]
st["chain_ok_to"] = max(n for n in range(1, 116) if all(R[3][m] <= R[4][m] <= R[5][m] <= R[6][m] for m in range(1, n + 1)))
st["k6_increments_ok"] = all(R[6][n + 1] - R[6][n] in (0, 1) for n in range(0, max(R[6])))
out["structure_independent"] = st

# product exponent from scratch
best = sorted(((math.log(v) / math.log(2 * n - 1), n, v) for n, v in R[3].items() if n >= 2), reverse=True)[:7]
out["product_exponent_top"] = [(n, v, round(e, 6)) for e, n, v in best]
b4 = max(((math.log(v) / math.log(2 * n - 1), n, v) for n, v in R[4].items() if n >= 2))
out["product_exponent_k4"] = b4

# ---------- uncanny: independent recomputation ----------
mp.mp.dps = 40
U = {}
LN2 = mp.log(2)
for e in (10, 100, 1000, 10000):
    lnN = e * mp.log(10)
    ll = mp.log(lnN)
    log2N = lnN / LN2
    # exact digit counts with an independent counter: numbers 0..N-1 whose base-B digits lie in S
    def cnt(Nn, B, S):
        ds = []
        x = Nn - 1
        while x:
            ds.append(x % B)
            x //= B
        ds.reverse()
        tot = 0
        for i, dgt in enumerate(ds):
            tot += sum(1 for s in S if s < dgt) * len(S) ** (len(ds) - 1 - i)
            if dgt not in S:
                return tot
        return tot + 1
    Nn = 10 ** e
    U[e] = {
        "base3": float(lnN - mp.log(cnt(Nn, 3, {0, 1}))),
        "base5_0123": float(lnN - mp.log(cnt(Nn, 5, {0, 1, 2, 3}))),
        "behrend_form": float(2 * mp.sqrt(2 * LN2 * lnN)),
        "EHPS_form": float(2 * mp.sqrt(mp.log(mp.mpf(24) / 7)) * mp.sqrt(lnN)),
        "OBryant_k3": float(2 * mp.sqrt(2 * LN2 * lnN) - mp.log(mp.sqrt(360) / (mp.e * mp.pi ** 1.5)) - mp.log(2 * log2N) / 4),
        "OBryant_k4_C1": float(2 * mp.sqrt(2) * mp.sqrt(log2N) * LN2 - mp.log(log2N) / 4),
        "OBryant_k5_C1": float(6 * mp.cbrt(log2N) * LN2 - mp.log(log2N) / 6),
        "roth": float(mp.log(ll)), "BS2020": float(ll), "KM_c1": float(lnN ** (mp.mpf(1) / 12)),
        "BS2023_c1": float(lnN ** (mp.mpf(1) / 9)), "Raghavan_c1": float(lnN ** (mp.mpf(1) / 6) / ll),
        "LSS_c1": float(ll),
    }
    # k=4 product construction from the 48-element set in [0,106], base 213
    d = 0
    while (213 ** (d + 1) - 1) // 2 <= Nn - 1:
        d += 1
    U[e]["k4_product"] = float(lnN - d * mp.log(48))
    lo3 = min(U[e]["base3"], U[e]["EHPS_form"], U[e]["OBryant_k3"])
    U[e]["k3_gap_vs_BS2020"] = float(lo3 - ll)
    U[e]["k3_gap_log10"] = float((lo3 - ll) / mp.log(10))
    lo5 = min(U[e]["base5_0123"], U[e]["OBryant_k5_C1"], U[e]["EHPS_form"])
    U[e]["k5_gap_vs_LSS1"] = float(lo5 - ll)
    lo4 = min(U[e]["k4_product"], U[e]["OBryant_k4_C1"], U[e]["EHPS_form"])
    U[e]["k4_gap_vs_GT1"] = float(lo4 - ll)
out["uncanny_independent"] = U


def root_bisect(f, a, b):
    fa = f(a)
    for _ in range(200):
        m = (a + b) / 2
        fm = f(m)
        if (fm > 0) == (fa > 0):
            a, fa = m, fm
        else:
            b = m
    return (a + b) / 2


lnln10 = mp.log(mp.log(10))
cr = {}
for c in (mp.mpf(1), mp.mpf("0.1"), mp.mpf("0.01")):
    # large root of c e^{x/9} = x ; bracket [20, 400]
    x9 = root_bisect(lambda x: c * mp.e ** (x / 9) - x, mp.mpf(12), mp.mpf(400))
    x12 = root_bisect(lambda x: c * mp.e ** (x / 12) - x, mp.mpf(20), mp.mpf(600))
    cr[str(c)] = {"BS2023_vs_lnN^-1": float((x9 - lnln10) / mp.log(10)), "KM_vs_lnN^-1": float((x12 - lnln10) / mp.log(10)),
                  "KM_r<N/2_log10N": float((LN2 / c) ** 12 / mp.log(10))}
x18 = root_bisect(lambda x: mp.e ** (x / 18) - x, mp.mpf(10), mp.mpf(400))
cr["Raghavan_vs_BS2023"] = float((x18 - lnln10) / mp.log(10))
y = (6 / (2 * mp.sqrt(mp.log(mp.mpf(24) / 7) / LN2))) ** 6
cr["OBryant5_vs_EHPS_log10N"] = float(y * LN2 / mp.log(10))
cr["LSS_c_max_at_1e10"] = float(mp.log(U[10]["base5_0123"]) / mp.log(mp.log(10 * mp.log(10))))
cr["gowers_log10"] = float(-(2 ** 14) * LN2 / mp.log(10))
out["crossovers_independent"] = cr
json.dump(out, open(os.path.join(OUT, "verify_misc.json"), "w"), indent=1, default=str)
print(json.dumps(out, indent=1, default=str))
