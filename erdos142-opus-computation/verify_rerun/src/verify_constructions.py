"""verify_constructions.py (verifier-written).
Brute-force / independent checks of the counting code in constructions.py (a byte-identical
copy in this folder is imported for its functions only; its main() is not run):
  1. base3_count vs enumeration (all N <= 3000, random N <= 2e5) and greedy == base-3 (N <= 20000)
  2. behrend_count (digit DP) vs brute enumeration, every m, both bases, many N <= 20000
  3. behrend_count vs an independent meet-in-the-middle count at the large-N table points
  4. table numbers quoted in the notes (10^3 .. 10^18), crossover bracket, staircase ratios
  5. rigorous 'no earlier win' check on a geometric grid (both counts are non-decreasing in N)
  6. wider m-range scan (is the best m inside the 3x-heuristic window?)
"""
import json
import math
import os
import random
import sys
import time
from collections import Counter

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import constructions as C  # noqa: E402  (copy of the code under test)

OUT = os.path.join(os.path.dirname(HERE), "out")
res = {}
t0 = time.time()
cache = {}


def digits(x, B):
    out = []
    while x:
        out.append(x % B)
        x //= B
    return out or [0]


# 1. base-3
bad = []
cnt = 0
for N in range(0, 3001):
    if N >= 1 and all(c != 2 for c in digits(N - 1, 3)):
        cnt += 1
    if C.base3_count(N) != cnt:
        bad.append(N)
rng = random.Random(7)
for _ in range(300):
    N = rng.randint(1, 200000)
    bf = sum(1 for x in range(N) if all(c != 2 for c in digits(x, 3)))
    if C.base3_count(N) != bf:
        bad.append(N)
res["base3_count_bruteforce_mismatches"] = bad
G = C.greedy_lex(20000)
res["greedy_eq_base3_N<=20000"] = (G == C.base3_set(20000))

# 2. Behrend DP vs brute enumeration
bad = []
checked = 0
Ns = list(range(1, 400)) + [rng.randint(400, 20000) for _ in range(25)] + [1000, 5000, 20000]
for N in Ns:
    for m in range(2, 12):
        for B in (2 * m - 1, 2 * m):
            hist = Counter()
            for x in range(N):
                dg = digits(x, B)
                if all(c < m for c in dg):
                    hist[sum(c * c for c in dg)] += 1
            best = max(hist.values()) if hist else 0
            c, s, d = C.behrend_count(N, m, B, cache)
            checked += 1
            if c != best or (best and hist[s] != c):
                bad.append((N, m, B, c, best))
res["behrend_dp_vs_bruteforce"] = {"cases": checked, "mismatches": bad[:20]}
# explicit AP-freeness of a sample of shells (not only the best shell)
apbad = []
for (N, m, B) in [(3000, 3, 5), (3000, 4, 7), (5000, 5, 9), (5000, 5, 10), (20000, 6, 11)]:
    sh = {}
    for x in range(N):
        dg = digits(x, B)
        if all(c < m for c in dg):
            sh.setdefault(sum(c * c for c in dg), []).append(x)
    for s, A in sh.items():
        S = set(A)
        for i in range(len(A)):
            for j in range(i + 1, len(A)):
                if 2 * A[j] - A[i] in S:
                    apbad.append((N, m, B, s))
                    break
            else:
                continue
            break
res["behrend_all_shells_3AP_free_sample_violations"] = apbad


# 3. independent meet-in-the-middle count of the best shell
def mitm_best(N, m, B):
    M = N - 1
    d = len(digits(M, B))
    dl = d // 2
    dh = d - dl

    def enum(nd):
        vals = np.zeros(1, dtype=np.int64)
        nrm = np.zeros(1, dtype=np.int64)
        for _ in range(nd):
            a = np.arange(m, dtype=np.int64)
            vals = (vals[:, None] * B + a[None, :]).ravel()
            nrm = (nrm[:, None] + (a * a)[None, :]).ravel()
        return vals, nrm
    vl, nl = enum(dl)
    vh, nh = enum(dh)
    assert B ** d < 2 ** 62
    BL = B ** dl
    maxlow = int(vl.max())
    smax = d * (m - 1) ** 2
    hist_low = np.bincount(nl, minlength=smax + 1).astype(np.int64)
    total = [0] * (smax + 1)
    full = (vh * BL + maxlow) <= M  # numpy int64 is safe here: B^d < 2^62 asserted above
    hf = np.bincount(nh[full], minlength=smax + 1).astype(np.int64)
    conv = np.convolve(hf, hist_low)
    for s in range(min(len(conv), smax + 1)):
        total[s] += int(conv[s])
    part = (~full) & (vh * BL <= M)
    order = np.argsort(vl)
    vls, nls = vl[order], nl[order]
    for idx in np.nonzero(part)[0]:
        bound = M - int(vh[idx]) * BL
        k = np.searchsorted(vls, bound, side="right")
        hc = np.bincount(nls[:k], minlength=smax + 1)
        for s in np.nonzero(hc)[0]:
            total[int(s) + int(nh[idx])] += int(hc[s])
    best = max(total)
    return best, total.index(best), d


large = []
for N, m in ((10 ** 3, 2), (10 ** 6, 2), (10 ** 9, 4), (10 ** 10, 6), (10 ** 12, 9), (10 ** 15, 13), (10 ** 16, 12)):
    B = 2 * m - 1
    c_dp, s_dp, d_dp = C.behrend_count(N, m, B, cache)
    c_mm, s_mm, d_mm = mitm_best(N, m, B)
    large.append({"N": N, "m": m, "B": B, "dp": c_dp, "mitm": c_mm, "s_dp": s_dp, "s_mitm": s_mm, "agree": c_dp == c_mm})
res["behrend_dp_vs_mitm_large"] = large

# 4. table numbers
tab = []
for e in (3, 6, 9, 10, 12, 15, 16, 18):
    N = 10 ** e
    b3 = C.base3_count(N)
    b2m = C.behrend_best(N, cache, "2m")
    b21 = C.behrend_best(N, cache, "2m-1")
    tab.append({"N": "1e%d" % e, "base3": b3, "behrend_2m": b2m[0], "behrend_2m_1": b21[0], "m": b21[1], "d": b21[3],
                "ratio": round(b21[0] / b3, 4), "ln_N_over_behrend": round(math.log(N) - math.log(b21[0]), 3),
                "2sqrt(2ln2 lnN)": round(2 * math.sqrt(2 * math.log(2) * math.log(N)), 3),
                "ln_N_over_base3": round(math.log(N) - math.log(b3), 3)})
res["table_recomputed"] = tab
lo, hi = 174104643090797, 174104791535814
blo, bhi = C.behrend_best(lo, cache, "2m-1"), C.behrend_best(hi, cache, "2m-1")
res["crossover_bracket_check"] = {"lo": lo, "hi": hi, "behrend_lo": blo[0], "behrend_hi": bhi[0], "m_lo": blo[1], "m_hi": bhi[1],
                                  "base3_lo": C.base3_count(lo), "base3_hi": C.base3_count(hi), "2^30": 2 ** 30,
                                  "flat_stretch": [(3 ** 30 + 1) // 2, 3 ** 30]}
st = []
for j in range(27, 34):
    for lab, N in (("3^j", 3 ** j), ("(3^(j+1)+1)/2-1", (3 ** (j + 1) + 1) // 2 - 1)):
        b = C.behrend_best(N, cache, "2m-1")[0]
        st.append((j, lab, N, round(b / C.base3_count(N), 4)))
res["staircase_recomputed"] = st
flips = []
prev = None
for t in np.linspace(math.log10(hi) - 1, math.log10(hi) + 1, 401):
    N = int(10 ** t)
    bb = C.behrend_best(N, cache, "2m-1")[0] > C.base3_count(N)
    if prev is not None and bb != prev:
        flips.append(N)
    prev = bb
res["scan401_flips"] = flips

# 5. rigorous no-earlier-win check: for a < b consecutive, behrend(b) <= base3(a) excludes a win on [a, b]
viol = []
for N in range(1, 1001):
    if C.behrend_best(N, cache, "2m-1")[0] > C.base3_count(N):
        viol.append(N)
a = 1000
steps = 0
unresolved = []
while a < lo:
    f = 1.02
    while True:
        b = min(lo, int(a * f) + 1)
        if C.behrend_best(b, cache, "2m-1")[0] <= C.base3_count(a):
            break
        f = 1 + (f - 1) / 2
        if f < 1 + 1e-7:
            unresolved.append(a)
            b = a + 1
            break
    a = b
    steps += 1
res["no_win_below_bracket_lo"] = {"pointwise_N<=1000_wins": viol, "grid_steps": steps,
                                  "unresolved_intervals": unresolved[:20], "covers": [1, lo]}

# 6. wider m scan at a few N (is the optimum inside the searched window?)
wide = []
for e in (6, 9, 12, 15):
    N = 10 ** e
    mmax_used = int(3 * C.m_star(N)) + 6
    best = (0, None)
    for m in range(2, 4 * mmax_used):
        c = C.behrend_count(N, m, 2 * m - 1, cache)[0]
        if c > best[0]:
            best = (c, m)
    wide.append({"N": "1e%d" % e, "m_window_max": mmax_used, "best_m_wide": best[1], "best_count_wide": best[0],
                 "best_in_window": C.behrend_best(N, cache, "2m-1")[0]})
res["wide_m_scan"] = wide
res["seconds"] = round(time.time() - t0, 1)
json.dump(res, open(os.path.join(OUT, "verify_constructions.json"), "w"), indent=1, default=str)
print(json.dumps(res, indent=1, default=str))
