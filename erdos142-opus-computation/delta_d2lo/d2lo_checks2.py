# AI-assisted working document, not peer-reviewed.
# Prepared for the user by claude-sonnet-5-5 (delta update, reader lab-other), 2026-12-01 PT.
# Own code; pure standard library; no code of any other team is run. Paths are project-relative (root = parents[2]).
import os
# d2lo_checks2.py - more independent checks (claude-sonnet-5-5, 2026-12-01 PT)
import json, math
from fractions import Fraction
from math import ceil, log, sqrt
out = {}

# (a) steps {1,3}: f(n) = max ones in [0,n) with no triple x,x+d,x+2d for d in {1,3}; DP over last 6 sites
def f_table(N, steps=(1, 3), k=3):
    W = (k - 1) * max(steps)
    wm = (1 << W) - 1
    masks = []
    for d in steps:
        m = 0
        for i in range(1, k):
            m |= 1 << (i * d - 1)
        masks.append(m)
    cur = {0: 0}
    res = [0]
    for n in range(1, N + 1):
        nxt = {}
        for h, c in cur.items():
            h0 = (h << 1) & wm
            if nxt.get(h0, -1) < c: nxt[h0] = c
            if all((h & m) != m for m in masks):
                h1 = ((h << 1) | 1) & wm
                if nxt.get(h1, -1) < c + 1: nxt[h1] = c + 1
        cur = nxt
        res.append(max(cur.values()))
    return res
t = f_table(700)
bad = [n for n in range(0, 701) if t[n] != (4 if n == 5 else -(-4 * n // 7))]
out["one_three_formula_mismatch_0_700"] = bad
out["one_three_const8"] = [n for n in range(0, 701) if 7 * t[n] > 4 * n + 8]
out["one_three_const7_fail"] = [n for n in range(0, 701) if 7 * t[n] > 4 * n + 7][:5]

# (b) ratio note crossover
def E(Lnat):
    return -(Lnat / log(Lnat)) ** (1 / 6) + Lnat ** (1 / 7)
lo, hi = 10.0, 1e12
for _ in range(200):
    mid = sqrt(lo * hi)
    if E(mid) > 0: lo = mid
    else: hi = mid
out["crossover_logN"] = lo
out["E_at_N_1e200"] = E(200 * log(10))
# (d) constants
out["2sqrt_ln_250_73"] = 2 * sqrt(log(250 / 73))
out["2sqrt_ln_24_7"] = 2 * sqrt(log(24 / 7))
out["base2_2sqrt_log2_250_73"] = 2 * sqrt(log(250 / 73) / log(2))
out["abstract_71_entries"] = (51 - 17) + (26 - 8) + (24 - 5)
out["cutoff52_width_43_3120"] = str(Fraction(11, 48) - Fraction(14, 65))
out["cutoff52_width_json_1_65"] = str(Fraction(3, 13) - Fraction(14, 65))
out["k5_drop_ge_3_200"] = str(Fraction(16, 25) - Fraction(5, 8))
out["k4_drop_1_351"] = str(Fraction(16, 39) - Fraction(11, 27))
out["k4_22_gaps"] = [str(Fraction(16, 39) - Fraction(11, 27)), str(Fraction(23, 55) - Fraction(16, 39))]
out["23_55_vs_18_43"] = str(Fraction(18, 43) - Fraction(23, 55))
out["sa_20_density"] = str(Fraction(1198211, 125000 * 20)) + " = " + str(float(Fraction(1198211, 125000 * 20)))
out["sa_23_density"] = float(Fraction(109452849, 230000000))
out["sa_26_density_9490189_20000000"] = float(Fraction(9490189, 20000000))
out["sa_26_from_cert_901827491_67500000_over_26"] = float(Fraction(901827491, 67500000) / 26)
json.dump(out, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "results", "d2lo_checks2_result.json"), "w"), indent=1)
print(json.dumps(out, indent=1))
