"""Exact r_k(N) by HiGHS MILP (independent of the branch-and-bound in half_extension.py)."""
import json, sys, time
from pathlib import Path
import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import coo_matrix

HERE = Path(__file__).resolve().parent
OUT = HERE / "results" / "rk_tables.json"
OUT.parent.mkdir(parents=True, exist_ok=True)

def rk_milp(k, n, tl=120.0):
    rows, cols, data = [], [], []
    row = 0
    for d in range(1, (n - 1) // (k - 1) + 1):
        for a in range(n - (k - 1) * d):
            for j in range(k):
                rows.append(row); cols.append(a + j * d); data.append(1.0)
            row += 1
    M = coo_matrix((data, (rows, cols)), shape=(row, n)).tocsr()
    res = milp(c=-np.ones(n), constraints=LinearConstraint(M, -np.inf, np.full(row, float(k - 1))),
               integrality=np.ones(n), bounds=Bounds(0, 1), options={"time_limit": tl})
    if res.status != 0:
        return None
    return int(round(-res.fun))

def brute(k, n):
    best = 0
    for mask in range(1 << n):
        ok = True
        for d in range(1, (n - 1) // (k - 1) + 1):
            h = mask
            for _ in range(k - 1):
                h = (h << d) & mask
            if h:
                ok = False; break
        if ok:
            best = max(best, bin(mask).count("1"))
    return best

out = {"generated": time.strftime("%Y-%m-%dT%H:%M:%S"), "r": {}}
mm = []
for k in (3, 4, 5):
    for n in range(1, 17):
        bf = brute(k, n); mp = rk_milp(k, n)
        if mp != bf:
            mm.append({"k": k, "n": n, "brute": bf, "milp": mp})
out["brute_force_vs_milp_mismatches"] = mm
print("brute-force vs MILP mismatches (n<=16):", mm, flush=True)

limits = {3: 80, 4: 60, 5: 40}
for k, top in limits.items():
    tab = {}
    t0 = time.time()
    for n in range(1, top + 1):
        tab[str(n)] = rk_milp(k, n)
        if n % 10 == 0:
            print(f"  k={k} n={n} r_k={tab[str(n)]} ({time.time()-t0:.0f}s)", flush=True)
    out["r"][f"k={k}"] = tab
    print(f"k={k} done in {time.time()-t0:.0f}s: {[tab[str(n)] for n in range(1, min(top,40)+1)]}", flush=True)

ratios = {}
for k in (3, 4):
    a = out["r"][f"k={k}"]; b = out["r"][f"k={k+1}"]
    ratios[f"r{k}/r{k+1}"] = [
        {"n": n, "ratio": a[str(n)] / b[str(n)]}
        for n in sorted(int(x) for x in a) if str(n) in b and a[str(n)] and b[str(n)]
    ]
out["adjacent_ratios"] = ratios

dbl = {}
for k in (3, 4, 5):
    a = out["r"][f"k={k}"]
    dbl[f"k={k}"] = [
        {"m": m, "r_m": a[str(m)], "r_2m": a[str(2*m)], "two_r_m": 2*a[str(m)],
         "strict": a[str(2*m)] < 2*a[str(m)], "deficit": 2*a[str(m)] - a[str(2*m)]}
        for m in range(1, max(int(x) for x in a)//2 + 1)
    ]
out["doubling"] = dbl
OUT.write_text(json.dumps(out, indent=2) + chr(10), encoding="utf-8")
print("wrote", OUT, flush=True)
