#!/usr/bin/env python3
"""Compute exact cap_6(Z_P) cyclic densities for P=7..45 via CaDiCaL."""
from pysat.solvers import Cadical195
from pysat.card import CardEnc

def cap_k_cyclic(k, P):
    clauses = []
    seen = set()
    for d in range(1, P):
        for a in range(P):
            pts = tuple(sorted(set((a + j * d) % P for j in range(k))))
            if pts not in seen:
                seen.add(pts)
                clauses.append([-(x + 1) for x in pts])
    lo, hi = 1, P - 1
    best = 0
    best_model = None
    while lo <= hi:
        mid = (lo + hi) // 2
        with Cadical195(bootstrap_with=clauses) as s:
            cnf = CardEnc.atleast(lits=list(range(1, P + 1)), bound=mid, top_id=P)
            s.append_formula(cnf.clauses)
            if s.solve():
                best = mid
                best_model = [x - 1 for x in s.get_model()[:P] if x > 0]
                lo = mid + 1
            else:
                hi = mid - 1
    return best, best_model

best_dens = (0, 1, 0)
for P in range(7, 46):
    c, _ = cap_k_cyclic(6, P)
    if P >= 8 and c * best_dens[1] > best_dens[0] * P:
        best_dens = (c, P, c / P)
    print(f"P={P:2d}: cap_6(Z_P)={c:2d}, density={c/P:.6f}")
print(f"MAX for P in [8..45]: {best_dens[0]}/{best_dens[1]} = {best_dens[2]:.6f}")
