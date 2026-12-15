import numpy as np
from scipy.optimize import linprog
from fractions import Fraction

# 1. Inspect the optimal vector of probe_free_finite(M=54, K=216) AND check if F(x) + alpha*...
#    Actually: minimize F[2*M] on [0..K], then inspect F[54], F[108], F[162], F[216], and check
#    what linear tail K_tail or period P achieves 160/137!

def solve_periodic_general(M, P):
    """F(x) = alpha*x + g(x mod P), g[0]=0, g >= 0, F(M) = 1, minimize F(2M) = alpha*2M + g[2M % P]!"""
    nvars = P
    def idx_g(r):
        r = r % P
        return None if r == 0 else r
    rows, rhs = [], []
    A_eq = np.zeros((1, nvars))
    A_eq[0, 0] = M
    if idx_g(M) is not None:
        A_eq[0, idx_g(M)] = 1.0
    b_eq = np.array([1.0])

    def add_ineq(terms, bound=0.0):
        row = np.zeros(nvars)
        for k, v in terms:
            if k is not None:
                row[k] += v
        rows.append(row); rhs.append(bound)

    for i in range(P):
        add_ineq([(0, -1.0), (idx_g(i + 1), -1.0), (idx_g(i), 1.0)])
    for i in range(1, P):
        for j in range(i, P):
            add_ineq([(idx_g(i + j), 1.0), (idx_g(i), -1.0), (idx_g(j), -1.0)])

    def g_interp(val):
        val = val % P
        lo = int(np.floor(val + 1e-12)) % P
        frac = val - np.floor(val + 1e-12)
        if abs(frac) < 1e-11:
            return [(idx_g(lo), 1.0)]
        hi = (lo + 1) % P
        return [(idx_g(lo), 1.0 - frac), (idx_g(hi), frac)]

    def add_glue_pt(u, v):
        x_eff = u if u >= v - 1e-12 else P + u
        terms = [(0, -x_eff)]
        terms.extend(g_interp(u))
        terms.extend(g_interp(v))
        for k, w in g_interp(2.0 * u + v):
            terms.append((k, -w))
        add_ineq(terms)

    for i in range(P):
        for j in range(P):
            add_glue_pt(float(i), float(j))
            add_glue_pt(i + 0.5, float(j))
        add_glue_pt(i + 1.0 / 3.0, i + 1.0 / 3.0)
        add_glue_pt(i + 2.0 / 3.0, i + 2.0 / 3.0)

    c = np.zeros(nvars)
    c[0] = 2.0 * M
    if idx_g(2 * M) is not None:
        c[idx_g(2 * M)] = 1.0
    res = linprog(c, A_ub=np.array(rows), b_ub=np.array(rhs), A_eq=A_eq, b_eq=b_eq, bounds=[(0, None)] * nvars, method='highs')
    return res

for M, P in [(54, 108), (54, 135), (54, 144), (54, 162), (54, 180), (54, 216)]:
    res = solve_periodic_general(M, P)
    fr = Fraction(res.fun).limit_denominator(100000)
    print(f"Periodic M={M}, P={P:3d}: min F(2M)/F(M) = {res.fun:.12f} ~= {fr} (diff {abs(res.fun-float(fr)):.2e}), alpha={res.x[0]:.6f}")
