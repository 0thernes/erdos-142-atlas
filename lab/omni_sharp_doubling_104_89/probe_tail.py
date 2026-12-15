import numpy as np
from scipy.optimize import linprog
from fractions import Fraction

# 1. Test non-periodic continuous F on [0, L] extended linearly (or subadditively) for x >= L,
#    AND test periods P = 2*M, 3*M, 4*M, 6*M!
# Wait: for a non-periodic function with linear tail F(x) = alpha*x + c for x >= K (with c >= 0),
# check:
#   - sub(x, y) for x, y >= K: alpha*(x+y) + c <= alpha*x + c + alpha*y + c  <=> c >= 0! ALWAYS TRUE!
#   - sub(x, y) for x < K, y >= K: alpha*(x+y) + c <= F(x) + alpha*y + c  <=>  alpha*x <= F(x)!
#   - glue(x, y) for 2x+y >= K:
#       if x, y < K: F(x) + F(y) <= alpha*(2x+y) + c
#       if x >= K, y < K: alpha*x + c + F(y) <= alpha*(2x+y) + c  <=>  F(y) <= alpha*(x+y) (need F(y) <= alpha*(K+y)!)
#       if x, y >= K: alpha*x + c + alpha*y + c <= alpha*(2x+y) + c  <=>  c <= alpha*x (need c <= alpha*K!)
# OH!! A PIECEWISE-LINEAR FUNCTION ON [0, K] WITH LINEAR TAIL F(x) = alpha*x + c FOR x >= K
# HAS ONLY FINITELY MANY CONSTRAINTS TO VERIFY FOR ALL REAL x, y >= 0!!
# WAIT A SECOND! CHECK THAT!
# Suppose F(x) = alpha*x + g(x) where g(x) = c (constant >= 0) for all x >= K, and g(0) = 0, g(x) >= 0 on [0, K].
# Wait: then for ALL x >= 0:
#   1. mono: F(x) nondecreasing on [0, K] (and alpha >= 0 for x >= K).
#   2. sub(x, y):
#      - x, y <= K, x+y <= K: g(x+y) <= g(x) + g(y)
#      - x, y <= K, x+y >= K: c <= g(x) + g(y)
#      - x <= K, y >= K: x+y >= K, so alpha*(x+y)+c <= alpha*x+g(x)+alpha*y+c <=> 0 <= g(x) (ALREADY TRUE since g >= 0!)
#      - x >= K, y >= K: c <= 2c <=> 0 <= c (ALREADY TRUE!)
#   3. glue(x, y) with 0 <= y <= x:
#      - x <= K, y <= K: F(x) + F(y) <= F(2x+y) (using F(z) = alpha*z + c for z >= K!)
#      - x >= K, y <= K: F(x) + F(y) = alpha*x + c + alpha*y + g(y) <= alpha*(2x+y) + c <=> g(y) <= alpha*x.
#        Worst case is x = K: g(y) <= alpha*K for ALL y in [0, K]!
#      - x >= K, y >= K: 2*c <= alpha*x + c <=> c <= alpha*x. Worst case x = K: c <= alpha*K!
#   4. Bounds for universal Stanley lift (if desired):
#      Since g(x) = c for x >= K, F(x) >= alpha*x for all x >= 0, and F(x) <= R*alpha*x for all x >= 0
#      iff g(x) <= (R - 1)*alpha*x for all x in [0, K]! (Since for x >= K, g(x) = c = g(K) <= (R-1)*alpha*K <= (R-1)*alpha*x!)
#
# HOLY MOLY!! LET'S TEST THIS LINEAR-TAIL MODEL ON M = 54, K = 108, 162, 216 RIGHT NOW!!

def solve_tail_barrier(M=54, K=162, ratio_cap=None):
    # Variables: [alpha, g_1, ..., g_K]  (g_0 = 0, and for x >= K, g(x) = g_K = c)
    nvars = K + 1  # 0: alpha, 1..K: g_1..g_K
    def idx_g(i):
        if i <= 0:
            return None
        if i >= K:
            return K
        return i

    rows = []
    rhs = []

    # Normalization: F(M) = alpha*M + g[M] = 1
    A_eq = np.zeros((1, nvars))
    A_eq[0, 0] = M
    A_eq[0, idx_g(M)] = 1.0
    b_eq = np.array([1.0])

    def add_ineq(terms, bound=0.0):
        row = np.zeros(nvars)
        for k, v in terms:
            if k is not None:
                row[k] += v
        rows.append(row)
        rhs.append(bound)

    # 1. Mono: -alpha - g[i+1] + g[i] <= 0 for i = 0..K-1
    for i in range(K):
        add_ineq([(0, -1.0), (idx_g(i + 1), -1.0), (idx_g(i), 1.0)])

    # 2. Sub on [0, K] x [0, K]: g[min(i+j, K)] - g[i] - g[j] <= 0
    for i in range(1, K + 1):
        for j in range(i, K + 1):
            add_ineq([(idx_g(i + j), 1.0), (idx_g(i), -1.0), (idx_g(j), -1.0)])

    # 3. Glue on 0 <= y <= x <= K:
    def g_interp(val):
        if val >= K:
            return [(K, 1.0)]
        if val <= 0:
            return []
        lo = int(np.floor(val + 1e-12))
        frac = val - lo
        if abs(frac) < 1e-11:
            return [(idx_g(lo), 1.0)] if lo > 0 else []
        hi = min(lo + 1, K)
        res = []
        if lo > 0:
            res.append((idx_g(lo), 1.0 - frac))
        res.append((idx_g(hi), frac))
        return res

    def add_glue_pt(x, y):
        # -alpha*x + g(x) + g(y) - g(2x+y) <= 0
        terms = [(0, -x)]
        terms.extend(g_interp(x))
        terms.extend(g_interp(y))
        for k, w in g_interp(2.0 * x + y):
            terms.append((k, -w))
        add_ineq(terms)

    # Vertices of 0 <= y <= x <= K:
    for i in range(K + 1):
        for j in range(i + 1):
            add_glue_pt(float(i), float(j))
    for i in range(K):
        for j in range(i + 1):
            add_glue_pt(i + 0.5, float(j))
        add_glue_pt(i + 1.0 / 3.0, i + 1.0 / 3.0)
        add_glue_pt(i + 2.0 / 3.0, i + 2.0 / 3.0)

    # Glue boundary for x >= K, y <= K: g(y) <= alpha * K
    for i in range(1, K + 1):
        add_ineq([(idx_g(i), 1.0), (0, -float(K))])

    # 4. Ratio cap
    if ratio_cap is not None:
        for i in range(1, K + 1):
            add_ineq([(idx_g(i), 1.0), (0, -(ratio_cap - 1.0) * i)])

    A_ub = np.array(rows)
    b_ub = np.array(rhs)
    bounds = [(0, None)] * nvars

    # Objective: minimize F(2*M) = alpha*(2*M) + g[2*M]
    c = np.zeros(nvars)
    c[0] = 2.0 * M
    c[idx_g(2 * M)] = 1.0

    res = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=bounds, method='highs')
    if not res.success:
        return None
    alpha = res.x[0]
    g = np.zeros(K + 1)
    g[1:] = res.x[1:]
    mr = max((alpha * i + g[i]) / (alpha * i) for i in range(1, K + 1)) if alpha > 0 else float('inf')
    return res.fun, alpha, g, mr

for K in [108, 162]:
    for name, cap in [("FREE", None), ("cap=9/4", 9/4), ("cap=5/2", 5/2), ("cap=2", 2.0)]:
        out = solve_tail_barrier(M=54, K=K, ratio_cap=cap)
        if out is None:
            print(f"K={K} {name}: INFEASIBLE")
        else:
            val, alpha, g, mr = out
            frac = Fraction(val).limit_denominator(10000)
            print(f"K={K} {name:8s}: min F(2M)/F(M) = {val:.12f} ~= {frac} (diff {abs(val-float(frac)):.2e}), alpha={alpha:.6f}, c={g[K]:.6f}, max_ratio={mr:.4f}")
