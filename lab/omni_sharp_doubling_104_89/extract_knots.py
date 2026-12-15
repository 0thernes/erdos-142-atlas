import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix, coo_matrix
from fractions import Fraction

def extract_sparse_periodic(M=54, P=108, target_num=104, target_den=89, ratio_cap=None):
    alpha = target_num / (2.0 * M * target_den)
    gM = 1.0 - target_num / (2.0 * target_den)

    ng = P - 1
    nt = P
    nvars = ng + nt + 1
    idx_R = ng + nt

    def idx_g(r):
        r = r % P
        return None if r == 0 else r - 1

    r_idx, c_idx, vals, rhs = [], [], [], []
    row_cnt = [0]

    A_eq = csc_matrix(([1.0], ([0], [idx_g(M)])), shape=(1, nvars))
    b_eq = np.array([gM])

    def add_ineq(terms, bound=0.0):
        acc = {}
        for k, v in terms:
            if k is not None:
                acc[k] = acc.get(k, 0.0) + v
        ri = row_cnt[0]
        for k, v in acc.items():
            if abs(v) > 1e-15:
                r_idx.append(ri); c_idx.append(k); vals.append(v)
        rhs.append(bound)
        row_cnt[0] += 1

    # 1. Mono: g[i] - g[i+1] <= alpha
    for i in range(P):
        add_ineq([(idx_g(i), 1.0), (idx_g(i + 1), -1.0)], alpha)

    # 2. Sub: g[i+j] - g[i] - g[j] <= 0
    for i in range(1, P):
        for j in range(i, P):
            add_ineq([(idx_g(i + j), 1.0), (idx_g(i), -1.0), (idx_g(j), -1.0)], 0.0)

    # 3. Glue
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
        terms = []
        terms.extend(g_interp(u))
        terms.extend(g_interp(v))
        for k, w in g_interp(2.0 * u + v):
            terms.append((k, -w))
        add_ineq(terms, alpha * x_eff)

    for i in range(P):
        for j in range(P):
            add_glue_pt(float(i), float(j))
            add_glue_pt(i + 0.5, float(j))
        add_glue_pt(i + 1.0 / 3.0, i + 1.0 / 3.0)
        add_glue_pt(i + 2.0 / 3.0, i + 2.0 / 3.0)

    # 4. Ratio cap / tracking R >= (alpha*i + g[i]) / (alpha*i) <=> g[i] - alpha*i*R <= -alpha*i
    for i in range(1, P):
        add_ineq([(idx_g(i), 1.0), (idx_R, -alpha * i)], -alpha * i)
        if ratio_cap is not None:
            add_ineq([(idx_g(i), 1.0)], (ratio_cap - 1.0) * alpha * i)

    # 5. Second-difference L1: |g[i+1] - 2*g[i] + g[i-1]| <= t_i
    for i in range(P):
        ti = ng + i
        add_ineq([(idx_g(i + 1), 1.0), (idx_g(i), -2.0), (idx_g(i - 1), 1.0), (ti, -1.0)], 0.0)
        add_ineq([(idx_g(i + 1), -1.0), (idx_g(i), 2.0), (idx_g(i - 1), -1.0), (ti, -1.0)], 0.0)

    c = np.zeros(nvars)
    c[ng:ng + nt] = 1.0
    c[idx_R] = 0.05  # mild preference for low max_ratio too!

    A_ub = coo_matrix((vals, (r_idx, c_idx)), shape=(row_cnt[0], nvars)).tocsc()
    res = linprog(c, A_ub=A_ub, b_ub=np.array(rhs), A_eq=A_eq, b_eq=b_eq, bounds=[(0, None)] * nvars, method='highs')
    assert res.success, f"Failed: {res.message}"
    g = np.zeros(P + 1)
    g[1:P] = res.x[:ng]
    R = res.x[idx_R]
    # Find knots (where second diff != 0)
    knots = []
    for i in range(P + 1):
        prev_s = (g[i] - g[i - 1]) if i > 0 else None
        next_s = (g[i + 1] - g[i]) if i < P else None
        if prev_s is None or next_s is None or abs(next_s - prev_s) > 1e-7:
            # F(i) = alpha*i + g[i]
            val_F = alpha * i + g[i]
            fr_g = Fraction(g[i]).limit_denominator(100000)
            fr_F = Fraction(val_F).limit_denominator(100000)
            knots.append((i, fr_g, fr_F))
    return alpha, g, R, knots

# Also check Stanley lifts r_3(a)*F(x) <= F((2a-1)*x) and F(2a*x) for a = 1..40
r3 = [0, 1, 2, 2, 3, 4, 4, 4, 4, 5, 5, 6, 6, 7, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 10, 10, 11, 11, 11, 11, 12, 12, 13, 13, 13, 13, 14, 14, 14, 14, 15]

for label, num, den, cap in [
    ("104/89 (FREE)", 104, 89, None),
    ("48/41 (cap 5/2 = ALL 2a Stanley lifts a>=3)", 48, 41, 2.5),
    ("32/27 (cap 9/4 = ALL 2a-1 sharp Stanley lifts a>=3)", 32, 27, 2.25),
]:
    alpha, g, R, knots = extract_sparse_periodic(54, 108, num, den, cap)
    print(f"\n=== {label} ===")
    print(f"alpha = {Fraction(alpha).limit_denominator(100000)}, max_ratio = {R:.6f}, num_knots = {len(knots)}")
    for (i, fr_g, fr_F) in knots:
        print(f"  x={i:3d}/54: g={str(fr_g):12s}  F={str(fr_F):12s}  (F/x={float(fr_F)/(i if i>0 else 1):.6f})")
    # Check Stanley lifts on fine grid x = 1..540 (step 0.5)
    def eval_F(x):
        u = x % 108.0
        lo = int(np.floor(u + 1e-12)) % 108
        frac = u - np.floor(u + 1e-12)
        gv = g[lo] * (1.0 - frac) + g[lo + 1] * frac
        return alpha * x + gv
    worst_2a = (0.0, None)
    worst_2am1 = (0.0, None)
    for a in range(1, 41):
        b = r3[a]
        for x2 in range(1, 433):
            x = x2 * 0.5
            v2a = b * eval_F(x) - eval_F(2 * a * x)
            if v2a > worst_2a[0]:
                worst_2a = (v2a, (a, b, x))
            v2am1 = b * eval_F(x) - eval_F((2 * a - 1) * x)
            if v2am1 > worst_2am1[0]:
                worst_2am1 = (v2am1, (a, b, x))
    print(f"  Worst r3(a)*F(x) - F(2a*x)    for a=1..40: {worst_2a[0]:+.6e} at {worst_2a[1]}")
    print(f"  Worst r3(a)*F(x) - F((2a-1)x) for a=1..40: {worst_2am1[0]:+.6e} at {worst_2am1[1]}")
