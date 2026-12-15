import numpy as np
from scipy.optimize import linprog
from fractions import Fraction

# Test 1: Does a 3-self-similar function F(3x) = 2 F(x) on R_{>=0} achieve 160/137?!
# If F(3x) = 2 F(x), then F is COMPLETELY determined by its values on [18, 54] (with F(54) = 2 * F(18))!
# Even better: let's define piecewise-linear F on [18, 54] (breakpoints 18..54, 37 values, F(54) = 1, F(18) = 1/2),
# and extend to ALL x > 0 by F(3^k * u) = 2^k * F(u) for u in [18, 54]!
# Wait: for ANY x >= y > 0, by scaling both by 3^k we can assume x in [18, 54], and y in (0, x]!
# Check:
#   - sub(x, y): F(x+y) <= F(x) + F(y) for x in [18, 54], 0 < y <= x.
#     Note: if y is VERY small (y -> 0), F(x+y) - F(x) <= S_max * y, while F(y) = Omega(y^{log_3 2}) >> y!
#     In fact, since F(y) >= c_min * y^{log_3 2} and F is Lipschitz on [18, 54], small y is AUTOMATIC!
#     Specifically, check y in [18/3^m, x] for m = 0, 1, 2, 3!
#   - glue(x, y): F(x) + F(y) <= F(2x+y) for x in [18, 54], 0 < y <= x.
#     WAIT A SECOND! For y -> 0: F(x) + F(y) <= F(2x+y) requires F(2x) >= F(x) + F(0) = F(x) (true by mono),
#     AND near y = 0: F(x) + c * y^{0.63} <= F(2x) + L * y!
#     As long as F(2x) > F(x) strictly for all x in [18, 54], small y is AUTOMATIC!
#     Wait: if F(2x) == F(x) at some x (i.e. F is flat on [x, 2x]!), then for small y > 0,
#     F(x) + F(y) > F(x) = F(2x+y) would FAIL unless F(2x+y) > F(x) + F(y)!
#
# LET'S TEST BOTH:
# (A) F(3x) = 2 F(x) on grid M = 54 (u in [18, 54], plus checking [6, 18] and [2, 6])!
# (B) What if F(x) = alpha*x + g(x) with linear tail K = 216, 324?
# (C) What does the actual optimal vector of solve_free_finite(54, 216) look like?

def solve_self_similar_3(M=54):
    # Represent F at integers 1..3*M with F[3*i] = 2*F[i] for i=1..M, F[M] = 1!
    # Wait: M=54 => 18 = M/3, 6 = M/9, 2 = M/27!
    # Let's allow finer grid: base M = 54 (so grid 1..162, or 1..324 with F[3*i]=2*F[i])!
    K = 3 * M  # 162
    nvars = K  # F[1..K]
    rows, rhs = [], []
    A_eq_rows, b_eq_vals = [], []
    # F[M] = 1
    e0 = np.zeros(nvars); e0[M - 1] = 1.0
    A_eq_rows.append(e0); b_eq_vals.append(1.0)
    # F[3*i] = 2 * F[i] for 3*i <= K
    for i in range(1, K // 3 + 1):
        e = np.zeros(nvars)
        e[3 * i - 1] = 1.0
        e[i - 1] = -2.0
        A_eq_rows.append(e); b_eq_vals.append(0.0)
    # mono
    for i in range(1, K):
        r = np.zeros(nvars); r[i - 1] = 1.0; r[i] = -1.0
        rows.append(r); rhs.append(0.0)
    # sub
    for i in range(1, K + 1):
        for j in range(i, K - i + 1):
            r = np.zeros(nvars); r[i + j - 1] += 1.0; r[i - 1] -= 1.0; r[j - 1] -= 1.0
            rows.append(r); rhs.append(0.0)
    # glue
    for i in range(1, K + 1):
        for j in range(0, i + 1):
            if 2 * i + j <= K:
                r = np.zeros(nvars); r[i - 1] += 1.0
                if j > 0: r[j - 1] += 1.0
                r[2 * i + j - 1] -= 1.0
                rows.append(r); rhs.append(0.0)
    c = np.zeros(nvars); c[2 * M - 1] = 1.0
    res = linprog(c, A_ub=np.array(rows), b_ub=np.array(rhs), A_eq=np.array(A_eq_rows), b_eq=np.array(b_eq_vals),
                  bounds=[(0, None)] * nvars, method='highs')
    return res

for M in [54, 108]:
    res = solve_self_similar_3(M)
    if res.success:
        fr = Fraction(res.fun).limit_denominator(100000)
        print(f"3-self-similar F(3x)=2F(x) on M={M}: min F(2M)/F(M) = {res.fun:.12f} ~= {fr} (diff {abs(res.fun-float(fr)):.2e})")
        # Check if F[2*i] > F[i] everywhere on [M/3, M]
        x = res.x
        min_gap = min(x[2 * i - 1] - x[i - 1] for i in range(M // 3, M + 1))
        print(f"  min(F(2i)-F(i)) on [M/3..M] = {min_gap:.6f}")
        print(f"  F(M/3..M) sample ratios:")
        if M == 54:
            for i in [18, 20, 22, 24, 27, 30, 36, 40, 45, 54, 72, 108, 162]:
                print(f"    F({i:3d}) = {Fraction(x[i-1]).limit_denominator(10000)} ({x[i-1]:.6f})")
    else:
        print(f"M={M}: INFEASIBLE")
