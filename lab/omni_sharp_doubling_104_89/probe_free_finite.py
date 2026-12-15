import numpy as np
from scipy.optimize import linprog
from fractions import Fraction

def solve_free_finite(M, K):
    """
    Pure finite LP on F[0..K] with F[0]=0, F[M]=1:
    1. mono: F[i] <= F[i+1]  (0 <= i < K)
    2. sub:  F[i+j] <= F[i] + F[j]  (1 <= i <= j, i+j <= K)
    3. glue: F[i] + F[j] <= F[2*i+j]  (0 <= j <= i, 2*i+j <= K)
    Minimize F[2*M]!
    NO periodicity, NO linear tail! If min F[2*M] > 160/137, then its DUAL
    is a NEW STRICTLY STRONGER UNIFORM DOUBLING THEOREM for all r_k(N)!!
    """
    nvars = K  # F[1..K] at index 0..K-1
    rows = []
    rhs = []
    # mono
    for i in range(1, K):
        r = np.zeros(nvars)
        r[i - 1] = 1.0
        r[i] = -1.0
        rows.append(r)
        rhs.append(0.0)
    # sub
    for i in range(1, K + 1):
        for j in range(i, K - i + 1):
            r = np.zeros(nvars)
            r[i + j - 1] += 1.0
            r[i - 1] -= 1.0
            r[j - 1] -= 1.0
            rows.append(r)
            rhs.append(0.0)
    # glue
    for i in range(1, K + 1):
        for j in range(0, i + 1):
            if 2 * i + j <= K:
                r = np.zeros(nvars)
                r[i - 1] += 1.0
                if j > 0:
                    r[j - 1] += 1.0
                r[2 * i + j - 1] -= 1.0
                rows.append(r)
                rhs.append(0.0)
    A_eq = np.zeros((1, nvars))
    A_eq[0, M - 1] = 1.0
    b_eq = np.array([1.0])
    c = np.zeros(nvars)
    c[2 * M - 1] = 1.0
    res = linprog(c, A_ub=np.array(rows), b_ub=np.array(rhs), A_eq=A_eq, b_eq=b_eq, bounds=[(0, None)] * nvars, method='highs')
    return res.fun, res.x

for M, K in [(18, 36), (27, 54), (54, 108), (54, 162), (54, 216), (108, 216), (108, 324), (81, 162), (162, 324)]:
    val, x = solve_free_finite(M, K)
    fr = Fraction(val).limit_denominator(100000)
    print(f"M={M:3d}, K={K:3d}: min F(2M)/F(M) = {val:.12f} ~= {fr} (diff {abs(val-float(fr)):.2e})")
