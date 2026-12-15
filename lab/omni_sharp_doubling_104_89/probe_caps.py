import numpy as np
from scipy.optimize import linprog
from fractions import Fraction

def solve_periodic_barrier(M=54, P=108, ratio_cap=None, sparse_for_alpha=None):
    """
    Model: F(x) = alpha * x + g(x mod P) for x >= 0, P = 2*M, normalized so F(M) = 1.
    Piecewise-linear on integer grid x = 0, 1, ..., P-1 with g[0] = 0.
    Then F(M) = alpha*M + g[M] = 1, and F(2*M) = alpha*2*M + g[0] = 2*alpha*M.
    So the doubling ratio F(2*M) / F(M) = 2 * M * alpha!

    Wait: let's check ALL continuous inequalities on F(x) = alpha*x + g(x mod P):
    1. Mono: F(i+1) >= F(i)  <=>  alpha + g[(i+1)%P] - g[i] >= 0.
    2. Sub: F(x+y) <= F(x) + F(y) for all real x, y >= 0.
       Since F(x) - alpha*x = g(x mod P) is P-periodic and linear on unit intervals,
       F(x+y) - F(x) - F(y) = g((x+y)%P) - g(x%P) - g(y%P).
       On each unit square [i, i+1] x [j, j+1], the diagonal x+y = i+j+1 cuts it into 2 triangles;
       the vertices of BOTH triangles are ONLY the 4 integer corners (i,j), (i+1,j), (i,j+1), (i+1,j+1)!
       So subadditivity holds for ALL real x, y >= 0 iff:
         g[(i+j)%P] - g[i] - g[j] <= 0  for all 0 <= i, j < P!
    3. Glue: F(x) + F(y) <= F(2*x + y) for all real 0 <= y <= x.
       Let's rewrite: F(2x+y) - F(x) - F(y) = alpha*x + g((2x+y)%P) - g(x%P) - g(y%P) >= 0.
       WAIT A SECOND!
       For x >= P (or large x): since g >= 0 (from sub(i, P-i): 0 = g[0] <= g[i] + g[P-i], Wait: we want g >= 0 too! Let's enforce g[i] >= 0 so alpha*x <= F(x)!):
       If g[i] <= G_max for all i, then for x >= 2*G_max / alpha, alpha*x >= 2*G_max >= g(x%P) + g(y%P) - g((2x+y)%P) AUTOMATICALLY!
       Wait: what about x in [0, 2*G_max/alpha]? In particular for x in [0, 2*P]:
       Let's check ALL real 0 <= y <= x with x <= K*P:
       On a unit square (i <= x <= i+1, j <= y <= j+1) with y <= x:
       The breakpoints of 2x+y are 2x+y = integer (2i+j, 2i+j+1, 2i+j+2, 2i+j+3).
       Where do lines 2x+y = c intersect the boundaries of the unit square and the diagonal y = x?
       - With x = i or i+1: integer points (i, j), (i+1, j), etc.
       - With y = j or j+1: half-integer x points (i + 0.5, j), (i + 0.5, j+1)!
       - With y = x (when i = j): 3x = integer => third-integer points (i + 1/3, i + 1/3) and (i + 2/3, i + 2/3)!
       Notice: since g is periodic mod P, for x = q*P + u (q >= 0, u in [0, P)):
       alpha*x + g((2x+y)%P) - g(x%P) - g(y%P) is INCREASING in q!
       Wait: for fixed u = x%P and v = y%P:
       - If v <= u, the smallest x >= y with (x%P, y%P) = (u, v) is x = u, y = v (q = 0)!
       - If v > u, the smallest x >= y with (x%P, y%P) = (u, v) is x = P + u, y = v (q = 1)!
       OH!! THAT'S EXACT FOR ALL REAL 0 <= y <= x < infty WITH ZERO APPROXIMATION!!
       Let's double check that!
       For ANY real 0 <= y <= x: write x = q1*P + u, y = q2*P + v with u, v in [0, P) and q1 >= q2 >= 0.
       If u >= v: x = q1*P + u >= u, so alpha*x >= alpha*u, and (2x+y)%P = (2u+v)%P, so LHS(x,y) >= LHS(u,v).
       If u < v: then q1 >= q2 + 1 >= 1, so x >= P + u, so alpha*x >= alpha*(P+u), so LHS(x,y) >= LHS(P+u, v)!
       AND on [0, P)^2:
       - Region u >= v: vertices of subdivision by 2u+v in Z are:
         (i, j) with j <= i; (i+1/2, j) with j <= i; (i+1/3, i+1/3); (i+2/3, i+2/3)!
       - Region u < v: vertices of subdivision by 2u+v in Z are:
         (i, j) with i < j; (i+1/2, j) with i+1 <= j (Wait: when u = i+1/2 < j => i+1 <= j; and at the boundary u = v, x = P+u > u, which is strictly weaker than q=0 u=v!).
       SO CHECKING THOSE FINITE LINEAR INEQUALITIES GUARANTEES `glue` FOR ALL REAL 0 <= y <= x < INFINITY!
    4. Optional universal Stanley lift cap `ratio_cap`:
       F(x) <= ratio_cap * alpha * x for all x > 0.
       Since F(0) = 0, F(x) = alpha*x + g(x%P), and g >= 0, F(x)/x <= ratio_cap * alpha for all x > 0
       iff g[i] <= (ratio_cap - 1) * alpha * i for all i = 1, ..., P-1!
       (Because for x >= P, F(x) <= alpha*x + max g <= ... wait: on each interval [i, i+1], F(x) - C*x is linear,
       so it's <= 0 on [0, P] iff <= 0 at all i = 0..P; and for x >= P, since g(x%P) = g(u) <= (ratio_cap - 1)*alpha*u <= (ratio_cap - 1)*alpha*x automatically!)
       WAIT A SECOND! That's ALSO 100% EXACT FOR ALL REAL x >= 0!!
    """
    # Variables: [alpha, g_1, ..., g_{P-1}]  (g_0 = 0 fixed)
    # Index 0 is alpha, index i (1..P-1) is g_i.
    nvars = P
    def idx_g(r):
        r = r % P
        return None if r == 0 else r

    rows = []
    rhs = []

    # Normalization: alpha*M + g[M] = 1  (equality)
    A_eq = np.zeros((1, nvars))
    A_eq[0, 0] = M
    A_eq[0, idx_g(M)] = 1.0
    b_eq = np.array([1.0])

    def add_ineq(terms, bound):
        row = np.zeros(nvars)
        for k, v in terms:
            if k is not None:
                row[k] += v
        rows.append(row)
        rhs.append(bound)

    # 1. Mono: -alpha - g[(i+1)%P] + g[i] <= 0
    for i in range(P):
        add_ineq([(0, -1.0), (idx_g(i + 1), -1.0), (idx_g(i), 1.0)], 0.0)

    # 2. Sub: g[(i+j)%P] - g[i] - g[j] <= 0
    for i in range(1, P):
        for j in range(i, P):
            add_ineq([(idx_g(i + j), 1.0), (idx_g(i), -1.0), (idx_g(j), -1.0)], 0.0)

    # 3. Glue helper: for real u in [0, P), v in [0, P), x_eff = u if u >= v else P + u:
    # We need: -alpha * x_eff + g(u) + g(v) - g(2u+v) <= 0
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
        for k, w in g_interp(u):
            terms.append((k, w))
        for k, w in g_interp(v):
            terms.append((k, w))
        for k, w in g_interp(2.0 * u + v):
            terms.append((k, -w))
        add_ineq(terms, 0.0)

    # Integer vertices (i, j)
    for i in range(P):
        for j in range(P):
            add_glue_pt(float(i), float(j))
    # Half-integer x vertices (i + 0.5, j)
    for i in range(P):
        for j in range(P):
            add_glue_pt(i + 0.5, float(j))
    # Third-integer diagonal vertices (i + 1/3, i + 1/3) and (i + 2/3, i + 2/3)
    for i in range(P):
        add_glue_pt(i + 1.0 / 3.0, i + 1.0 / 3.0)
        add_glue_pt(i + 2.0 / 3.0, i + 2.0 / 3.0)

    # 4. Ratio cap: g[i] - (ratio_cap - 1) * i * alpha <= 0
    if ratio_cap is not None:
        for i in range(1, P):
            add_ineq([(idx_g(i), 1.0), (0, -(ratio_cap - 1.0) * i)], 0.0)

    A_ub = np.array(rows)
    b_ub = np.array(rhs)
    bounds = [(0, None)] * nvars  # alpha >= 0, g_i >= 0

    c = np.zeros(nvars)
    c[0] = 2.0 * M  # minimize 2*M*alpha = F(2M)/F(M)

    res = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=bounds, method='highs')
    if not res.success:
        return None
    alpha = res.x[0]
    g = np.zeros(P)
    g[1:] = res.x[1:]
    max_ratio = max((alpha * i + g[i]) / (alpha * i) for i in range(1, P))
    return res.fun, alpha, g, max_ratio

for cap_name, cap in [
    ("NO cap (free)", None),
    ("9/4 = 2.25 (ALL sharp Stanley lifts a>=3: r3(a)/(2a-1)<=4/9)", 9/4),
    ("5/2 = 2.50 (ALL 2a Stanley lifts a>=3: r3(a)/(2a)<=2/5)", 5/2),
    ("2.00 (MeshBarrier false 2b<=q lift)", 2.0),
]:
    out = solve_periodic_barrier(M=54, P=108, ratio_cap=cap)
    if out is None:
        print(f"{cap_name}: INFEASIBLE")
    else:
        val, alpha, g, mr = out
        frac = Fraction(val).limit_denominator(10000)
        print(f"{cap_name}:")
        print(f"  min F(2M)/F(M) = {val:.12f}  ~= {frac} (diff {abs(val - float(frac)):.2e}),  max(F(x)/(alpha*x)) = {mr:.6f}")
