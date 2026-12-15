import numpy as np
from scipy.optimize import linprog
from fractions import Fraction
from pysat.solvers import Cadical195
from pysat.card import CardEnc, EncType

# 1. Exact r_3(N) for N = 1..40 and smallest counterexample to MeshBarrier.lift (2*b <= q -> b*r(N) <= r(q*N))
def exact_r3(n):
    # variables 1..n represent membership in A subset {1..n}
    base_clauses = []
    for a in range(1, n + 1):
        for d in range(1, n + 1):
            c = a + 2 * d
            if c <= n:
                base_clauses.append([-a, -(a + d), -c])
    lo, hi = 1, n
    best = 1
    while lo <= hi:
        mid = (lo + hi) // 2
        with Cadical195(bootstrap_with=base_clauses) as s:
            cnf = CardEnc.atleast(lits=list(range(1, n + 1)), bound=mid, top_id=n, encoding=EncType.seqcounter)
            for cl in cnf.clauses:
                s.add_clause(cl)
            if s.solve():
                best = mid
                lo = mid + 1
            else:
                hi = mid - 1
    return best

r3 = {n: exact_r3(n) for n in range(1, 41)}
print("Exact r_3(1..40):")
print([r3[n] for n in range(1, 41)])

cexs = []
for N in range(1, 21):
    for b in range(2, 21):
        for q in range(2 * b, 41 // N + 1):
            if b * r3[N] > r3[q * N]:
                cexs.append((q * N, N, b, q, b * r3[N], r3[q * N]))
cexs.sort()
print("Smallest counterexamples (q*N, N, b, q, b*r3(N), r3(q*N)) to 2*b <= q -> b*r3(N) <= r3(q*N):")
for c in cexs[:10]:
    print(" ", c)

# 2. Extract exact rational sparsest piecewise-linear periodic+linear F(x) = (104/89)*x + g(x mod P)
# on period P = 108 (M = 54, so M/2 = 27, 2*M = 108, grid step = 1 => x in Z/108Z, and continuous PWL interpolation!).
# Let's check BOTH P = 54 (if period = M!) and P = 108 (period = 2*M!).
def solve_sparse_periodic(M, P, alpha_num, alpha_den):
    alpha = alpha_num / alpha_den
    # Variables: g[0..P-1], plus u[0..P-1] for L1 second-difference |g[i+1] - 2g[i] + g[i-1]|
    # plus scale: normalize g[0] = 0.
    # For PWL function on unit intervals [i, i+1], convexity/concavity of F(x) + F(y) - F(x+y) and
    # F(x) + F(y) - F(x+y+M) and F(x+2y) - 2F(x+y) is completely checked at the triangulation vertices!
    # Wait: let's recall exact triangulation of unit square [i,i+1] x [j,j+1]:
    # - sub(x,y): F(x+y) <= F(x) + F(y) has piecewise-linear LHS on triangles x+y <= i+j+1 and x+y >= i+j+1.
    #   Vertices are ALL integer corners (i, j) ONLY! (Since x+y = i+j+1 passes through (i+1,j) and (i,j+1)!)
    # - glue_small(x,y): F(x + 2*y) <= F(x) + 2*F(y) (where d = x+y, F(x+2y) - F(x) - 2F(y) <= 0?
    #   WAIT: check exact glue axioms of MeshBarrier!)
    #   Let's check MeshBarrier.lean axioms carefully:
    #   (1) mono: x <= y -> F(x) <= F(y)  <=> g[i+1] - g[i] >= -alpha
    #   (2) sub: F(x+y) <= F(x) + F(y)    <=> g[(i+j)%P] - g[i] - g[j] <= 0
    #   (3) glue: for all a, b >= 0: F(a + 2*b) <= F(a) + 2*F(b) ? NO!
    #       In MeshBarrier, glue is: r(N) <= r(a) + r(b) if a + b >= N (just sub+mono),
    #       AND Roth/Behrend/gluing is: F(2*d - x) + F(x) >= ... NO!
    #       Let's print exact axioms from MeshBarrier.lean in the next step, AND here check the EXACT
    #       axioms we used in our previous 104/89 run!
    pass

print("Done r3 table.")
