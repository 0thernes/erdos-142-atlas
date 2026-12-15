from fractions import Fraction
import json

# 1. Exact integer lookup tables G[0..108] for 104/89, 48/41, 32/27!
# Recall from extract_knots.py:
#  - 104/89: scale by 4 * 4806 = 19224 (so d = 54, A = 4*52 = 208, F(d, x) = 208*(54*x) + extra(d, x % 2d)
#            where extra(d, u) = (d - r)*G[q] + r*G[q+1] for 54*u = q*d + r).
#            Wait: check GCD of (208*54, G[0..108]) to keep integers as small as possible!

knots_104_89 = [
    (0,   Fraction(0, 1)),
    (1,   Fraction(55, 2403)),
    (9,   Fraction(40, 267)),
    (12,  Fraction(130, 801)),
    (13,  Fraction(418, 2403)),
    (14,  Fraction(473, 2403)),
    (15,  Fraction(167, 801)),
    (18,  Fraction(59, 267)),
    (24,  Fraction(161, 801)),
    (26,  Fraction(485, 2403)),
    (28,  Fraction(514, 2403)),
    (30,  Fraction(172, 801)),
    (36,  Fraction(52, 267)),
    (39,  Fraction(166, 801)),
    (40,  Fraction(526, 2403)),
    (41,  Fraction(581, 2403)),
    (42,  Fraction(203, 801)),
    (45,  Fraction(71, 267)),
    (53,  Fraction(944, 2403)),
    (54,  Fraction(37, 89)),
    (108, Fraction(0, 1)),
]

knots_48_41 = [
    (0,   Fraction(0, 1)),
    (9,   Fraction(6, 41)),
    (12,  Fraction(20, 123)),
    (15,  Fraction(25, 123)),
    (18,  Fraction(9, 41)),
    (24,  Fraction(25, 123)),
    (30,  Fraction(26, 123)),
    (36,  Fraction(8, 41)),
    (39,  Fraction(26, 123)),
    (42,  Fraction(31, 123)),
    (45,  Fraction(11, 41)),
    (54,  Fraction(17, 41)),
    (108, Fraction(0, 1)),
]

knots_32_27 = [
    (0,   Fraction(0, 1)),
    (13,  Fraction(130, 729)),
    (18,  Fraction(17, 81)),
    (36,  Fraction(16, 81)),
    (41,  Fraction(167, 729)),
    (54,  Fraction(11, 27)),
    (108, Fraction(0, 1)),
]

def build_table(knots, alpha_frac, M=54):
    # Evaluate exact g(i) for i = 0..2*M
    P = 2 * M
    g_frac = []
    for i in range(P + 1):
        for k in range(len(knots) - 1):
            x0, y0 = knots[k]
            x1, y1 = knots[k + 1]
            if x0 <= i <= x1:
                g_frac.append(y0 + (y1 - y0) * Fraction(i - x0, x1 - x0))
                break
    # Find LCM of denominators of alpha_frac and all g_frac
    from math import lcm, gcd
    D = alpha_frac.denominator
    for v in g_frac:
        D = lcm(D, v.denominator)
    A = int(alpha_frac * D)
    G = [int(v * D) for v in g_frac]
    g_all = gcd(A, *G)
    A //= g_all
    G = [v // g_all for v in G]
    # Note: F_norm(i) = A * i + G[i]
    # For general d: F(d, x) = A * M * x + ((d - r)*G[q] + r*G[q+1]) where M*(x % 2d) = q*d + r
    # Check: at x = d, q = M, r = 0 => F(d, d) = (A*M + G[M]) * d
    #        at x = 2d, q = 0, r = 0 => F(d, 2d) = (A*2*M) * d
    return A, G, A * M + G[M], 2 * A * M

for name, kn, afr in [
    ("104/89", knots_104_89, Fraction(26, 2403)),
    ("48/41",  knots_48_41,  Fraction(4, 369)),
    ("32/27",  knots_32_27,  Fraction(8, 729)),
]:
    A, G, fd, f2d = build_table(kn, afr, 54)
    from math import gcd
    g0 = gcd(fd, f2d)
    print(f"\n{name}: A={A}, F(d,d)={fd}*d, F(d,2d)={f2d}*d, ratio={f2d//g0}/{fd//g0}")
    # Verify exact integer triangulation conditions:
    # 1. mono: G[i] <= A + G[i+1] for i=0..107
    ok_mono = all(G[i] <= A + G[i + 1] for i in range(108))
    # 2. sub: G[(i+j)%108] <= G[i] + G[j] for i,j in 0..107
    ok_sub = all(G[(i + j) % 108] <= G[i] + G[j] for i in range(108) for j in range(108))
    # 3. glue at integer (i,j), half-integer (i+1/2, j) [multiply by 2], third-integer (i+1/3, i+1/3) & (i+2/3, i+2/3) [multiply by 3]:
    def glue_int_ok():
        for i in range(108):
            for j in range(108):
                # x_eff = i if j <= i else i + 108
                xe = i if j <= i else i + 108
                if G[i] + G[j] > A * xe + G[(2 * i + j) % 108]:
                    return False
                # half-integer x = i + 1/2, y = j:
                # 2*x_eff = 2*i + 1 if j <= i else 2*i + 1 + 216
                xe2 = (2 * i + 1) if j <= i else (2 * i + 1 + 216)
                # 2*g(i+1/2) = G[i] + G[i+1], 2*g(j) = 2*G[j], 2*g(2i+1+j) = 2*G[(2i+1+j)%108]
                if (G[i] + G[i + 1]) + 2 * G[j] > A * xe2 + 2 * G[(2 * i + 1 + j) % 108]:
                    return False
            # third-integer diagonal (i+1/3, i+1/3) and (i+2/3, i+2/3):
            # 3*F(i+1/3) = A*(3i+1) + 2*G[i] + G[i+1], 3*F(3i+1) = 3*(A*(3i+1) + G[(3i+1)%108])
            if 2 * (2 * G[i] + G[i + 1]) > A * (3 * i + 1) + 3 * G[(3 * i + 1) % 108]:
                return False
            if 2 * (G[i] + 2 * G[i + 1]) > A * (3 * i + 2) + 3 * G[(3 * i + 2) % 108]:
                return False
        return True
    print(f"  ok_mono={ok_mono}, ok_sub={ok_sub}, ok_glue={glue_int_ok()}")
    if name == "104/89":
        print(f"  G_104_89 (len {len(G)}, max {max(G)}): {G}")
    elif name == "48/41":
        # Note 48/41 has knots at multiples of 3! Check if M=18 works directly!
        A18, G18, fd18, f2d18 = build_table([(x//3, y) for x, y in kn], Fraction(12, 369), 18)
        print(f"  48/41 on M=18 (P=36!): A={A18}, F(d,d)={fd18}*d, F(d,2d)={f2d18}*d, G18={G18}")
    elif name == "32/27":
        print(f"  G_32_27 (max {max(G)}): first 20 = {G[:20]}")

# 2. Check minimal finite r_3 bounds proving 81 * r_3(a) <= 26 * (2*a - 1) for ALL a >= 8!
# Using subadditivity from r_3(1..18) = [0,1,2,2,3,4,4,4,4,5,5,6,6,7,8,8,8,8,8]:
r3_exact = [0,1,2,2,3,4,4,4,4,5,5,6,6,7,8,8,8,8,8]
# Suppose we prove ONLY r_3(8) <= 4, r_3(14) <= 8, r_3(18) <= 8 (or r_3(9) <= 5, r_3(18) <= 8)!
# Wait: what upper bound U(a) do we get from subadditivity using ONLY {r_3(3)<=2, r_3(5)<=4, r_3(8)<=4, r_3(10)<=5, r_3(18)<=8}?
base = {0:0, 1:1, 2:2, 3:2, 4:3, 5:4, 6:4, 7:4, 8:4, 9:5, 10:5, 11:6, 12:6, 13:7, 14:8, 15:8, 16:8, 17:8, 18:8}
# Check if using ONLY r_3(8) <= 4, r_3(10) <= 5, r_3(18) <= 8 + subadditivity (with trivial r_3(k) <= k for k<=7, r_3(3)<=2):
def min_subadd_bound(known, Nmax=100):
    U = [k for k in range(Nmax + 1)]
    for k, v in known.items():
        if k <= Nmax:
            U[k] = min(U[k], v)
    changed = True
    while changed:
        changed = False
        for i in range(1, Nmax + 1):
            if U[i] > U[i - 1] + 1:
                U[i] = U[i - 1] + 1; changed = True
            for j in range(1, i // 2 + 1):
                if U[j] + U[i - j] < U[i]:
                    U[i] = U[j] + U[i - j]; changed = True
    return U

for desc, known in [
    ("ONLY r3(8)<=4, r3(18)<=8", {8:4, 18:8}),
    ("r3(3)<=2, r3(8)<=4, r3(10)<=5, r3(18)<=8", {3:2, 8:4, 10:5, 18:8}),
    ("r3(3)<=2, r3(8)<=4, r3(9)<=5, r3(18)<=8", {3:2, 8:4, 9:5, 18:8}),
]:
    U = min_subadd_bound(known, 100)
    fails = [(a, U[a], 81*U[a], 26*(2*a-1)) for a in range(8, 101) if 81*U[a] > 26*(2*a-1)]
    print(f"\nSubadd check [{desc}]: fails on 8..100 = {fails}")

# 3. Compute minimal branch-and-bound proof tree size for r_3(18) <= 8!
# Simple recursive solver with unit propagation (if a,b chosen => forbid 2b-a, 2a-b, (a+b)/2) + upper bound by remaining available!
def count_bb_nodes(n, limit):
    # Prove no 3-AP-free subset of {0..n-1} has size >= limit+1 (i.e. > limit).
    # State: bitmask of chosen `in_s` (popcount k) and available `avail`.
    # Forbid lookup: for each pair (i, j), mask of elements forming a 3-AP with i, j!
    forbid = [[0]*n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            if i == j: continue
            m = 0
            c1 = 2*j - i
            if 0 <= c1 < n: m |= (1 << c1)
            c2 = 2*i - j
            if 0 <= c2 < n: m |= (1 << c2)
            if (i + j) % 2 == 0:
                m |= (1 << ((i + j) // 2))
            forbid[i][j] = m

    # Precompute small exact upper bounds r3(len) for interval packing pruning (or simple popcount)
    # Wait: if we ONLY prune by popcount(in_s) + popcount(avail) <= limit, how many nodes?
    # Even better: pick vertex v in avail that maximizes conflicts (or smallest/middle index)!
    memo_nodes = [0]
    def solve(in_s, avail, k):
        memo_nodes[0] += 1
        rem = avail.bit_count()
        if k + rem <= limit:
            return True  # proved impossible!
        if k > limit:
            return False  # found counterexample!
        # Pick v in avail minimizing branch size: try middle or max degree in avail
        best_v = -1
        best_score = -10**9
        tmp = avail
        while tmp:
            lsb = tmp & -tmp
            v = lsb.bit_length() - 1
            tmp ^= lsb
            # How many elements in avail does picking v forbid?
            killed = 0
            t2 = in_s
            while t2:
                l2 = t2 & -t2
                u = l2.bit_length() - 1
                t2 ^= l2
                killed |= forbid[u][v]
            score = (killed & avail).bit_count() * 100 - abs(2*v - (n-1))
            if score > best_score:
                best_score = score
                best_v = v
        # Branch 1: include best_v
        killed = (1 << best_v)
        t2 = in_s
        while t2:
            l2 = t2 & -t2
            u = l2.bit_length() - 1
            t2 ^= l2
            killed |= forbid[u][best_v]
        if not solve(in_s | (1 << best_v), avail & ~killed, k + 1):
            return False
        # Branch 2: exclude best_v
        if not solve(in_s, avail & ~(1 << best_v), k):
            return False
        return True

    ok = solve(0, (1 << n) - 1, 0)
    return ok, memo_nodes[0]

for n, lim in [(8, 4), (9, 5), (10, 5), (18, 8)]:
    ok, nodes = count_bb_nodes(n, lim)
    print(f"Pure unit-prop B&B for r_3({n}) <= {lim}: proved={ok}, nodes={nodes}")
