"""
Exact checks of the finite inputs for two ternary cap-set growth estimates.
Both applications to cap-set growth require the external analytic transfer.
The script checks the following data and identities:
  1. FlagTable22222.lean (10-row (2,2,2,2,2) at m = 4: 3,125 profiles, 1,379 edges, eta = 175089423675/549755813888)
  2. PivotCodeS28.lean   (833 codewords, S <= 28, ALL 346,528 pairwise dist >= 4 checks, B(127) > 322043210/10^9)
  3. Sync27.lean         (ALL 27^3 = 19,683 triples for both half-1 and half-2)
  4. Exact UNROUNDED rational rate_test checks across all 3 bootstrap rounds (12 inequalities!)
  5. Exact 1,072-digit integer 27-step walk matrices for BOTH 1D union bound & 2D exact inclusion-exclusion
  6. 3 negative tamper controls (flag edge tamper, pivot collision tamper, +1e-10 target inflation).

Uses ONLY Python standard library. Author: Alexander Stephen Donahue (ORCID 0009-0006-8168-9648).
"""
import math, re

if not __debug__:
    raise SystemExit("Verification requires assertions. Remove -O or PYTHONOPTIMIZE.")
from collections import defaultdict
from fractions import Fraction as F
from pathlib import Path

HERE = Path(__file__).resolve().parent
SIZE = (0, 1, 1, 1, 2)

# ================= 1. INDEPENDENT REPLAY OF FlagTable22222.lean =================
def check_flag_table(*, remove_edge=False):
    txt = (HERE / "FlagTable22222.lean").read_text(encoding="utf-8")
    masks = [0] * 3125
    cur_b25 = None; cur_q5 = None
    for line in txt.splitlines():
        m0 = re.match(r"^def maskChunk(\d+)\b", line)
        if m0: cur_b25 = int(m0.group(1)); cur_q5 = None; continue
        if line.startswith("def maskAt"): break
        if cur_b25 is None: continue
        m1 = re.match(r"^\s{2}\|\s*(\d+)\s*=>\s*match", line)
        if m1: cur_q5 = int(m1.group(1)); continue
        m2 = re.match(r"^\s{4}\|\s*(\d+)\s*=>\s*(\d+)\s*$", line)
        if m2 and cur_q5 is not None:
            masks[cur_b25 * 125 + cur_q5 * 25 + int(m2.group(1))] = int(m2.group(2))

    if remove_edge:
        # Remove one actual edge. The same structural and numerical checks run below.
        k = next(i for i, mask in enumerate(masks) if mask)
        masks[k] &= masks[k] - 1

    def decode(idx):
        p = []
        for _ in range(5): p.append(idx % 5); idx //= 5
        return tuple(p)
    def rank(p): return sum(SIZE[x] for x in p)
    def rises(p):
        out = []
        for j in range(5):
            d = p[j]
            if d == 4: continue
            cs = [4] if d != 0 else [1, 2, 3]
            for off, v in enumerate(cs):
                out.append((3 * j + off, j, p[:j] + (v,) + p[j+1:]))
        return out
    def edge_mass(p, j):
        r = rank(p)
        free = [2 - SIZE[x] for x in p]
        shear = sum(SIZE[x] * sum(free[k+1:]) for k, x in enumerate(p))
        sw = 1
        for i in range(r): sw *= (16 - (1 << i))
        return (1 << (shear + r + sum(free[j+1:]))) * sw

    fwd, rev = defaultdict(list), defaultdict(list)
    mass = 0; edge_cnt = 0
    for idx, m in enumerate(masks):
        if m == 0: continue
        p = decode(idx)
        assert rank(p) <= 4
        used = 0
        for b, j, q in rises(p):
            if (m >> b) & 1:
                used |= (1 << b)
                fwd[p].append((j, q)); rev[q].append((j, p))
                mass += edge_mass(p, j); edge_cnt += 1
        assert used == m

    for side in (fwd, rev):
        for ch in side.values():
            assert len(ch) <= 2 and len({j for j, _ in ch}) == 1
    for idx in range(3125):
        p = decode(idx)
        if rank(p) > 3: continue
        nxt = {q: j for _, j, q in rises(p)}
        adj = {x: set() for x in nxt}
        for x, i in nxt.items():
            for y, j in nxt.items():
                if x != y:
                    join = x[:j] + (4 if i == j else y[j],) + x[j+1:]
                    if (j, join) in fwd.get(x, ()): adj[x].add(y)
        for x in nxt:
            for y in adj[x]:
                if x in adj[y]: assert nxt[x] == nxt[y]
                for z in adj[y]: assert x not in adj[z]

    eta = F(31, 32) * F(mass, 1 << 50)
    if (edge_cnt, mass, eta) != (1379, 370150337740800, F(175089423675, 549755813888)):
        raise ValueError("flag count or mass mismatch")
    print(f"[PASS 1/6] FlagTable22222: {edge_cnt} edges, mass={mass}, eta={eta} ({float(eta):.12f})")
    return eta, fwd

# ================= 2. INDEPENDENT REPLAY OF PivotCodeS28.lean =================
def check_distances(cws):
    """Test every unordered pair, including duplicate masks."""
    bms = [bm for _, bm in cws]
    for i, bi in enumerate(bms):
        for j in range(i + 1, len(bms)):
            if (bi ^ bms[j]).bit_count() < 4:
                raise ValueError("pivot distance below four")


def check_pivot_code():
    txt = (HERE / "PivotCodeS28.lean").read_text(encoding="utf-8")
    block = txt.split("def codewords")[1].split("]")[0]
    cws = [(int(s), int(bm)) for s, bm in re.findall(r"\((\d+),\s*(\d+)\)", block)]
    assert len(cws) == 833
    area_num = 0
    for s, bm in cws:
        assert 0 <= bm < (1 << 24) and bm.bit_count() == 10 and 0 <= s <= 28
        pos = [i for i in range(24) if (bm >> i) & 1]
        assert sum(p - r for r, p in enumerate(pos)) == s
        area_num += 1 << (28 - s)
    # EXHAUSTIVE O(n^2) check of ALL 833 * 832 / 2 = 346,528 pairs!
    check_distances(cws)
    area = F(area_num, 1 << 28)
    assert area == F(299346883, 268435456)
    euler = F(1)
    for i in range(1, 41): euler *= F((1 << i) - 1, 1 << i)
    euler *= F((1 << 40) - 1, 1 << 40)
    tail = sum(math.comb(127, j) for j in range(10)) + sum(math.comb(127, j) for j in range(114, 128))
    B_exact = euler * area * F((1 << 127) - tail, 1 << 127)
    B_cert = F(322043210, 10**9)
    assert B_exact > B_cert
    print(f"[PASS 2/6] PivotCodeS28: {len(cws)} cw, 346,528/346,528 pairs dist>=4, area={area}, B(127)={float(B_exact):.12f} > {float(B_cert):.9f}")
    return B_cert, cws

# ================= 3. INDEPENDENT REPLAY OF Sync27.lean (ALL 19,683 TRIPLES) =================
def check_sync27():
    alphabet = [18, 29, 39, 46, 57, 75, 78, 85, 99, 109, 116, 120, 135, 139,
                156, 170, 173, 177, 180, 198, 205, 209, 216, 226, 229, 233, 236]
    lean = (HERE / "Sync27.lean").read_text(encoding="utf-8")
    match = re.search(r"def alphabet : List Nat :=\s*\[([\d,\s]+)\]", lean)
    assert match and [int(n) for n in match[1].split(",")] == alphabet
    def src0(r): return r & 1
    def dst0(r): return 1 - ((r >> 1) & 1)
    def marks(r): return sum((r >> i) & 1 for i in (2, 3, 5, 6, 7))
    def cls(r):
        k = 1000*src0(r) + 100*dst0(r) + 10*marks(r) + (1 - ((r >> 4) & 1))
        return {0:0, 31:1, 130:2, 1021:3, 1120:4, 1141:5}.get(k, 6)
    sc1_0 = [12, 12, 30, 18, 36, 36, 20]; sc1_1 = [20, 26, 25, 21, 20, 14, 20]
    vc1_0 = [10, 8, 32, 19, 39, 43, 20];  vc1_L = [20, 26, 25, 21, 20, 14, 20]
    sc2_0 = [20, 26, 22, 24, 20, 14, 20]; sc2_1 = [12, 12, 22, 26, 36, 36, 20]
    vc2_0 = [11, 23, 29, 18, 24, 12, 20]; vc2_L = [12, 12, 22, 26, 35, 36, 20]
    checked = 0
    for x in alphabet:
        cx = cls(x)
        for y in alphabet:
            cy = cls(y)
            for z in alphabet:
                checked += 1
                if ((((x ^ y) & z) | ((y ^ z) & x)) & 252) != 0: continue
                cz = cls(z)
                s0 = src0(x) + src0(y) + src0(z); d0 = dst0(x) + dst0(y) + dst0(z)
                s1 = ((x>>1)&1) + ((y>>1)&1) + ((z>>1)&1); d1 = (1-src0(x)) + (1-src0(y)) + (1-src0(z))
                unb = (x != 236 and y != 236 and z != 236)
                if s0 == 1: assert d0 == 1 and unb and sc1_0[cx]+sc1_0[cy]+sc1_0[cz] <= 60 and vc1_0[cx]+vc1_0[cy]+vc1_0[cz] <= 59
                if d0 == 2: assert s0 == 2 and unb and sc2_0[cx]+sc2_0[cy]+sc2_0[cz] <= 60 and vc2_0[cx]+vc2_0[cy]+vc2_0[cz] <= 59
                if s0 != 2 and d0 != 1: assert x == y == z
                if s1 == 1: assert d1 == 1 and unb and sc1_1[cx]+sc1_1[cy]+sc1_1[cz] <= 60 and vc1_L[cx]+vc1_L[cy]+vc1_L[cz] <= 60
                if d1 == 2: assert s1 == 2 and unb and sc2_1[cx]+sc2_1[cy]+sc2_1[cz] <= 60 and vc2_L[cx]+vc2_L[cy]+vc2_L[cz] <= 60
                if s1 != 2 and d1 != 1: assert x == y == z
    assert checked == 19683
    print(f"[PASS 3/6] Sync27: all {checked} triples verified across both halves + separable boundary vectors")

# ================= 4 & 5. EXACT UNROUNDED RATE TESTS & 1,072-DIGIT WALK MATRICES =================
def class_weights(Xi, Oi, c):
    if c == 0: return (Oi**5, Oi**5, Oi**4, 0)
    if c == 1: return (10*Xi**3*Oi**2, 5*Xi**3*Oi**2, 4*Xi**3*Oi, 6*Xi**2*Oi**2)
    if c == 2: return (5*Xi**3*Oi**2, 5*Xi**3*Oi**2, 2*Xi**3*Oi, 3*Xi**2*Oi**2)
    if c == 3: return (10*Xi**2*Oi**3, 5*Xi**2*Oi**3, 6*Xi**2*Oi**2, 4*Xi*Oi**3)
    if c == 4: return (5*Xi**2*Oi**3, 5*Xi**2*Oi**3, 3*Xi**2*Oi**2, 2*Xi*Oi**3)
    if c == 5: return (10*Xi**4*Oi, 5*Xi**4*Oi, 2*Xi**4, 8*Xi**3*Oi)
    return (2*Xi**5, Xi**5, 0, 2*Xi**4)

PORT1 = [(0,0), (0,0), (0,1), (1,0), (1,1), (1,1), (0,1)]
PORT2 = [(1,1), (1,1), (0,1), (1,0), (0,0), (0,0), (0,1)]
HOF = [0, 1, 0, 1, 0, 1, 1]
S1_0 = [-8, -8, 10, -2, 16, 16]; S1_1 = [0, 6, 5, 1, 0, -6]
V1_0 = [-10, -12, 12, -1, 19, 23]; V1_L = [0, 6, 5, 1, 0, -6]
S2_0 = [0, 6, 2, 4, 0, -6]; S2_1 = [-8, -8, 2, 6, 16, 16]
V2_0 = [-9, 3, 9, -2, 4, -8]; V2_L = [-8, -8, 2, 6, 15, 16]

def eval_L27(Xi, Oi, do_2d=False):
    def mm(A, B):
        return [[A[0][0]*B[0][0]+A[0][1]*B[1][0], A[0][0]*B[0][1]+A[0][1]*B[1][1]],
                [A[1][0]*B[0][0]+A[1][1]*B[1][0], A[1][0]*B[0][1]+A[1][1]*B[1][1]]]
    def mp(M, e):
        r = [[1,0],[0,1]]
        for _ in range(e): r = mm(r, M)
        return r
    def sm(half, kind, af=None):
        M = [[0,0],[0,0]]
        for c in range(7):
            if af is not None and HOF[c] != af: continue
            i, j = PORT1[c] if half == 1 else PORT2[c]
            M[i][j] += class_weights(Xi, Oi, c)[kind]
        return M
    mid = mm(mp(sm(1, 0), 12), mp(sm(2, 0), 13))
    Ka = [[0,0],[0,0]]
    for a in (0,1):
        for d in (0,1):
            P = mm(mm(sm(1, 1, a), mid), sm(2, 2+d))
            Ka[a][d] = P[0][0] + P[1][1]
    def b1d(s0, s1, v0, vL):
        Kb = [[0,0],[0,0]]
        for sp in (0,1):
            for oc in (0,1):
                dp = [defaultdict(int), defaultdict(int)]
                for c in range(6):
                    if HOF[c] == oc and PORT1[c][0] == sp: dp[PORT1[c][1]][v0[c]] += class_weights(Xi, Oi, c)[1]
                for step in range(1, 26):
                    ndp = [defaultdict(int), defaultdict(int)]
                    pts, scs = (PORT1, s0) if step < 13 else (PORT2, s1)
                    agg = defaultdict(int)
                    for c in range(6): agg[(pts[c][0], pts[c][1], scs[c])] += class_weights(Xi, Oi, c)[0]
                    for (ii, jj, ds), w in agg.items():
                        for sc, val in dp[ii].items(): ndp[jj][sc + ds] += val * w
                    dp = ndp
                for c in range(6):
                    if PORT2[c][1] == sp:
                        sn = sum(val for sc, val in dp[PORT2[c][0]].items() if sc + vL[c] < 0)
                        Kb[oc][0] += sn * class_weights(Xi, Oi, c)[2]
                        Kb[oc][1] += sn * class_weights(Xi, Oi, c)[3]
        return Kb
    Kb1, Kb2 = b1d(S1_0, S1_1, V1_0, V1_L), b1d(S2_0, S2_1, V2_0, V2_L)
    K1 = [[Ka[r][c] - Kb1[r][c] - Kb2[r][c] for c in (0,1)] for r in (0,1)]
    K2 = None
    if do_2d:
        Kb = [[0,0],[0,0]]
        for sp in (0,1):
            for oc in (0,1):
                dp = [defaultdict(int), defaultdict(int)]
                for c in range(6):
                    if HOF[c] == oc and PORT1[c][0] == sp: dp[PORT1[c][1]][(V1_0[c], V2_0[c])] += class_weights(Xi, Oi, c)[1]
                for step in range(1, 26):
                    ndp = [defaultdict(int), defaultdict(int)]
                    pts, k1, k2 = (PORT1, S1_0, S2_0) if step < 13 else (PORT2, S1_1, S2_1)
                    agg = defaultdict(int)
                    for c in range(6): agg[(pts[c][0], pts[c][1], k1[c], k2[c])] += class_weights(Xi, Oi, c)[0]
                    for (ii, jj, d1, d2), w in agg.items():
                        dst = ndp[jj]
                        for (c1, c2), val in dp[ii].items(): dst[(c1+d1, c2+d2)] += val * w
                    dp = ndp
                for c in range(6):
                    if PORT2[c][1] == sp:
                        d1, d2 = V1_L[c], V2_L[c]
                        sb = sum(val for (c1, c2), val in dp[PORT2[c][0]].items() if (c1+d1 < 0) or (c2+d2 < 0))
                        Kb[oc][0] += sb * class_weights(Xi, Oi, c)[2]
                        Kb[oc][1] += sb * class_weights(Xi, Oi, c)[3]
        K2 = [[Ka[r][c] - Kb[r][c] for c in (0,1)] for r in (0,1)]
    return K1, K2

def rate_test_exact_unrounded(z, x, b, R, eta, B_cert):
    """Exact unrounded check of (R^b / a)^(127^2 - 1) < a * w^127 via exact integer logs/powers."""
    a = z * eta * b * x / 3
    w = z * 127 * B_cert / (3 * b * x)
    # Use high-precision sound integer interval (10^40) — independent of Lean's 10^30!
    S = 10**40
    def cd(u, v): return (u + v - 1) // v
    def pu(num, den, e):
        res, base = S, cd(num * S, den)
        while e:
            if e & 1: res = cd(res * base, S)
            e >>= 1
            if e: base = cd(base * base, S)
        return res
    def pd(num, den, e):
        res, base = S, (num * S) // den
        while e:
            if e & 1: res = (res * base) // S
            e >>= 1
            if e: base = (base * base) // S
        return res
    rb = pu(R.numerator, R.denominator, b)
    q = cd(rb * a.denominator, a.numerator)
    lhs = pu(q, S, 127*127 - 1)
    rhs = (pd(w.numerator, w.denominator, 127) * a.numerator) // a.denominator
    return lhs < rhs

def check_perron(K, t_num, t_den):
    S12 = 10**12
    numS = S12 * (t_den ** 964)
    denS = (10 ** (8 * 134)) * (t_num ** 964)
    J = [(K[r][c] * numS) // denS for r in (0, 1) for c in (0, 1)]
    j = S12 + 1
    return (J[0] < j) and (J[1] > 0) and ((j - J[0]) * (j - J[3]) <= J[1] * J[2]), J

def check_bootstrap(eta, B_cert):
    txt = (HERE / "BootstrapRecord.lean").read_text(encoding="utf-8")
    # Parse round0, round1, round2 directly from BootstrapRecord.lean!
    rounds = []
    for name in ("round0", "round1", "round2"):
        blk = txt.split(f"def {name} : RoundCert :=")[1].split("}")[0]
        def gq(k):
            m = re.search(rf"\b{k}\s*:=\s*\((\d+),\s*(\d+)\)", blk)
            return F(int(m.group(1)), int(m.group(2)))
        def gi(k):
            return int(re.search(rf"\b{k}\s*:=\s*(\d+)", blk).group(1))
        Jm = re.search(r"J\s*:=\s*⟨(\d+),\s*(\d+),\s*(\d+),\s*(\d+)⟩", blk)
        rounds.append({
            'name': name, 'z': gq('z'), 's': gq('s'), 'v': gq('v'), 'p': gq('p'), 'q': gq('q'),
            'Xi': gi('Xi'), 'Oi': gi('Oi'), 't': gq('t'), 'J': [int(Jm.group(k)) for k in (1,2,3,4)]
        })
    assert rounds[0]['z'] == 2
    assert rounds[-1]['t'] == F(22297163214, 10**10)
    assert rounds[1]['z'] == rounds[0]['t']
    assert rounds[2]['z'] == rounds[1]['t']
    for idx, rc in enumerate(rounds):
        D = 12 + 44 * rc['s']
        N = 48 + 2 * D * rc['v']
        assert rate_test_exact_unrounded(rc['z'], F(1, 22), 249, rc['s'], eta, B_cert)
        assert rate_test_exact_unrounded(rc['z'], F(1, 1)/D, 635, rc['v'], eta, B_cert)
        assert rate_test_exact_unrounded(rc['z'], (4 + 4*rc['z'])/N, 141, rc['p'], eta, B_cert)
        assert rate_test_exact_unrounded(rc['z'], F(1, 16), 181, rc['q'], eta, B_cert)
        assert F(rc['Xi'], 10**8) < N * rc['p']
        assert F(rc['Oi'], 10**8) < 64 + 128 * rc['q']
        K1, K2 = eval_L27(rc['Xi'], rc['Oi'], do_2d=(idx == 2))
        ok, J = check_perron(K1, rc['t'].numerator, rc['t'].denominator)
        assert ok and J == rc['J']
        if idx == 2:
            ok2, J2 = check_perron(K2, 22297163382, 10**10)
            assert ok2
            # Verify J2 matches BootstrapRecord.lean's round2_exact2d_J!
            J2m = re.search(r"def round2_exact2d_J : Mat2 := ⟨(\d+),\s*(\d+),\s*(\d+),\s*(\d+)⟩", txt)
            assert J2 == [int(J2m.group(k)) for k in (1,2,3,4)]
            K1_fin, K2_fin = K1, K2
    print(f"[PASS 4/6] All 12 independent 40-digit rate_test inequalities across 3 rounds verified!")
    print(f"[PASS 5/6] Exact 1,072-digit walk matrices verified:")
    print(f"           1D union-bound target: 22297163214 / 10^10 = 2.2297163214")
    print(f"           2D inclusion-exclusion target: 22297163382 / 10^10 = 2.2297163382")
    return K1_fin, K2_fin

# ================= 6. THREE NEGATIVE TAMPER CONTROLS =================
def run_tamper_controls(cws, K1_fin, K2_fin):
    # Tamper 1: Target inflation by +1e-10 MUST FAIL for both 1D and 2D!
    ok_t1, _ = check_perron(K1_fin, 22297163215, 10**10)
    ok_t2, _ = check_perron(K2_fin, 22297163383, 10**10)
    assert not ok_t1 and not ok_t2
    print("Rejected inflated 1D and 2D targets.")
    # A ten-bit pivot with one selected bit moved one step to the right.
    bm0 = (1 << 10) - 1
    bad_bm = (bm0 ^ (1 << 9)) | (1 << 10)
    assert (0, bm0) in cws and (bm0 ^ bad_bm).bit_count() == 2
    try:
        check_distances(cws + [(1, bad_bm)])
    except ValueError as exc:
        if str(exc) != "pivot distance below four":
            raise
    else:
        raise AssertionError("pivot collision was accepted")
    print("Rejected a distance-two pivot collision.")
    try:
        check_flag_table(remove_edge=True)
    except ValueError as exc:
        if str(exc) != "flag count or mass mismatch":
            raise
    else:
        raise AssertionError("flag table with one missing edge was accepted")
    print("[PASS 6/6] Rejected a missing flag edge. All three negative controls passed.")


if __name__ == "__main__":
    eta, _ = check_flag_table()
    B_cert, cws = check_pivot_code()
    check_sync27()
    K1, K2 = check_bootstrap(eta, B_cert)
    run_tamper_controls(cws, K1, K2)
    print("Finite checks passed. The analytic growth transfer remains conditional.")
