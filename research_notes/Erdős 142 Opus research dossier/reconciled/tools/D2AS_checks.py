# AI-assisted working document, not peer-reviewed.
# Written by claude-fable-5-2 (interrupted earlier run, 2026-12-01 PT); re-run unchanged by claude-sonnet-5-5 (delta update, delta reader astra), 2026-12-01 PT.
#
# D2AS_checks.py
# Own small exact recomputations of finite claims found in the Astra 6.2 delta
# (seats/astra-*.md, lab/astra_*). Every check is about a VARIANT or a finite
# instance (bounded differences, cyclic groups, finite groups, small intervals),
# never about the asymptotic formula asked for in Erdos Problem #142.
# Standard library only. Inputs are literals copied from the other team's files
# (read-only data); none of their code is imported or run.
#
# Usage: py -3.12 D2AS_checks.py <out_json> [oeis_dir]
# oeis_dir (optional) holds b334187.txt, b262347.txt, b003002.txt fetched from oeis.org.
import itertools
import json
import pathlib
import sys
import time
from fractions import Fraction

LOG = {"checks": {}, "started": time.strftime("%Y-%m-%d %H:%M:%S")}


def record(name, ok, **data):
    LOG["checks"][name] = {"ok": bool(ok), **data}
    print(("PASS " if ok else "FAIL ") + name, json.dumps(data, sort_keys=True)[:300])
    assert ok, name


# ---------------------------------------------------------------- A. periodic lower words
def cyc_hits(occ, p, d):
    return sum(1 for a in range(p) if a in occ and (a + d) % p in occ and (a + 2 * d) % p in occ)


def word_set(w):
    return {i for i, c in enumerate(w) if c == "1"}


WORDS = {
    "D27_p28": (set([0, 1, 3, 4, 9, 10, 12, 13]), 28, 27),
    "D28_p29": (word_set("11000000000000000110110000110"), 29, 28),
    "D29_36_p37": (word_set("0100010000000001000000110011000001011"), 37, 36),
    "D37_38_p39": (word_set("000100000001100110000001011010001000000"), 39, 38),
    "D39_51_p52": (set([0, 1, 3, 7, 8, 10, 18, 32, 37, 38, 41, 43]), 52, 51),
    "D52_64_p65": (set([0, 1, 7, 8, 17, 18, 21, 22, 31, 32, 38, 39, 51, 53]), 65, 64),
}
for name, (occ, p, dmax) in WORDS.items():
    hits = [cyc_hits(occ, p, d) for d in range(1, dmax + 2)]
    ok = all(h == 0 for h in hits[:dmax]) and hits[dmax] == len(occ)
    record("lower_word_" + name, ok, ones=len(occ), period=p, free_through=dmax,
           density=str(Fraction(len(occ), p)), hits_at_next_step=hits[dmax])

# ---------------------------------------------------------------- B. sharpness word
W41 = "11011000011011000000000000011011000011011"
S41 = sorted(word_set(W41))
ap3 = any((2 * b - a) in set(S41) for a, b in itertools.combinations(S41, 2))
record("sharp_word_41", len(W41) == 41 and len(S41) == 16 and not ap3
       and 13 * 16 - 3 * 41 == 85 and 7 * 16 - 2 * 41 == 30,
       length=len(W41), ones=len(S41), surplus_3_13=13 * 16 - 3 * 41, surplus_2_7=7 * 16 - 2 * 41)

# ---------------------------------------------------------------- C. Z/27 classification
P27 = 27
TRIPLES = set()
for a in range(P27):
    for d in range(1, P27):
        TRIPLES.add(frozenset(((a) % P27, (a + d) % P27, (a + 2 * d) % P27)))
assert all(len(t) == 3 for t in TRIPLES)
by_max = [[] for _ in range(P27)]
for t in TRIPLES:
    m = sum(1 << v for v in t)
    by_max[max(t)].append(m)

found = {}


def dfs(start, mask, size):
    found.setdefault(size, []).append(mask)
    for v in range(start, P27):
        nm = mask | (1 << v)
        if any((nm & t) == t for t in by_max[v]):
            continue
        dfs(v + 1, nm, size + 1)


dfs(0, 0, 0)
maxsize = max(found)
tops = found[maxsize]


def rot(mask, s):
    return ((mask << s) | (mask >> (P27 - s))) & ((1 << P27) - 1)


classes = {min(rot(m, s) for s in range(P27)) for m in tops}
Pm = sum(1 << v for v in [0, 1, 3, 4, 9, 10, 12, 13])
Qm = sum(1 << v for v in [5, 7, 8, 10, 14, 19, 25, 26])
neon_word = "000001011010001000010000011"
record("z27_fully_free_sets", maxsize == 8 and len(tops) == 2187 and len(classes) == 81
       and Pm in tops and Qm in tops
       and min(rot(Pm, s) for s in range(P27)) != min(rot(Qm, s) for s in range(P27))
       and bin(Pm ^ Qm).count("1") == 14 and word_set(neon_word) == {5, 7, 8, 10, 14, 19, 25, 26},
       max_size=maxsize, sets=len(tops), rotation_classes=len(classes), P_xor_Q=bin(Pm ^ Qm).count("1"),
       disagreement_lower_bound=str(Fraction(14, 54)))

# ---------------------------------------------------------------- D. multilag orbits
ORB = {27: "000000000000011011000011011", 21: "100110000001010000001",
       28: "0100101000001000110001000001"}


def stats(w):
    p = len(w)
    occ = word_set(w)
    free19 = all(cyc_hits(occ, p, d) == 0 for d in range(1, 20))
    M = {d: sum(1 for i in occ if (i - d) % p not in occ) for d in range(1, 28)}
    return p, len(occ), free19, M


S = {}
for p, w in ORB.items():
    pp, o, free19, M = stats(w)
    assert pp == p and free19
    S[p] = (o, M)
mix = {27: 3, 21: 3, 28: 1}
length = sum(mix[p] * p for p in mix)
ones = sum(mix[p] * S[p][0] for p in mix)
surplus = [sum(mix[p] * (2 * S[p][1][d] - S[p][0]) for p in mix) for d in range(1, 28)]
claimed = [12, 28, 18, 22, 30, 34, 30, 22, 12, 22, 24, 22, 24, 32, 30, 34, 18, 16, 30, 28, 0, 28, 24, 16, 24, 16, 0]
mix2 = {27: 3, 21: 4}
record("multilag_three_orbit_mixture",
       (S[27][0], S[27][1][21], S[27][1][27]) == (8, 6, 0)
       and (S[21][0], S[21][1][21], S[21][1][27]) == (6, 0, 6)
       and (S[28][0], S[28][1][21], S[28][1][27]) == (8, 7, 7)
       and length == 172 and ones == 50 and surplus == claimed
       and Fraction(sum(mix2[p] * S[p][0] for p in mix2), sum(mix2[p] * p for p in mix2)) == Fraction(16, 55)
       and sum(mix2[p] * (2 * S[p][1][27] - S[p][0]) for p in mix2) == 0
       and Fraction(25, 86) - Fraction(384, 1321) == Fraction(1, 113606)
       and Fraction(384, 1321) - Fraction(2, 7) == Fraction(46, 9247)
       and Fraction(25, 86) - Fraction(2, 7) == Fraction(3, 602)
       and Fraction(8, 27) - Fraction(517, 1746) == Fraction(1, 5238),
       length=length, ones=ones, density=str(Fraction(ones, length)), surplus_vector_matches=surplus == claimed)

W97 = "0010110100010110000000000101100011010000000000110100010110100000000000001101100001101100000000000"
p97, o97, free97, M97 = stats(W97)
record("multilag_97_cycle", p97 == 97 and o97 == 28 and free97 and M97[21] == 18 and M97[27] == 18,
       period=p97, ones=o97, births21=M97[21], births27=M97[27])

# ---------------------------------------------------------------- E. finite groups
def heis(m):
    sites = list(itertools.product(range(m), repeat=3))

    def mul(a, g):
        return ((a[0] + g[0]) % m, (a[1] + g[1]) % m, (a[2] + g[2] + a[0] * g[1]) % m)
    return sites, mul


def supports(sites, mul, k):
    ordered = 0
    sup = set()
    for a in sites:
        for g in sites:
            w = [a]
            for _ in range(k - 1):
                w.append(mul(w[-1], g))
            if len(set(w)) == k:
                ordered += 1
                sup.add(frozenset(w))
    return ordered, sup


def free(sup, A):
    return not any(s <= A for s in sup)


s4, mul4 = heis(4)
o4, sup4 = supports(s4, mul4, 4)
W32 = [0, 4, 5, 6, 9, 11, 12, 13, 14, 16, 18, 20, 21, 22, 24, 26,
       33, 35, 36, 37, 38, 40, 44, 45, 46, 48, 50, 56, 58, 60, 61, 62]
A32 = {(i // 16, i // 4 % 4, i % 4) for i in W32}
record("H4_four_term_witness", o4 == 3584 and len(sup4) == 832 and len(A32) == 32 and free(sup4, A32),
       ordered=o4, supports=len(sup4), witness=len(A32))

o45, sup45 = supports(s4, mul4, 5)
A48 = {s for s in s4 if s[0] != 0}
# Upper bound 48: the eight cycles of the increment (1,1,0) partition H4, each window of 5
# consecutive cycle points is a forbidden word, and a cyclic 8-set with no 5 consecutive has <= 6.
g110 = (1, 1, 0)
cycles = []
seen = set()
for y in range(4):
    for z in range(2):
        c = [(0, y, z)]
        for _ in range(7):
            c.append(mul4(c[-1], g110))
        assert len(set(c)) == 8 and mul4(c[-1], g110) == c[0]
        cycles.append(c)
        seen |= set(c)
cap8 = max(bin(mk).count("1") for mk in range(256)
           if not any(all((mk >> ((t + j) % 8)) & 1 for j in range(5)) for t in range(8)))
record("H4_five_term_48", o45 == 1024 and len(sup45) == 512 and len(A48) == 48 and free(sup45, A48)
       and len(seen) == 64 and cap8 == 6,
       ordered=o45, supports=len(sup45), witness=len(A48), cycle_cap=cap8, upper=8 * cap8)


def abelian(mods):
    sites = list(itertools.product(*[range(m) for m in mods]))

    def add(a, g):
        return tuple((x + u) % m for x, u, m in zip(a, g, mods))
    return sites, add


sz, addz = abelian((4, 4, 4))
oz, supz = supports(sz, addz, 4)
W36 = [0, 1, 2, 4, 5, 7, 8, 9, 10, 14, 16, 17, 19, 20, 21, 23, 25, 26, 27, 28, 32, 33, 34, 36,
       40, 41, 42, 45, 46, 47, 50, 53, 54, 55, 56, 62]
A36 = {(i // 16, i // 4 % 4, i % 4) for i in W36}
record("Z4cubed_four_term_witness", len(supz) == 448 and len(A36) == 36 and free(supz, A36),
       supports=len(supz), witness=len(A36))

s8, add8 = abelian((8, 8))
o8, sup8 = supports(s8, add8, 4)
W28 = [0, 1, 3, 4, 5, 9, 10, 12, 13, 14, 16, 17, 19, 20, 21, 27, 31, 35, 41, 42, 44, 45, 46, 48,
       49, 52, 53, 55]
A28 = {(i // 8, i % 8) for i in W28}
record("Z8squared_four_term_witness", len(sup8) == 1632 and len(A28) == 28 and free(sup8, A28),
       supports=len(sup8), witness=len(A28))

s5, mul5 = heis(5)
o5, sup5 = supports(s5, mul5, 4)
G42 = [0, 1, 4, 7, 9, 15, 16, 18, 22, 25, 26, 29, 34, 35, 37, 38, 45, 55, 56, 57, 60, 61, 62, 65,
       66, 67, 78, 79, 80, 81, 82, 88, 91, 93, 94, 100, 101, 103, 106, 110, 114, 118]
A42 = {(i // 25, i // 5 % 5, i % 5) for i in G42}
# odd-modulus straightening T(x,y,z) = (x, y, z - xy/2), 1/2 = 3 mod 5: image has <= 3 points per affine line
T42 = {(x, y, (z - 3 * x * y) % 5) for x, y, z in A42}
sa, adda = abelian((5, 5, 5))
lines = set()
for a in sa:
    for d in sa:
        if d != (0, 0, 0):
            lines.add(frozenset(tuple((a[i] + j * d[i]) % 5 for i in range(3)) for j in range(5)))
maxline = max(len(l & T42) for l in lines)
record("H5_four_term_witness_42", o5 == 15500 and len(sup5) == 3875 and len(A42) == 42 and free(sup5, A42)
       and len(lines) == 775 and maxline == 3,
       ordered=o5, supports=len(sup5), witness=len(A42), affine_lines=len(lines), max_points_on_line=maxline)

# moment identity excluding size 50 given plane maximum 11 (five.md)
record("H5_upper_49_identity", 31 * 50 == 1550 and 6 * 50 * 49 - 16 * 31 * 50 + 66 * 155 == 130,
       value=6 * 50 * 49 - 16 * 31 * 50 + 66 * 155)

# ---------------------------------------------------------------- F. short intervals
def ap_masks(n, k):
    out = []
    for a in range(n):
        d = 1
        while a + (k - 1) * d < n:
            out.append(sum(1 << (a + i * d) for i in range(k)))
            d += 1
    return out


def max_free(n, k):
    aps = ap_masks(n, k)
    by_last = [[] for _ in range(n)]
    for m in aps:
        by_last[m.bit_length() - 1].append(m)
    best = [0, 0]

    def go(v, mask, size):
        if v == n:
            if size > best[0]:
                best[0], best[1] = size, 1
            elif size == best[0]:
                best[1] += 1
            return
        if size + (n - v) < best[0]:
            return
        nm = mask | (1 << v)
        if not any((nm & t) == t for t in by_last[v]):
            go(v + 1, nm, size + 1)
        go(v + 1, mask, size)
    go(0, 0, 0)
    return best[0], best[1]


bad = []
pairs = 0
for k in range(3, 9):
    for n in range(1, 2 * k + 1):
        r, cnt = max_free(n, k)
        if n < k:
            exp = (n, 1)
        elif n <= 2 * k - 2:
            exp = (n - 1, 2 * k - n)
        elif n == 2 * k - 1 and k % 2 == 1:
            exp = (n - 1, 1)
        elif n == 2 * k - 1:
            m = k // 2
            exp = (n - 2, 3 * m * (m + 1) // 2)
        else:
            exp = (n - 2, ((k + 1) // 2) ** 2)
        pairs += 1
        if (r, cnt) != exp:
            bad.append((k, n, r, cnt, exp))
record("short_interval_table_k3_to_8", not bad and max_free(7, 4)[0] == 5 and max_free(11, 6)[0] == 9,
       pairs_checked=pairs, r4_7=max_free(7, 4)[0], r6_11=max_free(11, 6)[0], mismatches=bad[:5])

# ---------------------------------------------------------------- G. four-term saturation
def saturation(n, k):
    aps = ap_masks(n, k)
    by_last = [[] for _ in range(n)]
    for m in aps:
        by_last[m.bit_length() - 1].append(m)
    near = [[] for _ in range(n)]  # near[x]: AP masks through x with x removed
    for m in aps:
        for x in range(n):
            if (m >> x) & 1:
                near[x].append(m & ~(1 << x))
    best = [n + 1, 0]

    def maximal(mask):
        for x in range(n):
            if not (mask >> x) & 1:
                if not any((mask & t) == t for t in near[x]):
                    return False
        return True

    def go(v, mask, size):
        if size > best[0]:
            return
        if v == n:
            if maximal(mask):
                if size < best[0]:
                    best[0], best[1] = size, 1
                elif size == best[0]:
                    best[1] += 1
            return
        # a skipped site v must eventually be blocked; cheap necessary test deferred to the end
        nm = mask | (1 << v)
        if not any((nm & t) == t for t in by_last[v]):
            go(v + 1, nm, size + 1)
        go(v + 1, mask, size)
    go(0, 0, 0)
    return best[0], best[1]


SAT_CLAIM = {12: (7, 26), 13: (7, 25), 14: (7, 14), 15: (7, 6), 16: (7, 2),
             17: (8, 70), 18: (8, 26), 19: (8, 10), 20: (8, 3)}
t0 = time.time()
sat = {n: saturation(n, 4) for n in range(1, 21)}
record("saturation4_census_1_20", all(sat[n] == SAT_CLAIM[n] for n in SAT_CLAIM)
       and sat[4] == (3, 4) and sat[8] == (5, 10),
       values={str(n): list(sat[n]) for n in sat}, seconds=round(time.time() - t0, 1))

# ---------------------------------------------------------------- H. complement census
def maximizers(n):
    aps = ap_masks(n, 3)
    by_last = [[] for _ in range(n)]
    for m in aps:
        by_last[m.bit_length() - 1].append(m)
    best = [0]
    sets = []

    def go(v, mask, size):
        if size + (n - v) < best[0]:
            return
        if v == n:
            if size > best[0]:
                best[0] = size
                sets.clear()
            sets.append(mask)
            return
        nm = mask | (1 << v)
        if not any((nm & t) == t for t in by_last[v]):
            go(v + 1, nm, size + 1)
        go(v + 1, mask, size)
    go(0, 0, 0)
    full = (1 << n) - 1
    costs = [sum(1 for t in aps if ((full ^ m) & t) == t) for m in sets]
    return best[0], sets, costs


r7, sets7, costs7 = maximizers(7)
rule = all((c == 1) == (((m >> 2) & 1) == ((m >> 4) & 1)) for m, c in zip(sets7, costs7))
other_pairs = []
for i, j in itertools.combinations(range(7), 2):
    table = {}
    okp = True
    for m, c in zip(sets7, costs7):
        key = ((m >> i) & 1, (m >> j) & 1)
        if table.setdefault(key, c) != c:
            okp = False
    if okp:
        other_pairs.append((i + 1, j + 1))
census = {}
for n in range(1, 25):
    r, sets, costs = maximizers(n)
    census[n] = (r, len(sets), min(costs), max(costs))
record("complement_census_small", r7 == 4 and len(sets7) == 10 and sorted(set(costs7)) == [0, 1] and rule
       and other_pairs == [(3, 5)],
       maximizers_7=len(sets7), costs_7=sorted(set(costs7)), determining_pairs=other_pairs,
       census={str(n): list(census[n]) for n in census})

# ---------------------------------------------------------------- I. OEIS comparisons (optional)
if len(sys.argv) > 2:
    od = pathlib.Path(sys.argv[2])

    def bfile(name):
        vals = {}
        for line in (od / name).read_text(encoding="ascii", errors="replace").splitlines():
            parts = line.split()
            if len(parts) >= 2 and parts[0].lstrip("-").isdigit():
                vals[int(parts[0])] = int(parts[1])
        return vals
    a262347 = bfile("b262347.txt")
    a003002 = bfile("b003002.txt")
    tri = bfile("b334187.txt")
    flat = [tri[i] for i in sorted(tri)]
    rows = {}
    pos = 0
    n = 0
    while pos < len(flat):
        width = a003002[n] + 1 if n >= 1 else 1
        rows[n] = flat[pos:pos + width]
        pos += width
        n += 1
    nmax = n - 1
    lc_fail = [n for n in range(1, nmax + 1)
               if any(rows[n][j] ** 2 < rows[n][j - 1] * rows[n][j + 1] for j in range(1, len(rows[n]) - 1))]
    record("oeis_A334187_tail_and_logconcavity",
           rows[58][17:20] == [34226, 187, 2] and rows[59][17:20] == [85112, 500, 4]
           and all(rows[n][-1] == a262347[n] for n in range(1, min(nmax, max(a262347)) + 1))
           and all(census[n][1] == a262347[n] for n in census),
           triangle_rows_through=nmax, logconcavity_failures=lc_fail,
           A262347_39=a262347.get(39), A262347_40=a262347.get(40),
           row58_tail=rows[58][17:20], row59_tail=rows[59][17:20])

# ---------------------------------------------------------------- J. first lift at 7 and 10 sites
# Multilinear identity at N = 7: (1-x3)g012 + x3 g123 + x3 g345 + (1-x3)g456 + x3 g036 = 4 - sum x_i.
def lin_times_x(j, E):          # x_j * (2 - sum_{i in E} x_i), linearised with y_jj = x_j
    out = {("x", j): Fraction(2)}
    for i in E:
        key = ("x", j) if i == j else ("y", min(i, j), max(i, j))
        out[key] = out.get(key, 0) - 1
    return out


def lin_g(E):
    out = {("c",): Fraction(2)}
    for i in E:
        out[("x", i)] = out.get(("x", i), 0) - 1
    return out


def add_to(acc, term, sign=1):
    for key, val in term.items():
        acc[key] = acc.get(key, 0) + sign * val


acc = {}
for E in [(0, 1, 2), (4, 5, 6)]:
    add_to(acc, lin_g(E))
    add_to(acc, lin_times_x(3, E), -1)
for E in [(1, 2, 3), (3, 4, 5), (0, 3, 6)]:
    add_to(acc, lin_times_x(3, E))
target = {("c",): Fraction(4)}
for i in range(7):
    target[("x", i)] = Fraction(-1)
acc = {k: v for k, v in acc.items() if v != 0}
ident7 = acc == target

X = [22, 16, 14, 17, 14, 14, 17, 14, 16, 22]
TRI = ["12 10 11 10 12 11 12 12 20", "4 9 8 4 9 8 10 12", "8 4 6 8 6 8 12", "8 8 6 8 9 11",
       "6 8 6 4 12", "8 4 8 10", "8 9 11", "4 10", "12"]
Y = [[0] * 10 for _ in range(10)]
for i in range(10):
    Y[i][i] = X[i]
for i, row in enumerate(TRI):
    for off, val in enumerate(row.split()):
        j = i + 1 + off
        Y[i][j] = Y[j][i] = int(val)
feasible = all(0 <= x <= 29 for x in X)
rows10 = 0
for i in range(10):
    for j in range(i + 1, 10):
        feasible &= 0 <= Y[i][j] <= min(X[i], X[j]) and X[i] + X[j] - Y[i][j] <= 29
        rows10 += 3
for a in range(10):
    d = 1
    while a + 2 * d < 10:
        E = (a, a + d, a + 2 * d)
        feasible &= sum(X[i] for i in E) <= 58
        rows10 += 1
        for j in range(10):
            sy = sum(Y[j][i] for i in E)
            feasible &= sy <= 2 * X[j] and 2 * X[j] + sum(X[i] for i in E) - sy <= 58
            rows10 += 2
        d += 1
record("first_lift_7_identity_and_10_point", ident7 and feasible and sum(X) == 166
       and Fraction(166, 29) - Fraction(40, 7) == Fraction(2, 203)
       and Fraction(60, 13) - Fraction(32, 7) == Fraction(4, 91),
       identity_7=ident7, ten_site_feasible=feasible, objective_10=str(Fraction(sum(X), 29)), rows_checked=rows10)

# ---------------------------------------------------------------- M. arithmetic in the doubling note
b26, lo52, hi52 = Fraction(8, 27), Fraction(14, 65), Fraction(11, 48)
record("doubling_arithmetic",
       Fraction(3, 13) / b26 == Fraction(81, 104) and lo52 / b26 == Fraction(189, 260)
       and hi52 / b26 == Fraction(99, 128) and Fraction(99, 128) < Fraction(81, 104)
       and lo52 / Fraction(10, 37) == Fraction(259, 325) and hi52 / Fraction(10, 37) == Fraction(407, 480)
       and hi52 - lo52 == Fraction(43, 3120) and Fraction(61, 250) - Fraction(3, 13) == Fraction(43, 3250)
       and Fraction(56, 177) - Fraction(6, 19) == Fraction(2, 3363)
       and (Fraction(6, 19) - Fraction(8, 27)) / (Fraction(56, 177) - Fraction(6, 19)) == Fraction(295, 9)
       and Fraction(16, 39) - Fraction(11, 27) == Fraction(1, 351),
       Q26=[str(lo52 / b26), str(hi52 / b26)])

# ---------------------------------------------------------------- four-term lower words (context for lean/)
def cyc_free_k(occ, p, k, dmax):
    return all(not all((a + i * d) % p in occ for i in range(k)) for a in range(p) for d in range(1, dmax + 1))


w27 = word_set("111011011100000101010000000")
r27 = set([0, 3, 11, 13, 14, 16, 17, 18, 23, 24, 25])
record("four_term_period27_words",
       len(w27) == 11 and cyc_free_k(w27, 27, 4, 26) and not cyc_free_k(w27, 27, 4, 27)
       and len(r27) == 11 and cyc_free_k(r27, 27, 4, 22),
       ones=len(w27), density=str(Fraction(11, 27)), free_through=26)


# ---------------------------------------------------------------- extra assertions
# two maximizing orbits at cutoff 27: multiplication by 23 mod 28 maps one onto the other
OA = word_set("0000000000000011011000011011")
OB = word_set("0000010001100010000010100101")
record("cutoff27_two_orbits_affine",
       {(23 * x) % 28 for x in OA} == OB and len(OA) == len(OB) == 8
       and all(cyc_hits(OA, 28, d) == 0 and cyc_hits(OB, 28, d) == 0 for d in range(1, 28)),
       image=sorted((23 * x) % 28 for x in OA))

# unique multipliers of the scalar certificate at mu = 25/86
mu = Fraction(25, 86)
l21, l27 = Fraction(1, 344), Fraction(7, 344)
rows3 = [(27, 8, 4, -8), (21, 6, -6, 6), (28, 8, 6, 6)]
record("multilag_multipliers", all(o - mu * p + l21 * s21 + l27 * s27 == 0 for p, o, s21, s27 in rows3),
       lambda21=str(l21), lambda27=str(l27))

record("psd_cut_arithmetic", Fraction(433, 51) - Fraction(25, 3) == Fraction(8, 51)
       and Fraction(17, 2) < Fraction(60, 7) and Fraction(433, 51) < Fraction(17, 2)
       and Fraction(46363623121702599, 115000000000000000) < Fraction(403162, 10**6)
       and Fraction(40007124496144471, 5 * 10**15) < Fraction(17, 2),
       width=str(Fraction(433, 51) - Fraction(25, 3)))


# cyclic caps with all nonzero residue steps forbidden (first and third term may coincide)
def cyclic_cap(p, largest_step):
    masks = {sum(1 << i for i in {(a + t * d) % p for t in range(3)})
             for a in range(p) for d in range(1, largest_step + 1)}
    best = 0
    for w in range(1 << p):
        c = bin(w).count("1")
        if c > best and all((w & e) != e for e in masks):
            best = c
    return best


record("cyclic_caps_small", cyclic_cap(13, 6) == 4 and (cyclic_cap(6, 2), cyclic_cap(6, 3)) == (4, 2)
       and (cyclic_cap(14, 6), cyclic_cap(14, 7)) == (6, 4),
       c13=cyclic_cap(13, 6))


# the minimizing pair {1,3}: f(n) = ceil(4n/7) except f(5) = 4
def f13(n):
    best = 0
    for w in range(1 << n):
        if (w & (w >> 1) & (w >> 2)) or (w & (w >> 3) & (w >> 6)):
            continue
        c = bin(w).count("1")
        if c > best:
            best = c
    return best


vals13 = {n: f13(n) for n in range(0, 23)}
record("pair_1_3_exact_extremum", all(vals13[n] == (-(-4 * n // 7) if n != 5 else 4) for n in vals13)
       and all(7 * vals13[n] <= 4 * n + 8 for n in vals13) and 7 * vals13[5] == 4 * 5 + 8,
       checked_through=22)

# r_3(N) = F(N) exactly for N in {1..7, 14} (given the stated values of F), N <= 20
R3 = {n: max_free(n, 3)[0] for n in range(1, 21)}
FV = {1: Fraction(1), 2: Fraction(2), 3: Fraction(2), 4: Fraction(3), 5: Fraction(4), 6: Fraction(4),
      7: Fraction(4), 8: Fraction(60, 13), 9: Fraction(36, 7), 10: Fraction(166, 29)}
FV.update({n: Fraction(4 * n, 7) for n in range(11, 21)})
record("integral_lengths_of_first_lift", [n for n in R3 if R3[n] == FV[n]] == [1, 2, 3, 4, 5, 6, 7, 14]
       and all(R3[n] <= FV[n] for n in R3), lengths=[n for n in R3 if R3[n] == FV[n]])

if len(sys.argv) > 2:
    # consistency of the whole three-term ladder with the OEIS interval maxima (not a proof):
    # max_L r_3(L)/(L+D) <= beta_3(D) <= min_{m <= 2D+2} r_3(m)/m
    LADDER = {}
    for D, v in zip(range(1, 14), ["2/3", "2/3", "1/2", "4/9", "4/9", "4/9", "4/9", "4/9", "2/5", "4/11", "1/3",
                                   "56/177", "6/19"]):
        LADDER[D] = (Fraction(v), Fraction(v))
    for D in range(14, 19):
        LADDER[D] = (Fraction(6, 19),) * 2
    for D in range(19, 27):
        LADDER[D] = (Fraction(8, 27),) * 2
    LADDER[27] = (Fraction(2, 7),) * 2
    LADDER[28] = (Fraction(8, 29),) * 2
    for D in range(29, 37):
        LADDER[D] = (Fraction(10, 37),) * 2
    for D in (37, 38):
        LADDER[D] = (Fraction(10, 39),) * 2
    for D in range(39, 52):
        LADDER[D] = (Fraction(3, 13),) * 2
    for D in range(52, 65):
        LADDER[D] = (Fraction(14, 65), Fraction(11, 48))
    nmax3 = max(a003002)
    viol = []
    tight = []
    for D, (lo, hi) in LADDER.items():
        lower = max(Fraction(a003002[L], L + D) for L in range(1, nmax3 + 1))
        upper = min(Fraction(a003002[m], m) for m in range(1, min(2 * D + 2, nmax3) + 1))
        if not (lower <= hi and lo <= upper):
            viol.append(D)
        if lower == lo:
            tight.append(D)
    record("ladder_consistent_with_A003002", not viol and all(LADDER[D + 1][1] <= LADDER[D][1] for D in range(1, 64)),
           cutoffs=len(LADDER), violations=viol, interval_maxima_through=nmax3, padding_bound_attained_at=tight)
    a304884 = bfile("b304884.txt")
    cand = {p: Fraction(a304884[p], p) for p in range(53, 80) if p in a304884}
    bestp = max(cand, key=lambda p: cand[p])
    record("A304884_periods_53_79", len(cand) == 27 and bestp == 65 and cand[65] == Fraction(14, 65)
           and sum(1 for p in cand if cand[p] == cand[65]) == 1,
           best_period=bestp, best_ratio=str(cand[bestp]), terms_available=len(cand))

LOG["finished"] = time.strftime("%Y-%m-%d %H:%M:%S")
LOG["all_ok"] = all(c["ok"] for c in LOG["checks"].values())
pathlib.Path(sys.argv[1]).write_text(json.dumps(LOG, indent=1, sort_keys=True), encoding="ascii")
print("ALL OK", len(LOG["checks"]), "checks")
