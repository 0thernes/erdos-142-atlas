# -*- coding: ascii -*-
# AI-assisted working document, not peer-reviewed.
# Prepared for the user by claude-sonnet-5-5 (delta update, release-compliance reader), 2026-12-01 PT.
"""D2RC extra exact checks (own code, standard library, read-only git).  Run from the project root:
    py -3.12 -B <this file> <out.json>
All objects are finite or bounded-difference VARIANTS; nothing here concerns the asymptotics of r_k(N).
"""
import json
import lzma
import math
import subprocess
import sys
from fractions import Fraction as F

CUT = "ee93511a59c48e3d012e2c9e012a917b5d8029d5"


def gitshow(path):
    return subprocess.run(["git", "-c", "core.quotepath=false", "show", "%s:%s" % (CUT, path)],
                          stdout=subprocess.PIPE, check=True).stdout


def free(S, P, k, dmax):
    """First (start, step) of a k-term progression modulo P inside S with step 1..dmax, else None."""
    for d in range(1, dmax + 1):
        for a in S:
            if all(((a + j * d) % P) in S for j in range(1, k)):
                return [a, d]
    return None


def maximal_sets(k, N):
    """All inclusion-maximal k-AP-free subsets of {0..N-1}; returns {size: count}."""
    edges = []
    for d in range(1, N):
        for a in range(N):
            if a + (k - 1) * d < N:
                edges.append(sum(1 << (a + j * d) for j in range(k)))
    by_pt = [[e for e in edges if e >> x & 1] for x in range(N)]
    res = {}

    def can_add(mask, x):
        m = mask | (1 << x)
        return all((m & e) != e for e in by_pt[x])

    def rec(x, mask, size):
        if x == N:
            for y in range(N):
                if not (mask >> y & 1) and can_add(mask, y):
                    return
            res[size] = res.get(size, 0) + 1
            return
        if can_add(mask, x):
            rec(x + 1, mask | (1 << x), size + 1)
        rec(x + 1, mask, size)

    rec(0, 0, 0)
    return res


def max_13(n):
    """Largest subset of {1..n} with no 3-term progression of step 1 or step 3 (DP over the last 6 sites)."""
    best = {0: 0}
    for i in range(1, n + 1):
        nxt = {}
        for st, v in best.items():
            # bit j of st says whether site i-1-j is occupied
            for put in (0, 1):
                if put:
                    s1 = (st & 1) and ((st >> 1) & 1)          # i-1 and i-2 occupied: step 1
                    s3 = ((st >> 2) & 1) and ((st >> 5) & 1)   # i-3 and i-6 occupied: step 3
                    if s1 or s3:
                        continue
                ns = ((st << 1) | put) & 63
                if nxt.get(ns, -1) < v + put:
                    nxt[ns] = v + put
        best = nxt
    return max(best.values())


def main():
    out = {"script": "reconciled/tools/D2RC_checks/D2RC_extra_checks.py", "cut": CUT,
           "python": sys.version.split()[0], "checks": {}}
    C = out["checks"]
    # 1. the period-78 word printed in lab/cutoff22-lower/README.md (beta_4(22) = 16/39 lower construction)
    w = "110010110100101011001000001101100101001101100000100110101001011010011000000000"
    P = len(w)
    S = set(i for i, c in enumerate(w) if c == "1")
    rot0 = all(sum(1 for j in range(n) if w[j] == "1") >= math.ceil(F(16 * n, 39)) for n in range(1, P + 1))
    C["w78"] = {"length": P, "weight": len(S), "density": str(F(len(S), P)),
                "k4_free_steps_1_22": free(S, P, 4, 22) is None, "first_violation_step_23": free(S, P, 4, 23),
                "pairs_checked": P * 22, "intercept_39*20-16*34": 39 * 20 - 16 * 34,
                "no_proper_period": all(not all(w[i] == w[(i + p) % P] for i in range(P))
                                        for p in range(1, P) if P % p == 0),
                "prefix_property_of_printed_rotation": rot0}
    assert C["w78"]["k4_free_steps_1_22"] and C["w78"]["first_violation_step_23"] == [16, 23] and rot0
    # 2. the 27-site word used for four-term cutoffs 23..26
    w27 = "111011011100000101010000000"
    S27 = set(i for i, c in enumerate(w27) if c == "1")
    C["w27_k4"] = {"weight": len(S27), "free_steps_1_26": free(S27, 27, 4, 26) is None,
                   "violation_found_at_step_27": free(S27, 27, 4, 27) is not None}
    assert C["w27_k4"]["free_steps_1_26"] and len(S27) == 11
    # 3. the xz certificates of lab/cutoff22-future and lab/cutoff23-26 (sizes and container header only)
    x22 = gitshow("lab/cutoff22-future/cutoff22.ap4.xz")
    d22 = lzma.decompress(x22)
    sizes = {n: len(gitshow("lab/cutoff23-26/cutoff%d.ap4.xz" % n)) for n in (23, 24, 25, 26)}
    C["xz_files"] = {"cutoff22_xz_bytes": len(x22), "cutoff22_decompressed_bytes": len(d22),
                     "magic": d22[:8].decode("ascii"), "cutoff23_26_xz_bytes": sizes}
    assert len(x22) == 3593468 and len(d22) == 18081236 and sizes == {23: 564208, 24: 44356, 25: 8220, 26: 1480}
    # 4. saturation: every maximal k-AP-free set, k = 4, 5, 6, N <= 17; N <= s^2 and, for odd s, N <= s(s-1)+1
    viol, minsz, cases = [], {}, 0
    for k in (4, 5, 6):
        for N in range(k, 18):
            cases += 1
            r = maximal_sets(k, N)
            for s in r:
                if N > s * s:
                    viol.append(["square", k, N, s])
                if s % 2 == 1 and N > s * (s - 1) + 1:
                    viol.append(["odd", k, N, s])
            if k == 4:
                minsz[N] = min(r)
    as20 = {x["n"]: x["minimum"] for x in json.loads(gitshow("lab/astra_saturation4.json").decode("utf-8"))}
    C["saturation"] = {"cases_k_N": cases, "violations": viol, "k4_min_maximal_size_N4_17": minsz,
                       "agrees_with_AS20_on_N4_17": all(as20[n] == minsz[n] for n in minsz)}
    assert not viol and C["saturation"]["agrees_with_AS20_on_N4_17"]
    # 5. triples with forbidden steps {1,3}: maximum is ceil(4n/7) except 4 at n = 5 (README), n <= 60
    got = {n: max_13(n) for n in range(1, 61)}
    want = {n: (4 if n == 5 else math.ceil(F(4 * n, 7))) for n in got}
    C["steps_1_3"] = {"range": "1<=n<=60", "all_match_README": got == want,
                      "mismatches": [n for n in got if got[n] != want[n]], "values_1_12": [got[n] for n in range(1, 13)]}
    assert got == want
    # 6. OEIS plateau claimed in the README: r_3(N) = 40 for N = 174..193 (20 values)
    r3 = {}
    for line in gitshow("erdos142-opus-computation/data/oeis/b003002.txt").decode("utf-8", "replace").splitlines():
        p = line.split()
        if len(p) >= 2 and p[0].lstrip("-").isdigit():
            r3[int(p[0])] = int(p[1])
    plateau = [n for n in r3 if r3[n] == 40]
    C["r3_plateau"] = {"N_with_value_40_min_max_count": [min(plateau), max(plateau), len(plateau)],
                       "r3_173": r3[173], "r3_194": r3[194]}
    assert (min(plateau), max(plateau), len(plateau)) == (174, 193, 20)
    # 7. arithmetic printed in the delta docs
    C["arith"] = {"U26/26": str(F(123372457, 10 ** 7) / 26), "U26/26_decimal": "%.8f" % float(F(123372457, 10 ** 7) / 26),
                  "109452849/230000000": "%.10f" % float(F(109452849, 230000000)),
                  "4097-3": 4097 - 3, "factors_j3_to_64": 64 - 3 + 1,
                  "fraction_chain": str(F(11, 27) < F(16, 39) < F(23, 55) < F(18, 43) < F(13, 31) < F(7, 16))}
    assert C["arith"]["U26/26"] == "9490189/20000000" and C["arith"]["U26/26_decimal"] == "0.47450945"
    with open(sys.argv[1], "w", encoding="ascii") as f:
        json.dump(out, f, indent=1, sort_keys=True)
    print("WROTE", sys.argv[1])


main()
