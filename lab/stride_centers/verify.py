"""Exact, offline checks for the progression-free coefficient paper.

Use Python 3.9+ and pass --rows PATH if Rows.lean is outside ../interval_shape.
By default the generated evidence is compared with the archived JSON.
An explicit --write replaces that file after all tests have passed.
"""
import argparse
import hashlib
import json
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from math import comb
from pathlib import Path


ROOT = Path(__file__).resolve().parent
PIN = "2ffd5df7de1eb89680d4c6798466c6df72de8d279d44ab235c4ecdb5fddfda74"
popcount = getattr(int, "bit_count", lambda x: bin(x).count("1"))


def require(test, context):
    if not test:
        raise ValueError(context)


def coefficients(path):
    raw = path.read_bytes().replace(b"\r\n", b"\n")
    require(hashlib.sha256(raw).hexdigest() == PIN, "Rows.lean digest")
    source = raw.decode("utf-8").split("def rows : List (List Nat) := ", 1)[1]
    rows, _ = json.JSONDecoder().raw_decode(source)
    require(len(rows) == 81, "row count")
    for n, t in enumerate(rows):
        require(1 <= len(t) <= n + 1 and t[0] == 1, (n, "support"))
        require(all(type(x) is int and x > 0 for x in t), (n, "positive counts"))
        require(t[:3] == [comb(n, i) for i in range(min(n + 1, 3))], (n, "prefix"))
    return rows


def shifted_ratios(t):
    r = len(t) - 1
    return [k + Q((k+1)*t[k+1], t[k]) for k in range(r)] + [Q(r)]


def chords(t):
    """Every nonpositive strict-chord test, including ties."""
    for i, k, j in combinations(range(len(t)), 3):
        if t[k]**(j-i) <= t[i]**(j-k) * t[j]**(k-i):
            yield i, k, j


def stride_failures(t):
    for k in range(1, len(t)-1):
        for d in range(1, min(k, len(t)-1-k)+1):
            if t[k]**2 <= t[k-d] * t[k+d]:
                yield k, d


def estimator(t, k):
    """Recover r exactly for the binomial model when 0 < k < r."""
    delta = Q(k*t[k]**2, (k+1)*t[k-1]*t[k+1]) - 1
    if delta <= 0:
        return None
    return k + 1/delta


def fixed_rows(rows):
    count = Counter()
    strides, chord_list, undefined, bulk_errors = [], [], [], []
    for n, t in enumerate(rows):
        r = len(t) - 1
        count["chords"] += comb(r+1, 3)
        count["strides"] += sum(min(k, r-k) for k in range(1, r))
        count["centers"] += max(r-1, 0)
        fail = list(chords(t))
        direct = list(stride_failures(t))
        require(sorted((k, k-i) for i, k, j in fail if k-i == j-k) == direct,
                (n, "symmetric versus chord"))
        chord_list.extend([n, *triple] for triple in fail)
        strides.extend([n, *pair] for pair in direct)
        b = shifted_ratios(t)
        for k in range(1, r):
            result = estimator(t, k)
            gap = 1 - (b[k]-b[k-1])
            require((result is None) == (gap <= 0), (n, k, "estimator sign"))
            if result is None:
                undefined.append([n, k])
                continue
            require(result == k + (b[k]-k)/gap, (n, k, "estimator identity"))
            if r <= 4*k <= 3*r:
                bulk_errors.append(abs(result-r)/r)
            count["positive_estimator_denominators"] += 1
    require(strides == [[58,18,1], [59,18,1], [63,19,1], [64,19,1],
                        [65,19,1], [74,21,1]], "stride failure list")
    require(count["strides"] == 4507, "stride count")
    for r in range(2, 101):
        model = [comb(r, i) for i in range(r+1)]
        for k in range(1, r):
            require(estimator(model, k) == r, ("binomial estimate", r, k))
            count["binomial_estimator_tests"] += 1
    bulk_errors.sort()
    m = len(bulk_errors)
    return {
        "source": "lab/interval_shape/Rows.lean, n=0..80, OEIS A334892 and A003002",
        "sha256_lf": PIN, "counts": dict(count),
        "nonpositive_stride_n_k_d": strides,
        "nonpositive_chord_n_i_k_j": chord_list,
        "centers_failing_some_chord": len({(n,k) for n,_,k,_ in chord_list}),
        "nonpositive_estimator_denominator_n_k": undefined,
        "positive_denominators_in_middle_half": m,
        "median_relative_error_in_that_sample": str((bulk_errors[(m-1)//2]+bulk_errors[m//2])/2),
    }


def stress():
    # A bounded error in b does not turn local success into all-stride success.
    dense = [4*comb(12, i) for i in range(9)] + [440, 132, 36, 9]
    require(max(abs(x-12) for x in shifted_ratios(dense)) <= 2, "band")
    require(list(stride_failures(dense)) == [(9, 1), (10, 2)], "band failures")
    # The join of one independent set of size 11 and 24 independent pairs.
    # Every nonempty independent set belongs to exactly one block.
    graph = [1] + [comb(11,k) + 24*comb(2,k) for k in range(1,12)]
    require(graph[3]**2 > graph[2]*graph[4] and graph[3]**2 < graph[1]*graph[5],
            "graph witness")
    # With 21 pairs the center k=3 passes all three admissible strides,
    # yet the unbalanced chord i=1, j=4 lies strictly above it.
    tilted = [1] + [comb(11,k) + 21*comb(2,k) for k in range(1,12)]
    require(tilted[3]**2 > max(tilted[2]*tilted[4], tilted[1]*tilted[5], tilted[0]*tilted[6]) and
            tilted[3]**3 < tilted[1]*tilted[4]**2, "unbalanced graph witness")
    return {"synthetic_row": dense, "synthetic_failures_k_d": list(stride_failures(dense)),
            "graph_row": graph, "graph_failures_k_d": list(stride_failures(graph)),
            "graph_21_pairs": tilted, "graph_21_failures_k_d": list(stride_failures(tilted)),
            "graph_21_failures_i_k_j": list(chords(tilted))}


def bits(x):
    while x:
        yield x & -x
        x &= x-1


def decision_leaves(family, depth, positive=0):
    """Branch on the least frequent unforced site. Bit masks encode sets."""
    container = 0
    for a in family:
        container |= a
    live = container ^ positive
    if not live or not depth:
        yield positive, container, family
        return
    v = min(bits(live), key=lambda b: sum(bool(a & b) for a in family))
    yield from decision_leaves([a for a in family if not a & v], depth-1, positive)
    yield from decision_leaves([a for a in family if a & v], depth-1, positive | v)


def inspect_leaf(leaf, family, edges, h, R, totals, count):
    fixed, container, part = leaf
    s = popcount(fixed)
    require(set(part) == {a for a in family if a & fixed == fixed and a | container == container},
            "leaf interval")
    count["leaves"] += 1
    levels = [[] for _ in range(R+2)]
    allowed = {}
    members = set(part)
    for a in part:
        levels[popcount(a)].append(a)
        allowed[a] = {v for v in bits(container ^ a) if a | v in members}
    for k in range(s+1, R+1):
        m = k-s
        x, y, z = map(len, levels[k-1:k+2])
        a_sum = w = pred_sum = 0
        for a in levels[k]:
            d = len(allowed[a])
            blocked = R-k-d
            a_sum += d
            w += blocked
            local_sum = sum(len(allowed[a ^ v]) for v in bits(a ^ fixed))
            for v in bits(container ^ a):
                if v in allowed[a]:
                    continue
                witness = next(e for e in edges if e & (a | v) == e)
                released = [q for q in bits(a ^ fixed) if v in allowed[a ^ q]]
                require(all(witness & q for q in released) and len(released) <= h-1,
                        "released-site witness")
                count["blocked_real_site_checks"] += 1
            require(local_sum <= m*(d+1)+(h-1)*blocked, "local inequality")
            count["local_checks"] += 1
            pred_sum += local_sum
        deg = [len(allowed[a]) for a in levels[k-1]]
        require(sum(deg) == m*y and a_sum == (m+1)*z, "incidences")
        require(pred_sum == sum(a*a for a in deg), "predecessor squares")
        require(m*m*y*y <= x*pred_sum <= x*(m*(y+a_sum)+(h-1)*w), "leaf bound")
        totals[k] += w
        count["nonempty_leaf_bounds"] += int(y > 0)


def inspect_family(n, edges, count):
    h = max((popcount(e) for e in edges), default=1)
    family = [a for a in range(1 << n) if not any(a & e == e for e in edges)]
    count["hypergraphs"] += 1
    levels = Counter(popcount(a) for a in family)
    r = max(levels)
    for depth in range(3):
        leaves = list(decision_leaves(family, depth))
        require(sorted(a for _, _, part in leaves for a in part) == family, "partition")
        R = max(popcount(c) for _, c, _ in leaves)
        L = max(popcount(p) for p, _, _ in leaves)
        count["partitions"] += 1
        count["nontrivial_partitions"] += int(len(leaves) > 1)
        require(r <= R <= n, "padded size")
        totals = Counter()
        for leaf in leaves:
            inspect_leaf(leaf, family, edges, h, R, totals, count)
        for k in range(max(1, 2*L), r+1):
            X, Y, Z = levels[k-1], levels[k], levels[k+1]
            W = totals[k]
            require(W+(k+1)*Z <= (R-k)*Y+L*Z, "blocked mass")
            upper = k*Y + k*(k+1)*Z + 2*L*(Y+Z) + 4*(h-1)*W
            require(k*k*Y*Y <= X*upper, "mixture")
            count["mixture_checks"] += 1
            count["mixtures_with_fixed_sites"] += int(L > 0)
            count["mixtures_with_two_fixed_sites"] += int(L == 2)


def hypergraphs():
    report = {}
    for n, sizes in [(4, (1,2,3)), (5, (3,))]:
        candidates = [e for e in range(1 << n) if popcount(e) in sizes]
        count = Counter()
        for code in range(1 << len(candidates)):
            edges = [e for i, e in enumerate(candidates) if (code >> i) & 1]
            inspect_family(n, edges, count)
        require(count["mixtures_with_two_fixed_sites"] > 0, "nontrivial mixture coverage")
        report[f"n={n}, edge sizes {sizes}, query depths 0,1,2"] = dict(count)
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rows", type=Path, default=ROOT.parent/"interval_shape"/"Rows.lean")
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    results = {"fixed_rows": fixed_rows(coefficients(args.rows)),
               "stress": stress(), "decision_trees": hypergraphs()}
    payload = (json.dumps(results, indent=2, sort_keys=True) + "\n").encode("ascii")
    path = ROOT/"evidence.json"
    if args.write:
        path.write_bytes(payload)
    require(payload == path.read_bytes().replace(b"\r\n", b"\n"), "evidence.json differs")
    print("Exact checks passed. SHA-256 (LF)", hashlib.sha256(payload).hexdigest())


if __name__ == "__main__":
    main()
