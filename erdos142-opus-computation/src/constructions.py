"""constructions.py -- 3-AP-free constructions versus the exact r_3(N).

Constructions (all sets live in [1, N]; internally x in [0, N-1], then +1):
  * base3(N): x whose ternary digits lie in {0,1}  (Szekeres / Erdos-Turan).
              Equals the lexicographic greedy set (Stanley sequence S(0,1)),
              which is re-verified here by direct simulation for N <= 2*10^5.
  * Behrend(N; m, base): digits a_i in [0, m-1] in base B with 2(m-1) < B, all
              x <= N-1 counted EXACTLY by a digit DP (tight upper bound), then
              the most popular squared-norm shell sum a_i^2 = s is taken.  Two
              bases: B = 2m (as in Behrend 1946 / the task statement) and the
              smallest carry-free base B = 2m-1.  The best m is searched.
              Proof of AP-freeness: no carries => x+z=2y digitwise; equal norms
              + strict convexity of the sphere => x=y=z.
  * product(D): digit set D = an extremal 3-AP-free subset of [0, M] used in
              base 2M+1; density exponent log|D| / log(2M+1).  Computed from
              exact r_3 values, it shows whether small optimal sets could beat
              the log 2/log 3 exponent.
  * random greedy: random insertion order, keep x unless it completes a 3-AP.
Elkin's (2011) refinement and the Elsholtz-Hunter-Proske-Sauermann (2024)
construction are NOT implemented (see notes): doing them correctly requires the
thin-annulus / torus machinery of those papers, which was not reproduced here.
Integer arithmetic is exact (numpy int64; every partial count is bounded by the
number of digit vectors <= N <= 10^18 < 2^63).
Usage: py -3.12 -I src/constructions.py
"""
import csv
import json
import math
import os
import random
import time

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
RES = os.path.join(ROOT, "results")
OEIS = os.path.join(ROOT, "data", "oeis")


def digits_of(M, B):
    if M == 0:
        return [0]
    out = []
    while M:
        out.append(M % B)
        M //= B
    return out[::-1]


def base3_count(N):
    """#{0 <= x <= N-1 : ternary digits in {0,1}}"""
    if N <= 0:
        return 0
    D = digits_of(N - 1, 3)
    total, L = 0, len(D)
    for i, di in enumerate(D):
        rem = L - 1 - i
        if di >= 1:
            total += 2 ** rem          # put 0 here, rest free
        if di == 2:
            total += 2 ** rem          # put 1 here (< 2), rest free
            return total
        # di in {0,1}: stay tight with digit di
    return total + 1                   # N-1 itself


def base3_set(N):
    return [x + 1 for x in range(N) if all(c != 2 for c in digits_of(x, 3))]


def greedy_lex(N):
    """lexicographic greedy 3-AP-free subset of [1,N] (Stanley sequence from 1)."""
    forb = np.zeros(2 * N + 2, dtype=bool)
    A = []
    for x in range(1, N + 1):
        if forb[x]:
            continue
        if A:
            arr = np.fromiter(A, dtype=np.int64)
            t = 2 * x - arr
            forb[t[t <= N]] = True
        A.append(x)
    return A


def random_greedy(N, rng):
    forb = np.zeros(N + 1, dtype=bool)
    A = []
    order = list(range(1, N + 1))
    rng.shuffle(order)
    for x in order:
        if forb[x]:
            continue
        if A:
            arr = np.fromiter(A, dtype=np.int64)
            for t in (2 * x - arr, 2 * arr - x):
                t = t[(t >= 1) & (t <= N)]
                forb[t] = True
            s = x + arr
            s = s[(s % 2) == 0] // 2
            forb[s] = True
        A.append(x)
        forb[x] = True
    return sorted(A)


def poly_pow_sparse(m, j, cache):
    """coefficients of (sum_{a<m} x^{a^2})^j as int64 array (exact)."""
    key = (m, j)
    if key in cache:
        return cache[key]
    if j == 0:
        res = np.ones(1, dtype=np.int64)
    else:
        prev = poly_pow_sparse(m, j - 1, cache)
        res = np.zeros(len(prev) + (m - 1) ** 2, dtype=np.int64)
        for a in range(m):
            res[a * a: a * a + len(prev)] += prev
    cache[key] = res
    return res


def behrend_count(N, m, B, cache):
    """exact size of the most popular shell of {x<=N-1 : base-B digits < m}. Returns (count, s, d)."""
    assert 2 * (m - 1) < B
    if N <= 0:
        return 0, 0, 0
    D = digits_of(N - 1, B)
    d = len(D)
    G = np.zeros(d * (m - 1) ** 2 + 1, dtype=np.int64)
    pre = 0
    tight = True
    for i, di in enumerate(D):
        rem = d - 1 - i
        F = poly_pow_sparse(m, rem, cache)
        cmax = min(di - 1, m - 1)
        for c in range(cmax + 1):
            o = pre + c * c
            G[o: o + len(F)] += F
        if di <= m - 1:
            pre += di * di
        else:
            tight = False
            break
    if tight:
        G[pre] += 1
    s = int(np.argmax(G))
    return int(G[s]), s, d


def behrend_set(N, m, B, s):
    """explicit Behrend shell (for small-N verification)."""
    out = []
    for x in range(N):
        dg = digits_of(x, B)
        if all(c < m for c in dg) and sum(c * c for c in dg) == s:
            out.append(x + 1)
    return out


def is_3free(A):
    S = set(A)
    A = sorted(S)
    for i in range(len(A)):
        for j in range(i + 1, len(A)):
            if 2 * A[j] - A[i] in S:
                return False
    return True


def m_star(N):
    L = math.log(2 * N)
    u = math.sqrt(L * math.log(2) / 2.0)
    return max(2.0, math.exp(u) / 2.0)


def behrend_best(N, cache, variant):
    best = (0, None, None, None)
    mmax = int(3 * m_star(N)) + 6      # optimum observed at m ~ m_star; 3x margin
    for m in range(2, mmax + 1):
        B = 2 * m if variant == "2m" else 2 * m - 1
        c, s, d = behrend_count(N, m, B, cache)
        if c > best[0]:
            best = (c, m, s, d)
    return best


def read_bfile(path):
    vals = {}
    with open(path) as fh:
        for line in fh:
            if line.strip():
                a, b = line.split()
                vals[int(a)] = int(b)
    return vals


def main():
    t0 = time.time()
    out = {}
    r3 = read_bfile(os.path.join(OEIS, "b003002.txt"))
    cache = {}

    # 1. greedy == base-3 check
    G = greedy_lex(200000)
    b3 = base3_set(200000)
    out["greedy_equals_base3_up_to"] = 200000 if G == b3 else "MISMATCH"
    assert G == b3
    for N in (1, 2, 5, 14, 41, 122, 1000, 12345, 200000):
        assert base3_count(N) == sum(1 for v in b3 if v <= N)

    # 2. small N: exact vs constructions
    small = []
    for N in range(1, max(r3) + 1):
        c2m = behrend_best(N, cache, "2m")
        c21 = behrend_best(N, cache, "2m-1")
        small.append({"N": N, "r3_exact_oeis": r3[N], "base3": base3_count(N),
                      "behrend_base2m": c2m[0], "behrend_base2m_minus1": c21[0],
                      "behrend_best_m": c21[1]})
    # explicit verification of some Behrend sets
    for N in (100, 211, 1000, 5000):
        c, m, s, d = behrend_best(N, cache, "2m-1")
        S = behrend_set(N, m, 2 * m - 1, s)
        assert len(S) == c and is_3free(S), (N, c, len(S))
    out["behrend_explicit_sets_verified_at"] = [100, 211, 1000, 5000]
    with open(os.path.join(RES, "constructions_small.csv"), "w", newline="") as fh:
        w = csv.DictWriter(fh, fieldnames=list(small[0].keys()))
        w.writeheader()
        w.writerows(small)
    out["small_N_summary"] = {
        "N_range": [1, max(r3)],
        "base3_equals_exact_at": [row["N"] for row in small if row["base3"] == row["r3_exact_oeis"]],
        "behrend2m1_equals_exact_at": [row["N"] for row in small if row["behrend_base2m_minus1"] == row["r3_exact_oeis"]],
        "max_ratio_exact_over_base3": max(row["r3_exact_oeis"] / row["base3"] for row in small),
        "ratio_exact_over_base3_at_211": small[-1]["r3_exact_oeis"] / small[-1]["base3"],
    }

    # 3. product-construction exponent from exact optimal digit sets
    prod = []
    for n, v in sorted(r3.items()):
        if n >= 2:
            prod.append((math.log(v) / math.log(2 * n - 1), n, v))
    prod.sort(reverse=True)
    out["product_exponent_top"] = [{"M_plus_1": n, "r3": v, "exponent": e} for e, n, v in prod[:8]]
    out["log2_over_log3"] = math.log(2) / math.log(3)

    # 4. large N grid 10^3 .. 10^18 (exact)
    grid = []
    for j in range(12, 73):          # N = 10^(j/4)
        N = int(round(10 ** (j / 4.0)))
        b3c = base3_count(N)
        c2m = behrend_best(N, cache, "2m")
        c21 = behrend_best(N, cache, "2m-1")
        lnN = math.log(N)
        grid.append({"log10N": j / 4.0, "N": N, "base3": b3c,
                     "behrend_2m": c2m[0], "m_2m": c2m[1], "d_2m": c2m[3],
                     "behrend_2m_1": c21[0], "m_2m_1": c21[1], "d_2m_1": c21[3], "s_2m_1": c21[2],
                     "ln_N_over_base3": lnN - math.log(b3c),
                     "ln_N_over_behrend": lnN - math.log(c21[0]),
                     "behrend_asym_deficit_2sqrt2ln2": 2 * math.sqrt(2 * math.log(2)) * math.sqrt(lnN),
                     "ratio_behrend_over_base3": c21[0] / b3c})
    with open(os.path.join(RES, "constructions_large.csv"), "w", newline="") as fh:
        w = csv.DictWriter(fh, fieldnames=list(grid[0].keys()))
        w.writeheader()
        w.writerows(grid)

    # 5. crossover: first N where Behrend (base 2m-1) > base3; scan decades then bisect
    def beats(N, variant="2m-1"):
        return behrend_best(N, cache, variant)[0] > base3_count(N)
    first_grid = next((g["N"] for g in grid if g["behrend_2m_1"] > g["base3"]), None)
    out["first_grid_N_behrend_2m_1_beats_base3"] = first_grid
    first_grid_2m = next((g["N"] for g in grid if g["behrend_2m"] > g["base3"]), None)
    out["first_grid_N_behrend_2m_beats_base3"] = first_grid_2m
    # bisection for the last N at which base3 >= behrend, below first_grid (not monotone -> report bracket)
    if first_grid:
        lo = int(round(first_grid / 10 ** 0.25))
        hi = first_grid
        assert not beats(lo) and beats(hi)
        while hi - lo > max(1, hi // 10 ** 6):
            mid = (lo + hi) // 2
            if beats(mid):
                hi = mid
            else:
                lo = mid
        out["crossover_bracket_2m_1"] = [lo, hi]
        # local non-monotonicity probe: sample 2000 points in [hi/10, 10 hi] and record sign flips
        flips = []
        prev = None
        for t in np.linspace(math.log10(hi) - 1, math.log10(hi) + 1, 401):
            N = int(10 ** t)
            b = beats(N)
            if prev is not None and b != prev:
                flips.append(N)
            prev = b
        out["sign_flips_near_crossover_(401_log_samples)"] = flips[:60]
        out["n_sign_flips_near_crossover"] = len(flips)

    # 5b. ratio at the ends of base-3 flat stretches [ (3^j+1)/2, 3^j ] and just before them;
    #     both counts are non-decreasing in N, base-3 is a self-similar staircase.
    stair = []
    for j in range(20, 34):
        for lab, N in (("3^j (end of flat)", 3 ** j), ("(3^(j+1)+1)/2-1 (base-3 local max)", (3 ** (j + 1) + 1) // 2 - 1)):
            b3c = base3_count(N)
            be = behrend_best(N, cache, "2m-1")
            stair.append({"j": j, "where": lab, "N": N, "base3": b3c, "behrend_2m_1": be[0], "m": be[1],
                          "ratio": be[0] / b3c})
    out["staircase_ratios"] = stair

    # 6. random greedy
    rng = random.Random(142)
    rg = []
    for N in (1000, 10000, 100000):
        sizes = []
        for t in range(5 if N <= 10000 else 2):
            A = random_greedy(N, rng)
            if N <= 10000:
                assert is_3free(A)
            sizes.append(len(A))
        rg.append({"N": N, "trials": len(sizes), "sizes": sizes, "mean": sum(sizes) / len(sizes),
                   "base3": base3_count(N), "behrend": behrend_best(N, cache, "2m-1")[0]})
    out["random_greedy"] = rg
    out["seconds"] = round(time.time() - t0, 2)
    with open(os.path.join(RES, "constructions_summary.json"), "w") as fh:
        json.dump(out, fh, indent=2)
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
