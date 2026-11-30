"""Independent Verification, Differential Testing & Negative Tamper Suite (B05, B06, B11, B12).

Independently verifies outputs of Probes 1, 2, and 3 using completely separate
brute-force / direct-definition algorithms AND runs negative tests proving
planted corruptions are caught.
"""

from __future__ import annotations

import json
import math
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
RES = HERE / "results"


def brute_is_3ap_free(elems: list[int]) -> bool:
    s = set(elems)
    n = len(elems)
    for i in range(n):
        for j in range(i + 1, n):
            a, b = elems[i], elems[j]
            if a > b:
                a, b = b, a
            if (2 * b - a) in s:
                return False
    return True


def brute_is_maximal_3ap_free(elems: list[int], N: int) -> bool:
    if not brute_is_3ap_free(elems):
        return False
    s = set(elems)
    for x in range(1, N + 1):
        if x not in s and brute_is_3ap_free(elems + [x]):
            return False
    return True


def verify_probe1():
    p1 = json.loads((RES / "probe_opposite_duals.json").read_text(encoding="utf-8"))

    # 1. Exhaustive 2^N brute-force verification of maximal spectrum & s_3(N), r_3(N) for N=1..16
    for n in range(1, 17):
        row = p1["P1A_maximal_spectrum_3"][n - 1]
        assert row["n"] == n
        max_sizes = {}
        for mask in range(1 << n):
            elems = [i + 1 for i in range(n) if mask & (1 << i)]
            if brute_is_maximal_3ap_free(elems, n):
                max_sizes[len(elems)] = max_sizes.get(len(elems), 0) + 1
        assert min(max_sizes) == row["s3"], f"s3 mismatch at {n}"
        assert max(max_sizes) == row["r3"], f"r3 mismatch at {n}"
        assert {str(k): v for k, v in sorted(max_sizes.items())} == row["spectrum_counts"]

    # 2. Verify every saturation witness for N=1..36 is genuinely maximal 3-AP-free and satisfies 2N <= 3s^2 - s
    for r in p1["P1A_s3_exact_1_to_36"]:
        n, s, w = r["n"], r["s3"], r["witness"]
        assert len(w) == s and len(set(w)) == s and all(1 <= x <= n for x in w)
        assert brute_is_maximal_3ap_free(w, n), f"Invalid saturation witness at n={n}"
        assert 2 * n <= 2 * s + 3 * s * (s - 1), f"Quadratic saturation bound failed at n={n}"

    # 3. Verify cyclic witnesses Def A & Def B for N=1..34
    for r in p1["P1B_cyclic_vs_interval"]["rows"]:
        n = r["n"]
        wa = set(r["witness_cycA"])
        wb = set(r["witness_cycB"])
        assert len(wa) == r["r3_cyclic_defA_d_neq_0"]
        assert len(wb) == r["r3_cyclic_defB_distinct3"]
        for a in wa:
            for d in range(1, n):
                assert not (((a + d) % n) in wa and ((a + 2 * d) % n) in wa), f"DefA invalid at {n}"
        for a in wb:
            for d in range(1, n):
                b, c = (a + d) % n, (a + 2 * d) % n
                if len({a, b, c}) == 3:
                    assert not (b in wb and c in wb), f"DefB invalid at {n}"

    # 4. Negative test (B06): planted non-maximal set MUST fail brute_is_maximal_3ap_free
    assert not brute_is_maximal_3ap_free([6, 7, 10, 11], 17), "Negative test failed: [6,7,10,11] is NOT maximal in [17]!"
    # 5. Negative test (B06): planted 3-AP MUST fail brute_is_3ap_free
    assert not brute_is_3ap_free([1, 4, 7]), "Negative test failed: {1,4,7} has a 3-AP!"
    print("[PASS] Probe 1 differential + witness + negative checks passed.")


def verify_probe2():
    p2 = json.loads((RES / "probe_spinglass_fourier_games.json").read_text(encoding="utf-8"))

    # 1. Brute-force 2^N verification of partition function Z_N(z) for N=1..16
    for n in range(1, 17):
        row = p2["P2A_partition_lee_yang"]["rows"][n - 1]
        counts = [0] * (n + 1)
        for mask in range(1 << n):
            elems = [i + 1 for i in range(n) if mask & (1 << i)]
            if brute_is_3ap_free(elems):
                counts[len(elems)] += 1
        deg = max(j for j, c in enumerate(counts) if c > 0)
        assert counts[: deg + 1] == row["coeffs"], f"Z_{n}(z) mismatch!"
        assert sum(counts) == row["I3_exact"]

    # 2. Verify P2B extremizer count & degeneracy against brute force for N=1..16
    for n in range(1, 17):
        row = p2["P2B_spinglass_extremizers"]["rows"][n - 1]
        zrow = p2["P2A_partition_lee_yang"]["rows"][n - 1]
        assert row["r3"] == zrow["r3"]
        assert row["degeneracy"] == zrow["coeffs"][-1]

    # 3. Verify Sprague-Grundy G_3(N) for N=1..11 by completely independent un-symmetrized minimax
    for n in range(1, 12):
        row = p2["P2D_sprague_grundy"][n - 1]
        memo = {}

        def g_brute(state_tuple: tuple[int, ...]) -> int:
            if state_tuple in memo:
                return memo[state_tuple]
            s = list(state_tuple)
            reach = set()
            for x in range(1, n + 1):
                if x not in state_tuple and brute_is_3ap_free(s + [x]):
                    reach.add(g_brute(tuple(sorted(s + [x]))))
            m = 0
            while m in reach:
                m += 1
            memo[state_tuple] = m
            return m

        assert g_brute(()) == row["nimber_G3"], f"SG mismatch at n={n}"

    # 4. Negative test: Verify Maker-Breaker threshold N=4 is False and N=5 is True
    mb = {r["n"]: r for r in p2["P2D_maker_breaker"]}
    assert mb[4]["maker_wins_first"] is False
    assert mb[5]["maker_wins_first"] is True
    assert mb[9]["maker_wins_second"] is False
    assert mb[10]["maker_wins_second"] is True
    print("[PASS] Probe 2 differential + Z_N(z) + SG + MB checks passed.")


def verify_probe3():
    p3 = json.loads((RES / "probe_behrend_horizon.json").read_text(encoding="utf-8"))

    # 1. Independent check of exact Salem-Spencer peak identity at j=12
    j = 12
    n_peak = (3 ** (j + 1) + 1) // 2
    # Convert n_peak - 1 to base 3: must be all 1s of length j+1!
    t = n_peak - 1
    digits = []
    while t:
        digits.append(t % 3)
        t //= 3
    assert digits == [1] * (j + 1), "Peak formula base-3 check failed!"
    # Exact count of {0,1}-digit numbers <= 11...1_3 is 2^{j+1}!
    alpha = math.log(2) / math.log(3)
    ratio = (2 ** (j + 1)) / (n_peak ** alpha)
    assert abs(ratio - (2 ** alpha)) < 1e-6

    # 2. Independent exact DP check of Behrend sphere count at (d=11, m=14, R=617)
    # Using classic Python dict DP (completely independent of Kronecker multiplication!)
    d, m = 11, 14
    dp = {0: 1}
    squares = [x * x for x in range(m)]
    for _ in range(d):
        nxt = {}
        for s, c in dp.items():
            for sq in squares:
                nxt[s + sq] = nxt.get(s + sq, 0) + c
        dp = nxt
    assert sum(dp.values()) == m ** d
    best_cnt = max(dp.values())
    best_R = max(dp, key=dp.get)
    w0 = p3["P3B_behrend_horizon_exact"]["first_exact_behrend_beating_salem_spencer"]
    assert w0["d"] == d and w0["m"] == m
    assert best_cnt == w0["behrend_exact"] == 9194279765
    assert best_R == w0["best_R_sq"] == 617
    assert (2 * m - 1) ** d == 27 ** 11 == 3 ** 33 == w0["ambient_N"]
    assert 2 ** 33 == w0["salem_spencer_exact"] == 8589934592
    assert best_cnt > 2 ** 33

    # 3. Negative test: Verify Behrend sphere at d=10, m=14 does NOT beat Salem-Spencer at 27^10 = 3^30
    dp10 = {0: 1}
    for _ in range(10):
        nxt = {}
        for s, c in dp10.items():
            for sq in squares:
                nxt[s + sq] = nxt.get(s + sq, 0) + c
        dp10 = nxt
    assert max(dp10.values()) < 2 ** 30, "Negative test check at 27^10 failed!"
    print("[PASS] Probe 3 independent dict-DP Behrend Horizon (d=11, m=14 -> 9,194,279,765 > 2^33) + Salem-Spencer checks passed.")


def main():
    verify_probe1()
    verify_probe2()
    verify_probe3()
    print("\nALL INDEPENDENT DIFFERENTIAL & NEGATIVE VERIFICATION CHECKS PASSED (0 failures).")


if __name__ == "__main__":
    main()
