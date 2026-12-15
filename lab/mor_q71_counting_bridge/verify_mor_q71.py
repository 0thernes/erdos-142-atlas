#!/usr/bin/env python3
"""
Independent exact-arithmetic oracle and adversarial negative-control verifier
for MORQ71CountingBridge (Morris–Ortega–Rué arXiv:2607.17746 Question 7.1).

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Affiliation: Independent Researcher, Spokane, Washington, USA
License: Apache-2.0
"""
from __future__ import annotations
import argparse, json, sys
from fractions import Fraction
from pathlib import Path

# Known exact r_3(2^j) for j = 0..7 (from OEIS A003002 / RothInterval59 / atlas):
# r_3(1)=1, r_3(2)=2, r_3(4)=3, r_3(8)=4, r_3(16)=8, r_3(32)=13, r_3(64)=20, r_3(128)=32
R3_DYADIC = {0: 1, 1: 2, 2: 3, 3: 4, 4: 8, 5: 13, 6: 20, 7: 32}

def exact_census(k: int, max_n: int):
    rows = []
    for N in range(1, max_n + 1):
        ending = [[] for _ in range(N)]
        for d in range(1, N):
            for a in range(0, N - (k - 1) * d):
                end = a + (k - 1) * d
                prev = 0
                for j in range(k - 1):
                    prev |= 1 << (a + j * d)
                ending[end].append(prev)
        cnt_by_sz = [0] * (N + 1)
        def rec(idx: int, mask: int, sz: int):
            if idx == N:
                cnt_by_sz[sz] += 1
                return
            rec(idx + 1, mask, sz)
            for p in ending[idx]:
                if (mask & p) == p:
                    return
            rec(idx + 1, mask | (1 << idx), sz + 1)
        rec(0, 0, 0)
        I_val = sum(cnt_by_sz)
        r_val = max(i for i, c in enumerate(cnt_by_sz) if c > 0)
        M_val = cnt_by_sz[r_val]
        assert I_val >= (1 << r_val), f"Hereditary lower bound violated at k={k}, N={N}"
        if M_val >= 2:
            assert I_val >= 3 * (1 << (r_val - 1)), f"Multi-extremizer 3/2 lift violated at k={k}, N={N}"
        rows.append({
            "N": N, "r": r_val, "I": I_val, "M": M_val,
            "excess_ratio": str(Fraction(I_val, 1 << r_val)),
            "excess_float": round(I_val / (1 << r_val), 6),
        })
    return rows

def verify_dyadic_identities():
    # Check exact subadditivity, defect telescoping, Donahue 160/137 floor, and bad-scale bound on R3_DYADIC!
    for j in range(7):
        assert R3_DYADIC[j + 1] <= 2 * R3_DYADIC[j]
        assert 160 * R3_DYADIC[j] <= 137 * R3_DYADIC[j + 1], f"160/137 failed at j={j}"
    for a in range(7):
        for s in range(0, 8 - a):
            wsum = 0
            for t in range(s):
                d_j = 2 * R3_DYADIC[a + t] - R3_DYADIC[a + t + 1]
                wsum += (1 << (s - 1 - t)) * d_j
            assert R3_DYADIC[a + s] + wsum == (1 << s) * R3_DYADIC[a]
    # Check multiplicative bad-scale product bound for u/v = 1/4 (2v-u = 7, 2v = 8):
    u, v = 1, 4
    for a in range(7):
        for s in range(0, 8 - a):
            B = sum(1 for t in range(s) if v * R3_DYADIC[a + t + 1] <= (2 * v - u) * R3_DYADIC[a + t])
            lhs = ((2 * v) ** B) * R3_DYADIC[a + s]
            rhs = ((2 * v - u) ** B) * (1 << s) * R3_DYADIC[a]
            assert lhs <= rhs

def run_negative_controls():
    # Control 1: Claiming I_3(N) = 2^{r_3(N)} for N=3 must FAIL (7 != 4)
    r3 = exact_census(3, 5)
    c1_rejected = not (r3[2]["I"] == (1 << r3[2]["r"]))
    # Control 2: Claiming unique extremizer always satisfies I_3(N) >= 3 * 2^{r-1} must FAIL at N=5 (23 < 24!)
    c2_rejected = not (r3[4]["I"] >= 3 * (1 << (r3[4]["r"] - 1)))
    # Control 3: Claiming r_3(2^{j+1}) >= (3/2) r_3(2^j) for k=3 must FAIL at j=2 (r_3(8)=4 < 4.5 = (3/2)*r_3(4)!)
    c3_rejected = not (2 * R3_DYADIC[3] >= 3 * R3_DYADIC[2])
    assert c1_rejected and c2_rejected and c3_rejected, "A negative control failed to reject!"
    return {"control1_exact_2pow_rejected": c1_rejected,
            "control2_unique_extremizer_below_3_2_at_N5": c2_rejected,
            "control3_k3_violates_3_2_at_N4_to_8": c3_rejected}

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--controls", action="store_true")
    ap.add_argument("--json", type=str, default="")
    args = ap.parse_args()

    k3 = exact_census(3, 18)
    k4 = exact_census(4, 14)
    verify_dyadic_identities()

    # Cross-check Lean kernel census values verbatim
    expected_k3 = [(1,1,2,1),(2,2,4,1),(3,2,7,3),(4,3,13,2),(5,4,23,1),(6,4,40,4),(7,4,65,10)]
    for i, (N, r, I, M) in enumerate(expected_k3):
        assert (k3[i]["N"], k3[i]["r"], k3[i]["I"], k3[i]["M"]) == (N, r, I, M)
    expected_k4 = [(1,1,2,1),(2,2,4,1),(3,3,8,1),(4,3,15,4),(5,4,29,3),(6,5,56,2)]
    for i, (N, r, I, M) in enumerate(expected_k4):
        assert (k4[i]["N"], k4[i]["r"], k4[i]["I"], k4[i]["M"]) == (N, r, I, M)

    result = {"status": "PASS", "k3_count": len(k3), "k4_count": len(k4), "k3_N14_rigid": k3[13], "k4_N10_rigid": k4[9]}
    if args.controls:
        result["controls"] = run_negative_controls()
        print("CONTROLS PASS (3/3 adversarial false claims rejected):", result["controls"])
    if args.json:
        Path(args.json).write_text(json.dumps({"k3": k3, "k4": k4, "summary": result}, indent=2), encoding="utf-8")
    print(f"ORACLE PASS: k=3 (N=1..18), k=4 (N=1..14), dyadic telescoping & bad-scale barriers verified.")

if __name__ == "__main__":
    main()
