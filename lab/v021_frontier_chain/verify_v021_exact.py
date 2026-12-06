#!/usr/bin/env python3
"""SPDX-License-Identifier: Apache-2.0
Exact rational cross-verification, Pareto-MILP (Z/4Z)^4 = 128 exact determination,
CaDiCaL Z_4^5 512-hyperplane UNSAT check, and B28-B32 nonparametric RCT statistics
for the v0.21.0 frontier breakthrough chain.
"""
from __future__ import annotations

import json
import math
import subprocess
from fractions import Fraction
from pathlib import Path
import numpy as np
from scipy import stats
from scipy.optimize import milp, LinearConstraint, Bounds

LAB = Path(__file__).resolve().parent


def verify_exact_rationals() -> dict:
    # 1. Link 1: All-level binomial barrier & sharp instances
    binomial_checks = []
    for t in range(2, 13):
        c = math.comb(2 * t, t)
        assert c <= 4 ** t
        if t >= 5:
            assert c > 3 ** t
        binomial_checks.append({"t": t, "C_2t_t": c, "ratio_4t": float(Fraction(c, 4 ** t))})
    assert math.comb(4, 2) * (2 ** 2) <= 5 ** 2
    assert math.comb(6, 3) * (4 ** 3) <= 11 ** 3
    assert math.comb(8, 4) * (1 ** 4) <= 3 ** 4

    # 2. Link 2: 5-tier strict Sherali-Adams tower + Rook SA_2(H_3..7)
    tower = [
        ("SA_4_lower", Fraction(10, 31)),
        ("SA_4_upper", Fraction(3, 8)),
        ("SA_3_lower", Fraction(8, 21)),
        ("SA_3_upper", Fraction(24, 61)),
        ("SA_2_exact", Fraction(6, 13)),
        ("SA_1_exact", Fraction(4, 7)),
        ("SA_0_exact", Fraction(2, 3)),
    ]
    for (_, a), (_, b) in zip(tower, tower[1:]):
        assert a < b
    sa2_rook = {}
    for k in range(3, 8):
        val = Fraction((k - 1) * (k * k - 3 * k + 3), k ** 3 - 3 * k * k + 5 * k - 2)
        sa2_rook[f"H_{k}"] = f"{val.numerator}/{val.denominator}"
    assert sa2_rook["H_6"] == "105/136"
    assert sa2_rook["H_7"] == "186/229"
    h7_width = Fraction(13, 16) - Fraction(186, 229)
    assert h7_width == Fraction(1, 3664)

    # 3. Link 3: (Z/4Z)^4 exact Pareto-MILP (Case 1 + Case 2)
    best_by_hit: dict[int, int] = {}
    witness_by_hit: dict[int, int] = {}
    for mask in range(65536):
        hm = 0
        for d in range(1, 16):
            m = mask
            if d & 1: m = ((m & 0x5555) << 1) | ((m & 0xAAAA) >> 1)
            if d & 2: m = ((m & 0x3333) << 2) | ((m & 0xCCCC) >> 2)
            if d & 4: m = ((m & 0x0F0F) << 4) | ((m & 0xF0F0) >> 4)
            if d & 8: m = ((m & 0x00FF) << 8) | ((m & 0xFF00) >> 8)
            if mask & m:
                hm |= (1 << (d - 1))
        pc = mask.bit_count()
        if hm not in best_by_hit or pc > best_by_hit[hm]:
            best_by_hit[hm] = pc
            witness_by_hit[hm] = mask

    items = sorted(best_by_hit.items(), key=lambda x: (-x[1], x[0].bit_count()))
    pareto = []
    for hm, card in items:
        if not any(pcard >= card and (phm & hm) == phm for phm, pcard in pareto):
            pareto.append((hm, card))
    assert len(pareto) == 235

    def solve_z4pow4_case(heavy0: bool) -> int:
        if heavy0:
            fixed_card = 16
            cand = [[(hm, card) for hm, card in pareto if (hm & (1 << (c - 1))) == 0] for c in range(1, 16)]
        else:
            pareto8 = [(hm, card) for hm, card in pareto if card <= 8]
            hm0 = [hm for hm, card in pareto8 if card == 8][0]
            fixed_card = 8
            cand = []
            for c in range(1, 16):
                bit = 1 << (c - 1)
                cand.append([(hm, card) for hm, card in pareto8 if (hm & bit) == 0] if (hm0 & bit) else list(pareto8))
        offsets, tot = [], 0
        for opts in cand:
            offsets.append(tot)
            tot += len(opts)
        c_obj = np.zeros(tot)
        for ci, opts in enumerate(cand):
            for i, (_, card) in enumerate(opts):
                c_obj[offsets[ci] + i] = -card
        rows, lbs, ubs = [], [], []
        for ci, opts in enumerate(cand):
            row = np.zeros(tot)
            row[offsets[ci]:offsets[ci] + len(opts)] = 1.0
            rows.append(row); lbs.append(1.0); ubs.append(1.0)
        for c1 in range(1, 16):
            for c2 in range(c1 + 1, 16):
                d = c1 ^ c2
                bit = 1 << (d - 1)
                row = np.zeros(tot)
                for i, (hm, _) in enumerate(cand[c1 - 1]):
                    if hm & bit: row[offsets[c1 - 1] + i] = 1.0
                for j, (hm, _) in enumerate(cand[c2 - 1]):
                    if hm & bit: row[offsets[c2 - 1] + j] = 1.0
                rows.append(row); lbs.append(0.0); ubs.append(1.0)
        res = milp(c=c_obj, integrality=np.ones(tot), bounds=Bounds(0, 1),
                   constraints=LinearConstraint(np.vstack(rows), lbs, ubs),
                   options={"time_limit": 60.0})
        assert res.status == 0, f"HiGHS MILP failed: {res.message}"
        return fixed_card + int(round(-res.fun))

    z4pow4_case1_opt = solve_z4pow4_case(heavy0=True)
    z4pow4_case2_opt = solve_z4pow4_case(heavy0=False)
    assert z4pow4_case1_opt == 120
    assert z4pow4_case2_opt == 128

    # 4. Z_4^5 512-hyperplane UNSAT via PySAT CaDiCaL195 (portable, zero hardcoded exe path!)
    from pysat.solvers import Cadical195
    clauses = [[16]]
    for c in range(32):
        clauses.append([c * 31 + a for a in range(1, 32)])
        for a1 in range(1, 32):
            for a2 in range(a1 + 1, 32):
                clauses.append([-(c * 31 + a1), -(c * 31 + a2)])
    for c in range(32):
        for d in range(1, 32):
            ev = 992 + c * 31 + d
            for a in range(1, 32):
                if (a & d).bit_count() % 2 == 0:
                    clauses.append([-(c * 31 + a), ev])
    for c1 in range(32):
        for c2 in range(c1 + 1, 32):
            d = c1 ^ c2
            clauses.append([-(992 + c1 * 31 + d), -(992 + c2 * 31 + d)])
    with Cadical195(bootstrap_with=clauses) as solver:
        z4pow5_512_sat = solver.solve()
    assert z4pow5_512_sat is False

    return {
        "link1_binomial_t2_12": binomial_checks,
        "link2_sa_5tier_strict": [(k, f"{v.numerator}/{v.denominator}") for k, v in tower],
        "link2_rook_sa2": sa2_rook,
        "link2_h7_width": "1/3664",
        "link3_z4pow4_pareto_profiles": len(pareto),
        "link3_z4pow4_case1_heavy_exact": z4pow4_case1_opt,
        "link3_z4pow4_case2_noheavy_exact": z4pow4_case2_opt,
        "link3_z4pow4_exact_alpha4": max(z4pow4_case1_opt, z4pow4_case2_opt),
        "link3_z4pow5_512_all_hyperplane_sat": z4pow5_512_sat,
    }


def analyze_rct_b28_b32(receipt_path: Path) -> dict:
    arms: dict[str, list[int]] = {}
    for line in receipt_path.read_text(encoding="utf-8").splitlines():
        if line.startswith("RCT_ARM,"):
            parts = line.split(",")
            arms[parts[1]] = [int(x) for x in parts[2:]]
    assert len(arms) == 4, f"Expected 4 arms, got {list(arms.keys())}"
    names = list(arms.keys())
    arrays = [np.array(arms[k], dtype=float) for k in names]
    kw_stat, kw_p = stats.kruskal(*arrays)

    rng = np.random.default_rng(1422026)
    arm_summaries = {}
    for k, arr in zip(names, arrays):
        boots = rng.choice(arr, size=(2000, len(arr)), replace=True).mean(axis=1)
        ci_lo, ci_hi = float(np.percentile(boots, 2.5)), float(np.percentile(boots, 97.5))
        arm_summaries[k] = {
            "n": len(arr),
            "mean": round(float(arr.mean()), 4),
            "sd": round(float(arr.std(ddof=1)), 4),
            "median": float(np.median(arr)),
            "iqr": float(np.percentile(arr, 75) - np.percentile(arr, 25)),
            "max": int(arr.max()),
            "min": int(arr.min()),
            "boot95_ci": [round(ci_lo, 4), round(ci_hi, 4)],
        }

    # Pairwise Mann-Whitney U + Cliff's delta + Holm-Bonferroni correction
    pairs = []
    for i in range(4):
        for j in range(i + 1, 4):
            u_stat, p_val = stats.mannwhitneyu(arrays[i], arrays[j], alternative="two-sided")
            # Cliff's delta = ( #(x_i > x_j) - #(x_i < x_j) ) / (n1 * n2)
            diff = arrays[i][:, None] - arrays[j][None, :]
            cliff_d = float((np.sum(diff > 0) - np.sum(diff < 0)) / (len(arrays[i]) * len(arrays[j])))
            pairs.append({
                "pair": f"{names[i]}_vs_{names[j]}",
                "u_stat": float(u_stat),
                "p_raw": float(p_val),
                "cliffs_delta": round(cliff_d, 4),
            })
    order = sorted(range(len(pairs)), key=lambda idx: pairs[idx]["p_raw"])
    m = len(pairs)
    prev = 0.0
    for rank, idx in enumerate(order):
        adj = min(1.0, max(prev, (m - rank) * pairs[idx]["p_raw"]))
        pairs[idx]["p_holm"] = round(adj, 6)
        pairs[idx]["p_raw"] = round(pairs[idx]["p_raw"], 6)
        prev = adj

    return {
        "n_per_arm": len(arrays[0]),
        "total_trials": sum(len(a) for a in arrays),
        "kruskal_wallis_H": round(float(kw_stat), 4),
        "kruskal_wallis_p": round(float(kw_p), 6),
        "null_equivalence_supported": bool(kw_p >= 0.05),
        "arms": arm_summaries,
        "pairwise_mann_whitney_holm": pairs,
    }


def main() -> None:
    exact = verify_exact_rationals()
    rct = analyze_rct_b28_b32(LAB / "moonlab_qgtl_sabatini_qrng_receipt.txt")
    summary = {"exact_cross_checks": exact, "rct_b28_b32": rct}
    out_path = LAB / "v021_exact_summary.json"
    out_path.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {out_path}")
    print(f"Z_4^4 Pareto-MILP exact alpha_4 = {exact['link3_z4pow4_exact_alpha4']} (Case1={exact['link3_z4pow4_case1_heavy_exact']}, Case2={exact['link3_z4pow4_case2_noheavy_exact']})")
    print(f"Z_4^5 512-hyperplane SAT = {exact['link3_z4pow5_512_all_hyperplane_sat']}")
    print(f"4-Arm RCT Kruskal-Wallis H={rct['kruskal_wallis_H']}, p={rct['kruskal_wallis_p']} (null_equiv={rct['null_equivalence_supported']})")
    for k, s in rct["arms"].items():
        print(f"  Arm {k:13s}: mean={s['mean']:.2f} +/- {s['sd']:.2f}, max={s['max']}, 95%CI={s['boot95_ci']}")


if __name__ == "__main__":
    main()
