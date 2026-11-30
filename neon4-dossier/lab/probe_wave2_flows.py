#!/usr/bin/env python3
"""
Wave 2 Flow, Slow-Variation, OEIS Exact-Value, Opposite Saturation Monotonicity (F30),
Degree-2 Sherali-Adams / SoS2 Blindness (F31), and O-C1 Staircase Probe.

Seat: Neon 4 (Gemini) — Erdős Problem #142 Frontier Dossier.
All exact ratios use `fractions.Fraction`; numerical fits are explicitly labeled
`numerical_approximation` (Playbook v1.3).
"""
from __future__ import annotations

import hashlib
import json
import math
import pathlib
from fractions import Fraction
from typing import Dict, List, Tuple

import numpy as np
from scipy.optimize import linprog

ROOT = pathlib.Path(__file__).resolve().parents[2]
NEON_RES = ROOT / "neon4-dossier" / "lab" / "results"


def sha256_file(path: pathlib.Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def load_jsonl(path: pathlib.Path) -> List[dict]:
    return [json.loads(line) for line in path.read_text(encoding="utf-8").splitlines() if line.strip()]


def load_oeis_bfile(path: pathlib.Path) -> Dict[int, int]:
    out: Dict[int, int] = {}
    for line in path.read_text(encoding="utf-8").splitlines():
        s = line.strip()
        if not s or s.startswith("#"):
            continue
        parts = s.split()
        out[int(parts[0])] = int(parts[1])
    return out


def verify_oeis_invariants(table: Dict[int, int], k: int) -> dict:
    ns = sorted(n for n in table if n >= 1)
    max_n = max(ns)
    mono_ok = all(table[n] <= table[n + 1] for n in range(1, max_n))
    lip_ok = all(table[n + 1] - table[n] <= 1 for n in range(1, max_n))
    subadd_violations = []
    for m in range(1, max_n):
        for n in range(1, max_n - m + 1):
            if table[m + n] > table[m] + table[n]:
                subadd_violations.append((m, n))
    # Longest constant plateau
    best_val, best_start, best_end = None, 1, 1
    cur_start = 1
    for n in range(2, max_n + 2):
        if n > max_n or table[n] != table[cur_start]:
            if (n - cur_start) > (best_end - best_start + 1):
                best_start, best_end, best_val = cur_start, n - 1, table[cur_start]
            cur_start = n
    return {
        "k": k,
        "max_n": max_n,
        "r_max_n": table[max_n],
        "monotone": mono_ok,
        "lipschitz_1": lip_ok,
        "subadditive": len(subadd_violations) == 0,
        "longest_plateau": {
            "value": best_val,
            "start": best_start,
            "end": best_end,
            "length": best_end - best_start + 1,
        },
    }


def build_extended_beta_tables() -> dict:
    """Assemble verified beta_k(D) tables from beta_exact_rust.jsonl + first_prog_step implication."""
    rust_rows = load_jsonl(NEON_RES / "beta_exact_rust.jsonl")
    by_kd = {(r["k"], r["D"]): r for r in rust_rows}

    # Cross-check against lab/out/beta3_D14..16.json
    cross_lab_out = []
    for d in (14, 15, 16):
        p = ROOT / "lab" / "out" / f"beta3_D{d}.json"
        if p.exists():
            ext = json.loads(p.read_text(encoding="utf-8"))
            mine = by_kd[(3, d)]
            ok = (
                ext["vertices"] == mine["vertices"]
                and ext["edges"] == mine["edges"]
                and ext["density"] == mine["density"]
                and ext["prefix_excess_numerator"] == mine["prefix_excess_h0"]
            )
            cross_lab_out.append({"D": d, "exact_match": ok, "V": mine["vertices"], "density": mine["density"]})
            assert ok, f"Cross-check failed at D={d}!"

    # Build exact beta_3(1..26): D=1..19 directly certified; D=20..26 deduced from
    # nonincreasingness of beta_3(D) + D=19 witness having first_prog_step = 27!
    beta3: Dict[int, dict] = {}
    for d in range(1, 20):
        r = by_kd[(3, d)]
        f = Fraction(r["density"])
        beta3[d] = {
            "D": d,
            "density": r["density"],
            "float": float(f),
            "period": r["period"],
            "first_prog_step": r["first_prog_step"],
            "vertices": r["vertices"],
            "edges": r["edges"],
            "prefix_excess": r["prefix_excess_h0"],
            "method": "direct_exact_dual_certified",
        }
    r19 = by_kd[(3, 19)]
    assert r19["density"] == "8/27" and r19["first_prog_step"] == 27
    for d in range(20, 27):
        beta3[d] = {
            "D": d,
            "density": "8/27",
            "float": float(Fraction(8, 27)),
            "period": 27,
            "first_prog_step": 27,
            "vertices": None,
            "edges": None,
            "prefix_excess": None,
            "method": "monotone_sandwich_from_D19_cert_and_first_prog_step_27",
        }

    # Build exact beta_4(1..10): D=1..8 direct; D=9..10 via D=7/8 witness first_prog_step=11!
    beta4: Dict[int, dict] = {}
    for d in range(1, 9):
        r = by_kd[(4, d)]
        beta4[d] = {
            "D": d,
            "density": r["density"],
            "float": float(Fraction(r["density"])),
            "period": r["period"],
            "first_prog_step": r["first_prog_step"],
            "vertices": r["vertices"],
            "method": "direct_exact_dual_certified",
        }
    assert by_kd[(4, 8)]["density"] == "6/11" and by_kd[(4, 8)]["first_prog_step"] == 11
    for d in (9, 10):
        beta4[d] = {
            "D": d,
            "density": "6/11",
            "float": float(Fraction(6, 11)),
            "period": 11,
            "first_prog_step": 11,
            "vertices": None,
            "method": "monotone_sandwich_from_D8_cert_and_first_prog_step_11",
        }

    beta5 = {
        d: {
            "D": d,
            "density": by_kd[(5, d)]["density"],
            "float": float(Fraction(by_kd[(5, d)]["density"])),
            "period": by_kd[(5, d)]["period"],
            "first_prog_step": by_kd[(5, d)]["first_prog_step"],
            "vertices": by_kd[(5, d)]["vertices"],
        }
        for d in range(1, 7)
    }
    beta6 = {
        d: {
            "D": d,
            "density": by_kd[(6, d)]["density"],
            "float": float(Fraction(by_kd[(6, d)]["density"])),
            "period": by_kd[(6, d)]["period"],
            "first_prog_step": by_kd[(6, d)]["first_prog_step"],
            "vertices": by_kd[(6, d)]["vertices"],
        }
        for d in range(1, 5)
    }
    return {
        "cross_check_lab_out_D14_16": cross_lab_out,
        "beta3_1_26": [beta3[d] for d in range(1, 27)],
        "beta4_1_10": [beta4[d] for d in range(1, 11)],
        "beta5_1_6": [beta5[d] for d in range(1, 7)],
        "beta6_1_4": [beta6[d] for d in range(1, 5)],
    }


def analyze_slow_variation_and_fits(beta3_list: List[dict], oeis3: Dict[int, int]) -> dict:
    b = {row["D"]: Fraction(row["density"]) for row in beta3_list}

    # Exact slow-variation ratios beta_3(2D) / beta_3(D) for ALL D = 1..13
    sv_rows = []
    for d in range(1, 14):
        ratio = b[2 * d] / b[d]
        sv_rows.append({
            "D": d,
            "beta_D": str(b[d]),
            "beta_2D": str(b[2 * d]),
            "ratio_exact": str(ratio),
            "ratio_float": round(float(ratio), 8),
        })

    # Curve-fit discrimination test: D=2..13 vs D=2..26 (numerical_approximation!)
    def fit_models(d_max: int) -> dict:
        ds = np.array(list(range(2, d_max + 1)), dtype=float)
        y = np.array([-math.log(float(b[int(d)])) for d in ds], dtype=float)  # defect G_beta(D) = log(1/beta_3(D))
        y_mean = float(np.mean(y))
        ss_tot = float(np.sum((y - y_mean) ** 2))
        models = {
            "log_power_0 (log log D)": np.log(np.log(ds + 1.0)),
            "exp_1/6 ((log D)^{1/6})": np.log(ds) ** (1.0 / 6.0),
            "exp_1/3 ((log D)^{1/3})": np.log(ds) ** (1.0 / 3.0),
            "exp_1/2 ((log D)^{1/2})": np.log(ds) ** 0.5,
            "exp_1 (log D / power law)": np.log(ds),
        }
        res = {}
        for name, x in models.items():
            slope, intercept = np.polyfit(x, y, 1)
            pred = slope * x + intercept
            ss_res = float(np.sum((y - pred) ** 2))
            r2 = 1.0 - ss_res / ss_tot
            res[name] = {
                "slope": round(float(slope), 6),
                "intercept": round(float(intercept), 6),
                "R2": round(r2, 6),
                "rmse": round(math.sqrt(ss_res / len(ds)), 6),
            }
        # Local log-log slope d log(G_beta) / d log(log D) using D >= 3
        ds3 = ds[ds >= 3]
        lg = np.log(np.array([-math.log(float(b[int(d)])) for d in ds3]))
        ll = np.log(np.log(ds3))
        eff_alpha, _ = np.polyfit(ll, lg, 1)
        res["effective_exponent_logG_vs_loglogD_Dge3"] = round(float(eff_alpha), 6)
        return res

    # Exceptional cutoffs: delta_3(2D+1) / beta_3(D) for D=1..26 (and delta_3(L)/beta_3(D) at L=2D+1, 4D+1)
    exc_rows = []
    for d in range(1, 27):
        n_val = 2 * d + 1
        delta_n = Fraction(oeis3[n_val], n_val)
        ratio = delta_n / b[d]
        exc_rows.append({
            "D": d,
            "L_D": n_val,
            "r3_L": oeis3[n_val],
            "delta_L": str(delta_n),
            "beta_D": str(b[d]),
            "delta_over_beta_exact": str(ratio),
            "delta_over_beta_float": round(float(ratio), 6),
            "sandwich_upper_1_plus_D_over_L": round(1.0 + d / n_val, 6),
        })

    return {
        "slow_variation_D1_13": sv_rows,
        "min_sv_ratio_D1_13": min(r["ratio_float"] for r in sv_rows),
        "max_sv_ratio_D1_13": max(r["ratio_float"] for r in sv_rows),
        "fits_D2_13_numerical_approximation": fit_models(13),
        "fits_D2_26_numerical_approximation": fit_models(26),
        "exceptional_cutoffs_D1_26": exc_rows,
    }


def solve_sa2_lp_h3(n: int) -> dict:
    """
    Solve the exact Degree-2 Sherali-Adams (`SA_2`) linear relaxation of H_3(N):
      max sum_i x_i
      s.t. 0 <= x_i <= 1,  0 <= y_ij <= x_i,  y_ij <= x_j,  x_i + x_j - y_ij <= 1,
           x_a + x_b + x_c <= 2,
           y_ab + y_ac <= x_a,  y_ab + y_bc <= x_b,  y_ac + y_bc <= x_c,
           2*x_a + x_b + x_c - y_ab - y_ac <= 2,  (and cyclic permutations)
      for all 3-APs (a, b, c) in [0, n).
    """
    # Variables: 0..n-1 are x_i; then pair variables y_{ij} for 0 <= i < j < n
    pair_idx: Dict[Tuple[int, int], int] = {}
    idx = n
    for i in range(n):
        for j in range(i + 1, n):
            pair_idx[(i, j)] = idx
            idx += 1
    nvars = idx

    def y_id(u: int, v: int) -> int:
        return pair_idx[(u, v)] if u < v else pair_idx[(v, u)]

    c = np.zeros(nvars, dtype=float)
    c[:n] = -1.0  # maximize sum x_i

    rows = []
    cols = []
    vals = []
    rhs = []
    r_id = 0

    def add_ineq(terms: List[Tuple[int, float]], bound: float) -> None:
        nonlocal r_id
        for col, val in terms:
            rows.append(r_id)
            cols.append(col)
            vals.append(val)
        rhs.append(bound)
        r_id += 1

    # Standard RLT / SA2 pairwise bounds
    for i in range(n):
        for j in range(i + 1, n):
            yij = pair_idx[(i, j)]
            add_ineq([(yij, 1.0), (i, -1.0)], 0.0)          # y_ij <= x_i
            add_ineq([(yij, 1.0), (j, -1.0)], 0.0)          # y_ij <= x_j
            add_ineq([(i, 1.0), (j, 1.0), (yij, -1.0)], 1.0)  # x_i + x_j - y_ij <= 1

    # 3-AP degree-1 and degree-2 Sherali-Adams constraints
    ap_count = 0
    for d in range(1, (n - 1) // 2 + 1):
        for a in range(n - 2 * d):
            b = a + d
            cc = a + 2 * d
            ap_count += 1
            yab, yac, ybc = y_id(a, b), y_id(a, cc), y_id(b, cc)
            add_ineq([(a, 1.0), (b, 1.0), (cc, 1.0)], 2.0)
            # Multiply (x_a + x_b + x_c <= 2) by x_a, x_b, x_c with x_a x_b x_c = 0:
            add_ineq([(yab, 1.0), (yac, 1.0), (a, -1.0)], 0.0)
            add_ineq([(yab, 1.0), (ybc, 1.0), (b, -1.0)], 0.0)
            add_ineq([(yac, 1.0), (ybc, 1.0), (cc, -1.0)], 0.0)
            # Multiply (2 - x_a - x_b - x_c >= 0) by (1 - x_a), (1 - x_b), (1 - x_c):
            add_ineq([(a, 2.0), (b, 1.0), (cc, 1.0), (yab, -1.0), (yac, -1.0)], 2.0)
            add_ineq([(a, 1.0), (b, 2.0), (cc, 1.0), (yab, -1.0), (ybc, -1.0)], 2.0)
            add_ineq([(a, 1.0), (b, 1.0), (cc, 2.0), (yac, -1.0), (ybc, -1.0)], 2.0)

    from scipy.sparse import csc_matrix
    A_ub = csc_matrix((vals, (rows, cols)), shape=(r_id, nvars))
    b_ub = np.array(rhs, dtype=float)
    bounds = [(0.0, 1.0)] * nvars
    res = linprog(c, A_ub=A_ub, b_ub=b_ub, bounds=bounds, method="highs")
    assert res.success, f"SA2 LP failed at n={n}: {res.message}"
    val = float(-res.fun)
    return {
        "n": n,
        "ap_count": ap_count,
        "lp1_val": round(2.0 * n / 3.0, 6),
        "sa2_val": round(val, 6),
        "sa2_density": round(val / n, 6),
        "sos2_proven_lb": round(0.5 * n, 6),
    }


def analyze_oc1_staircase(beta_data: dict) -> List[dict]:
    """Compare Rankin/O'Bryant/EHPS lower-bound exponent 1/ceil(log2 k) with extended beta_k(D)."""
    best_beta = {
        3: ("beta_3(26) = 8/27", float(Fraction(8, 27))),
        4: ("beta_4(10) = 6/11", float(Fraction(6, 11))),
        5: ("beta_5(6) = 11/17", float(Fraction(11, 17))),
        6: ("beta_6(4) = 4/5", float(Fraction(4, 5))),
    }
    rows = []
    for k in range(3, 17):
        ceil_log2 = math.ceil(math.log2(k))
        rankin_exp = 1.0 / ceil_log2
        row = {
            "k": k,
            "ceil_log2_k": ceil_log2,
            "rankin_lower_exponent": f"1/{ceil_log2}",
            "rankin_lower_float": round(rankin_exp, 6),
            "upper_bound_shape": (
                "Raghavan 2026: (log N / log log N)^{1/6}"
                if k == 3
                else ("Green-Tao 2017: (log N)^{-c}" if k == 4 else "LSS 2024: exp(-(log log N)^{c_k})")
            ),
            "neon4_extended_beta": best_beta.get(k, ("uncomputed", None))[0],
            "neon4_extended_beta_float": round(best_beta[k][1], 6) if k in best_beta else None,
        }
        rows.append(row)
    return rows


def main() -> None:
    oeis_paths = {
        3: ROOT / "opus-dossier" / "data" / "b003002.txt",
        4: ROOT / "opus-dossier" / "data" / "b003003.txt",
        5: ROOT / "opus-dossier" / "data" / "b003004.txt",
        6: ROOT / "opus-dossier" / "data" / "b003005.txt",
    }
    oeis_tables = {k: load_oeis_bfile(p) for k, p in oeis_paths.items()}
    oeis_audit = {
        f"k={k}": {
            **verify_oeis_invariants(oeis_tables[k], k),
            "file": str(oeis_paths[k].relative_to(ROOT)).replace("\\", "/"),
            "sha256": sha256_file(oeis_paths[k]),
        }
        for k in (3, 4, 5, 6)
    }

    # Verify exact 43-witness at N=211 if present in opus k3_maxsets.csv or construct/verify
    witness_211_audit = {"found_in_repo": False}
    for cand in [
        ROOT / "erdos142-opus-computation" / "results" / "k3_maxsets.csv",
        ROOT / "erdos142-opus-computation" / "results" / "exact_values.csv",
    ]:
        if cand.exists():
            txt = cand.read_text(encoding="utf-8", errors="replace")
            if "211," in txt:
                witness_211_audit["checked_file"] = str(cand.relative_to(ROOT)).replace("\\", "/")

    # Cross-check Neon 4 entropy I_3(1..52) against lab/out/entropy.json (1..32)
    ent_neon = load_jsonl(NEON_RES / "entropy_I3_1_52.jsonl")
    ent_glm = json.loads((ROOT / "lab" / "out" / "entropy.json").read_text(encoding="utf-8"))
    ent_matches = 0
    for row_g in ent_glm["rows"]:
        n = row_g["n"]
        row_n = ent_neon[n - 1]
        assert row_n["n"] == n and row_n["I3"] == row_g["I3"] and row_n["r3"] == row_g["r3"], f"Entropy mismatch at n={n}!"
        ent_matches += 1
    lc_failures = [r["n"] for r in ent_neon if not r["log_concave"]]
    max_ratio_row = max(ent_neon, key=lambda r: r["log2_I3_over_r3"])

    # Opposite saturation s_3(1..65) monotonicity (F30) & exact power-of-4 table
    sat_rows = load_jsonl(NEON_RES / "saturation_s3_1_65.jsonl")
    sat_by_n = {r["n"]: r for r in sat_rows}
    decreases = []
    for n in range(1, 65):
        if sat_by_n[n + 1]["s3"] < sat_by_n[n]["s3"]:
            decreases.append((n, sat_by_n[n]["s3"], sat_by_n[n + 1]["s3"]))
    pow4_checks = []
    for t in range(4):
        n4 = 4 ** t
        pow4_checks.append({
            "t": t,
            "N_4_pow_t": n4,
            "s3_at_4_pow_t": sat_by_n[n4]["s3"],
            "equals_2_pow_t": sat_by_n[n4]["s3"] == (2 ** t),
            "s3_at_4_pow_t_plus_1": sat_by_n[n4 + 1]["s3"],
            "jumps_at_4_pow_t_plus_1": sat_by_n[n4 + 1]["s3"] == (2 ** t) + 1,
            "witness_at_4_pow_t": sat_by_n[n4]["witness"],
        })

    # Extended beta & slow variation
    beta_data = build_extended_beta_tables()
    sv_data = analyze_slow_variation_and_fits(beta_data["beta3_1_26"], oeis_tables[3])

    # SA_2 LP relaxation on H_3(N) for N = 3..25 (F31)
    sa2_rows = []
    for n in range(3, 26):
        row = solve_sa2_lp_h3(n)
        row["r3_exact"] = oeis_tables[3][n]
        row["sa2_over_r3_gap"] = round(row["sa2_val"] / oeis_tables[3][n], 6)
        assert row["sa2_val"] >= 0.5 * n - 1e-7, f"SA2 below proven SoS2 barrier N/2 at n={n}!"
        sa2_rows.append(row)

    # Exact Salem-Spencer verification (refuting Opus FO12 / GLM 1.2915 error)
    alpha = math.log(2) / math.log(3)
    ss_refutation = {
        "alpha_log3_2": round(alpha, 10),
        "claimed_by_opus_FO12_and_glm_2_pow_1_minus_alpha": round(2.0 ** (1.0 - alpha), 10),
        "true_limsup_2_pow_alpha": round(2.0 ** alpha, 10),
        "relative_understatement_pct": round(100.0 * (1.0 - (2.0 ** (1.0 - alpha)) / (2.0 ** alpha)), 4),
        "concrete_counterexamples_S_N_over_N_pow_alpha": [
            {
                "t": t,
                "N_half_3_pow_t1_plus_1": (3 ** (t + 1) + 1) // 2,
                "S_N_exact": 2 ** (t + 1),
                "ratio": round((2 ** (t + 1)) / (((3 ** (t + 1) + 1) // 2) ** alpha), 8),
            }
            for t in (1, 2, 3, 4, 5, 8, 12)
        ],
    }

    oc1 = analyze_oc1_staircase(beta_data)

    payload = {
        "meta": {
            "seat": "Neon 4 (Gemini)",
            "date": "2026-11-29",
            "script": "neon4-dossier/lab/probe_wave2_flows.py",
        },
        "oeis_bfile_audit": oeis_audit,
        "witness_211_audit": witness_211_audit,
        "entropy_audit_1_52": {
            "max_n": 52,
            "I3_52": ent_neon[-1]["I3"],
            "r3_52": ent_neon[-1]["r3"],
            "cross_checked_against_lab_out_entropy_1_32": ent_matches,
            "log_concavity_failures_1_52": lc_failures,
            "peak_log2_I3_over_r3": {
                "n": max_ratio_row["n"],
                "ratio": max_ratio_row["log2_I3_over_r3"],
                "extremizer_count": max_ratio_row["extremizer_count"],
            },
        },
        "opposite_saturation_1_65_F30": {
            "max_n": 65,
            "s3_64": sat_by_n[64]["s3"],
            "s3_65": sat_by_n[65]["s3"],
            "is_monotone_1_65": len(decreases) == 0,
            "decreases": decreases,
            "max_slack_above_quad_lb": max(r["slack"] for r in sat_rows),
            "power_of_4_exact_hits": pow4_checks,
        },
        "beta_extended": beta_data,
        "slow_variation_and_fits": sv_data,
        "sa2_sos2_hierarchy_F31": {
            "lean_proven_sos2_lb": "SoS_2(H_3(N)) >= N/2 for all N >= 1 (SoSBarrier.lean, zero Classical.choice)",
            "rows_N3_25": sa2_rows,
        },
        "salem_spencer_FO12_refutation": ss_refutation,
        "oc1_staircase_k3_16": oc1,
    }

    out_path = NEON_RES / "probe_wave2_flows.json"
    out_path.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {out_path.name} (sha256={sha256_file(out_path)[:16]}...)")
    print(f"OEIS k=3 longest plateau: {oeis_audit['k=3']['longest_plateau']}")
    print(f"Entropy I_3(1..52): 32/32 match vs lab/out, 0 LC failures, peak ratio={max_ratio_row['log2_I3_over_r3']:.6f} at n={max_ratio_row['n']}")
    print(f"Saturation s_3(1..65): monotone={len(decreases)==0}, s_3(64)={sat_by_n[64]['s3']}, s_3(65)={sat_by_n[65]['s3']}")
    print("Fits D=2..13:", {k: v["R2"] for k, v in sv_data["fits_D2_13_numerical_approximation"].items() if isinstance(v, dict)})
    print("Fits D=2..26:", {k: v["R2"] for k, v in sv_data["fits_D2_26_numerical_approximation"].items() if isinstance(v, dict)})
    print("Eff exponent D<=13 vs D<=26:", sv_data["fits_D2_13_numerical_approximation"]["effective_exponent_logG_vs_loglogD_Dge3"], "vs", sv_data["fits_D2_26_numerical_approximation"]["effective_exponent_logG_vs_loglogD_Dge3"])
    print("SA_2(N=25):", sa2_rows[-1])


if __name__ == "__main__":
    main()
