#!/usr/bin/env python3
"""TS-2: Tsotchke 5-Kernel / 6-Run Lean 4.35.0 Verification of Neon4Erdos142 (40 theorems).

Adapts Z:\\[Vibe Coded (AI)]\\(Tsotchke)\\scripts\\verify_lean_six_kernels.py to verify ALL 40
audited theorems in neon4-dossier/lean/ across 5 distinct kernel implementations in 6 runs:
  1. lake build --wfail (Lean 4.35.0)
  2. lake env lean VerifyAxioms.lean (strict axiom audit: 0 sorryAx, 0 ofReduceBool, 0 custom axioms)
  3. leanchecker --fresh Neon4Erdos142
  4. leanchecker-paranoid --fresh Neon4Erdos142
  5. leanexport -> con-leche --verified + con-ron --verified + nanoda_bin
  6. NegativeTamperTest.lean rejection check (must exit non-zero)
"""
from __future__ import annotations

import json
import os
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LEAN_DIR = ROOT / "lean"
OUT_DIR = Path(__file__).resolve().parent / "results"
TOOLCHAIN_BIN = Path(r"C:\Users\Alexa\.elan\toolchains\leanprover--lean4---v4.35.0\bin")
ELAN_BIN = Path(r"C:\Users\Alexa\.elan\bin")
LAKE = str(TOOLCHAIN_BIN / "lake.exe")

TARGETS = [
    "Neon4Erdos142.validSubset_split_subadditive",
    "Neon4Erdos142.validSubset_lipschitz_one",
    "Neon4Erdos142.carryFree_product_valid",
    "Neon4Erdos142.saturation_quadratic_bound",
    "Neon4Erdos142.saturation_16_ge_4",
    "Neon4Erdos142.tautology_exploit_unconstrained_asymptotic",
    "Neon4Erdos142.oai_eq_fc_of_ge_two",
    "Neon4Erdos142.oai_vs_fc_diverge_k0",
    "Neon4Erdos142.oai_vs_fc_diverge_k1",
    "Neon4Erdos142.cyclic_defA_vs_defB_diverge_mod2",
    "Neon4Erdos142.dyadic_telescoping_identity",
    "Neon4Erdos142.pigeonhole_adjacent_ratio",
    "Neon4Erdos142.monotone_grid_squeeze",
    "Neon4Erdos142.exact_s3_16_eq_4",
    "Neon4Erdos142.cantorCrystal14_valid",
    "Neon4Erdos142.cantorCrystal14_blocks_all_27",
    "Neon4Erdos142.carryFree_cantor_squared",
    "Neon4Erdos142.base4SatAt_isMaximal",
    "Neon4Erdos142.base4Bridge_isMaximal",
    "Neon4Erdos142.opposite_erdos_142_pow4_exact",
    "Neon4Erdos142.opposite_erdos_142_theta_sqrt_all_N",
    "Neon4Erdos142.sos2_moment_matrix_psd",
    "Neon4Erdos142.sos2_sa2_blindness_barrier",
    "Neon4Erdos142.sa2_full_four_sevenths_barrier",
    "Neon4Erdos142.saturation4_quadratic_lower_bound",
    "Neon4Erdos142.base5Sat4_isMaximal",
    "Neon4Erdos142.opposite_erdos_142_k4_pow5_sandwich",
    "Neon4Erdos142.nat_log2_truncation_not_harmless_for_relOne",
    "Neon4Erdos142.holographic_membrane_no_interior_ge4",
    "Neon4Erdos142.holographic_membrane_only_boundary_four",
    "Neon4Erdos142.holographic_membrane_four_achievable",
    "Neon4Erdos142.midpoint_erosion_one_step_collapse",
    "Neon4Erdos142.xor_shift_odd_popcount_valid",
    "Neon4Erdos142.odd_popcount_count_even",
    "Neon4Erdos142.parity_split_perm_monotone_3ap_free",
    "Neon4Erdos142.parity_locked_mod4_valid",
    "Neon4Erdos142.klein_bottle_half_interval_valid",
    "Neon4Erdos142.braid_step_ge2_parity_split",
    "Neon4Erdos142.omega_dual_fiber_3ap_free",
    "Neon4Erdos142.syndetic_gap_size_lb",
    "Neon4Erdos142.k5_period25_free_24",
    "Neon4Erdos142.k5_period27_free_26",
    "Neon4Erdos142.k6_period30_roth_escape",
    "Neon4Erdos142.k6_period7_exact_witness",
    "Neon4Erdos142.k3_period65_witness",
    "Neon4Erdos142.szekeres122_valid",
    "Neon4Erdos142.totalizer_clauses_satisfied",
    "Neon4Erdos142.apFreeClauses_satisfied",
    "Neon4Erdos142.totalizer_unsat_implies_no_subset",
    "Neon4Erdos142.sa1_block7_upper",
    "Neon4Erdos142.sa1_block7_multiples",
    "Neon4Erdos142.psd_15_ordinary_quad",
    "Neon4Erdos142.psd_15_refutes_linear_face",
    "Neon4Erdos142.psd_15_le_17_over_2",
    "Neon4Erdos142.psd_15_center_cut_le_433_over_51",
    "Neon4Erdos142.psd_strict_seed_15",
    "Neon4Erdos142.psd_strict_seed_16",
    "Neon4Erdos142.psd_strict_seed_17",
    "Neon4Erdos142.psd_strict_seed_18",
    "Neon4Erdos142.psd_strict_seed_19",
    "Neon4Erdos142.psd_strict_seed_20",
    "Neon4Erdos142.psd_strict_seed_21",
    "Neon4Erdos142.psd_strict_gap_all_ge_15",
    "Neon4Erdos142.psd_modular_feasible",
    "Neon4Erdos142.psd_modular_psd",
    "Neon4Erdos142.psd_mod7_attains_4_over_7",
    "Neon4Erdos142.psd_15_lower_25_over_3",
]


def make_env() -> dict[str, str]:
    env = os.environ.copy()
    env["PATH"] = f"{TOOLCHAIN_BIN};{ELAN_BIN};" + env.get("PATH", "")
    return env


def run_step(cmd: list[str], cwd: Path, env: dict[str, str]) -> tuple[int, str, str]:
    if cmd and cmd[0] == "lake":
        cmd = [LAKE, *cmd[1:]]
    res = subprocess.run(cmd, cwd=str(cwd), env=env, capture_output=True, text=True, encoding="utf-8", errors="replace")
    return res.returncode, res.stdout, res.stderr


def main() -> int:
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    env = make_env()
    log: list[str] = ["=== NEON4 ERDOS-142 TSOTCHKE 5-KERNEL / 6-RUN LEAN 4.35.0 AUDIT ==="]

    rc, out, err = run_step(["lake", "build", "--wfail"], LEAN_DIR, env)
    log.append(f"[1/6] lake build --wfail: exit={rc}\n{out.strip()} {err.strip()}".strip())
    if rc != 0:
        print("\n".join(log)); return rc

    rc, out, err = run_step(["lake", "env", "lean", "VerifyAxioms.lean"], LEAN_DIR, env)
    ax_text = (out.strip() + ("\n" + err.strip() if err.strip() else "")).strip()
    log.append(f"[2/6] VerifyAxioms.lean: exit={rc} ({len(ax_text.splitlines())} audited lines)")
    if rc != 0:
        print("\n".join(log)); return rc
    for bad in ("sorryAx", "ofReduceBool", "trustCompiler"):
        if bad in ax_text:
            print(f"FORBIDDEN AXIOM {bad}"); return 2

    rc, out, err = run_step(["lake", "env", "leanchecker", "--fresh", "Neon4Erdos142"], LEAN_DIR, env)
    log.append(f"[3/6] leanchecker --fresh Neon4Erdos142: exit={rc} {out.strip()} {err.strip()}".strip())
    if rc != 0:
        print("\n".join(log)); return rc

    rc, out, err = run_step(["lake", "env", "leanchecker-paranoid", "--fresh", "Neon4Erdos142"], LEAN_DIR, env)
    log.append(f"[4/6] leanchecker-paranoid --fresh Neon4Erdos142: exit={rc} {out.strip()} {err.strip()}".strip())
    if rc != 0:
        print("\n".join(log)); return rc

    export_path = OUT_DIR / "neon4_export.ndjson"
    with open(export_path, "wb") as fh:
        res = subprocess.run(
            [LAKE, "env", "leanexport", "Neon4Erdos142", "--", *TARGETS],
            cwd=str(LEAN_DIR), env=env, stdout=fh, stderr=subprocess.PIPE
        )
    if res.returncode != 0:
        print("leanexport failed:", res.stderr.decode("utf-8", errors="replace"))
        return res.returncode
    log.append(f"[5a/6] leanexport ({len(TARGETS)} targets): exit=0, bytes={export_path.stat().st_size:,}")

    rc, out, err = run_step(["lake", "env", "con-leche", "--verified", str(export_path)], LEAN_DIR, env)
    log.append(f"[5b/6] con-leche --verified: exit={rc} {out.strip()} {err.strip()}".strip())
    if rc != 0:
        print("\n".join(log)); return rc

    rc, out, err = run_step(["lake", "env", "con-ron", "--verified", str(export_path)], LEAN_DIR, env)
    log.append(f"[5c/6] con-ron --verified: exit={rc} {out.strip()} {err.strip()}".strip())
    if rc != 0:
        print("\n".join(log)); return rc

    nanoda_cfg = OUT_DIR / "nanoda_config.json"
    nanoda_cfg.write_text(json.dumps({
        "export_file_path": str(export_path),
        "use_stdin": False,
        "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
        "unpermitted_axiom_hard_error": True,
        "nat_extension": True,
        "string_extension": True,
        "print_success_message": True,
    }, indent=2) + "\n", encoding="utf-8")
    rc, out, err = run_step(["lake", "env", "nanoda_bin", str(nanoda_cfg)], LEAN_DIR, env)
    log.append(f"[5d/6] nanoda_bin: exit={rc} {out.strip()} {err.strip()}".strip())
    if rc != 0:
        print("\n".join(log)); return rc

    rc_t, _, _ = run_step(["lake", "env", "lean", "NegativeTamperTest.lean"], LEAN_DIR, env)
    if rc_t == 0:
        print("CRITICAL FAILURE: NegativeTamperTest unexpectedly passed!"); return 99
    log.append(f"[6/6] NegativeTamperTest.lean: REJECTED cleanly (exit={rc_t})")

    export_path.unlink(missing_ok=True)
    log.append(f"RESULT: ALL {len(TARGETS)} NEON4 ERDOS-142 THEOREMS PASSED 5 INDEPENDENT LEAN KERNELS / 6 RUNS + NEGATIVE TAMPER TEST!")
    full = "\n".join(log) + "\n"
    (OUT_DIR / "neon4_six_kernel_audit.txt").write_text(full, encoding="utf-8", newline="\n")
    print(full)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
