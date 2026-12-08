#!/usr/bin/env python3
"""5-Independent-Kernel / 6-Run Lean 4.35.0 Certification of the 6-Link Obstruction Chain.

Verifies all 7 new zero-Mathlib Lean 4.35.0 headline modules (48 headline theorems)
across 5 independent kernel implementations in 6 runs:
  1. lake build (Lean 4.35.0)
  2. lake env lean VerifyObstructionChainAxioms.lean (strict axiom audit: 0 sorryAx, 0 ofReduceBool, 0 custom)
  3. leanchecker <module>
  4. leanchecker-paranoid <module>
  5. leanexport -> con-leche --verified + con-ron --verified + nanoda_bin
  6. Live NegativeTamperTest rejection check (must exit non-zero)
"""
from __future__ import annotations

import json
import os
import subprocess
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
LEAN_DIR = ROOT / "lean"
OUT_DIR = Path(__file__).resolve().parent / "receipts"
OUT_DIR.mkdir(parents=True, exist_ok=True)
TOOLCHAIN_BIN = Path(Path.home() / '.elan' / 'toolchains' / 'leanprover--lean4---v4.35.0' / 'bin')
ELAN_BIN = Path(Path.home() / '.elan' / 'bin')
LAKE = str(TOOLCHAIN_BIN / "lake.exe")

MODULES: dict[str, list[str]] = {
    "LasserreHigherKBarrier": [
        "LasserreHigherKBarrier.lasserre_all_order_2r_linear_barrier",
        "LasserreHigherKBarrier.lasserre2_H4_ge_two_sevenths",
        "LasserreHigherKBarrier.lasserre3_H6_ge_one_third",
        "LasserreHigherKBarrier.lasserre_all_order_2r_ge_one_third_ge_7",
        "LasserreHigherKBarrier.lasserre2_H4_nonvacuity_N7",
        "LasserreHigherKBarrier.tamper_4ap_vanishes",
        "LasserreHigherKBarrier.tamper_6ap_vanishes",
        "LasserreHigherKBarrier.tamper_H4_partner_count_N7",
    ],
    "Lasserre2SharpN10": [
        "Lasserre2SharpN10.lasserre2_sharp_tenth_all_N",
        "Lasserre2SharpN10.lasserre2_sharp_tenth_nonvacuity",
        "Lasserre2SharpN10.tamper_mu10_ap3_rejected",
    ],
    "SliceRankObstruction": [
        "SliceRankObstruction.karingula_lovett_slice_rank_maximal",
        "SliceRankObstruction.karingula_lovett_nontrivial_kap_ge_sub_one",
        "SliceRankObstruction.nonvacuity_Z5_GF2_4ap_slice_rank_ge_5",
        "SliceRankObstruction.nonvacuity_Z4_GF3_4ap_slice_rank_ge_4",
        "SliceRankObstruction.tamper_k3_not_injective_on_Z4",
    ],
    "Z4ExponentialDrop": [
        "Z4ExponentialDrop.subspace_closure_three_fourths",
        "Z4ExponentialDrop.subspace_four_cosets",
        "Z4ExponentialDrop.hyperplane_of_gt_three_eighths",
        "Z4ExponentialDrop.hyperplane_rank_defect_bound",
        "Z4ExponentialDrop.z4Pow_exponential_drop_exact",
        "Z4ExponentialDrop.z4Pow_upper_half_plus_linear",
        "Z4ExponentialDrop.upper_Z4Pow4_133",
        "Z4ExponentialDrop.upper_Z4Pow5_519",
        "Z4ExponentialDrop.upper_Z4Pow10_524300",
        "Z4ExponentialDrop.tamper_n3_threshold_sharp",
    ],
    "SabatiniEvenBaerTransfer": [
        "SabatiniEvenBaerTransfer.subgroup_density_transfer",
        "SabatiniEvenBaerTransfer.subgroup_upper_bound_transfer",
        "SabatiniEvenBaerTransfer.sabatini_baer_hasKAP_iff",
        "SabatiniEvenBaerTransfer.sabatini_class2_abelian_density_transfer",
        "SabatiniEvenBaerTransfer.sabatiniBaerAbelian_isAbelian",
        "SabatiniEvenBaerTransfer.odd_class2_full_baer_exactMax_iff",
        "SabatiniEvenBaerTransfer.H3_baer_exactMax_iff",
        "SabatiniEvenBaerTransfer.H4_sabatini_card_eq_16",
        "SabatiniEvenBaerTransfer.H4_sabatini_abelian_transfer",
        "SabatiniEvenBaerTransfer.tamper_S3_not_class2",
    ],
    "CsajbokNagyAllMSat": [
        "CsajbokNagyAllMSat.mixedSet_complete_3ap_free_mod",
        "CsajbokNagyAllMSat.all_m_ge_257_covered",
        "CsajbokNagyAllMSat.csajbok_nagy_all_m_lt_two_sqrt",
        "CsajbokNagyAllMSat.cyclic_pow4_exact_sqrt_saturation",
        "CsajbokNagyAllMSat.nonvacuity_m1000",
        "CsajbokNagyAllMSat.tamper_non_3ap_free_rejected",
        "CsajbokNagyAllMSat.tamper_incomplete_rejected",
    ],
    "AvoiderEnforcerK4N16Uncond": [
        "AvoiderEnforcer.k4_N16_AF_enforcer",
        "AvoiderEnforcer.k4_N17_EF_enforcer",
        "AvoiderEnforcer.ae_k4_complete_unconditional",
        "AvoiderEnforcer.tamper_ae16_cycle_rejected",
        "AvoiderEnforcer.tamper_ae16_corrupted_leaf_rejected",
    ],
}


def make_env() -> dict[str, str]:
    env = os.environ.copy()
    env["PATH"] = f"{TOOLCHAIN_BIN};{ELAN_BIN};" + env.get("PATH", "")
    return env


def run_step(cmd: list[str], cwd: Path, env: dict[str, str]) -> tuple[int, str, str]:
    if cmd and cmd[0] == "lake":
        cmd = [LAKE, *cmd[1:]]
    res = subprocess.run(
        cmd, cwd=str(cwd), env=env, capture_output=True, text=True, encoding="utf-8", errors="replace"
    )
    return res.returncode, res.stdout, res.stderr


def main() -> int:
    env = make_env()
    mod_names = list(MODULES.keys())
    total_thms = sum(len(v) for v in MODULES.values())
    t_all = time.perf_counter()
    log: list[str] = [
        "=== ERDOS-142 6-LINK OBSTRUCTION CHAIN: 5-INDEPENDENT-KERNEL / 6-RUN AUDIT ===",
        f"Modules ({len(mod_names)}): {', '.join(mod_names)}",
        f"Headline Theorems Audited: {total_thms}",
    ]
    summary: dict[str, object] = {
        "modules": mod_names,
        "total_theorems": total_thms,
        "per_module": {},
    }

    # [1/6] lake build on all 7 modules
    t0 = time.perf_counter()
    rc, out, err = run_step(["lake", "build", *mod_names], LEAN_DIR, env)
    msg = f"[1/6] lake build ({len(mod_names)} modules): exit={rc} ({time.perf_counter()-t0:.2f}s)"
    log.append(msg); print(msg, flush=True)
    if rc != 0:
        log.append(out + "\n" + err)
        print("\n".join(log))
        return rc

    # [2/6] Verbatim #print axioms audit via VerifyObstructionChainAxioms.lean
    t0 = time.perf_counter()
    rc, out, err = run_step(["lake", "env", "lean", "VerifyObstructionChainAxioms.lean"], LEAN_DIR, env)
    ax_text = (out.strip() + ("\n" + err.strip() if err.strip() else "")).strip()
    ax_lines = [ln for ln in ax_text.splitlines() if "depends on axioms:" in ln or "does not depend on any axioms" in ln]
    msg = f"[2/6] #print axioms ({len(ax_lines)}/{total_thms} theorems): exit={rc} ({time.perf_counter()-t0:.2f}s)"
    log.append(msg); print(msg, flush=True)
    if rc != 0 or len(ax_lines) != total_thms:
        print("\n".join(log))
        print(ax_text[-3000:])
        return 2
    for bad in ("sorryAx", "ofReduceBool", "trustCompiler"):
        if bad in ax_text:
            print(f"FORBIDDEN AXIOM {bad} DETECTED!")
            return 3
    log.extend("  " + ln for ln in ax_lines)
    summary["axiom_lines"] = ax_lines

    # [3/6] - [5/6] Independent kernels per module
    with tempfile.TemporaryDirectory() as tmpdir:
        tmp = Path(tmpdir)
        for mod, targets in MODULES.items():
            mrec: dict[str, object] = {"theorems": len(targets)}
            t0 = time.perf_counter()
            rc, out, err = run_step(["lake", "env", "leanchecker", mod], LEAN_DIR, env)
            dt = time.perf_counter() - t0
            msg = f"[3/6] leanchecker {mod}: exit={rc} ({dt:.2f}s)"
            log.append(msg); print(msg, flush=True)
            mrec["leanchecker_exit"] = rc; mrec["leanchecker_s"] = round(dt, 2)
            if rc != 0:
                print("\n".join(log), out, err)
                return rc

            t0 = time.perf_counter()
            rc, out, err = run_step(["lake", "env", "leanchecker-paranoid", mod], LEAN_DIR, env)
            dt = time.perf_counter() - t0
            msg = f"[4/6] leanchecker-paranoid {mod}: exit={rc} ({dt:.2f}s)"
            log.append(msg); print(msg, flush=True)
            mrec["leanchecker_paranoid_exit"] = rc; mrec["leanchecker_paranoid_s"] = round(dt, 2)
            if rc != 0:
                print("\n".join(log), out, err)
                return rc

            t0 = time.perf_counter()
            export_path = tmp / f"{mod}.ndjson"
            with open(export_path, "wb") as fh:
                res = subprocess.run(
                    [LAKE, "env", "leanexport", mod, "--", *targets],
                    cwd=str(LEAN_DIR), env=env, stdout=fh, stderr=subprocess.PIPE,
                )
            if res.returncode != 0:
                print(f"leanexport {mod} failed:", res.stderr.decode("utf-8", errors="replace"))
                return res.returncode
            nbytes = export_path.stat().st_size
            mrec["export_bytes"] = nbytes

            t0 = time.perf_counter()
            rc, out, err = run_step(["lake", "env", "con-leche", "--verified", str(export_path)], LEAN_DIR, env)
            dt = time.perf_counter() - t0
            leche_msg = (out.strip() or err.strip()).replace("\n", " | ")
            msg = f"[5a/6] con-leche --verified {mod} ({nbytes:,} B): exit={rc} ({dt:.2f}s) {leche_msg}"
            log.append(msg); print(msg, flush=True)
            mrec["con_leche_exit"] = rc; mrec["con_leche_s"] = round(dt, 2)
            if rc != 0:
                print("\n".join(log))
                return rc

            t0 = time.perf_counter()
            rc, out, err = run_step(["lake", "env", "con-ron", "--verified", str(export_path)], LEAN_DIR, env)
            dt = time.perf_counter() - t0
            ron_msg = (out.strip() or err.strip()).replace("\n", " | ")
            msg = f"[5b/6] con-ron --verified {mod}: exit={rc} ({dt:.2f}s) {ron_msg}"
            log.append(msg); print(msg, flush=True)
            mrec["con_ron_exit"] = rc; mrec["con_ron_s"] = round(dt, 2)
            if rc != 0:
                print("\n".join(log))
                return rc

            t0 = time.perf_counter()
            nanoda_cfg = tmp / f"nanoda_{mod}.json"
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
            dt = time.perf_counter() - t0
            nanoda_msg = (out.strip() or err.strip()).replace("\n", " | ")
            msg = f"[5c/6] nanoda_bin {mod}: exit={rc} ({dt:.2f}s) {nanoda_msg}"
            log.append(msg); print(msg, flush=True)
            mrec["nanoda_exit"] = rc; mrec["nanoda_s"] = round(dt, 2)
            if rc != 0:
                print("\n".join(log))
                return rc
            summary["per_module"][mod] = mrec

        # [6/6] Live Negative Tamper Test (must fail cleanly with nonzero exit!)
        tamper_file = tmp / "NegativeTamperObstructionChain.lean"
        tamper_file.write_text(
            "import Z4ExponentialDrop\n"
            "theorem false_z4_4_zero : (Z4RankObstruction.Z4Pow 4).UpperBound 0 := by\n"
            "  intro S _; exact Nat.zero_le _\n",
            encoding="utf-8",
        )
        rc_t, _, _ = run_step(["lake", "env", "lean", str(tamper_file)], LEAN_DIR, env)
        if rc_t == 0:
            print("CRITICAL FAILURE: Negative tamper test unexpectedly compiled with exit 0!")
            return 99
        msg = f"[6/6] Live NegativeTamperTest: REJECTED as required (exit={rc_t})"
        log.append(msg); print(msg, flush=True)
        summary["negative_tamper_exit"] = rc_t

    total_s = time.perf_counter() - t_all
    final_msg = f"=== ALL 5 INDEPENDENT KERNELS PASSED (6/6 RUNS, {total_thms}/{total_thms} THEOREMS, {total_s:.2f}s) ==="
    log.append(final_msg); print(final_msg, flush=True)
    summary["total_seconds"] = round(total_s, 2)
    summary["status"] = "PASS"

    (OUT_DIR / "five_kernel_obstruction_chain_receipt.txt").write_text("\n".join(log) + "\n", encoding="utf-8")
    (OUT_DIR / "five_kernel_obstruction_chain_receipt.json").write_text(
        json.dumps(summary, indent=2) + "\n", encoding="utf-8"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
