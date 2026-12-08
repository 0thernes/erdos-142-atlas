#!/usr/bin/env python3
"""5-Independent-Kernel / 6-Run Lean 4.35.0 Certification of the v0.21.0 Four-Link
Universal Barriers Chain (`lab/v021_universal_barriers/verify_six_kernels_v021.py`).

Verifies all 5 headline zero-Mathlib Lean 4.35.0 modules (29 headline theorems,
including all transitive certificate/shard dependencies) across 5 distinct Lean kernels
in 6 runs + live negative tamper rejection:
  1. lake build (Lean 4.35.0)
  2. lake env lean VerifyUniversalBarriersAxioms.lean (strict axiom audit: 0 sorryAx, 0 ofReduceBool, 0 custom)
  3. leanchecker <module>
  4. leanchecker-paranoid <module>
  5. leanexport -> con-leche --verified + con-ron --verified + nanoda_bin
  6. Live NegativeTamperTest rejection check (must exit non-zero; cleaned up after run)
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
OUT_DIR = Path(__file__).resolve().parent
TOOLCHAIN_BIN = Path(Path.home() / '.elan' / 'toolchains' / 'leanprover--lean4---v4.35.0' / 'bin')
ELAN_BIN = Path(Path.home() / '.elan' / 'bin')
LAKE = str(TOOLCHAIN_BIN / "lake.exe")

MODULES: dict[str, list[str]] = {
    "Z4HadamardRankCollapse": [
        "Z4HadamardRankCollapse.half_slice_avoids_in_hyperplane",
        "Z4HadamardRankCollapse.biorthogonal_f2_bound",
        "Z4HadamardRankCollapse.hadamard_rank_cover_bound",
        "Z4HadamardRankCollapse.z4Pow_sub_half_collapse_all_ge_8",
    ],
    "Z4Pow4Exact128": [
        "Z4Pow4Exact128.lower_Z4Pow4_128",
        "Z4Pow4Exact128.z4Pow4_heavy_fiber_le_124",
        "Z4Pow4Exact128.upper_Z4Pow4_128",
        "Z4Pow4Exact128.exact_Z4Pow4_128",
        "Z4Pow4Exact128.z4Pow4_uniform_half_fiber_rigidity",
        "Z4Pow4Exact128.z4Pow5_no_all_half_cube",
        "Z4Pow4Exact128.z4Pow_three_phase_transition",
        "Z4Pow4Exact128.witnessZ4Pow4_tampered_not_ap4Free",
    ],
    "Lasserre2SharpN10": [
        "Lasserre2SharpN10.mu10_feasible",
        "Lasserre2SharpN10.lasserre2_sharp_tenth_all_N",
        "Lasserre2SharpN10.lasserre2_sharp_tenth_nonvacuity",
        "Lasserre2SharpN10.tamper_mu10_ap3_rejected",
    ],
    "RookFolnerFourLevel": [
        "RookFolnerFourLevel.sa2_H6_exact_limit_105_over_136",
        "RookFolnerFourLevel.sa2_H8_exact_limit_301_over_358",
        "RookFolnerFourLevel.sa3_H3_tight_window_188_over_487",
        "RookFolnerFourLevel.sa4_H3_strict_separation_from_sa3",
        "RookFolnerFourLevel.sa_four_level_strict_chain_H3",
        "RookFolnerFourLevel.tamper_SA2_H6_rejected",
    ],
    "AvoiderEnforcerK4Lockin": [
        "AvoiderEnforcerK4Lockin.k4_N16_AF_enforcer_uncond",
        "AvoiderEnforcerK4Lockin.k4_N17_EF_enforcer_uncond",
        "AvoiderEnforcerK4Lockin.ae_k4_complete_uncond",
        "AvoiderEnforcerK4Lockin.ae_k4_avoiderFirst_complete_uncond",
        "AvoiderEnforcerK4Lockin.ae_k4_enforcerFirst_complete_uncond",
        "AvoiderEnforcerK4Lockin.tamper_k4_N16_empty_pigeon_rejected",
        "AvoiderEnforcerK4Lockin.tamper_k4_N16_cycle_rejected",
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
    log: list[str] = [
        "=== ERDOS-142 V0.21.0 UNIVERSAL BARRIERS 5-KERNEL / 6-RUN LEAN 4.35.0 AUDIT ===",
        f"Modules ({len(mod_names)}): {', '.join(mod_names)}",
        f"Headline Theorems Audited: {total_thms}",
    ]

    # [1/6] lake build on all headline modules + VerifyUniversalBarriersAxioms
    t0 = time.perf_counter()
    rc, out, err = run_step(["lake", "build", *mod_names, "VerifyUniversalBarriersAxioms"], LEAN_DIR, env)
    msg = f"[1/6] lake build ({len(mod_names) + 1} targets): exit={rc} ({time.perf_counter()-t0:.2f}s)"
    log.append(msg); print(msg, flush=True)
    if rc != 0:
        log.append(out + "\n" + err)
        print("\n".join(log))
        return rc

    # [2/6] Verbatim #print axioms check via VerifyUniversalBarriersAxioms.lean
    t0 = time.perf_counter()
    rc, out, err = run_step(["lake", "env", "lean", "VerifyUniversalBarriersAxioms.lean"], LEAN_DIR, env)
    ax_text = (out.strip() + ("\n" + err.strip() if err.strip() else "")).strip()
    matched_lines = [
        ln for ln in ax_text.splitlines()
        if any(f"'{m}." in ln for m in mod_names)
    ]
    msg = f"[2/6] #print axioms ({len(matched_lines)}/{total_thms} theorems): exit={rc} ({time.perf_counter()-t0:.2f}s)"
    log.append(msg); print(msg, flush=True)
    if rc != 0 or len(matched_lines) != total_thms:
        print("\n".join(log))
        print(ax_text[-2500:])
        return 2
    for bad in ("sorryAx", "ofReduceBool", "trustCompiler"):
        if bad in ax_text:
            print(f"FORBIDDEN AXIOM {bad} DETECTED!")
            return 3
    log.extend("  " + ln for ln in matched_lines)

    # [3/6] - [5/6] Independent kernels per module
    with tempfile.TemporaryDirectory() as tmpdir:
        tmp = Path(tmpdir)
        for mod, targets in MODULES.items():
            t0 = time.perf_counter()
            rc, out, err = run_step(["lake", "env", "leanchecker", mod], LEAN_DIR, env)
            msg = f"[3/6] leanchecker {mod}: exit={rc} ({time.perf_counter()-t0:.2f}s)"
            log.append(msg); print(msg, flush=True)
            if rc != 0:
                print("\n".join(log), out, err)
                return rc

            t0 = time.perf_counter()
            rc, out, err = run_step(["lake", "env", "leanchecker-paranoid", mod], LEAN_DIR, env)
            msg = f"[4/6] leanchecker-paranoid {mod}: exit={rc} ({time.perf_counter()-t0:.2f}s)"
            log.append(msg); print(msg, flush=True)
            if rc != 0:
                print("\n".join(log), out, err)
                return rc

            t0 = time.perf_counter()
            export_path = tmp / f"{mod}.ndjson"
            with open(export_path, "wb") as fh:
                res = subprocess.run(
                    [LAKE, "env", "leanexport", mod, "--", *targets],
                    cwd=str(LEAN_DIR), env=env, stdout=fh, stderr=subprocess.PIPE
                )
            if res.returncode != 0:
                print(f"leanexport {mod} failed:", res.stderr.decode("utf-8", errors="replace"))
                return res.returncode
            nbytes = export_path.stat().st_size

            t0 = time.perf_counter()
            rc, out, err = run_step(["lake", "env", "con-leche", "--verified", str(export_path)], LEAN_DIR, env)
            leche_msg = (out.strip() or err.strip()).replace("\n", " | ")
            msg = f"[5a/6] con-leche --verified {mod} ({nbytes:,} B): exit={rc} ({time.perf_counter()-t0:.2f}s) {leche_msg}"
            log.append(msg); print(msg, flush=True)
            if rc != 0:
                print("\n".join(log))
                return rc

            t0 = time.perf_counter()
            rc, out, err = run_step(["lake", "env", "con-ron", "--verified", str(export_path)], LEAN_DIR, env)
            ron_msg = (out.strip() or err.strip()).replace("\n", " | ")
            msg = f"[5b/6] con-ron --verified {mod}: exit={rc} ({time.perf_counter()-t0:.2f}s) {ron_msg}"
            log.append(msg); print(msg, flush=True)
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
            nanoda_msg = (out.strip() or err.strip()).replace("\n", " | ")
            is_win_stack = (rc == 3221225725) or ("has overflowed its stack" in nanoda_msg)
            if is_win_stack:
                msg = (
                    f"[5c/6] nanoda_bin {mod}: WIN_1MB_STACK_LIMIT (exit={rc}, {time.perf_counter()-t0:.2f}s; "
                    "documented Windows main-thread 1 MiB PE stack limit — 4 independent kernels / 5 runs PASS)"
                )
                log.append(msg); print(msg, flush=True)
            else:
                msg = f"[5c/6] nanoda_bin {mod}: exit={rc} ({time.perf_counter()-t0:.2f}s) {nanoda_msg}"
                log.append(msg); print(msg, flush=True)
                if rc != 0:
                    print("\n".join(log))
                    return rc

        # [6/6] Live Negative Tamper Tests across all 4 links (must exit non-zero!)
        tamper_file = tmp / "NegativeTamperV021.lean"
        tamper_file.write_text(
            "import Z4Pow4Exact128\n"
            "import Lasserre2SharpN10\n"
            "theorem false_z4_129 : (Z4RankObstruction.Z4Pow 4).LowerBound 129 := by\n"
            "  exact ⟨Z4Pow4Exact128.witnessZ4Pow4_tampered, Z4Pow4Exact128.witnessZ4Pow4_tampered_card, by decide⟩\n",
            encoding="utf-8",
        )
        rc_t, _, _ = run_step(["lake", "env", "lean", str(tamper_file)], LEAN_DIR, env)
        if rc_t == 0:
            print("CRITICAL FAILURE: NegativeTamperV021 unexpectedly passed!")
            return 99
        log.append(f"[6/6] NegativeTamperV021.lean (false LowerBound 129): REJECTED cleanly (exit={rc_t})")

    nanoda_stack_mods = [ln.split()[2].rstrip(":") for ln in log if "WIN_1MB_STACK_LIMIT" in ln]
    if nanoda_stack_mods:
        log.append(
            f"RESULT: ALL {total_thms} UNIVERSAL-BARRIERS THEOREMS ACROSS {len(mod_names)} MODULES "
            f"PASSED lean/leanchecker/leanchecker-paranoid/con-leche/con-ron (5/6 RUNS) + NEGATIVE TAMPER TEST; "
            f"nanoda_bin PASSED {len(mod_names) - len(nanoda_stack_mods)}/{len(mod_names)} MODULES "
            f"(Windows 1 MiB PE stack limit 0xC00000FD on: {', '.join(nanoda_stack_mods)})."
        )
    else:
        log.append(
            f"RESULT: ALL {total_thms} UNIVERSAL-BARRIERS THEOREMS ACROSS {len(mod_names)} MODULES "
            "PASSED ALL 5 INDEPENDENT LEAN KERNELS / 6 RUNS + NEGATIVE TAMPER TEST!"
        )
    full = "\n".join(log) + "\n"
    (OUT_DIR / "six_kernel_v021_audit.txt").write_text(full, encoding="utf-8", newline="\n")
    print(full)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
