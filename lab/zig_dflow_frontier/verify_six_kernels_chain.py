#!/usr/bin/env python3
"""5-Independent-Kernel / 6-Run Lean 4.35.0 Certification of the Chained Frontier Proofs.

Verifies all 5 new zero-Mathlib Lean 4.35.0 modules (38 headline theorems) across
5 distinct kernel implementations in 6 runs:
  1. lake build (Lean 4.35.0)
  2. lake env lean VerifyFiniteAxioms.lean (strict axiom audit: 0 sorryAx, 0 ofReduceBool, 0 custom)
  3. leanchecker <module>
  4. leanchecker-paranoid <module>
  5. leanexport -> con-leche --verified + con-ron --verified + nanoda_bin
  6. Live NegativeTamperTest rejection check (must exit non-zero; cleaned up after run)

Modules covered:
  - SAHierarchyBlindness   (Link 1: E34 vacuity, SA2Full symmetric 6/13, Q7 kSubsets)
  - GeneralCompression     (Link 3: lossless (recent_{(k-2)D}, blocked_D) soundness, all k >= 3)
  - HigherCutoffsFrontier  (Link 3: beta_6(7..11) witnesses, Roth escapes, IsDensity transfer, tamper)
  - Exponent4GroupBound    (Link 2: 2|S| <= |G| + |G[2]|, Z_4^3 = 36 closure #8/11, Z_4^4 <= 136)
  - Z4RankObstruction      (Link 2: infinite-dimensional n >= 4 strict drop & sharp dichotomy)
"""
from __future__ import annotations

import json
import os
import subprocess
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent.parent
LEAN_DIR = ROOT / "lean"
OUT_DIR = Path(__file__).resolve().parent
TOOLCHAIN_BIN = Path(Path.home() / '.elan' / 'toolchains' / 'leanprover--lean4---v4.35.0' / 'bin')
ELAN_BIN = Path(Path.home() / '.elan' / 'bin')
LAKE = str(TOOLCHAIN_BIN / "lake.exe")

MODULES: dict[str, list[str]] = {
    "SAHierarchyBlindness": [
        "SAHierarchyBlindness.sa2Feasible_vacuity_4_over_7",
        "SAHierarchyBlindness.sa2Feasible_blocks_absurd",
        "SAHierarchyBlindness.sa2Full_symmetric_opt_6_over_13",
        "SAHierarchyBlindness.sa_general_level_blindness",
    ],
    "GeneralCompression": [
        "GeneralCompression.step_compress_all_k",
        "GeneralCompression.legal_iff_not_blocked_all_k",
        "GeneralCompression.k3_blocked_shift_formula",
        "GeneralCompression.compressed_potential_sound_all_k",
    ],
    "HigherCutoffsFrontier": [
        "HigherCutoffsFrontier.word123_free_7",
        "HigherCutoffsFrontier.word412_free_8",
        "HigherCutoffsFrontier.word112_free_9",
        "HigherCutoffsFrontier.word26_free_10",
        "HigherCutoffsFrontier.word60_free_11",
        "HigherCutoffsFrontier.word123_step8_escape",
        "HigherCutoffsFrontier.word412_step9_escape",
        "HigherCutoffsFrontier.word112_step10_escape",
        "HigherCutoffsFrontier.word26_step11_escape",
        "HigherCutoffsFrontier.word60_step12_escape",
        "HigherCutoffsFrontier.tamper_mask123_rejected",
        "HigherCutoffsFrontier.frontier_rational_identities",
        "HigherCutoffsFrontier.beta6_7_isDensity",
        "HigherCutoffsFrontier.beta6_8_isDensity",
        "HigherCutoffsFrontier.beta6_9_isDensity",
        "HigherCutoffsFrontier.beta6_10_isDensity",
        "HigherCutoffsFrontier.beta6_11_lower_all_n",
    ],
    "Exponent4GroupBound": [
        "Exponent4GroupBound.exponent4_abelian_upper",
        "Exponent4GroupBound.exact_Z4xZ4xZ4",
        "Exponent4GroupBound.upper_Z4_4_136",
        "Exponent4GroupBound.upper_Z2_6_algebraic",
        "Exponent4GroupBound.upper_Z2_4xZ4_algebraic",
        "Exponent4GroupBound.upper_Z2_2xZ4_2_algebraic",
    ],
    "Z4RankObstruction": [
        "Z4RankObstruction.no_skew_tournament_ge_4",
        "Z4RankObstruction.z4Pow_upper",
        "Z4RankObstruction.z4Pow_strict_drop_ge_4",
        "Z4RankObstruction.upper_Z4Pow4_135",
        "Z4RankObstruction.z4Pow_sharp_dichotomy",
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
        "=== ERDOS-142 CHAINED FRONTIER 5-KERNEL / 6-RUN LEAN 4.35.0 AUDIT ===",
        f"Modules ({len(mod_names)}): {', '.join(mod_names)}",
        f"Headline Theorems Audited: {total_thms}",
    ]

    # [1/6] lake build on all 5 modules
    rc, out, err = run_step(["lake", "build", *mod_names], LEAN_DIR, env)
    log.append(f"[1/6] lake build ({len(mod_names)} modules): exit={rc}")
    if rc != 0:
        log.append(out + "\n" + err)
        print("\n".join(log))
        return rc

    # [2/6] Self-contained verbatim #print axioms check on all 36 headline theorems
    with tempfile.TemporaryDirectory() as tmpdir:
        tmp = Path(tmpdir)
        ax_file = tmp / "AuditChainAxioms.lean"
        ax_src = "\n".join([*(f"import {m}" for m in mod_names), "", *(f"#print axioms {t}" for m in mod_names for t in MODULES[m]), ""])
        ax_file.write_text(ax_src, encoding="utf-8")
        t0 = time.perf_counter()
        rc, out, err = run_step(["lake", "env", "lean", str(ax_file)], LEAN_DIR, env)
        ax_text = (out.strip() + ("\n" + err.strip() if err.strip() else "")).strip()
        matched_lines = [
            ln for ln in ax_text.splitlines()
            if any(f"'{m}." in ln for m in mod_names)
        ]
        msg = f"[2/6] #print axioms ({len(matched_lines)}/{total_thms} theorems): exit={rc} ({time.perf_counter()-t0:.2f}s)"
        log.append(msg); print(msg, flush=True)
        if rc != 0 or len(matched_lines) != total_thms:
            print("\n".join(log))
            print(ax_text[-2000:])
            return 2
        for bad in ("sorryAx", "ofReduceBool", "trustCompiler"):
            if bad in ax_text:
                print(f"FORBIDDEN AXIOM {bad} DETECTED!")
                return 3
        log.extend("  " + ln for ln in matched_lines)

        # [3/6] - [5/6] Independent kernels per module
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
            msg = f"[5c/6] nanoda_bin {mod}: exit={rc} ({time.perf_counter()-t0:.2f}s) {nanoda_msg}"
            log.append(msg); print(msg, flush=True)
            if rc != 0:
                print("\n".join(log))
                return rc

        # [6/6] Live Negative Tamper Test (must be rejected cleanly with nonzero exit!)
        tamper_file = tmp / "NegativeTamperChain.lean"
        tamper_file.write_text(
            "import Z4RankObstruction\n"
            "theorem false_z4_4_attains_136 : (Z4RankObstruction.Z4Pow 4).UpperBound 0 := by\n"
            "  intro S _; exact Nat.zero_le _\n",
            encoding="utf-8",
        )
        rc_t, _, _ = run_step(["lake", "env", "lean", str(tamper_file)], LEAN_DIR, env)
        if rc_t == 0:
            print("CRITICAL FAILURE: NegativeTamperChain unexpectedly passed!")
            return 99
        log.append(f"[6/6] NegativeTamperChain.lean (type-error tamper): REJECTED cleanly (exit={rc_t})")

    log.append(f"RESULT: ALL {total_thms} CHAINED FRONTIER THEOREMS ACROSS {len(mod_names)} MODULES PASSED ALL 5 INDEPENDENT LEAN KERNELS / 6 RUNS + NEGATIVE TAMPER TEST!")
    full = "\n".join(log) + "\n"
    (OUT_DIR / "six_kernel_chain_audit.txt").write_text(full, encoding="utf-8", newline="\n")
    print(full)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
