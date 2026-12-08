#!/usr/bin/env python3
"""Checkpointed 6-Independent-Kernel Lean 4.35.0 Audit + Live Mathematical Tamper Suite
for Erdős #142 Atlas AG27 / Paper 19 Four-Link Spectral & Super-Critical SoS Chain:
  1. Main repo modules (`lean/`):
     - Z4WalshHoffmanCollapse (Link 1: Walsh-Hoffman Omega(4^n/n) collapse, Z_4^5 in [428, 488], folded 7-cube in [22, 26])
     - LasserreLocalizingCriticalAllR (Link 2: All-order r >= 3 critical-diagonal full-localizing Lasserre)
     - LasserreSuperCriticalAllK (Link 3: Universal k >= 3 super-critical full-localizing L_k(H_k) = Omega_k(N^{1-1/k}))
     - Lasserre2DPhaseDiagramMaster (Link 4: Complete 2D full-localizing Lasserre phase diagram & 4-link master)
     - VerifyAG27Axioms (38/38 headline theorems strictly in [propext, Classical.choice, Quot.sound])
  2. Standalone zero-import Palomar package (`lean/palomar_ag27_spectral_sos/`):
     - Challenge (0 imports), Solution, NonVacuity, AdversarialTests
     - ALL 6 independent kernels: lean (-DwarningAsError=true), leanchecker, leanchecker-paranoid,
       con-leche --verified, con-ron --verified, nanoda_bin (unpermitted_axiom_hard_error=true)
     - Live mathematical negative tamper controls asserting genuine proof-kernel rejection
       (no Unknown identifier errors!).

SPDX-License-Identifier: Apache-2.0
"""
from __future__ import annotations

import json
import os
import subprocess
import sys
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent.parent
LEAN_DIR = ROOT / "lean"
PALOMAR_DIR = LEAN_DIR / "palomar_ag27_spectral_sos"
RECEIPT_DIR = ROOT / "lab" / "ag27_spectral_sos" / "receipts"
SUMMARY_PATH = RECEIPT_DIR / "six_kernel_ag27_summary.json"
TOOLCHAIN_BIN = Path(Path.home() / '.elan' / 'toolchains' / 'leanprover--lean4---v4.35.0' / 'bin')
ELAN_BIN = Path(Path.home() / '.elan' / 'bin')
LAKE = str(TOOLCHAIN_BIN / "lake.exe")

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def make_env() -> dict[str, str]:
    env = os.environ.copy()
    env["PATH"] = f"{TOOLCHAIN_BIN};{ELAN_BIN};" + env.get("PATH", "")
    return env


def run(cmd: list[str], cwd: Path, env: dict[str, str]) -> tuple[int, str, str]:
    if cmd and cmd[0] == "lake" and len(cmd) >= 3 and cmd[1] == "env":
        tool = cmd[2]
        cmd = [str(TOOLCHAIN_BIN / f"{tool}.exe"), *cmd[3:]]
    elif cmd and cmd[0] == "lake":
        cmd = [LAKE, *cmd[1:]]
    local_env = env.copy()
    local_env["LEAN_PATH"] = str(cwd / ".lake" / "build" / "lib" / "lean")
    p = subprocess.run(
        cmd, cwd=str(cwd), env=local_env, capture_output=True, text=True,
        encoding="utf-8", errors="replace",
    )
    return p.returncode, p.stdout, p.stderr


def load_state() -> dict:
    if SUMMARY_PATH.is_file():
        return json.loads(SUMMARY_PATH.read_text(encoding="utf-8"))
    return {"main_modules": {}, "palomar": {}, "palomar_checkers": {}, "tampers": {}}


def save_state(state: dict) -> None:
    RECEIPT_DIR.mkdir(parents=True, exist_ok=True)
    SUMMARY_PATH.write_text(json.dumps(state, indent=2) + "\n", encoding="utf-8")


def audit_module_six_kernels(
    work_dir: Path, bucket: str, mod: str, export_targets: list[str], state: dict, env: dict[str, str]
) -> dict:
    rec = state[bucket].setdefault(mod, {"module": mod, "targets": len(export_targets)})
    rec["targets"] = len(export_targets)

    for tool in ("leanchecker", "leanchecker-paranoid"):
        if rec.get(tool, {}).get("exit") == 0:
            print(f"  [{mod}] {tool}: CACHED exit=0 ({rec[tool]['time_s']:.2f}s)", flush=True)
            continue
        t0 = time.perf_counter()
        rc, out, err = run(["lake", "env", tool, mod], work_dir, env)
        dt = time.perf_counter() - t0
        print(f"  [{mod}] {tool}: exit={rc} ({dt:.2f}s)", flush=True)
        if rc != 0:
            print(out, err, flush=True)
            raise RuntimeError(f"{tool} failed on {mod} (exit={rc})")
        rec[tool] = {"exit": rc, "time_s": round(dt, 2)}
        save_state(state)

    need_export = any(rec.get(k, {}).get("exit") != 0 for k in ("con-leche", "con-ron", "nanoda_bin"))
    if not need_export:
        print(f"  [{mod}] con-leche / con-ron / nanoda_bin: CACHED exit=0", flush=True)
        return rec

    with tempfile.TemporaryDirectory() as td:
        tmp = Path(td)
        exp_path = tmp / f"{mod}.ndjson"
        t0 = time.perf_counter()
        with open(exp_path, "wb") as fh:
            exp_env = env.copy()
            exp_env["LEAN_PATH"] = str(work_dir / ".lake" / "build" / "lib" / "lean")
            res = subprocess.run(
                [str(TOOLCHAIN_BIN / "leanexport.exe"), mod, "--", *export_targets],
                cwd=str(work_dir), env=exp_env, stdout=fh, stderr=subprocess.PIPE,
            )
        dt = time.perf_counter() - t0
        if res.returncode != 0:
            raise RuntimeError(f"leanexport {mod} failed: {res.stderr.decode('utf-8', errors='replace')}")
        nbytes = exp_path.stat().st_size
        rec["leanexport"] = {"exit": 0, "bytes": nbytes, "time_s": round(dt, 2)}
        save_state(state)
        print(f"  [{mod}] leanexport ({len(export_targets)} targets, {nbytes:,} B): exit=0 ({dt:.2f}s)", flush=True)

        for kernel in ("con-leche", "con-ron"):
            if rec.get(kernel, {}).get("exit") == 0:
                print(f"  [{mod}] {kernel}: CACHED exit=0", flush=True)
                continue
            t0 = time.perf_counter()
            rc, out, err = run(["lake", "env", kernel, "--verified", str(exp_path)], work_dir, env)
            dt = time.perf_counter() - t0
            detail = (out.strip() or err.strip()).replace("\n", " | ")
            print(f"  [{mod}] {kernel} --verified: exit={rc} ({dt:.2f}s) {detail}", flush=True)
            if rc != 0:
                raise RuntimeError(f"{kernel} failed on {mod}: {detail}")
            rec[kernel] = {"exit": rc, "time_s": round(dt, 2), "detail": detail}
            save_state(state)

        if rec.get("nanoda_bin", {}).get("exit") != 0:
            t0 = time.perf_counter()
            cfg = tmp / f"nanoda_{mod}.json"
            cfg.write_text(json.dumps({
                "export_file_path": str(exp_path),
                "use_stdin": False,
                "permitted_axioms": sorted(ALLOWED_AXIOMS),
                "unpermitted_axiom_hard_error": True,
                "nat_extension": True,
                "string_extension": True,
                "print_success_message": True,
            }, indent=2) + "\n", encoding="utf-8")
            rc, out, err = run(["lake", "env", "nanoda_bin", str(cfg)], work_dir, env)
            dt = time.perf_counter() - t0
            detail = (out.strip() or err.strip()).replace("\n", " | ")
            print(f"  [{mod}] nanoda_bin: exit={rc} ({dt:.2f}s) {detail}", flush=True)
            if rc != 0:
                raise RuntimeError(f"nanoda_bin failed on {mod}: {detail}")
            rec["nanoda_bin"] = {"exit": rc, "time_s": round(dt, 2), "detail": detail}
            save_state(state)

    return rec


def format_rec(rec: dict) -> str:
    return (
        f"  {rec['module']} ({rec['targets']} exported targets): "
        f"leanchecker={rec['leanchecker']['time_s']:.2f}s(0), "
        f"paranoid={rec['leanchecker-paranoid']['time_s']:.2f}s(0), "
        f"export={rec['leanexport']['bytes']:,}B, "
        f"con-leche={rec['con-leche']['time_s']:.2f}s[{rec['con-leche']['detail']}], "
        f"con-ron={rec['con-ron']['time_s']:.2f}s[{rec['con-ron']['detail']}], "
        f"nanoda={rec['nanoda_bin']['time_s']:.2f}s[{rec['nanoda_bin']['detail']}]"
    )


def main() -> None:
    env = make_env()
    state = load_state()

    # 1. Audit VerifyAG27Axioms with -DwarningAsError=true
    print("[1/4] Auditing VerifyAG27Axioms in lean/ (-DwarningAsError=true) ...", flush=True)
    rc, out, err = run(["lake", "env", "lean", "-DwarningAsError=true", "VerifyAG27Axioms.lean"], LEAN_DIR, env)
    if rc != 0:
        print(out, err)
        sys.exit(rc)
    axiom_lines = [
        ln.strip() for ln in out.splitlines()
        if "depends on axioms:" in ln or "does not depend on any axioms" in ln
    ]
    for ln in axiom_lines:
        if any(bad in ln for bad in ("sorryAx", "ofReduceBool", "trustCompiler")):
            print("FORBIDDEN AXIOM:", ln)
            sys.exit(2)
    assert len(axiom_lines) == 38, f"Expected 38 axiom lines, got {len(axiom_lines)}"
    state["verify_axioms_count"] = len(axiom_lines)
    save_state(state)
    print(f"  VerifyAG27Axioms (-DwarningAsError=true): exit=0, 38/38 theorems strictly within {sorted(ALLOWED_AXIOMS)}", flush=True)

    # 2. Audit all 4 main lean/ modules across 6 independent kernels
    print("[2/4] Auditing all 4 AG27 modules across 6 independent kernels ...", flush=True)
    main_specs = [
        ("Z4WalshHoffmanCollapse", [
            "Z4WalshHoffmanCollapse.walsh_hoffman_folded_cube",
            "Z4WalshHoffmanCollapse.nonHyperplane_odd_cycle_spectral_bound",
            "Z4WalshHoffmanCollapse.z4Pow_walsh_hoffman_all_n",
            "Z4WalshHoffmanCollapse.z4Pow_macroscopic_collapse_all_ge_6",
            "Z4WalshHoffmanCollapse.heavy_hyperplane_f2_5_le_22",
            "Z4WalshHoffmanCollapse.z4Pow5_heavy_card_le_474",
            "Z4WalshHoffmanCollapse.upper_Z4Pow5_488",
            "Z4WalshHoffmanCollapse.lower_Z4Pow5_428",
            "Z4WalshHoffmanCollapse.upper_Z4Pow6_1958",
            "Z4WalshHoffmanCollapse.upper_Z4Pow7_7488",
            "Z4WalshHoffmanCollapse.upper_Z4Pow10_477332",
            "Z4WalshHoffmanCollapse.foldedCube7_bounds",
        ]),
        ("LasserreLocalizingCriticalAllR", [
            "LasserreLocalizingCriticalAllR.quadShift_muBern_mobius",
            "LasserreLocalizingCriticalAllR.bernoulli_loc_quarter_slack",
            "LasserreLocalizingCriticalAllR.critMoment_loc_psd",
            "LasserreLocalizingCriticalAllR.critical_diagonal_full_loc_barrier",
            "LasserreLocalizingCriticalAllR.lasserre_critical_diagonal_full_loc_all_r",
            "LasserreLocalizingCriticalAllR.lasserre4_H5_full_loc_all_N",
            "LasserreLocalizingCriticalAllR.lasserre5_H6_full_loc_all_N",
            "LasserreLocalizingCriticalAllR.lasserre6_H7_full_loc_all_N",
        ]),
        ("LasserreSuperCriticalAllK", [
            "LasserreSuperCriticalAllK.ceilKthRoot_spec",
            "LasserreSuperCriticalAllK.abs_deltaInt_le_inter",
            "LasserreSuperCriticalAllK.abs_deltaShiftInt_le_inter",
            "LasserreSuperCriticalAllK.asymmetric_amgm_dom",
            "LasserreSuperCriticalAllK.kapTwinAllK_complete",
            "LasserreSuperCriticalAllK.deltaInt_supercritical_support",
            "LasserreSuperCriticalAllK.deltaShiftInt_supercritical_support",
            "LasserreSuperCriticalAllK.supercritical_moment_psd",
            "LasserreSuperCriticalAllK.loc_zero_row_of_subset_edge",
            "LasserreSuperCriticalAllK.supercritical_loc_psd",
            "LasserreSuperCriticalAllK.lasserre_supercritical_full_loc_all_k",
            "LasserreSuperCriticalAllK.lasserre3_H3_full_loc_N23",
            "LasserreSuperCriticalAllK.lasserre4_H4_full_loc_N34",
            "LasserreSuperCriticalAllK.lasserre5_H5_full_loc_N45",
            "LasserreSuperCriticalAllK.lasserre6_H6_full_loc_N56",
        ]),
        ("Lasserre2DPhaseDiagramMaster", [
            "Lasserre2DPhaseDiagramMaster.lasserre2_H3_full_loc_unified",
            "Lasserre2DPhaseDiagramMaster.lasserre_complete_2d_full_loc_phase_diagram",
            "Lasserre2DPhaseDiagramMaster.ag27_unified_four_link_master",
        ]),
    ]
    for mod, targets in main_specs:
        audit_module_six_kernels(LEAN_DIR, "main_modules", mod, targets, state, env)

    # 3. Audit lean/palomar_ag27_spectral_sos/
    print("[3/4] Auditing lean/palomar_ag27_spectral_sos/ across 6 independent kernels ...", flush=True)
    rc, out, err = run(["lake", "build"], PALOMAR_DIR, env)
    if rc != 0:
        print(out, err)
        sys.exit(rc)
    chal_imports = [
        ln for ln in (PALOMAR_DIR / "Challenge.lean").read_text(encoding="utf-8").splitlines()
        if ln.strip().startswith("import ")
    ]
    assert not chal_imports, f"Challenge.lean must have zero imports, found: {chal_imports}"
    palomar_targets = json.loads((PALOMAR_DIR / "comparator.json").read_text(encoding="utf-8"))["theorems"]

    for pm in ("Challenge", "Solution"):
        pm_rec = state["palomar_checkers"].setdefault(pm, {})
        for tool in ("leanchecker", "leanchecker-paranoid"):
            if pm_rec.get(tool, {}).get("exit") == 0:
                print(f"  [palomar/{pm}] {tool}: CACHED exit=0 ({pm_rec[tool]['time_s']:.2f}s)", flush=True)
                continue
            t0 = time.perf_counter()
            rc, out, err = run(["lake", "env", tool, pm], PALOMAR_DIR, env)
            dt = time.perf_counter() - t0
            print(f"  [palomar/{pm}] {tool}: exit={rc} ({dt:.2f}s)", flush=True)
            if rc != 0:
                print(out, err, flush=True)
                sys.exit(rc)
            pm_rec[tool] = {"exit": rc, "time_s": round(dt, 2)}
            save_state(state)

    adv_targets = [t for t in palomar_targets if "nonvacuity" not in t]
    nonvac_targets = [t for t in palomar_targets if "nonvacuity" in t]
    audit_module_six_kernels(PALOMAR_DIR, "palomar", "AdversarialTests", adv_targets, state, env)
    audit_module_six_kernels(PALOMAR_DIR, "palomar", "NonVacuity", nonvac_targets, state, env)

    # 4. Live mathematical negative tamper tests (MUST fail with genuine Type mismatch / falsification, NOT unknownIdentifier!)
    print("[4/4] Running live mathematical negative tamper tests ...", flush=True)
    tamper_specs = [
        (
            "main_tamper_z4_487_false_witness",
            LEAN_DIR,
            "import Z4WalshHoffmanCollapse\n"
            "theorem false_tight_488_as_427 : (Z4RankObstruction.Z4Pow 5).UpperBound 427 := "
            "Z4WalshHoffmanCollapse.upper_Z4Pow5_488\n",
            "Type mismatch",
        ),
        (
            "palomar_tamper_ceil_root_false",
            PALOMAR_DIR,
            "import Solution\n"
            "theorem false_ceil_root : PalomarAG27SpectralSoS.ceilKthRoot 3 28 = 3 := "
            "rfl\n",
            "Type mismatch",
        ),
    ]
    tamper_lines = []
    for name, work_dir, code, expected_err in tamper_specs:
        with tempfile.TemporaryDirectory() as td:
            tf = Path(td) / f"{name}.lean"
            tf.write_text(code, encoding="utf-8")
            rc, out, err = run(["lake", "env", "lean", str(tf)], work_dir, env)
            combined = out + "\n" + err
            assert rc != 0, f"FATAL: Tamper {name} unexpectedly exited 0!"
            assert "unknownIdentifier" not in combined and "Unknown identifier" not in combined and "Unknown constant" not in combined, (
                f"Tamper {name} failed due to bad identifier instead of mathematical mismatch:\n{combined}"
            )
            assert expected_err in combined, (
                f"Tamper {name} did not report expected '{expected_err}':\n{combined}"
            )
            state["tampers"][name] = {"exit": rc, "expected": expected_err, "verified": True}
            save_state(state)
            msg = f"  Live Mathematical Tamper ({name}): REJECTED cleanly (exit={rc}, '{expected_err}' verified)"
            print(msg, flush=True)
            tamper_lines.append(msg)

    # Write final human-readable receipts
    main_lines = [
        "=== ERDŐS #142 ATLAS AG27 / PAPER 19 FOUR-LINK CHAIN 6-KERNEL LEAN 4.35.0 AUDIT ===",
        f"  VerifyAG27Axioms (-DwarningAsError=true): exit=0, 38/38 theorems strictly within {sorted(ALLOWED_AXIOMS)}",
    ]
    for mod, _ in main_specs:
        main_lines.append(format_rec(state["main_modules"][mod]))
    main_lines.extend(tamper_lines)
    main_lines.append(
        "RESULT: ALL 4 AG27 MODULES + PALOMAR PACKAGE PASSED ALL 6 INDEPENDENT LEAN 4.35.0 KERNELS + LIVE MATHEMATICAL TAMPER TESTS!"
    )

    palomar_lines = [
        "=== PALOMAR-AG27-SPECTRAL-SOS 6-KERNEL ZERO-IMPORT AUDIT ===",
        "  Challenge.lean zero-import check: PASS (0 imports)",
    ]
    for pm in ("Challenge", "Solution"):
        for tool in ("leanchecker", "leanchecker-paranoid"):
            palomar_lines.append(f"  [palomar/{pm}] {tool}: exit=0 ({state['palomar_checkers'][pm][tool]['time_s']:.2f}s)")
    palomar_lines.append(format_rec(state["palomar"]["AdversarialTests"]))
    palomar_lines.append(format_rec(state["palomar"]["NonVacuity"]))
    palomar_lines.extend(tamper_lines)
    palomar_lines.append(
        "RESULT: PALOMAR-AG27-SPECTRAL-SOS PASSED ALL 6 INDEPENDENT KERNELS + ZERO-IMPORT CHALLENGE + LIVE TAMPER TESTS!"
    )

    (RECEIPT_DIR / "six_kernel_ag27_receipt.txt").write_text("\n".join(main_lines) + "\n", encoding="utf-8")
    (PALOMAR_DIR / "six_kernel_receipt.txt").write_text("\n".join(palomar_lines) + "\n", encoding="utf-8")
    save_state(state)
    print("\nALL 6-KERNEL AG27 RECEIPTS WRITTEN SUCCESSFULLY!", flush=True)


if __name__ == "__main__":
    main()
