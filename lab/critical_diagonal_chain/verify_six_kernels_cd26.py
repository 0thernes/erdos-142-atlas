#!/usr/bin/env python3
"""Checkpointed 6-Independent-Kernel Lean 4.35.0 Audit + Live Negative Tamper Suite
for the 4-Link Critical-Diagonal Frontier Chain (`CD26`, Paper 13):
  1. Main repo modules (`lean/`):
     - LasserreCriticalDiagonalAllR (13 audited headline theorems — ZERO imports!)
     - Lasserre2AllPrimesCapSet (11 audited headline theorems)
     - BaerNilpotentAndArfProduct (12 audited headline theorems — ZERO imports!)
     - SharpIntervalSaturation (11 audited headline theorems — ZERO imports!)
     - VerifyCriticalDiagV23Axioms (48 audited theorems incl. Link 2 x Link 3 cross-link)
  2. Standalone zero-import Palomar package (`lean/palomar_critical_diagonal_v23/`):
     - Challenge (0 imports), Solution, NonVacuity, AdversarialTests
     - ALL 6 independent kernels: lean, leanchecker --fresh, leanchecker-paranoid --fresh,
       con-leche --verified, con-ron --verified, nanoda_bin (unpermitted_axiom_hard_error=true)
  3. Live negative tamper rejection (`lean/NegativeTamperCD26.lean`, MUST exit != 0!)
  4. Automatic cleanup of `lean/palomar_critical_diagonal_v23/.lake/` after certification (Build Standard A24).

SPDX-License-Identifier: Apache-2.0
"""
from __future__ import annotations

import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent.parent
LEAN_DIR = ROOT / "lean"
PALOMAR_DIR = LEAN_DIR / "palomar_critical_diagonal_v23"
RECEIPT_DIR = ROOT / "lab" / "critical_diagonal_chain" / "receipts"
SUMMARY_PATH = RECEIPT_DIR / "six_kernel_cd26_summary.json"
TOOLCHAIN_BIN = Path(Path.home() / '.elan' / 'toolchains' / 'leanprover--lean4---v4.35.0' / 'bin')
ELAN_BIN = Path(Path.home() / '.elan' / 'bin')
LAKE = str(TOOLCHAIN_BIN / "lake.exe")

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
EXPECTED_AXIOM_THEOREMS = 48


def make_env(work_dir: Path | None = None) -> dict[str, str]:
    env = os.environ.copy()
    extra = f"{TOOLCHAIN_BIN};{ELAN_BIN};{Path.home() / '.cargo' / 'bin'};{Path.home() / '.local' / 'bin'}"
    env["PATH"] = f"{extra};" + env.get("PATH", "")
    if work_dir is not None:
        build_lib = work_dir / ".lake" / "build" / "lib" / "lean"
        sys_lib = TOOLCHAIN_BIN.parent / "lib" / "lean"
        env["LEAN_PATH"] = f"{build_lib};{sys_lib}"
    return env


def run(cmd: list[str], cwd: Path, env: dict[str, str]) -> tuple[int, str, str]:
    use_env = make_env(cwd)
    if cmd and cmd[0] == "lake":
        if len(cmd) >= 3 and cmd[1] == "env":
            tool = cmd[2]
            exe = TOOLCHAIN_BIN / f"{tool}.exe"
            cmd = [str(exe) if exe.is_file() else tool, *cmd[3:]]
        else:
            cmd = [LAKE, *cmd[1:]]
    p = subprocess.run(cmd, cwd=str(cwd), env=use_env, capture_output=True, text=True, encoding="utf-8", errors="replace")
    return p.returncode, p.stdout, p.stderr


def load_state() -> dict:
    if SUMMARY_PATH.is_file():
        return json.loads(SUMMARY_PATH.read_text(encoding="utf-8"))
    return {"main_modules": {}, "palomar": {}, "palomar_checkers": {}}


def save_state(state: dict) -> None:
    RECEIPT_DIR.mkdir(parents=True, exist_ok=True)
    SUMMARY_PATH.write_text(json.dumps(state, indent=2) + "\n", encoding="utf-8")


def parse_and_check_axioms(stdout: str) -> list[dict]:
    """Parse multiline `#print axioms` output strictly against ALLOWED_AXIOMS."""
    entries: list[dict] = []
    # Join continuation lines (Lean wraps long `[propext,\n Classical.choice,\n Quot.sound]`).
    cleaned = re.sub(r"\r\n?", "\n", stdout)
    # Collapse newlines inside `[ ... ]`.
    collapsed = re.sub(r"\[([^\]]+)\]", lambda m: "[" + " ".join(m.group(1).split()) + "]", cleaned)
    for ln in collapsed.splitlines():
        s = ln.strip()
        m_none = re.match(r"^'([^']+)' does not depend on any axioms$", s)
        if m_none:
            entries.append({"theorem": m_none.group(1), "axioms": []})
            continue
        m_dep = re.match(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", s)
        if m_dep:
            axs = [a.strip() for a in m_dep.group(2).split(",") if a.strip()]
            bad = [a for a in axs if a not in ALLOWED_AXIOMS]
            if bad:
                raise RuntimeError(f"FORBIDDEN AXIOM(S) {bad} in {m_dep.group(1)}")
            entries.append({"theorem": m_dep.group(1), "axioms": axs})
    return entries


def audit_module_six_kernels(
    work_dir: Path, bucket: str, mod: str, export_targets: list[str], state: dict, env: dict[str, str]
) -> dict:
    rec = state[bucket].setdefault(mod, {"module": mod, "targets": len(export_targets)})
    rec["targets"] = len(export_targets)

    for tool in ("leanchecker", "leanchecker-paranoid"):
        if rec.get(tool, {}).get("exit") == 0:
            print(f"  [{mod}] {tool} --fresh: CACHED exit=0 ({rec[tool]['time_s']:.2f}s)", flush=True)
            continue
        t0 = time.perf_counter()
        rc, out, err = run(["lake", "env", tool, "--fresh", mod], work_dir, env)
        dt = time.perf_counter() - t0
        print(f"  [{mod}] {tool} --fresh: exit={rc} ({dt:.2f}s)", flush=True)
        if rc != 0:
            print(out, err, flush=True)
            raise RuntimeError(f"{tool} --fresh failed on {mod} (exit={rc})")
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
            leanexport_exe = str(TOOLCHAIN_BIN / "leanexport.exe")
            res = subprocess.run(
                [leanexport_exe, mod, "--", *export_targets],
                cwd=str(work_dir), env=make_env(work_dir), stdout=fh, stderr=subprocess.PIPE,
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

    # 1. Build & audit VerifyCriticalDiagV23Axioms in lean/
    print("[1/4] Building & auditing VerifyCriticalDiagV23Axioms in lean/ ...", flush=True)
    if state.get("verify_axioms_count") != EXPECTED_AXIOM_THEOREMS:
        rc, out, err = run(["lake", "build", "VerifyCriticalDiagV23Axioms"], LEAN_DIR, env)
        if rc != 0:
            print(out, err)
            sys.exit(rc)
        rc, out, err = run(
            ["lake", "env", "lean", "-DwarningAsError=true", "VerifyCriticalDiagV23Axioms.lean"],
            LEAN_DIR,
            env,
        )
        if rc != 0:
            print(out, err)
            sys.exit(rc)
        entries = parse_and_check_axioms(out)
        if len(entries) != EXPECTED_AXIOM_THEOREMS:
            print(f"Expected {EXPECTED_AXIOM_THEOREMS} axiom lines, got {len(entries)}:\n{out}")
            sys.exit(2)
        state["verify_axioms_count"] = len(entries)
        state["axiom_entries"] = entries
        RECEIPT_DIR.mkdir(parents=True, exist_ok=True)
        (RECEIPT_DIR / "verify_axioms_cd26_verbatim.txt").write_text(out, encoding="utf-8")
        save_state(state)
    print(
        f"  VerifyCriticalDiagV23Axioms (-DwarningAsError=true): exit=0, "
        f"{state['verify_axioms_count']}/{EXPECTED_AXIOM_THEOREMS} theorems strictly within {sorted(ALLOWED_AXIOMS)}",
        flush=True,
    )

    # 2. Audit all 4 main lean/ modules across 6 independent kernels
    print("[2/4] Auditing all 4 CD26 modules across 6 independent kernels ...", flush=True)
    main_specs = [
        ("LasserreCriticalDiagonalAllR", [
            "LasserreCriticalDiagonalAllR.independent_set_feasible_all_r",
            "LasserreCriticalDiagonalAllR.BoundedHypergraph.quadLr_eq_centered",
            "LasserreCriticalDiagonalAllR.BoundedHypergraph.delta0_eq_zero_of_isolated",
            "LasserreCriticalDiagonalAllR.BoundedHypergraph.R0_singleton_all",
            "LasserreCriticalDiagonalAllR.BoundedHypergraph.mem_candRows_of_R0_ne_zero",
            "LasserreCriticalDiagonalAllR.BoundedHypergraph.quadR0_nonneg",
            "LasserreCriticalDiagonalAllR.BoundedHypergraph.lasserre_critical_diagonal_all_r",
            "LasserreCriticalDiagonalAllR.lasserre_steiner_critical_diagonal_all_r",
            "LasserreCriticalDiagonalAllR.lasserre_linesF4_all_n",
            "LasserreCriticalDiagonalAllR.ag24_line_count_exact",
            "LasserreCriticalDiagonalAllR.lasserre_Hkp1_critical_diagonal_all_r",
            "LasserreCriticalDiagonalAllR.lasserre_degree8_H5_all_N",
            "LasserreCriticalDiagonalAllR.ap_edge_counts_H4_7_H5_9",
        ]),
        ("Lasserre2AllPrimesCapSet", [
            "Lasserre2AllPrimesCapSet.AbelianGroup6.integral_L2Group_feasible",
            "Lasserre2AllPrimesCapSet.AbelianGroup6.quadL2_muGrp_eq_sos_plus_res",
            "Lasserre2AllPrimesCapSet.AbelianGroup6.rPair_off_diag_row_sum_le",
            "Lasserre2AllPrimesCapSet.AbelianGroup6.quadResidualGrp_nonneg",
            "Lasserre2AllPrimesCapSet.AbelianGroup6.muGrp_feasible",
            "Lasserre2AllPrimesCapSet.AbelianGroup6.lasserre2_all_abelian6_uniform5",
            "Lasserre2AllPrimesCapSet.lasserre2_capset_all_primes_ge_5",
            "Lasserre2AllPrimesCapSet.lasserre2_cyclic_all_coprime30",
            "Lasserre2AllPrimesCapSet.exp_separation_39_8924_all_ge_33",
            "Lasserre2AllPrimesCapSet.capset_all_primes_ge_5_exponential_gap",
            "Lasserre2AllPrimesCapSet.lasserre2_F5_2_and_F7_2_nonvacuity",
        ]),
        ("BaerNilpotentAndArfProduct", [
            "BaerNilpotentAndArfProduct.baer_hasKAP_iff_all_k",
            "BaerNilpotentAndArfProduct.baer_ap3_iff",
            "BaerNilpotentAndArfProduct.baer_ap4_iff",
            "BaerNilpotentAndArfProduct.oddHeis_isClass2",
            "BaerNilpotentAndArfProduct.oddHeis_exponent_p",
            "BaerNilpotentAndArfProduct.oddHeis_hasKAP_iff_vec",
            "BaerNilpotentAndArfProduct.extraspecial3Minus_nonabelian",
            "BaerNilpotentAndArfProduct.extraspecial3Minus_hasKAP_iff_Z9xZ3",
            "BaerNilpotentAndArfProduct.extraspecialPlus_z2r_ap4_exact",
            "BaerNilpotentAndArfProduct.extraspecialMinus_z2r_ap4_exact",
            "BaerNilpotentAndArfProduct.extraspecial_z2r_arf_witt_splitting",
            "BaerNilpotentAndArfProduct.extraspecial_z2Prod_cross_slice_singular",
        ]),
        ("SharpIntervalSaturation", [
            "SharpIntervalSaturation.interval_sat3_pow4_exact_sqrt",
            "SharpIntervalSaturation.cyclic_sat3_pow4_exact_sqrt",
            "SharpIntervalSaturation.rComplete_shift_product_interval",
            "SharpIntervalSaturation.genS5_valid",
            "SharpIntervalSaturation.genS6_valid",
            "SharpIntervalSaturation.genS7_valid",
            "SharpIntervalSaturation.interval_sat3_sharp_17_36_all_ge_8",
            "SharpIntervalSaturation.interval_sat3_N6_exact",
            "SharpIntervalSaturation.interval_sat3_global_supremum_exact",
            "SharpIntervalSaturation.rComplete_end_rigidity",
            "SharpIntervalSaturation.rComplete_no_card_3_5_6_7",
        ]),
    ]
    for mod, targets in main_specs:
        audit_module_six_kernels(LEAN_DIR, "main_modules", mod, targets, state, env)

    # 3. Audit lean/palomar_critical_diagonal_v23/ across 6 independent kernels
    print("[3/4] Auditing lean/palomar_critical_diagonal_v23/ across 6 independent kernels ...", flush=True)
    chal_imports = [
        ln for ln in (PALOMAR_DIR / "Challenge.lean").read_text(encoding="utf-8").splitlines()
        if ln.strip().startswith("import ")
    ]
    assert not chal_imports, f"Challenge.lean must have zero imports, found: {chal_imports}"
    rc, out, err = run(["lake", "build"], PALOMAR_DIR, env)
    if rc != 0:
        print(out, err)
        sys.exit(rc)
    palomar_targets = json.loads((PALOMAR_DIR / "comparator.json").read_text(encoding="utf-8"))["theorems"]

    for pm in ("Challenge", "Solution"):
        pm_rec = state["palomar_checkers"].setdefault(pm, {})
        for tool in ("leanchecker", "leanchecker-paranoid"):
            if pm_rec.get(tool, {}).get("exit") == 0:
                print(f"  [palomar/{pm}] {tool} --fresh: CACHED exit=0 ({pm_rec[tool]['time_s']:.2f}s)", flush=True)
                continue
            t0 = time.perf_counter()
            rc, out, err = run(["lake", "env", tool, "--fresh", pm], PALOMAR_DIR, env)
            dt = time.perf_counter() - t0
            print(f"  [palomar/{pm}] {tool} --fresh: exit={rc} ({dt:.2f}s)", flush=True)
            if rc != 0:
                print(out, err, flush=True)
                sys.exit(rc)
            pm_rec[tool] = {"exit": rc, "time_s": round(dt, 2)}
            save_state(state)

    audit_module_six_kernels(
        PALOMAR_DIR,
        "palomar",
        "AdversarialTests",
        [t for t in palomar_targets if t != "PalomarCriticalDiagonalV23.nonvacuity_checks"],
        state,
        env,
    )
    audit_module_six_kernels(
        PALOMAR_DIR,
        "palomar",
        "NonVacuity",
        ["PalomarCriticalDiagonalV23.nonvacuity_checks"],
        state,
        env,
    )

    # Clean up Palomar .lake cache so zero build caches remain (Build Standard A24).
    palomar_lake = PALOMAR_DIR / ".lake"
    if palomar_lake.exists():
        shutil.rmtree(palomar_lake)
        print("  Cleaned lean/palomar_critical_diagonal_v23/.lake/ (Build Standard A24)", flush=True)

    # 4. Live negative tamper test (MUST fail with non-zero exit!)
    print("[4/4] Running live negative tamper test (lean/NegativeTamperCD26.lean) ...", flush=True)
    rc, out, err = run(["lake", "env", "lean", "NegativeTamperCD26.lean"], LEAN_DIR, env)
    assert rc != 0, "FATAL: NegativeTamperCD26.lean unexpectedly succeeded!"
    state["live_negative_tamper_exit"] = rc
    state["live_negative_tamper_error"] = (out.strip() or err.strip())[:400]
    save_state(state)
    tmsg = f"  Live NegativeTamperCD26 (tamper_false_ag24_line_count): REJECTED cleanly (exit={rc})"
    print(tmsg, flush=True)

    # Write final human-readable receipts
    main_lines = [
        "=== ERDŐS #142 ATLAS CD26 4-LINK 6-KERNEL LEAN 4.35.0 AUDIT ===",
        f"  VerifyCriticalDiagV23Axioms (-DwarningAsError=true): exit=0, {state['verify_axioms_count']}/{EXPECTED_AXIOM_THEOREMS} theorems strictly within {sorted(ALLOWED_AXIOMS)}",
    ]
    for mod in ("LasserreCriticalDiagonalAllR", "Lasserre2AllPrimesCapSet", "BaerNilpotentAndArfProduct", "SharpIntervalSaturation"):
        main_lines.append(format_rec(state["main_modules"][mod]))
    main_lines.append(tmsg)
    main_lines.append("RESULT: ALL 4 CD26 MODULES + PALOMAR BUNDLE PASSED ALL 6 INDEPENDENT LEAN 4.35.0 KERNELS + LIVE TAMPER TEST!")

    palomar_lines = [
        "=== PALOMAR-CRITICAL-DIAGONAL-V23 6-KERNEL ZERO-IMPORT AUDIT ===",
        "  Challenge.lean zero-import check: PASS (0 imports)",
    ]
    for pm in ("Challenge", "Solution"):
        for tool in ("leanchecker", "leanchecker-paranoid"):
            palomar_lines.append(f"  [palomar/{pm}] {tool} --fresh: exit=0 ({state['palomar_checkers'][pm][tool]['time_s']:.2f}s)")
    palomar_lines.append(format_rec(state["palomar"]["AdversarialTests"]))
    palomar_lines.append(format_rec(state["palomar"]["NonVacuity"]))
    palomar_lines.append(tmsg)
    palomar_lines.append("RESULT: PALOMAR-CRITICAL-DIAGONAL-V23 PASSED ALL 6 INDEPENDENT KERNELS + ZERO-IMPORT CHALLENGE + LIVE TAMPER TEST!")

    (RECEIPT_DIR / "six_kernel_cd26_receipt.txt").write_text("\n".join(main_lines) + "\n", encoding="utf-8")
    (PALOMAR_DIR / "six_kernel_receipt.txt").write_text("\n".join(palomar_lines) + "\n", encoding="utf-8")
    save_state(state)
    print("\nALL 6-KERNEL RECEIPTS WRITTEN SUCCESSFULLY!", flush=True)


if __name__ == "__main__":
    main()
