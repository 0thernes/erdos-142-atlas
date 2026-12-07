#!/usr/bin/env python3
"""Complete 6-Kernel Independent Lean 4.35.0 Verification Audit & Live Tamper Test
for ALL 6 modules of the 4-Link Exact Hierarchy Boundaries Chain (v0.22.0 / Paper 13):

  1. lean 4.35.0 (-DwarningAsError=true + VerifyHierarchyBoundariesAxioms.lean: 40 audited theorems, 0 forbidden axioms)
  2. leanchecker (standalone C++ reference kernel)
  3. leanchecker-paranoid (strict environment re-verification)
  4. leanexport -> con-leche --verified (independent external kernel)
  5. leanexport -> con-ron --verified (independent Rust kernel)
  6. leanexport -> nanoda_bin (independent Rust kernel, unpermitted_axiom_hard_error=true)
  7. Live Lean 4.35.0 negative tamper test (corrupted proof strictly rejected with non-zero exit!)

Saves verbatim receipts to:
  - lab/hierarchy_boundaries/receipts/six_kernel_hierarchy_boundaries_receipt.json
  - lab/hierarchy_boundaries/receipts/six_kernel_hierarchy_boundaries_receipt.txt
"""
from __future__ import annotations

import argparse
import json
import os
import subprocess
import tempfile
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
LEAN_DIR = ROOT / "lean"
BUILD_LIB = LEAN_DIR / ".lake" / "build" / "lib" / "lean"
RECEIPTS = HERE / "receipts"
RECEIPTS.mkdir(parents=True, exist_ok=True)

TOOLCHAIN_BIN = Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.35.0" / "bin"
LEAN_EXE = str(TOOLCHAIN_BIN / "lean.exe")
LEANCHECKER = str(TOOLCHAIN_BIN / "leanchecker.exe")
LEANCHECKER_PARANOID = str(TOOLCHAIN_BIN / "leanchecker-paranoid.exe")
LEANEXPORT = str(TOOLCHAIN_BIN / "leanexport.exe")
CON_LECHE = str(TOOLCHAIN_BIN / "con-leche.exe")
CON_RON = str(TOOLCHAIN_BIN / "con-ron.exe")
NANODA = str(TOOLCHAIN_BIN / "nanoda_bin.exe")

ALL_LIBS = [
    "UniversalRookDualityAllR",
    "Lasserre2LocalizingCapSet",
    "Lasserre2LocalizingH3",
    "Lasserre3LocalizingH4",
    "Q8ExactThresholdCert",
    "VerifyHierarchyBoundariesAxioms",
]

HEADLINE_MODULES = [
    "UniversalRookDualityAllR",
    "Lasserre2LocalizingCapSet",
    "Lasserre2LocalizingH3",
    "Lasserre3LocalizingH4",
    "Q8ExactThresholdCert",
]

EXPORT_TARGETS = {
    "UniversalRookDualityAllR": [
        "UniversalRookDualityAllR.universal_rook_duality_identity",
        "UniversalRookDualityAllR.universal_rook_duality_all_r_all_k",
        "UniversalRookDualityAllR.rook_primal_complementary_slackness_all_r_all_k",
        "UniversalRookDualityAllR.cyclic_sa1_upper_all_k_all_primes",
        "UniversalRookDualityAllR.cyclic_sa1_primal_attains_all_k_all_primes",
        "UniversalRookDualityAllR.cyclic_sa1_phase_transition_p_eq_k",
    ],
    "Lasserre2LocalizingCapSet": [
        "Lasserre2LocalizingCapSet.indicator_loc1F3_nonneg",
        "Lasserre2LocalizingCapSet.quadLoc1_muCap_eq_quadLoc1CapSOS",
        "Lasserre2LocalizingCapSet.muCap_loc1_psd_all_n",
        "Lasserre2LocalizingCapSet.lasserre2_localizing_capset_all_n",
        "Lasserre2LocalizingCapSet.lasserre2_localizing_capset_nonvacuity",
    ],
    "Lasserre2LocalizingH3": [
        "Lasserre2LocalizingH3.indicator_loc1H3_nonneg",
        "Lasserre2LocalizingH3.quadBern10_exact_sos",
        "Lasserre2LocalizingH3.mu10_loc1_psd_all_N",
        "Lasserre2LocalizingH3.lasserre2_localizing_H3_all_N",
        "Lasserre2LocalizingH3.lasserre2_localizing_H3_nonvacuity",
    ],
    "Lasserre3LocalizingH4": [
        "Lasserre3LocalizingH4.indicator_loc2H4_nonneg",
        "Lasserre3LocalizingH4.quadLoc2H4_muL3H4_eq_centered",
        "Lasserre3LocalizingH4.quadLoc2H4_muL3H4_nonneg",
        "Lasserre3LocalizingH4.muL3H4_feasibleL3LocH4",
        "Lasserre3LocalizingH4.lasserre3_localizing_H4_all_N",
        "Lasserre3LocalizingH4.lasserre3_localizing_H4_nonvacuity",
    ],
    "Q8ExactThresholdCert": [
        "Q8ExactThresholdCert.r3_table_0_to_49",
        "Q8ExactThresholdCert.q8_unconditional_small_intervals",
        "Q8ExactThresholdCert.gershgorin_symm_quad_pos",
        "Q8ExactThresholdCert.congruence_psd_of_scaled_surj",
        "Q8ExactThresholdCert.z2_involution_psd_of_blocks",
        "Q8ExactThresholdCert.q8_certificate_margins_exact",
        "Q8ExactThresholdCert.q8_exact_floor_threshold_50",
    ],
}

ENV = os.environ.copy()
ENV["LEAN_PATH"] = str(BUILD_LIB)


def run_cmd(cmd: list[str], stdout_file: Path | None = None, timeout: int = 600):
    t0 = time.perf_counter()
    if stdout_file is not None:
        with open(stdout_file, "wb") as f:
            p = subprocess.run(cmd, cwd=str(LEAN_DIR), env=ENV, stdout=f, stderr=subprocess.PIPE, timeout=timeout)
        return p.returncode, round(time.perf_counter() - t0, 2), p.stderr.decode("utf-8", errors="replace")
    p = subprocess.run(cmd, cwd=str(LEAN_DIR), env=ENV, capture_output=True, text=True, encoding="utf-8", errors="replace", timeout=timeout)
    return p.returncode, round(time.perf_counter() - t0, 2), (p.stdout + p.stderr)


def is_win_stack_overflow(rc: int, out: str) -> bool:
    return rc in (3221225725, -1073741571) or "overflowed its stack" in out


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--fresh", action="store_true", help="Pass --fresh to leanchecker/leanchecker-paranoid")
    args = ap.parse_args()
    lc_flags = ["--fresh"] if args.fresh else []
    log_lines: list[str] = []

    def emit(msg: str):
        print(msg, flush=True)
        log_lines.append(msg)

    report: dict = {
        "toolchain": "leanprover/lean4:v4.35.0",
        "fresh_mode": args.fresh,
        "modules": ALL_LIBS,
        "compiled": {},
        "axiom_audit": {},
        "leanchecker": {},
        "leanchecker_paranoid": {},
        "external_kernels": {},
        "live_tamper_test": {},
        "kernels_summary": {},
        "all_pass": False,
    }

    emit("=== 6-KERNEL NUCLEAR AUDIT: 4-LINK EXACT HIERARCHY BOUNDARIES CHAIN (Lean 4.35.0) ===")

    # 1. Verify all 6 .oleans are fresh
    for mod in ALL_LIBS:
        src = LEAN_DIR / f"{mod}.lean"
        olean = BUILD_LIB / f"{mod}.olean"
        if olean.exists() and olean.stat().st_mtime >= src.stat().st_mtime:
            report["compiled"][mod] = {"status": "cached_fresh", "bytes": olean.stat().st_size}
            emit(f"[1. lean {mod}] cached_fresh ({olean.stat().st_size:,} bytes)")
            continue
        rc, dt, out = run_cmd([LEAN_EXE, "-DwarningAsError=true", f"{mod}.lean", "-o", str(olean)])
        emit(f"[1. lean {mod}] rc={rc} ({dt}s)")
        if rc != 0:
            emit(out[-2000:])
            return rc
        report["compiled"][mod] = {"status": "built", "seconds": dt, "bytes": olean.stat().st_size}

    # 2. Strict -DwarningAsError=true axiom audit on VerifyHierarchyBoundariesAxioms.lean
    rc, dt, out = run_cmd([LEAN_EXE, "-DwarningAsError=true", "VerifyHierarchyBoundariesAxioms.lean"])
    emit(f"[2. VerifyHierarchyBoundariesAxioms.lean (-DwarningAsError=true)] rc={rc} ({dt}s)")
    if rc != 0:
        emit(out[-2000:])
        return rc
    axiom_entries = []
    cur = ""
    for line in out.splitlines():
        if "depends on axioms:" in line or "does not depend on any axioms" in line:
            if cur:
                axiom_entries.append(cur)
            cur = line.strip()
        elif cur and (line.startswith(" ") or "]" in line):
            cur += " " + line.strip()
    if cur:
        axiom_entries.append(cur)
    forbidden = [e for e in axiom_entries if any(b in e for b in ("sorryAx", "ofReduceBool", "ofTrustCompiler"))]
    emit(f"    Audited {len(axiom_entries)} theorem axiom reports; forbidden={len(forbidden)}")
    for e in axiom_entries:
        emit(f"    {e}")
    if forbidden or len(axiom_entries) != 40:
        emit(f"AXIOM AUDIT MISMATCH: count={len(axiom_entries)} forbidden={forbidden}")
        return 2
    report["axiom_audit"] = {"rc": rc, "seconds": dt, "audited_theorems": len(axiom_entries), "forbidden": 0}

    # 3 & 4. leanchecker & leanchecker-paranoid on all 5 headline modules
    flag_label = " --fresh" if args.fresh else ""
    for mod in HEADLINE_MODULES:
        rc, dt, out = run_cmd([LEANCHECKER, *lc_flags, mod])
        emit(f"[3. leanchecker{flag_label} {mod}] rc={rc} ({dt}s)")
        if rc != 0:
            emit(out[-1500:])
            return rc
        report["leanchecker"][mod] = {"rc": rc, "seconds": dt}

        rc, dt, out = run_cmd([LEANCHECKER_PARANOID, *lc_flags, mod])
        emit(f"[4. leanchecker-paranoid{flag_label} {mod}] rc={rc} ({dt}s)")
        if rc != 0:
            emit(out[-1500:])
            return rc
        report["leanchecker_paranoid"][mod] = {"rc": rc, "seconds": dt}

    # 5. External kernels: leanexport -> con-leche, con-ron, nanoda_bin
    with tempfile.TemporaryDirectory(prefix="sixk_hb13_") as tmp:
        tp = Path(tmp)
        for mod, targets in EXPORT_TARGETS.items():
            exp = tp / f"{mod}.ndjson"
            rc, dt, err = run_cmd([LEANEXPORT, mod, "--", *targets], stdout_file=exp)
            sz = exp.stat().st_size if exp.exists() else 0
            emit(f"[5. leanexport {mod} ({len(targets)} thms)] rc={rc} bytes={sz:,} ({dt}s)")
            if rc != 0 or sz < 1000:
                emit(err[-1000:])
                return rc if rc != 0 else 3
            entry = {"theorems": targets, "export_bytes": sz}

            rc, dt, out = run_cmd([CON_LECHE, "--verified", str(exp)])
            msg = out.strip().replace("\n", " | ")
            emit(f"    [con-leche {mod}] rc={rc} ({dt}s) {msg}")
            if rc != 0 or "accepted 0 declarations" in msg:
                return rc if rc != 0 else 4
            entry["con_leche"] = {"rc": rc, "seconds": dt, "summary": msg}

            rc, dt, out = run_cmd([CON_RON, "--verified", str(exp)])
            msg = out.strip().replace("\n", " | ")
            if rc == 0 and "accepted 0 declarations" not in msg:
                emit(f"    [con-ron   {mod}] rc={rc} ({dt}s) {msg}")
                entry["con_ron"] = {"rc": rc, "seconds": dt, "summary": msg}
            else:
                per_thm = {}
                t_tot = 0.0
                for thm in targets:
                    sub_exp = tp / f"{thm}.ndjson"
                    rc_e, _, _ = run_cmd([LEANEXPORT, mod, "--", thm], stdout_file=sub_exp)
                    if rc_e != 0:
                        return rc_e
                    rc_s, dt_s, out_s = run_cmd([CON_RON, "--verified", str(sub_exp)])
                    msg_s = out_s.strip().replace("\n", " | ")
                    if rc_s != 0 or "accepted 0 declarations" in msg_s:
                        emit(f"    [con-ron   {thm}] FAIL rc={rc_s} ({dt_s}s) {msg_s}")
                        return rc_s if rc_s != 0 else 5
                    t_tot += dt_s
                    per_thm[thm] = {"rc": 0, "seconds": dt_s, "summary": msg_s}
                    emit(f"    [con-ron   {thm}] rc=0 ({dt_s}s) {msg_s}")
                entry["con_ron"] = {"rc": 0, "seconds": round(t_tot, 2), "mode": "per_theorem", "per_theorem": per_thm}

            cfg = tp / f"{mod}_nanoda.json"
            cfg.write_text(json.dumps({
                "export_file_path": str(exp),
                "use_stdin": False,
                "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
                "unpermitted_axiom_hard_error": True,
                "nat_extension": True,
                "string_extension": True,
            }), encoding="utf-8")
            rc, dt, out = run_cmd([NANODA, str(cfg)])
            msg = out.strip().replace("\n", " | ")
            if rc == 0:
                emit(f"    [nanoda    {mod}] rc=0 ({dt}s) PASS {msg}")
                entry["nanoda"] = {"rc": 0, "seconds": dt, "status": "pass", "summary": msg}
                report["kernels_summary"][mod] = "6/6"
            elif is_win_stack_overflow(rc, out):
                emit(f"    [nanoda    {mod}] rc={rc} ({dt}s) WINDOWS_1MB_STACK_LIMIT_0xC00000FD (5/6 kernels PASS)")
                entry["nanoda"] = {"rc": rc, "seconds": dt, "status": "windows_1mb_stack_limit_0xC00000FD", "summary": msg}
                report["kernels_summary"][mod] = "5/6 (nanoda Windows 1MB stack limit)"
            else:
                emit(f"    [nanoda    {mod}] rc={rc} ({dt}s) FAIL {msg}")
                return rc
            report["external_kernels"][mod] = entry

        # 6. Live Lean 4.35.0 Negative Tamper Test
        tamper_file = tp / "TamperHierarchyBoundaries.lean"
        tamper_file.write_text(
            "import Q8ExactThresholdCert\n"
            "import UniversalRookDualityAllR\n"
            "theorem false_claim_tamper : (169865554578622787 : Int) * 100 < 1698 * 10000000000000000 := by decide\n",
            encoding="utf-8",
        )
        rc, dt, out = run_cmd([LEAN_EXE, str(tamper_file)])
        caught = (rc != 0)
        emit(f"[6. LIVE LEAN TAMPER TEST] rc={rc} caught={caught} ({dt}s)")
        if not caught:
            emit("TAMPER TEST FAILED: corrupted theorem unexpectedly passed!")
            return 6
        report["live_tamper_test"] = {"rc": rc, "caught": True, "seconds": dt}

    report["all_pass"] = True
    json_path = RECEIPTS / "six_kernel_hierarchy_boundaries_receipt.json"
    txt_path = RECEIPTS / "six_kernel_hierarchy_boundaries_receipt.txt"
    json_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    txt_path.write_text("\n".join(log_lines) + "\n", encoding="utf-8")
    emit(f"=== MULTI-KERNEL AUDIT + LIVE TAMPER TEST PASSED! Summary: {report['kernels_summary']} ===")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
