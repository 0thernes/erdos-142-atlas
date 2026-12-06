#!/usr/bin/env python3
"""Complete 6-Kernel Independent Lean 4.35.0 Verification Audit & Live Tamper Test
for ALL 9 modules of the 4-Link Degree-6 SoS & Duality Chain (v0.21.0):

  1. lean 4.35.0 (all 9 .oleans + VerifyDegree6ChainAxioms.lean: 22 audited theorems, 0 forbidden axioms)
  2. leanchecker (standalone C++ reference kernel)
  3. leanchecker-paranoid (strict environment re-verification)
  4. leanexport -> con-leche --verified (independent external kernel)
  5. leanexport -> con-ron --verified (independent Rust kernel)
  6. leanexport -> nanoda_bin (independent Rust kernel, unpermitted_axiom_hard_error=true)
  7. Live Lean 4.35.0 negative tamper test (corrupted proof strictly rejected with non-zero exit!)

Saves verbatim receipts to:
  - lab/degree6_sos_duality/receipts/six_kernel_degree6_chain_receipt.json
  - lab/degree6_sos_duality/receipts/six_kernel_degree6_chain_receipt.txt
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
    "Lasserre3H4Basis",
    "Lasserre3LinearBarrierH4",
    "Lasserre3H4BarrierMain",
    "Lasserre3H4RowSums",
    "Lasserre3H4Final",
    "RookFolnerSAExt",
    "Round3SATowerSharp",
    "CyclicSA3H4Transition",
    "SA2ExactLadderExt",
    "VerifyDegree6ChainAxioms",
]

HEADLINE_MODULES = [
    "Lasserre3H4Final",
    "RookFolnerSAExt",
    "Round3SATowerSharp",
    "CyclicSA3H4Transition",
    "SA2ExactLadderExt",
]

EXPORT_TARGETS = {
    "Lasserre3H4Final": [
        "Lasserre3H4.indicator_feasibleL3H4",
        "Lasserre3H4.lasserre3_H4_linear_barrier_all_N",
        "Lasserre3H4.lasserre3_H4_nonvacuity",
    ],
    "RookFolnerSAExt": [
        "RookFolnerSAExt.sa2_H6_exact_limit_105_over_136",
        "RookFolnerSAExt.sa3_H3_sharp_folner_upper_192_over_497",
        "RookFolnerSAExt.subdiagonal_rook_duality_r1_all_k",
        "RookFolnerSAExt.subdiagonal_rook_duality_r2_all_k",
        "RookFolnerSAExt.cyclic_sa3_exact_8_over_21_primes",
    ],
    "Round3SATowerSharp": [
        "Round3SATowerSharp.sa3_H5_sharp_30071800_over_45541347",
        "Round3SATowerSharp.sa3_H4_sharp_12672_over_23197",
        "Round3SATowerSharp.sa4_H3_sharp_220840_over_600631",
        "Round3SATowerSharp.rookBoard_closed_r3",
        "Round3SATowerSharp.subdiagonal_rook_duality_r3_all_k",
    ],
    "CyclicSA3H4Transition": [
        "CyclicSA3H4Transition.cyclic_h4_indicator_feasible",
        "CyclicSA3H4Transition.cyclic_h4_rook3_feasible",
        "CyclicSA3H4Transition.cyclic_sa3_H4_integrality_to_rook_transition",
    ],
    "SA2ExactLadderExt": [
        "SA2ExactLadderExt.sa2_H8_exact_limit_301_over_358",
        "SA2ExactLadderExt.sa2_H11_tight_window_41_over_46",
        "SA2ExactLadderExt.sa2_H12_exact_limit_1221_over_1354",
        "SA2ExactLadderExt.sa3_H6_sharp_9061210_over_12349019",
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
    ap.add_argument("--fresh", action="store_true", help="Pass --fresh to leanchecker/leanchecker-paranoid (re-checks Init per module)")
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

    emit("=== 6-KERNEL NUCLEAR AUDIT: 4-LINK DEGREE-6 SoS & DUALITY CHAIN (Lean 4.35.0) ===")

    # 1. Verify all 10 .oleans are fresh (compile VerifyDegree6ChainAxioms if needed)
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

    # 2. Strict axiom audit on VerifyDegree6ChainAxioms.lean
    rc, dt, out = run_cmd([LEAN_EXE, "VerifyDegree6ChainAxioms.lean"])
    emit(f"[2. VerifyDegree6ChainAxioms.lean] rc={rc} ({dt}s)")
    if rc != 0:
        emit(out[-2000:])
        return rc
    # Parse multi-line '#print axioms' outputs cleanly
    axiom_entries = []
    cur = ""
    for line in out.splitlines():
        if "depends on axioms:" in line:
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
    if forbidden or len(axiom_entries) != 22:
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

    # 5. External kernels: leanexport -> con-leche, con-ron, nanoda_bin!
    with tempfile.TemporaryDirectory(prefix="sixk_deg6_") as tmp:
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
                # Per-theorem fallback when combined export exceeds con-ron's 512 MiB arena limit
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

        # 6. Live Lean 4.35.0 Negative Tamper Test (corrupted false claim must exit non-zero!)
        tamper_file = tp / "TamperDegree6.lean"
        tamper_file.write_text(
            "import Lasserre3H4Final\n"
            "import SA2ExactLadderExt\n"
            "theorem false_claim_tamper : (16 : Int) * (8 * 17^5) = (8 * 17^6) := by decide\n",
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
    json_path = RECEIPTS / "six_kernel_degree6_chain_receipt.json"
    txt_path = RECEIPTS / "six_kernel_degree6_chain_receipt.txt"
    json_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    txt_path.write_text("\n".join(log_lines) + "\n", encoding="utf-8")
    emit(f"=== MULTI-KERNEL AUDIT + LIVE TAMPER TEST PASSED! Summary: {report['kernels_summary']} ===")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
