#!/usr/bin/env python3
"""6-Kernel Independent Lean 4.35.0 Verification & Tamper Audit for the 5-Link Frontier Chain (v0.22).

Verifies all 5 headline modules:
  1. Lasserre3H4LinearBarrier  (Link 1: Order-3 Lasserre / deg-6 SoS barrier L_3^+(H_4(N)) >= N/65)
  2. Lasserre2CapSetBarrier    (Link 2: Order-2 Lasserre / deg-4 SoS cap-set barrier L_2^+(H_3(F_3^n)) >= 3^(n-1))
  3. ExtraspecialExactArfWitt  (Link 3: Exact all-d Arf-Witt laws for 2_+^{1+2d} and 2_-^{1+2d})
  4. SabatiniBaerTransfer      (Link 4: Subgroup density transfer + even-order Baer k-AP transfer)
  5. CsajbokNagySaturation     (Link 5: All-m Csajbok-Nagy < 2*sqrt(m) + all-N interval Theta(sqrt(N)))

Across 6 independent Lean kernels + negative tamper control:
  Kernel 1: lean -DwarningAsError=true (build & strict axiom printout via VerifyFrontierV21Axioms.lean)
  Kernel 2: leanchecker --fresh (standalone C++ reference kernel)
  Kernel 3: leanchecker-paranoid --fresh (strict environment re-verification)
  Kernel 4: leanexport -> con-leche --verified (independent external kernel)
  Kernel 5: leanexport -> con-ron --verified (independent Rust kernel)
  Kernel 6: leanexport -> nanoda_bin (independent Rust kernel, unpermitted_axiom_hard_error=true)
  Control : lean NegativeTamperV21.lean MUST fail (non-zero exit code).
"""
from __future__ import annotations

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
RESULTS = HERE / "results"
RESULTS.mkdir(parents=True, exist_ok=True)

TOOLCHAIN_BIN = Path(os.environ["USERPROFILE"]) / ".elan" / "toolchains" / "leanprover--lean4---v4.35.0" / "bin"
LEAN_EXE = str(TOOLCHAIN_BIN / "lean.exe")
LEANCHECKER = str(TOOLCHAIN_BIN / "leanchecker.exe")
LEANCHECKER_PARANOID = str(TOOLCHAIN_BIN / "leanchecker-paranoid.exe")
LEANEXPORT = str(TOOLCHAIN_BIN / "leanexport.exe")
CON_LECHE = str(TOOLCHAIN_BIN / "con-leche.exe")
CON_RON = str(TOOLCHAIN_BIN / "con-ron.exe")
NANODA = str(TOOLCHAIN_BIN / "nanoda_bin.exe")

HEADLINE_MODULES = [
    "Lasserre2CapSetBarrier",
    "ExtraspecialExactArfWitt",
    "SabatiniBaerTransfer",
    "CsajbokNagySaturation",
    "Lasserre3H4LinearBarrier",
]

EXPORT_TARGETS = {
    "Lasserre3H4LinearBarrier": [
        "Lasserre3H4LinearBarrier.muH4_feasible",
        "Lasserre3H4LinearBarrier.res33_diag_ge",
        "Lasserre3H4LinearBarrier.res33_off_diag_row_sum_le",
        "Lasserre3H4LinearBarrier.quadResidual_nonneg",
        "Lasserre3H4LinearBarrier.lasserre3_H4_linear_barrier_all_N",
        "Lasserre3H4LinearBarrier.lasserre3_H4_nonvacuity",
    ],
    "Lasserre2CapSetBarrier": [
        "Lasserre2CapSetBarrier.qCapMat_eq_muCap",
        "Lasserre2CapSetBarrier.quadL2_muCap_eq_quadCapSOS",
        "Lasserre2CapSetBarrier.muCap_feasible",
        "Lasserre2CapSetBarrier.lasserre2_capset_barrier_all_n",
        "Lasserre2CapSetBarrier.capset_exponential_gap_all_ge_14",
    ],
    "ExtraspecialExactArfWitt": [
        "ExtraspecialExactArfWitt.gaussSum_esQ",
        "ExtraspecialExactArfWitt.extraspecialPlus_ap4_exact",
        "ExtraspecialExactArfWitt.extraspecialMinus_ap4_exact",
        "ExtraspecialExactArfWitt.extraspecial_arf_witt_splitting",
        "ExtraspecialExactArfWitt.extraspecial_ap3_exact",
        "ExtraspecialExactArfWitt.extraspecial_ap3_transversal_stability",
        "ExtraspecialExactArfWitt.exact_E4Plus_order512_ap4",
        "ExtraspecialExactArfWitt.exact_E4Minus_order512_ap4",
    ],
    "SabatiniBaerTransfer": [
        "SabatiniBaerTransfer.subgroup_density_transfer_distinct",
        "SabatiniBaerTransfer.subgroup_density_transfer_nontriv",
        "SabatiniBaerTransfer.baer_even_order_ap_transfer",
        "SabatiniBaerTransfer.sabatini_baer_sharpness_obstruction",
    ],
    "CsajbokNagySaturation": [
        "CsajbokNagySaturation.rComplete_double",
        "CsajbokNagySaturation.csajbok_nagy_cyclic_all_m",
        "CsajbokNagySaturation.interval_sat3_universal_all_N",
        "CsajbokNagySaturation.interval_sat3_sharp_infinitely_often",
        "CsajbokNagySaturation.interval_sat3_universal_lower",
    ],
}

ENV = os.environ.copy()
ENV["LEAN_PATH"] = str(BUILD_LIB)


def run_cmd(cmd: list[str], stdout_file: Path | None = None, timeout: int = 900):
    t0 = time.perf_counter()
    if stdout_file is not None:
        with open(stdout_file, "wb") as f:
            p = subprocess.run(cmd, cwd=str(LEAN_DIR), env=ENV, stdout=f, stderr=subprocess.PIPE, timeout=timeout)
        return p.returncode, round(time.perf_counter() - t0, 2), p.stderr.decode("utf-8", errors="replace")
    p = subprocess.run(cmd, cwd=str(LEAN_DIR), env=ENV, capture_output=True, text=True, encoding="utf-8", errors="replace", timeout=timeout)
    return p.returncode, round(time.perf_counter() - t0, 2), (p.stdout + p.stderr)


def main() -> int:
    log_lines: list[str] = []

    def emit(msg: str):
        print(msg, flush=True)
        log_lines.append(msg)

    json_path = RESULTS / "six_kernel_frontier_v21_receipt.json"
    txt_path = RESULTS / "six_kernel_frontier_v21_receipt.txt"
    if json_path.exists():
        try:
            report = json.loads(json_path.read_text(encoding="utf-8"))
        except Exception:
            report = {}
    else:
        report = {}
    report.setdefault("toolchain", "leanprover/lean4:v4.35.0")
    report["modules"] = HEADLINE_MODULES
    report.setdefault("compiled", {})
    report.setdefault("axiom_audit", {})
    report.setdefault("leanchecker", {})
    report.setdefault("leanchecker_paranoid", {})
    report.setdefault("external_kernels", {})
    report.setdefault("negative_tamper", {})
    report["all_pass"] = False

    def save_ckpt():
        json_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
        txt_path.write_text("\n".join(log_lines) + "\n", encoding="utf-8")

    emit("=== 6-KERNEL NUCLEAR AUDIT: 5-LINK ERDOS #142 FRONTIER CHAIN (Lean 4.35.0) ===")

    # 1. Compile / verify fresh .oleans with -DwarningAsError=true
    for mod in HEADLINE_MODULES:
        src = LEAN_DIR / f"{mod}.lean"
        olean = BUILD_LIB / f"{mod}.olean"
        if olean.exists() and olean.stat().st_mtime >= src.stat().st_mtime:
            report["compiled"][mod] = {"status": "cached_fresh", "bytes": olean.stat().st_size}
            emit(f"[1. lean {mod}] cached_fresh ({olean.stat().st_size:,} bytes)")
            continue
        rc, dt, out = run_cmd([LEAN_EXE, "-DwarningAsError=true", f"{mod}.lean", "-o", str(olean)])
        emit(f"[1. lean {mod}] rc={rc} ({dt}s)")
        if rc != 0:
            emit(out[-2500:])
            return rc
        report["compiled"][mod] = {"status": "built", "seconds": dt, "bytes": olean.stat().st_size}

    # 2. Strict axiom audit on VerifyFrontierV21Axioms.lean
    rc, dt, out = run_cmd([LEAN_EXE, "VerifyFrontierV21Axioms.lean"])
    emit(f"[2. VerifyFrontierV21Axioms.lean] rc={rc} ({dt}s)")
    if rc != 0:
        emit(out[-2500:])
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
    forbidden = [e for e in axiom_entries if any(b in e for b in ("sorryAx", "ofReduceBool", "ofTrustCompiler", "trustCompiler"))]
    emit(f"    Audited {len(axiom_entries)} theorem axiom reports; forbidden={len(forbidden)}")
    for e in axiom_entries:
        emit(f"    {e}")
    if forbidden or len(axiom_entries) < 35:
        emit(f"AXIOM AUDIT FAILURE: count={len(axiom_entries)} forbidden={forbidden}")
        return 2
    report["axiom_audit"] = {"rc": rc, "seconds": dt, "audited_theorems": len(axiom_entries), "forbidden": 0, "entries": axiom_entries}
    save_ckpt()

    # 3 & 4. leanchecker & leanchecker-paranoid (--fresh)
    for mod in HEADLINE_MODULES:
        if report["leanchecker"].get(mod, {}).get("rc") == 0:
            emit(f"[3. leanchecker --fresh {mod}] CACHED PASS ({report['leanchecker'][mod].get('seconds')}s)")
        else:
            rc, dt, out = run_cmd([LEANCHECKER, "--fresh", mod])
            emit(f"[3. leanchecker --fresh {mod}] rc={rc} ({dt}s)")
            if rc != 0:
                emit(out[-1500:])
                return rc
            report["leanchecker"][mod] = {"rc": rc, "seconds": dt}
            save_ckpt()

        if report["leanchecker_paranoid"].get(mod, {}).get("rc") == 0:
            emit(f"[4. leanchecker-paranoid --fresh {mod}] CACHED PASS ({report['leanchecker_paranoid'][mod].get('seconds')}s)")
        else:
            rc, dt, out = run_cmd([LEANCHECKER_PARANOID, "--fresh", mod])
            emit(f"[4. leanchecker-paranoid --fresh {mod}] rc={rc} ({dt}s)")
            if rc != 0:
                emit(out[-1500:])
                return rc
            report["leanchecker_paranoid"][mod] = {"rc": rc, "seconds": dt}
            save_ckpt()

    # 5. External kernels: leanexport -> con-leche, con-ron, nanoda_bin
    with tempfile.TemporaryDirectory(prefix="sixk_v21_") as tmp:
        tp = Path(tmp)
        for mod, targets in EXPORT_TARGETS.items():
            prev = report["external_kernels"].get(mod, {})
            if (prev.get("con_leche", {}).get("rc") == 0 and
                prev.get("con_ron", {}).get("rc") == 0 and
                prev.get("nanoda", {}).get("rc") == 0):
                emit(f"[5. external_kernels {mod}] CACHED PASS (con-leche/con-ron/nanoda)")
                continue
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
            emit(f"    [con-ron   {mod}] rc={rc} ({dt}s) {msg}")
            if rc != 0 or "accepted 0 declarations" in msg:
                return rc if rc != 0 else 5
            entry["con_ron"] = {"rc": rc, "seconds": dt, "summary": msg}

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
            emit(f"    [nanoda    {mod}] rc={rc} ({dt}s) {msg}")
            if rc != 0:
                return rc
            entry["nanoda"] = {"rc": rc, "seconds": dt, "summary": msg}
            report["external_kernels"][mod] = entry
            save_ckpt()

    # 6. Negative Tamper Control (lean NegativeTamperV21.lean MUST exit non-zero!)
    rc, dt, out = run_cmd([LEAN_EXE, "NegativeTamperV21.lean"])
    caught = (rc != 0)
    emit(f"[6. NEGATIVE TAMPER TEST NegativeTamperV21.lean] rc={rc} caught={caught} ({dt}s)")
    if not caught:
        emit("NEGATIVE TAMPER TEST FAILED: falsified file unexpectedly passed!")
        return 6
    report["negative_tamper"] = {"rc": rc, "caught": True, "seconds": dt}

    report["all_pass"] = True
    save_ckpt()
    emit(f"=== ALL 6 KERNELS + NEGATIVE TAMPER PASSED 100%! Saved {txt_path} ===")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
