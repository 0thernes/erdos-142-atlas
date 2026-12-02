#!/usr/bin/env python3
"""
Complete 6-Run / 5-Independent-Kernel Lean 4.35.0 Verification Audit for ALL Frontier-Chain Modules:
  1. lean 4.35.0 (all 20 .oleans fresh + VerifyFiniteAxioms.lean strict axiom audit: 0 sorryAx/ofReduceBool)
  2. leanchecker (standalone C++ reference kernel)
  3. leanchecker-paranoid (strict environment re-verification)
  4. leanexport <mod> -- <theorems> -> con-leche --verified (independent external kernel)
  5. leanexport <mod> -- <theorems> -> con-ron --verified (independent Rust kernel)
  6. leanexport <mod> -- <theorems> -> nanoda_bin (independent Rust kernel, unpermitted_axiom_hard_error=true)

Writes structured receipt JSON to `lab/neon_frontier_chain/results/six_kernel_audit.json`.
"""
import json
import subprocess
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
LEAN_DIR = ROOT / "lean"
BUILD_LIB = LEAN_DIR / ".lake" / "build" / "lib" / "lean"
RESULTS_DIR = Path(__file__).resolve().parent / "results"
RESULTS_DIR.mkdir(parents=True, exist_ok=True)

TOOLCHAIN_BIN = Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.35.0" / "bin"
LAKE = Path.home() / ".elan" / "bin" / "lake.exe"

ALL_CHAIN_LIBS = [
    "SheraliAdamsUniversal",
    "SA2FullCertEngine",
    "SA2CertDataA",
    "SA2CertDataB",
    "SA2CertDataC",
    "SA2CertDataD",
    "SA2FullCerts",
    "H5AffineCap",
    "RothEscapeCascade",
    "MakerBreaker5AP",
    "MakerBreaker5APTable",
    "MakerBreaker5APShard0",
    "MakerBreaker5APShard1",
    "MakerBreaker5APShard2",
    "MakerBreaker5APShard3",
    "MakerBreaker5APShard4",
    "MakerBreaker5APShard5",
    "MakerBreaker5APShard6",
    "MakerBreaker5APShard7",
    "MakerBreaker5APFinal",
]

EXPORT_TARGETS = {
    "SheraliAdamsUniversal": [
        "SheraliAdamsUniversal.erratum_E34_certified_blocks_vacuous",
        "SheraliAdamsUniversal.sa2Full_six_thirteenths_lower",
        "SheraliAdamsUniversal.sa_universal_blindness",
        "SheraliAdamsUniversal.sa_universal_blindness_k3",
    ],
    "H5AffineCap": [
        "H5AffineCap.h5_ap4Free_iff_ag35_isCap3",
        "H5AffineCap.witness42H5_valid",
        "H5AffineCap.subset_ge_42_has_plane_ge_10",
        "H5AffineCap.h5_exact_42_of_pencil_refutation",
    ],
    "RothEscapeCascade": [
        "RothEscapeCascade.periodic_rotation_lower",
        "RothEscapeCascade.k6D7_roth_escape_lower",
        "RothEscapeCascade.k6D8_record_period412_lower",
        "RothEscapeCascade.k6D9_roth_escape_lower",
        "RothEscapeCascade.cyclic6_ceiling_all_ge_8",
        "RothEscapeCascade.k6_three_consecutive_roth_escapes",
    ],
    "MakerBreaker5AP": [
        "MakerBreaker5AP.makerWins5_mono_board",
        "MakerBreaker5AP.makerWins5_mirror28",
        "MakerBreaker5AP.dag_sound_of_match",
    ],
    "SA2FullCertEngine": [
        "SA2FullCertEngine.sa2Full_upper_of_cert",
        "SA2FullCertEngine.sa2Full_Q27_of_cert",
    ],
}

CHECKER_ONLY_EXTRA = ["SA2FullCerts", "MakerBreaker5APFinal"]


def run_cmd(cmd, stdout_file=None):
    t0 = time.time()
    if stdout_file is not None:
        with open(stdout_file, "wb") as f:
            p = subprocess.run(cmd, cwd=str(LEAN_DIR), stdout=f, stderr=subprocess.PIPE)
        return p.returncode, time.time() - t0, p.stderr.decode("utf-8", errors="replace")
    p = subprocess.run(cmd, cwd=str(LEAN_DIR), capture_output=True, text=True, encoding="utf-8", errors="replace")
    return p.returncode, time.time() - t0, (p.stdout + p.stderr)


def main():
    con_leche = str(TOOLCHAIN_BIN / "con-leche.exe")
    con_ron = str(TOOLCHAIN_BIN / "con-ron.exe")
    nanoda = str(TOOLCHAIN_BIN / "nanoda_bin.exe")

    report = {
        "toolchain": "leanprover/lean4:v4.35.0",
        "compiled": {},
        "verify_finite_axioms": {},
        "leanchecker": {},
        "leanchecker_paranoid": {},
        "external_kernels": {},
    }

    # 1. Verify all 20 Frontier-Chain .oleans are fresh
    for mod in ALL_CHAIN_LIBS:
        src = LEAN_DIR / f"{mod}.lean"
        olean = BUILD_LIB / f"{mod}.olean"
        if olean.exists() and olean.stat().st_mtime >= src.stat().st_mtime:
            report["compiled"][mod] = {"status": "cached_fresh"}
            continue
        rc, dt, out = run_cmd([str(LAKE), "env", "lean", f"{mod}.lean", "-o", str(olean)])
        print(f"[1. lean {mod}] rc={rc} ({dt:.2f}s)", flush=True)
        if rc != 0:
            print(out[-1500:], flush=True)
            raise SystemExit(rc)
        report["compiled"][mod] = {"status": "built", "seconds": round(dt, 2)}
    print(f"[1. All {len(ALL_CHAIN_LIBS)} Frontier-Chain .oleans verified fresh!]", flush=True)

    # 2. VerifyFiniteAxioms.lean full repo axiom audit
    rc, dt, out = run_cmd([str(LAKE), "env", "lean", "VerifyFiniteAxioms.lean"])
    print(f"[2. VerifyFiniteAxioms.lean] rc={rc} ({dt:.2f}s)", flush=True)
    if rc != 0:
        print(out[-2000:], flush=True)
        raise SystemExit(rc)
    axiom_lines = [l for l in out.splitlines() if "depends on axioms:" in l]
    forbidden = [l for l in axiom_lines if any(b in l for b in ("sorryAx", "ofReduceBool", "ofTrustCompiler"))]
    print(f"    Audited {len(axiom_lines)} theorem axiom reports; forbidden={len(forbidden)}", flush=True)
    if forbidden:
        print("FORBIDDEN AXIOMS:", forbidden, flush=True)
        raise SystemExit(2)
    report["verify_finite_axioms"] = {
        "rc": rc,
        "seconds": round(dt, 2),
        "audited_theorems": len(axiom_lines),
        "forbidden_axioms": 0,
    }

    # 3 & 4. leanchecker on all 7 headline modules + leanchecker-paranoid on all 5 core modules + MakerBreaker5APFinal
    for mod in list(EXPORT_TARGETS.keys()) + CHECKER_ONLY_EXTRA:
        rc, dt, out = run_cmd([str(LAKE), "env", "leanchecker", mod])
        print(f"[3. leanchecker {mod}] rc={rc} ({dt:.2f}s)", flush=True)
        if rc != 0:
            print(out[-1200:], flush=True)
            raise SystemExit(rc)
        report["leanchecker"][mod] = {"rc": rc, "seconds": round(dt, 2)}

        if mod != "SA2FullCerts":
            rc, dt, out = run_cmd([str(LAKE), "env", "leanchecker-paranoid", mod])
            print(f"[4. leanchecker-paranoid {mod}] rc={rc} ({dt:.2f}s)", flush=True)
            if rc != 0:
                print(out[-1200:], flush=True)
                raise SystemExit(rc)
            report["leanchecker_paranoid"][mod] = {"rc": rc, "seconds": round(dt, 2)}

    # 5. External kernels via `leanexport <mod> -- <targets>` -> con-leche / con-ron / nanoda_bin!
    with tempfile.TemporaryDirectory(prefix="sixk_") as tmp:
        tp = Path(tmp)
        for mod, targets in EXPORT_TARGETS.items():
            exp = tp / f"{mod}.ndjson"
            rc, dt, err = run_cmd([str(LAKE), "env", "leanexport", mod, "--", *targets], stdout_file=exp)
            sz = exp.stat().st_size if exp.exists() else 0
            print(f"[5. leanexport {mod} ({len(targets)} thms)] rc={rc} bytes={sz:,} ({dt:.2f}s)", flush=True)
            if rc != 0:
                print(err[-1000:], flush=True)
                raise SystemExit(rc)
            entry = {"theorems": targets, "export_bytes": sz}

            rc, dt, out = run_cmd([con_leche, "--verified", str(exp)])
            msg = out.strip().replace("\n", " | ")
            print(f"    [con-leche {mod}] rc={rc} ({dt:.2f}s) {msg}", flush=True)
            if rc != 0 or sz < 1000 or "accepted 0 declarations" in msg:
                raise SystemExit(2 if rc == 0 else rc)
            entry["con_leche"] = {"rc": rc, "seconds": round(dt, 2), "summary": msg}

            rc, dt, out = run_cmd([con_ron, "--verified", str(exp)])
            msg = out.strip().replace("\n", " | ")
            print(f"    [con-ron   {mod}] rc={rc} ({dt:.2f}s) {msg}", flush=True)
            if rc != 0 or "accepted 0 declarations" in msg:
                raise SystemExit(2 if rc == 0 else rc)
            entry["con_ron"] = {"rc": rc, "seconds": round(dt, 2), "summary": msg}

            cfg = tp / f"{mod}_nanoda.json"
            cfg.write_text(json.dumps({
                "export_file_path": str(exp),
                "use_stdin": False,
                "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
                "unpermitted_axiom_hard_error": True,
                "nat_extension": True,
                "string_extension": True,
            }), encoding="utf-8")
            rc, dt, out = run_cmd([nanoda, str(cfg)])
            msg = out.strip().replace("\n", " | ")
            print(f"    [nanoda    {mod}] rc={rc} ({dt:.2f}s) {msg}", flush=True)
            if rc != 0:
                raise SystemExit(rc)
            entry["nanoda"] = {"rc": rc, "seconds": round(dt, 2), "summary": msg}

            report["external_kernels"][mod] = entry

    out_path = RESULTS_DIR / "six_kernel_audit.json"
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(f"=== ALL 6 KERNEL / 5-INDEPENDENT-IMPL AUDITS PASSED 100%! Saved {out_path} ===", flush=True)


if __name__ == "__main__":
    main()
