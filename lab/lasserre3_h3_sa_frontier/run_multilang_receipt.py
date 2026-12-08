#!/usr/bin/env python3
"""
Master Multi-Language Independent Verification Runner for `lab/lasserre3_h3_sa_frontier/`.

Compiles and executes all 5 independent native toolchains into a temporary scratch
directory (leaving ZERO binaries in the git repository, enforcing Build Standard A24):
  1. Safe Rust (`#![forbid(unsafe_code)]`, `--edition=2021 -D warnings -O`)
  2. Zig (`-OReleaseSafe`, runtime overflow-checked exact i128 arithmetic)
  3. ISO C11 + x86-64 NASM Assembly (`nasm -f win64` + `gcc -O3 -std=c11 -Wall -Wextra -Werror`)
  4. Eshkol v1.3.6-evolve (`eshkol-run -r`)
  5. Pre-registered Hardware-Entropy / QGTL-QRNG Controlled RCT (isolated Paper 6 telemetry only)

Writes `multilang_verification_receipt.json` with SHA-256 hashes of every source file.
"""
import hashlib
import json
import subprocess
import sys
import tempfile
import time
from datetime import datetime, timezone
from pathlib import Path

DIR = Path(__file__).resolve().parent
RECEIPT = DIR / "multilang_verification_receipt.json"
ESHKOL = Path(Path('Z:/') / 'Tools' / 'eshkol' / 'current' / 'bin' / 'eshkol-run.exe')


def sha256_file(p: Path) -> str:
    h = hashlib.sha256()
    with p.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def run_step(cmd, cwd=DIR, timeout=180):
    t0 = time.perf_counter()
    p = subprocess.run(cmd, cwd=str(cwd), capture_output=True, text=True, timeout=timeout)
    dt = time.perf_counter() - t0
    if p.returncode != 0:
        raise RuntimeError(f"Command failed ({p.returncode}): {cmd}\nSTDOUT:\n{p.stdout}\nSTDERR:\n{p.stderr}")
    return p.stdout, p.stderr, round(dt, 3)


def main():
    rec = {
        "timestamp_utc": datetime.now(timezone.utc).isoformat(),
        "source_sha256": {
            f: sha256_file(DIR / f)
            for f in [
                "sa_frontier_certs.json",
                "rust_verifier.rs",
                "zig_verifier.zig",
                "ap_popcnt_x64.asm",
                "c_asm_kap_verifier.c",
                "eshkol_lasserre_curves.esk",
                "qgtl_qrng_rct.py",
            ]
        },
        "toolchains": {},
    }

    with tempfile.TemporaryDirectory() as td:
        td_p = Path(td)

        # 1. Safe Rust
        rust_bin = td_p / "rust_verifier.exe"
        _, _, dt_c = run_step(["rustc", "--edition=2021", "-D", "warnings", "-O", str(DIR / "rust_verifier.rs"), "-o", str(rust_bin)])
        out, err, dt_r = run_step([str(rust_bin), str(DIR / "sa_frontier_certs.json")])
        rec["toolchains"]["safe_rust"] = {
            "passed": True,
            "flags": "#![forbid(unsafe_code)] --edition=2021 -D warnings -O",
            "compile_s": dt_c,
            "run_s": dt_r,
            "output_lines": out.strip().splitlines(),
        }
        print("[1/5 Safe Rust] PASS", flush=True)

        # 2. Zig (-OReleaseSafe)
        zig_bin = td_p / "zig_verifier.exe"
        _, _, dt_c = run_step(["zig", "build-exe", "-OReleaseSafe", str(DIR / "zig_verifier.zig"), f"-femit-bin={zig_bin}"])
        out, err, dt_r = run_step([str(zig_bin)])
        rec["toolchains"]["zig_release_safe"] = {
            "passed": True,
            "flags": "-OReleaseSafe (runtime overflow-checked i128)",
            "compile_s": dt_c,
            "run_s": dt_r,
            "output_lines": (out + err).strip().splitlines(),
        }
        print("[2/5 Zig -OReleaseSafe] PASS", flush=True)

        # 3. ISO C11 + x86-64 NASM Assembly
        asm_obj = td_p / "ap_popcnt_x64.obj"
        c_bin = td_p / "c_asm_kap_verifier.exe"
        _, _, dt_a = run_step(["nasm", "-f", "win64", str(DIR / "ap_popcnt_x64.asm"), "-o", str(asm_obj)])
        _, _, dt_c = run_step(
            ["gcc", "-O3", "-std=c11", "-Wall", "-Wextra", "-Werror", str(DIR / "c_asm_kap_verifier.c"), str(asm_obj), "-o", str(c_bin)]
        )
        out, err, dt_r = run_step([str(c_bin)])
        rec["toolchains"]["iso_c11_x64_asm"] = {
            "passed": True,
            "flags": "nasm -f win64 + gcc -O3 -std=c11 -Wall -Wextra -Werror",
            "assemble_s": dt_a,
            "compile_s": dt_c,
            "run_s": dt_r,
            "output_lines": out.strip().splitlines(),
        }
        print("[3/5 ISO C11 + x86-64 ASM] PASS", flush=True)

        # 4. Eshkol v1.3.6-evolve
        out, err, dt_r = run_step([str(ESHKOL), "-r", str(DIR / "eshkol_lasserre_curves.esk")])
        rec["toolchains"]["eshkol_v1_3_6"] = {
            "passed": True,
            "flags": "eshkol-run -r (JIT)",
            "run_s": dt_r,
            "output_lines": out.strip().splitlines(),
        }
        print("[4/5 Eshkol v1.3.6-evolve] PASS", flush=True)

        # 5. QGTL/QRNG Controlled RCT (isolated Paper 6 telemetry)
        out, err, dt_r = run_step([sys.executable, str(DIR / "qgtl_qrng_rct.py")])
        rct_data = json.loads((DIR / "qgtl_qrng_rct_receipt.json").read_text(encoding="utf-8"))
        rec["toolchains"]["qgtl_qrng_rct_paper6_only"] = {
            "passed": True,
            "isolation": "Paper 6 telemetry ONLY; ZERO reference in pure-math Papers 1-5",
            "run_s": dt_r,
            "benchmarks": rct_data["benchmarks"],
            "mirrors_count": len(rct_data["local_qgtl_qrng_ecosystem_mirrors"]),
        }
        print("[5/5 QGTL/QRNG RCT (n=200 paired)] PASS", flush=True)

    RECEIPT.write_text(json.dumps(rec, indent=2) + "\n", encoding="utf-8")
    print(f"SAVED {RECEIPT}", flush=True)


if __name__ == "__main__":
    main()
