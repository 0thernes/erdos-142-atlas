#!/usr/bin/env python3
"""Master 6-Language Native & Exotic Verifier Runner for the Degree-6 Cap-Set Sandwich
& Universal Prime-Resonance 4-Link Frontier Chain:
  1. Safe Rust (#![forbid(unsafe_code)] -O -D warnings)      -> receipts/rust_chain_receipt.txt
  2. Zig 0.17.1 (-OReleaseSafe)                               -> receipts/zig_chain_receipt.txt
  3. ISO C11 + Hand-Written x86-64 NASM Assembly (-O3 -Werror)-> receipts/c11_nasm_chain_receipt.txt
  4. C++20 / OpenMP / BMI2 / POPCNT (-O3 -Werror)             -> receipts/cpp20_chain_receipt.txt
  5. Compiled Eshkol v1.3.6-evolve Higher-Order AD            -> receipts/eshkol_chain_receipt.txt
  6. Quarantined Tsotchke Moonlab + QGTL + QRNG (honest null) -> quantum_quarantine/moonlab_qgtl_receipt.txt

Compiles EVERY binary inside a temporary directory and asserts ZERO leftover binaries remain.
SPDX-License-Identifier: Apache-2.0
"""
from __future__ import annotations

import os
import subprocess
import sys
import tempfile
import time
from pathlib import Path

LAB_DIR = Path(__file__).resolve().parent
CERTS_TXT = LAB_DIR / "certs" / "chain_certs.txt"
RECEIPT_DIR = LAB_DIR / "receipts"
QUARANTINE_DIR = LAB_DIR / "quantum_quarantine"

MINGW_BIN = Path(
    Path.home() / 'AppData' / 'Local' / 'Microsoft' / 'WinGet' / 'Packages'
    / 'BrechtSanders.WinLibs.POSIX.UCRT_Microsoft.Winget.Source_8wekyb3d8bbwe' / 'mingw64' / 'bin'
)
CARGO_BIN = Path(Path.home() / '.cargo' / 'bin')
ZIG_EXE = Path(Path('C:/') / 'tools' / 'zig' / 'zig.exe')
if not ZIG_EXE.exists():
    ZIG_EXE = Path(Path.home() / 'AppData' / 'Local' / 'Microsoft' / 'WinGet' / 'Links' / 'zig.exe')
ESHKOL_RUN = Path(Path('Z:/') / 'Tools' / 'eshkol' / 'current' / 'bin' / 'eshkol-run.exe')
DOCKER_INF = Path(Path.home() / '.docker' / 'bin' / 'inference')
CUDA_BIN = Path(Path('Z:/') / 'Tools' / 'cuda-12.9-redist' / 'bin')
LLVM_BIN = Path(Path('Z:/') / 'Tools' / 'LLVM-21' / 'bin')
MOONLAB_ROOT = Path(Path('Z:/') / '[Vibe Coded (AI)]' / '(Tsotchke)' / 'mirrors' / 'moonlab')
MOONLAB_INC_Q = MOONLAB_ROOT / "src" / "quantum"
MOONLAB_INC_SRC = MOONLAB_ROOT / "src"
MOONLAB_BUILD = MOONLAB_ROOT / "build_mingw"
QRNG_DIR = Path(Path.home() / 'black-hole-simulation-lab' / 'external' / 'quantum_rng')


def make_env() -> dict[str, str]:
    env = os.environ.copy()
    env["PATH"] = (
        f"{MINGW_BIN};{CARGO_BIN};{ZIG_EXE.parent};{ESHKOL_RUN.parent};"
        f"{DOCKER_INF};{CUDA_BIN};{LLVM_BIN};{MOONLAB_BUILD};" + env.get("PATH", "")
    )
    return env


def run_checked(cmd: list[str], cwd: Path, env: dict[str, str], label: str) -> tuple[str, float]:
    t0 = time.perf_counter()
    p = subprocess.run(cmd, cwd=str(cwd), env=env, capture_output=True, text=True, encoding="utf-8", errors="replace")
    dt = time.perf_counter() - t0
    if p.returncode != 0:
        print(f"FAILED [{label}] (exit={p.returncode}, {dt:.2f}s):\nSTDOUT:\n{p.stdout}\nSTDERR:\n{p.stderr}", flush=True)
        sys.exit(p.returncode)
    return p.stdout, dt


def main() -> None:
    RECEIPT_DIR.mkdir(parents=True, exist_ok=True)
    env = make_env()

    with tempfile.TemporaryDirectory(prefix="capset_deg6_build_") as td:
        tmp = Path(td)

        # 1. Safe Rust (#![forbid(unsafe_code)])
        print("[1/6] Compiling & running Safe Rust (#![forbid(unsafe_code)] -O -D warnings) ...", flush=True)
        rust_exe = tmp / "verify_chain_rust.exe"
        run_checked(
            [str(CARGO_BIN / "rustc.exe"), "-O", "-D", "warnings", str(LAB_DIR / "verify_chain_rust.rs"), "-o", str(rust_exe)],
            tmp, env, "rustc",
        )
        out, dt = run_checked([str(rust_exe), str(CERTS_TXT)], tmp, env, "rust_run")
        assert "ALL_CAPSET_DEG6_RUST_CHECKS_PASS" in out
        (RECEIPT_DIR / "rust_chain_receipt.txt").write_text(out, encoding="utf-8", newline="\n")
        print(f"  PASS ({dt:.2f}s)", flush=True)

        # 2. Zig 0.17.1 (-OReleaseSafe)
        print("[2/6] Compiling & running Zig 0.17.1 (-OReleaseSafe) ...", flush=True)
        zig_exe = tmp / "verify_chain_zig.exe"
        run_checked(
            [str(ZIG_EXE), "build-exe", "-OReleaseSafe", str(LAB_DIR / "verify_chain_zig.zig"), f"-femit-bin={zig_exe}"],
            tmp, env, "zig_build",
        )
        out, dt = run_checked([str(zig_exe)], tmp, env, "zig_run")
        assert "ALL_CAPSET_DEG6_ZIG_CHECKS_PASS" in out
        (RECEIPT_DIR / "zig_chain_receipt.txt").write_text(out, encoding="utf-8", newline="\n")
        print(f"  PASS ({dt:.2f}s)", flush=True)

        # 3. ISO C11 + Hand-Written x86-64 NASM Assembly
        print("[3/6] Assembling x86-64 NASM + compiling ISO C11 (-O3 -Werror) ...", flush=True)
        asm_obj = tmp / "capset_asm_kernel.obj"
        c11_exe = tmp / "verify_chain_c11_asm.exe"
        run_checked(
            [str(MINGW_BIN / "nasm.exe"), "-f", "win64", str(LAB_DIR / "capset_asm_kernel.asm"), "-o", str(asm_obj)],
            tmp, env, "nasm",
        )
        run_checked(
            [
                str(MINGW_BIN / "gcc.exe"), "-O3", "-std=c11", "-Wall", "-Wextra", "-Werror",
                str(LAB_DIR / "verify_chain_c11_asm.c"), str(asm_obj), "-o", str(c11_exe),
            ],
            tmp, env, "gcc_c11_asm",
        )
        out, dt = run_checked([str(c11_exe), str(CERTS_TXT)], tmp, env, "c11_asm_run")
        assert "ALL_CAPSET_DEG6_C11_ASM_CHECKS_PASS" in out
        (RECEIPT_DIR / "c11_nasm_chain_receipt.txt").write_text(out, encoding="utf-8", newline="\n")
        print(f"  PASS ({dt:.2f}s)", flush=True)

        # 4. C++20 / OpenMP / BMI2 / POPCNT
        print("[4/6] Compiling & running C++20/OpenMP concrete spectral verifier (-O3 -Werror) ...", flush=True)
        cpp_exe = tmp / "verify_chain_cpp20.exe"
        run_checked(
            [
                str(MINGW_BIN / "g++.exe"), "-O3", "-std=c++20", "-fopenmp", "-mbmi2", "-mpopcnt",
                "-Wall", "-Wextra", "-Werror",
                str(LAB_DIR / "verify_chain_cpp20.cpp"), "-o", str(cpp_exe),
            ],
            tmp, env, "g++_cpp20",
        )
        out, dt = run_checked([str(cpp_exe), str(CERTS_TXT)], tmp, env, "cpp20_run")
        assert "ALL_CAPSET_DEG6_CPP20_CHECKS_PASS" in out
        (RECEIPT_DIR / "cpp20_chain_receipt.txt").write_text(out, encoding="utf-8", newline="\n")
        print(f"  PASS ({dt:.2f}s)", flush=True)

        # 5. Compiled Eshkol v1.3.6-evolve Higher-Order AD
        print("[5/6] Compiling & running Eshkol v1.3.6-evolve AD ...", flush=True)
        eshkol_exe = tmp / "eshkol_chain_ad.exe"
        run_checked([str(ESHKOL_RUN), "-o", str(eshkol_exe), str(LAB_DIR / "eshkol_chain_ad.esk")], tmp, env, "eshkol_compile")
        if not eshkol_exe.exists() and (tmp / "a.out.exe").exists():
            eshkol_exe = tmp / "a.out.exe"
        out, dt = run_checked([str(eshkol_exe)], tmp, env, "eshkol_run")
        assert "ESHKOL_CAPSET_DEG6_AD_ALL_PASS" in out
        (RECEIPT_DIR / "eshkol_chain_receipt.txt").write_text(out, encoding="utf-8", newline="\n")
        print(f"  PASS ({dt:.2f}s)", flush=True)

        # 6. Strictly Quarantined Tsotchke Moonlab + QGTL + QRNG (honest-null RCT)
        print("[6/6] Compiling & running quarantined Moonlab/QGTL/QRNG bridge ...", flush=True)
        qrng_obj = tmp / "quantum_rng.o"
        moon_exe = tmp / "moonlab_qgtl_capset_bridge.exe"
        run_checked(
            [str(MINGW_BIN / "gcc.exe"), "-O3", "-std=gnu11", "-D_USE_MATH_DEFINES", "-c", str(QRNG_DIR / "quantum_rng.c"), f"-I{QRNG_DIR}", "-o", str(qrng_obj)],
            tmp, env, "gcc_qrng",
        )
        run_checked(
            [
                str(MINGW_BIN / "gcc.exe"), "-O3", "-std=c11", "-Wall", "-Wextra",
                str(QUARANTINE_DIR / "moonlab_qgtl_capset_bridge.c"), str(qrng_obj),
                f"-I{MOONLAB_INC_Q}", f"-I{MOONLAB_INC_SRC}", f"-I{QRNG_DIR}",
                str(MOONLAB_BUILD / "libquantumsim.dll.a"), "-lm", "-lbcrypt",
                "-o", str(moon_exe),
            ],
            tmp, env, "gcc_moonlab",
        )
        out, dt = run_checked([str(moon_exe)], tmp, env, "moonlab_run")
        assert "MOONLAB_QGTL_QRNG_CAPSET_DEG6_ALL_PASS" in out
        (QUARANTINE_DIR / "moonlab_qgtl_receipt.txt").write_text(out, encoding="utf-8", newline="\n")
        print(f"  PASS ({dt:.2f}s)", flush=True)

    leftovers = [p for p in LAB_DIR.rglob("*") if p.suffix.lower() in {".exe", ".dll", ".o", ".obj", ".pdb"}]
    assert not leftovers, f"Leftover binaries found: {leftovers}"
    print("\nALL 6/6 NATIVE & EXOTIC VERIFIERS PASSED WITH ZERO LEFTOVER BINARIES!")


if __name__ == "__main__":
    main()
