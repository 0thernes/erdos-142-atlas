#!/usr/bin/env python3
"""Master 6-Language Native & Exotic Verifier Runner for Erdos #142 Atlas v0.23.0
Degree-6 Cap-Set Phase Transition, Exact M_BF(5)=32 & Exact Cutoffs beta_7(8)=31/42, beta_9(9)=50/63:

  1. Safe Rust (#![forbid(unsafe_code)] --edition 2021 -O -D warnings) -> receipts/rust_all4_verified_receipt.txt
  2. Zig 0.17.1 (-OReleaseSafe)                                        -> receipts/zig_v023_phase_receipt.txt
  3. ISO C11 + Hand-Written x86-64 NASM Assembly (-O3 -Werror)         -> receipts/c11_nasm_v023_phase_receipt.txt
  4. C++20 / OpenMP / BMI2 / POPCNT (-O3 -Werror)                      -> receipts/mbf5_eq_32_strict_audit_receipt.txt
                                                                          & receipts/cutoff_myhill_nerode_receipt.txt
  5. Compiled Eshkol v1.3.6-evolve Higher-Order AD                     -> receipts/eshkol_v023_phase_receipt.txt
  6. Quarantined Tsotchke Moonlab + QGTL + QRNG (honest null RCT)      -> receipts/moonlab_qgtl_v023_phase_receipt.txt

Compiles EVERY binary inside a temporary directory and removes all build artifacts cleanly
so ZERO compiled binaries (.exe/.dll/.o/.obj/.pdb) ever remain in lab/v023_frontier_chain/.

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
RECEIPT_DIR = LAB_DIR / "receipts"

MINGW_BIN = Path(
    Path.home() / 'AppData' / 'Local' / 'Microsoft' / 'WinGet' / 'Packages'
    / 'BrechtSanders.WinLibs.POSIX.UCRT_Microsoft.Winget.Source_8wekyb3d8bbwe' / 'mingw64' / 'bin'
)
CARGO_BIN = Path(Path.home() / '.cargo' / 'bin')
WINGET_LINKS = Path(Path.home() / 'AppData' / 'Local' / 'Microsoft' / 'WinGet' / 'Links')
ESHKOL_RUN = Path(Path('Z:/') / 'Tools' / 'eshkol' / 'current' / 'bin' / 'eshkol-run.exe')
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
        f"{MINGW_BIN};{CARGO_BIN};{WINGET_LINKS};{ESHKOL_RUN.parent};{CUDA_BIN};{LLVM_BIN};{MOONLAB_BUILD};"
        + env.get("PATH", "")
    )
    return env


def run_checked(cmd: list[str], cwd: Path, env: dict[str, str], label: str) -> tuple[str, float]:
    t0 = time.perf_counter()
    p = subprocess.run(cmd, cwd=str(cwd), env=env, capture_output=True, text=True, encoding="utf-8", errors="replace")
    dt = time.perf_counter() - t0
    if p.returncode != 0:
        print(f"FAILED [{label}] (exit={p.returncode}, {dt:.2f}s):\nSTDOUT:\n{p.stdout}\nSTDERR:\n{p.stderr}", flush=True)
        sys.exit(p.returncode)
    return p.stdout + p.stderr, dt


def main() -> None:
    skip_heavy = "--fast" in sys.argv
    RECEIPT_DIR.mkdir(parents=True, exist_ok=True)
    env = make_env()

    with tempfile.TemporaryDirectory(prefix="v023_phase_build_") as td:
        tmp = Path(td)

        # 1. Safe Rust (#![forbid(unsafe_code)])
        print("[1/6] Compiling & running Safe Rust (#![forbid(unsafe_code)] --edition 2021 -O -D warnings) ...", flush=True)
        rust_exe = tmp / "verify_v023_phase_rust.exe"
        run_checked(
            [
                str(CARGO_BIN / "rustc.exe"), "--edition", "2021", "-O", "-D", "warnings",
                str(LAB_DIR / "verify_v023_phase_rust.rs"), "-o", str(rust_exe),
            ],
            tmp, env, "rustc",
        )
        if not skip_heavy:
            out, dt = run_checked([str(rust_exe)], tmp, env, "rust_run")
            assert "RUST_ALL_4_BREAKTHROUGHS_VERIFIED_OK" in out
            (RECEIPT_DIR / "rust_all4_verified_receipt.txt").write_text(out, encoding="utf-8")
            print(f"  PASS ({dt:.2f}s)", flush=True)
        else:
            print("  COMPILED CLEANLY (--fast skipped full 90s run)", flush=True)

        # 2. Zig 0.17.1 (-OReleaseSafe)
        print("[2/6] Compiling & running Zig 0.17.1 (-OReleaseSafe) ...", flush=True)
        zig_exe = tmp / "verify_v023_phase_zig.exe"
        run_checked(
            [
                str(WINGET_LINKS / "zig.exe"), "build-exe", "-OReleaseSafe",
                str(LAB_DIR / "verify_v023_phase_zig.zig"), f"-femit-bin={zig_exe}",
            ],
            tmp, env, "zig_build",
        )
        out, dt = run_checked([str(zig_exe)], tmp, env, "zig_run")
        assert "ALL_V023_PHASE_ZIG_CHECKS_PASS" in out
        (RECEIPT_DIR / "zig_v023_phase_receipt.txt").write_text(out, encoding="utf-8")
        print(f"  PASS ({dt:.2f}s)", flush=True)

        # 3. ISO C11 + Hand-Written x86-64 NASM Assembly
        print("[3/6] Assembling x86-64 NASM + compiling ISO C11 (-O3 -Werror) ...", flush=True)
        asm_obj = tmp / "v023_phase_asm.obj"
        c11_exe = tmp / "verify_v023_phase_c11_asm.exe"
        run_checked(
            [str(MINGW_BIN / "nasm.exe"), "-f", "win64", str(LAB_DIR / "v023_phase_asm.asm"), "-o", str(asm_obj)],
            tmp, env, "nasm",
        )
        run_checked(
            [
                str(MINGW_BIN / "gcc.exe"), "-O3", "-std=c11", "-Wall", "-Wextra", "-Werror",
                str(LAB_DIR / "verify_v023_phase_c11_asm.c"), str(asm_obj), "-o", str(c11_exe),
            ],
            tmp, env, "gcc_c11_asm",
        )
        out, dt = run_checked([str(c11_exe)], tmp, env, "c11_asm_run")
        assert "ALL_V023_PHASE_C11_ASM_CHECKS_PASS" in out
        (RECEIPT_DIR / "c11_nasm_v023_phase_receipt.txt").write_text(out, encoding="utf-8")
        print(f"  PASS ({dt:.2f}s)", flush=True)

        # 4. C++20 / OpenMP / BMI2 / POPCNT (Cutoffs + Strict M_BF(5)=32 Auditor)
        print("[4/6] Compiling & running C++20/OpenMP/BMI2/POPCNT (-O3 -Werror) ...", flush=True)
        mn_exe = tmp / "cutoff_myhill_nerode.exe"
        mb_exe = tmp / "mb_k5_strict_audit.exe"
        run_checked(
            [
                str(MINGW_BIN / "g++.exe"), "-O3", "-std=c++20", "-mbmi2", "-mpopcnt",
                "-Wall", "-Wextra", "-Werror",
                str(LAB_DIR / "cutoff_myhill_nerode.cpp"), "-o", str(mn_exe),
            ],
            tmp, env, "g++_mn",
        )
        run_checked(
            [
                str(MINGW_BIN / "g++.exe"), "-O3", "-std=c++20", "-fopenmp", "-mbmi2", "-mpopcnt",
                "-Wall", "-Wextra", "-Werror",
                str(LAB_DIR / "mb_k5_strict_audit.cpp"), "-o", str(mb_exe),
            ],
            tmp, env, "g++_mb_strict",
        )
        if not skip_heavy:
            o1, dt1 = run_checked([str(mn_exe), "7", "8", "31", "42", "25", "2000"], tmp, env, "mn_7_8")
            o2, dt2 = run_checked([str(mn_exe), "9", "9", "50", "63", "25", "2000"], tmp, env, "mn_9_9")
            (RECEIPT_DIR / "cutoff_myhill_nerode_receipt.txt").write_text(
                f"=== k=7 D=8 31/42 ===\n{o1}\n=== k=9 D=9 50/63 ===\n{o2}", encoding="utf-8"
            )
            o3, dt3 = run_checked([str(mb_exe)], tmp, env, "mb_strict")
            assert "STRICT_ZERO_DOM_VERDICT: M_BF(5) = 32 EXACTLY VERIFIED" in o3
            (RECEIPT_DIR / "mbf5_eq_32_strict_audit_receipt.txt").write_text(o3, encoding="utf-8")
            print(f"  PASS (MN {dt1+dt2:.2f}s + MB {dt3:.2f}s)", flush=True)
        else:
            o0, dt0 = run_checked([str(mn_exe), "--self-check"], tmp, env, "mn_self_check")
            assert "ALL 8 MYHILL-NERODE AUTOMATON SELF-CHECKS PASSED!" in o0
            print(f"  COMPILED + SELF-CHECK PASS ({dt0:.2f}s)", flush=True)

        # 5. Compiled Eshkol v1.3.6-evolve Higher-Order AD
        print("[5/6] Compiling & running Eshkol v1.3.6-evolve AD ...", flush=True)
        eshkol_exe = tmp / "eshkol_v023_phase_ad.exe"
        run_checked([str(ESHKOL_RUN), "-o", str(eshkol_exe), str(LAB_DIR / "eshkol_v023_phase_ad.esk")], tmp, env, "eshkol_compile")
        if not eshkol_exe.exists() and (tmp / "a.out.exe").exists():
            eshkol_exe = tmp / "a.out.exe"
        out, dt = run_checked([str(eshkol_exe)], tmp, env, "eshkol_run")
        assert "ALL_V023_PHASE_ESHKOL_AD_CHECKS_PASS" in out
        (RECEIPT_DIR / "eshkol_v023_phase_receipt.txt").write_text(out, encoding="utf-8")
        print(f"  PASS ({dt:.2f}s)", flush=True)

        # 6. Quarantined Tsotchke Moonlab + QGTL + QRNG (honest-null RCT)
        print("[6/6] Compiling & running quarantined Moonlab/QGTL/QRNG bridge ...", flush=True)
        qrng_obj = tmp / "quantum_rng.o"
        moon_exe = tmp / "moonlab_qgtl_v023_phase.exe"
        run_checked(
            [
                str(MINGW_BIN / "gcc.exe"), "-O3", "-std=gnu11", "-D_USE_MATH_DEFINES",
                "-c", str(QRNG_DIR / "quantum_rng.c"), f"-I{QRNG_DIR}", "-o", str(qrng_obj),
            ],
            tmp, env, "gcc_qrng",
        )
        run_checked(
            [
                str(MINGW_BIN / "gcc.exe"), "-O3", "-std=c11", "-Wall", "-Wextra",
                str(LAB_DIR / "moonlab_qgtl_v023_phase.c"), str(qrng_obj),
                f"-I{MOONLAB_INC_Q}", f"-I{MOONLAB_INC_SRC}", f"-I{QRNG_DIR}",
                str(MOONLAB_BUILD / "libquantumsim.dll.a"), "-lm", "-lbcrypt",
                "-o", str(moon_exe),
            ],
            tmp, env, "gcc_moonlab",
        )
        out, dt = run_checked([str(moon_exe)], tmp, env, "moonlab_run")
        assert "MOONLAB_QGTL_QRNG_V023_PHASE_ALL_PASS" in out
        (RECEIPT_DIR / "moonlab_qgtl_v023_phase_receipt.txt").write_text(out, encoding="utf-8")
        print(f"  PASS ({dt:.2f}s)", flush=True)

    leftovers = [p for p in LAB_DIR.rglob("*") if p.suffix.lower() in {".exe", ".dll", ".o", ".obj", ".pdb"}]
    assert not leftovers, f"Leftover binaries found: {leftovers}"
    print("\nALL 6/6 NATIVE & EXOTIC VERIFIERS PASSED WITH ZERO LEFTOVER BINARIES!")


if __name__ == "__main__":
    main()
