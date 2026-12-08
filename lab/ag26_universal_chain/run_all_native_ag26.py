#!/usr/bin/env python3
"""Compile & run ALL 6 native/exotic independent cross-verifiers for the AG26 Four-Link
Universal Frontier Chain inside a clean temporary directory (ZERO binaries left in repo!)
and save verbatim execution receipts under lab/ag26_universal_chain/receipts/.

SPDX-License-Identifier: Apache-2.0
"""
from __future__ import annotations

import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

LAB = Path(__file__).resolve().parent
ROOT = LAB.parent.parent
RECEIPTS = LAB / "receipts"
RECEIPTS.mkdir(parents=True, exist_ok=True)

ESHKOL_RUN = str(Path('Z:/') / 'Tools' / 'eshkol' / 'current' / 'bin' / 'eshkol-run.exe')
MOONLAB_INC = str(Path('Z:/') / '[Vibe Coded (AI)]' / '(Tsotchke)' / 'mirrors' / 'moonlab' / 'src' / 'quantum')
MOONLAB_DLL = str(Path('Z:/') / '[Vibe Coded (AI)]' / '(Tsotchke)' / 'mirrors' / 'moonlab' / 'build_mingw' / 'libquantumsim.dll')
QRNG_INC = str(Path('Z:/') / '[Vibe Coded (AI)]' / '(Tsotchke)' / 'mirrors' / 'quantum_rng' / 'src' / 'quantum_rng')
QRNG_OBJ = str(Path('Z:/') / '[Vibe Coded (AI)]' / '(Tsotchke)' / 'mirrors' / 'quantum_rng' / 'build' / 'quantum_rng.o')


def run_step(label: str, cmd: list[str], cwd: Path, env: dict | None = None) -> str:
    print(f"[RUN] {label} ...", flush=True)
    p = subprocess.run(cmd, cwd=str(cwd), env=env, capture_output=True, text=True, encoding="utf-8", errors="replace")
    out = (p.stdout or "") + (p.stderr or "")
    if p.returncode != 0:
        print(f"[FAIL] {label} (exit={p.returncode}):\n{out}", flush=True)
        sys.exit(p.returncode)
    return out


def main() -> None:
    with tempfile.TemporaryDirectory() as td:
        tmp = Path(td)

        # 1. Safe Rust (#![forbid(unsafe_code)])
        rust_bin = tmp / "verify_ag26_rust.exe"
        run_step("Compile Safe Rust", ["rustc", "-O", "-D", "warnings", str(LAB / "verify_ag26_rust.rs"), "-o", str(rust_bin)], tmp)
        out = run_step("Run Safe Rust", [str(rust_bin), str(ROOT)], tmp)
        assert "RUST_AG26_UNIVERSAL_ALL_PASS" in out
        (RECEIPTS / "rust_ag26_receipt.txt").write_text(out, encoding="utf-8")
        print(out.strip(), flush=True)

        # 2. Zig (-OReleaseSafe)
        zig_bin = tmp / "verify_ag26_zig.exe"
        run_step("Compile Zig", ["zig", "build-exe", "-OReleaseSafe", str(LAB / "verify_ag26_zig.zig"), f"-femit-bin={zig_bin}"], tmp)
        out = run_step("Run Zig", [str(zig_bin)], tmp)
        assert "ZIG_AG26_UNIVERSAL_ALL_PASS" in out
        (RECEIPTS / "zig_ag26_receipt.txt").write_text(out, encoding="utf-8")
        print(out.strip(), flush=True)

        # 3. ISO C11 (-Werror) + x86-64 Win64 NASM Assembly
        asm_obj = tmp / "ag26_asm_kernel.obj"
        c_bin = tmp / "verify_ag26_c11_asm.exe"
        run_step("Assemble NASM x86-64", ["nasm", "-f", "win64", str(LAB / "ag26_asm_kernel.asm"), "-o", str(asm_obj)], tmp)
        run_step("Compile ISO C11 + NASM", ["gcc", "-O3", "-std=c11", "-Wall", "-Wextra", "-Werror",
                                            str(LAB / "verify_ag26_c11_asm.c"), str(asm_obj), "-o", str(c_bin)], tmp)
        out = run_step("Run ISO C11 + NASM", [str(c_bin)], tmp)
        assert "C11_NASM_AG26_ALL_PASS" in out
        (RECEIPTS / "c11_nasm_ag26_receipt.txt").write_text(out, encoding="utf-8")
        print(out.strip(), flush=True)

        # 4. C++20 / OpenMP / BMI2
        cpp_bin = tmp / "k10_frontier_cpp20.exe"
        run_step("Compile C++20/OpenMP/BMI2", ["g++", "-O3", "-std=c++20", "-fopenmp", "-mbmi2", "-Wall", "-Wextra", "-Werror",
                                               str(LAB / "k10_frontier_cpp20.cpp"), "-o", str(cpp_bin)], tmp)
        out = run_step("Run C++20/OpenMP/BMI2", [str(cpp_bin)], tmp)
        assert "CPP20_OPENMP_AG26_ALL_PASS" in out
        (RECEIPTS / "cpp20_openmp_ag26_receipt.txt").write_text(out, encoding="utf-8")
        print(out.strip(), flush=True)

        # 5. Compiled Eshkol v1.3.6-evolve (LLVM AOT AD)
        esk_copy = tmp / "eshkol_ag26_universal_ad.esk"
        shutil.copy2(LAB / "eshkol_ag26_universal_ad.esk", esk_copy)
        out = run_step("Compile & Run Eshkol AD", [ESHKOL_RUN, "-r", str(esk_copy)], tmp)
        assert "ESHKOL_AG26_UNIVERSAL_AD_ALL_PASS" in out
        (RECEIPTS / "eshkol_ag26_ad_receipt.txt").write_text(out, encoding="utf-8")
        print(out.strip(), flush=True)

        # 6. Quarantined Native Moonlab (libquantumsim.dll) + QGTL + quantum_rng.o
        shutil.copy2(MOONLAB_DLL, tmp / "libquantumsim.dll")
        ml_bin = tmp / "moonlab_qgtl_qrng_ag26_rct.exe"
        run_step("Compile Moonlab + QGTL + QRNG", [
            "gcc", "-O3", "-std=c11", "-Wall", "-Wextra", "-Werror",
            f"-I{MOONLAB_INC}", f"-I{QRNG_INC}",
            str(LAB / "moonlab_qgtl_qrng_ag26_rct.c"),
            QRNG_OBJ,
            str(tmp / "libquantumsim.dll"),
            "-lm", "-o", str(ml_bin),
        ], tmp)
        ml_env = os.environ.copy()
        ml_env["PATH"] = str(tmp) + ";" + ml_env.get("PATH", "")
        out = run_step("Run Moonlab + QGTL + QRNG", [str(ml_bin)], tmp, env=ml_env)
        assert "MOONLAB_QGTL_QRNG_AG26_ALL_PASS" in out
        (RECEIPTS / "moonlab_qgtl_qrng_ag26_receipt.txt").write_text(out, encoding="utf-8")
        print(out.strip(), flush=True)

    # Confirm ZERO leftover binaries in lab/ag26_universal_chain/
    leftovers = [p for p in LAB.rglob("*") if p.suffix.lower() in {".exe", ".dll", ".o", ".obj", ".pdb"}]
    assert not leftovers, f"Leftover binaries: {leftovers}"
    print("\nALL 6 NATIVE/EXOTIC AG26 VERIFIERS PASSED WITH ZERO LEFTOVER BINARIES!", flush=True)


if __name__ == "__main__":
    main()
