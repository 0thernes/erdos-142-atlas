#!/usr/bin/env python3
"""Build, run, and verify all 5 multi-language native engines for the 6-Link Obstruction Chain.

Engines (all compiled cleanly into a temporary build dir so zero binaries pollute git):
  1. Zig 0.17.0 (-OReleaseSafe): verify_obstruction_chain.zig
  2. Safe Rust (#![forbid(unsafe_code)], -O -D warnings): verify_obstruction_chain.rs
  3. C++20 / OpenMP + x86-64 inline ASM (popcntq/tzcntq, -static -fopenmp): search_z4_4_asm.cpp
  4. C11 + Moonlab (libquantumsim.dll) + QGTL + tsotchke/quantum_rng (-Wall -Wextra -Werror): moonlab_sabatini_qgtl.c
  5. Compiled Eshkol v1.3.6-evolve AD (eshkol-run.exe): eshkol_obstruction_ad.esk
"""
from __future__ import annotations

import json
import os
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
RECEIPTS = HERE / "receipts"
RECEIPTS.mkdir(parents=True, exist_ok=True)

MOONLAB_ROOT = Path(Path('Z:/') / '[Vibe Coded (AI)]' / '(Tsotchke)' / 'mirrors' / 'moonlab')
MOONLAB_DLL = MOONLAB_ROOT / "build_mingw" / "libquantumsim.dll"
MOONLAB_LIB = MOONLAB_ROOT / "build_mingw" / "libquantumsim.dll.a"
QRNG_DIR = Path(Path.home() / 'black-hole-simulation-lab' / 'external' / 'quantum_rng')
ESHKOL_RUN = Path(Path('Z:/') / 'Tools' / 'eshkol' / 'current' / 'bin' / 'eshkol-run.exe')


EXTRA_BINS = [
    str(Path.home() / 'AppData' / 'Local' / 'Microsoft' / 'WinGet' / 'Links'),
    str(Path.home() / '.cargo' / 'bin'),
    str(Path.home() / 'AppData' / 'Local' / 'Microsoft' / 'WinGet' / 'Packages' / 'BrechtSanders.WinLibs.POSIX.UCRT_Microsoft.Winget.Source_8wekyb3d8bbwe' / 'mingw64' / 'bin'),
    str(Path.home() / '.elan' / 'toolchains' / 'leanprover--lean4---v4.35.0' / 'bin'),
    str(Path.home() / '.elan' / 'bin'),
    str(Path('Z:/') / 'Tools' / 'eshkol' / 'current' / 'bin'),
    str(Path('Z:/') / 'Tools' / 'cuda-12.9-redist' / 'bin'),
    str(Path('Z:/') / 'Tools' / 'LLVM-21' / 'bin'),
]

BASE_ENV = os.environ.copy()
BASE_ENV["PATH"] = os.pathsep.join(EXTRA_BINS) + os.pathsep + BASE_ENV.get("PATH", "")


def run(cmd: list[str], cwd: Path = ROOT, env: dict[str, str] | None = None, timeout: int = 300) -> dict:
    t0 = time.perf_counter()
    use_env = env if env is not None else BASE_ENV
    resolved = shutil.which(cmd[0], path=use_env.get("PATH", "")) or cmd[0]
    p = subprocess.run([resolved, *cmd[1:]], cwd=str(cwd), env=use_env, capture_output=True, text=True, encoding="utf-8", errors="replace", timeout=timeout)
    dt = round(time.perf_counter() - t0, 3)
    return {
        "cmd": cmd,
        "exit": p.returncode,
        "seconds": dt,
        "stdout": p.stdout.strip(),
        "stderr": p.stderr.strip(),
    }


def main() -> int:
    summary: dict = {"engines": {}, "all_pass": False}
    with tempfile.TemporaryDirectory(prefix="obstruction_chain_native_") as tmp_s:
        tmp = Path(tmp_s)

        # 1. Zig 0.17.0 (-OReleaseSafe)
        zig_exe = tmp / "verify_obstruction_chain_zig.exe"
        r_zb = run(["zig", "build-exe", "-OReleaseSafe", f"-femit-bin={zig_exe}", str(HERE / "verify_obstruction_chain.zig")])
        print(f"[1/5] Zig build: exit={r_zb['exit']} ({r_zb['seconds']}s)", flush=True)
        if r_zb["exit"] != 0:
            print(r_zb["stdout"], r_zb["stderr"])
            return 1
        r_zr = run([str(zig_exe)])
        # Zig std.debug.print writes to stderr
        zig_out = (r_zr["stdout"] + "\n" + r_zr["stderr"]).strip()
        (RECEIPTS / "zig_obstruction_chain_receipt.txt").write_text(zig_out + "\n", encoding="utf-8")
        print(f"[1/5] Zig run: exit={r_zr['exit']} ({r_zr['seconds']}s)\n{zig_out}\n", flush=True)
        if r_zr["exit"] != 0 or "OBSTRUCTION_CHAIN_ZIG_VERIFIER_ALL_PASS" not in zig_out:
            return 1
        summary["engines"]["zig"] = {"build_s": r_zb["seconds"], "run_s": r_zr["seconds"], "pass": True}

        # 2. Safe Rust (#![forbid(unsafe_code)], -O -D warnings)
        rs_exe = tmp / "verify_obstruction_chain_rs.exe"
        r_rb = run(["rustc", "-O", "-D", "warnings", str(HERE / "verify_obstruction_chain.rs"), "-o", str(rs_exe)])
        print(f"[2/5] Safe Rust build: exit={r_rb['exit']} ({r_rb['seconds']}s)", flush=True)
        if r_rb["exit"] != 0:
            print(r_rb["stdout"], r_rb["stderr"])
            return 2
        r_rr = run([str(rs_exe)])
        rs_out = r_rr["stdout"]
        (RECEIPTS / "rust_obstruction_chain_receipt.txt").write_text(rs_out + "\n", encoding="utf-8")
        print(f"[2/5] Safe Rust run: exit={r_rr['exit']} ({r_rr['seconds']}s)\n{rs_out}\n", flush=True)
        if r_rr["exit"] != 0 or "OBSTRUCTION_CHAIN_RUST_VERIFIER_ALL_PASS" not in rs_out:
            print(r_rr["stderr"])
            return 2
        summary["engines"]["safe_rust"] = {"build_s": r_rb["seconds"], "run_s": r_rr["seconds"], "pass": True}

        # 3. C++20 / OpenMP + x86-64 inline ASM (popcntq/tzcntq)
        cpp_exe = tmp / "search_z4_4_asm.exe"
        r_cb = run([
            "g++", "-O3", "-std=c++20", "-mbmi2", "-mpopcnt", "-static", "-fopenmp",
            "-Wall", "-Wextra", "-Werror",
            str(HERE / "search_z4_4_asm.cpp"), "-o", str(cpp_exe),
        ])
        print(f"[3/5] C++20/OpenMP+ASM build: exit={r_cb['exit']} ({r_cb['seconds']}s)", flush=True)
        if r_cb["exit"] != 0:
            print(r_cb["stdout"], r_cb["stderr"])
            return 3
        r_cr = run([str(cpp_exe)])
        cpp_out = r_cr["stdout"]
        (RECEIPTS / "cpp_asm_z4_receipt.txt").write_text(cpp_out + "\n", encoding="utf-8")
        print(f"[3/5] C++20/OpenMP+ASM run: exit={r_cr['exit']} ({r_cr['seconds']}s)\n{cpp_out}\n", flush=True)
        if r_cr["exit"] != 0 or "OBSTRUCTION_CHAIN_CPP_ASM_ALL_PASS" not in cpp_out:
            return 3
        summary["engines"]["cpp20_openmp_x86_asm"] = {"build_s": r_cb["seconds"], "run_s": r_cr["seconds"], "pass": True}

        # 4. C11 + Moonlab (libquantumsim.dll) + QGTL + tsotchke/quantum_rng
        qrng_obj = tmp / "quantum_rng.o"
        r_qo = run(["gcc", "-O3", "-std=gnu11", "-D_USE_MATH_DEFINES", f"-I{QRNG_DIR}", "-c", str(QRNG_DIR / "quantum_rng.c"), "-o", str(qrng_obj)])
        if r_qo["exit"] != 0:
            print("quantum_rng.c compile failed:", r_qo["stdout"], r_qo["stderr"])
            return 4
        moon_exe = tmp / "moonlab_sabatini_qgtl.exe"
        r_mb = run([
            "gcc", "-O3", "-std=c11", "-Wall", "-Wextra", "-Werror",
            f"-I{MOONLAB_ROOT / 'src' / 'quantum'}",
            f"-I{MOONLAB_ROOT / 'src'}",
            f"-I{QRNG_DIR}",
            str(HERE / "moonlab_sabatini_qgtl.c"),
            str(qrng_obj),
            str(MOONLAB_LIB),
            "-lm", "-lbcrypt",
            "-o", str(moon_exe),
        ])
        print(f"[4/5] C11+Moonlab+QGTL+QRNG build: exit={r_mb['exit']} ({r_mb['seconds']}s)", flush=True)
        if r_mb["exit"] != 0:
            print(r_mb["stdout"], r_mb["stderr"])
            return 4
        shutil.copy2(MOONLAB_DLL, tmp / "libquantumsim.dll")
        env_moon = BASE_ENV.copy()
        env_moon["PATH"] = f"{tmp}{os.pathsep}{MOONLAB_DLL.parent}{os.pathsep}{env_moon.get('PATH', '')}"
        r_mr = run([str(moon_exe)], env=env_moon)
        moon_out = r_mr["stdout"]
        (RECEIPTS / "moonlab_sabatini_qgtl_receipt.txt").write_text(moon_out + "\n", encoding="utf-8")
        print(f"[4/5] C11+Moonlab+QGTL+QRNG run: exit={r_mr['exit']} ({r_mr['seconds']}s)\n{moon_out}\n", flush=True)
        if r_mr["exit"] != 0 or "MOONLAB_SABATINI_QGTL_QRNG_ALL_PASS" not in moon_out:
            print(r_mr["stderr"])
            return 4
        summary["engines"]["c11_moonlab_qgtl_qrng"] = {"build_s": r_mb["seconds"], "run_s": r_mr["seconds"], "pass": True}

        # 5. Compiled Eshkol v1.3.6-evolve AD -> native LLVM executable
        eshkol_exe = tmp / "eshkol_ad.exe"
        r_eb = run([str(ESHKOL_RUN), "-o", str(eshkol_exe), str(HERE / "eshkol_obstruction_ad.esk")], cwd=tmp)
        print(f"[5/5] Eshkol LLVM compile: exit={r_eb['exit']} ({r_eb['seconds']}s)", flush=True)
        if r_eb["exit"] != 0:
            print(r_eb["stdout"], r_eb["stderr"])
            return 5
        if not eshkol_exe.exists() and (tmp / "a.out.exe").exists():
            eshkol_exe = tmp / "a.out.exe"
        r_er = run([str(eshkol_exe)], cwd=tmp)
        eshkol_out = r_er["stdout"]
        (RECEIPTS / "eshkol_obstruction_ad_receipt.txt").write_text(eshkol_out + "\n", encoding="utf-8")
        print(f"[5/5] Eshkol AD run: exit={r_er['exit']} ({r_er['seconds']}s)\n{eshkol_out}\n", flush=True)
        if r_er["exit"] != 0 or "ESHKOL_OBSTRUCTION_CHAIN_AD_ALL_PASS" not in eshkol_out:
            print(r_er["stderr"])
            return 5
        summary["engines"]["eshkol_ad"] = {"build_s": r_eb["seconds"], "run_s": r_er["seconds"], "pass": True}

    summary["all_pass"] = True
    (RECEIPTS / "native_engines_summary.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print("=== ALL 5 MULTI-LANGUAGE NATIVE ENGINES PASSED (ZERO WARNINGS, ZERO BINARIES LEFT IN REPO) ===", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
