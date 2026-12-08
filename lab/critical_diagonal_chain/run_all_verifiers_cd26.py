#!/usr/bin/env python3
"""Build, run, and verify ALL 5 multi-language native & Tsotchke engines for the
4-Link Critical-Diagonal Frontier Chain (`CD26`, Paper 13).

Zero compiled binaries are left in the workspace (Build Standard A24); all binaries
compile into a temporary directory and verbatim receipts are saved under `receipts/`.

Engines:
  1. Safe Rust (#![forbid(unsafe_code)], -O -D warnings): verify_cd26_rust.rs
  2. Zig (-OReleaseSafe): verify_cd26_zig.zig
  3. C++20 + OpenMP + x86-64 Inline ASM (popcntq/tzcntq, -O3 -std=c++20 -fopenmp -mbmi2 -mpopcnt -Werror): verify_cd26_cpp_asm.cpp
  4. Compiled Eshkol v1.3.6-evolve Native LLVM AD (eshkol-run.exe): eshkol_cd26_ad.esk
  5. Quarantined C11 + Moonlab (libquantumsim.dll) + QGTL + tsotchke/quantum_rng (-Wall -Wextra -Werror): moonlab_qgtl_qrng_cd26.c

SPDX-License-Identifier: Apache-2.0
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
RECEIPTS = HERE / "receipts"
RECEIPTS.mkdir(parents=True, exist_ok=True)

MOONLAB_ROOT = Path(Path('Z:/') / '[Vibe Coded (AI)]' / '(Tsotchke)' / 'mirrors' / 'moonlab')
MOONLAB_DLL = MOONLAB_ROOT / "build_mingw" / "libquantumsim.dll"
MOONLAB_LIB = MOONLAB_ROOT / "build_mingw" / "libquantumsim.dll.a"
QRNG_DIR = Path(Path.home() / 'black-hole-simulation-lab' / 'external' / 'quantum_rng')
ESHKOL_RUN = Path(Path('Z:/') / 'Tools' / 'eshkol' / 'current' / 'bin' / 'eshkol-run.exe')

EXTRA_BINS = [
    str(Path('C:/') / 'tools' / 'zig'),
    str(Path.home() / 'AppData' / 'Local' / 'Microsoft' / 'WinGet' / 'Links'),
    str(Path.home() / '.cargo' / 'bin'),
    str(Path.home() / 'AppData' / 'Local' / 'Microsoft' / 'WinGet' / 'Packages' / 'BrechtSanders.WinLibs.POSIX.UCRT_Microsoft.Winget.Source_8wekyb3d8bbwe' / 'mingw64' / 'bin'),
    str(Path('Z:/') / 'Tools' / 'eshkol' / 'current' / 'bin'),
    str(Path('Z:/') / 'Tools' / 'cuda-12.9-redist' / 'bin'),
    str(Path('Z:/') / 'Tools' / 'LLVM-21' / 'bin'),
    str(MOONLAB_ROOT / "build_mingw"),
]

BASE_ENV = os.environ.copy()
BASE_ENV["PATH"] = os.pathsep.join(EXTRA_BINS) + os.pathsep + BASE_ENV.get("PATH", "")


def run(cmd: list[str], cwd: Path = HERE, env: dict[str, str] | None = None, timeout: int = 300) -> dict:
    t0 = time.perf_counter()
    use_env = env if env is not None else BASE_ENV
    resolved = shutil.which(cmd[0], path=use_env.get("PATH", "")) or cmd[0]
    p = subprocess.run(
        [resolved, *cmd[1:]],
        cwd=str(cwd),
        env=use_env,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        timeout=timeout,
    )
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
    with tempfile.TemporaryDirectory(prefix="cd26_chain_native_") as tmp_s:
        tmp = Path(tmp_s)

        # 1. Safe Rust (#![forbid(unsafe_code)], -O -D warnings)
        rs_exe = tmp / "verify_cd26_rust.exe"
        r_rb = run(["rustc", "-O", "-D", "warnings", str(HERE / "verify_cd26_rust.rs"), "-o", str(rs_exe)])
        print(f"[1/5] Safe Rust build: exit={r_rb['exit']} ({r_rb['seconds']}s)", flush=True)
        if r_rb["exit"] != 0:
            print(r_rb["stdout"], r_rb["stderr"])
            return 1
        r_rr = run([str(rs_exe)])
        (RECEIPTS / "rust_cd26_receipt.txt").write_text(r_rr["stdout"] + "\n", encoding="utf-8")
        print(f"[1/5] Safe Rust run: exit={r_rr['exit']} ({r_rr['seconds']}s)\n{r_rr['stdout']}\n", flush=True)
        if r_rr["exit"] != 0 or "SAFE_RUST_CD26_CHAIN_ALL_PASS" not in r_rr["stdout"]:
            print(r_rr["stderr"])
            return 1
        summary["engines"]["safe_rust"] = {"build_s": r_rb["seconds"], "run_s": r_rr["seconds"], "pass": True}

        # 2. Zig (-OReleaseSafe)
        zig_exe = tmp / "verify_cd26_zig.exe"
        r_zb = run(["zig", "build-exe", "-OReleaseSafe", f"-femit-bin={zig_exe}", str(HERE / "verify_cd26_zig.zig")])
        print(f"[2/5] Zig build: exit={r_zb['exit']} ({r_zb['seconds']}s)", flush=True)
        if r_zb["exit"] != 0:
            print(r_zb["stdout"], r_zb["stderr"])
            return 2
        r_zr = run([str(zig_exe)])
        zig_out = (r_zr["stdout"] + "\n" + r_zr["stderr"]).strip()
        (RECEIPTS / "zig_cd26_receipt.txt").write_text(zig_out + "\n", encoding="utf-8")
        print(f"[2/5] Zig run: exit={r_zr['exit']} ({r_zr['seconds']}s)\n{zig_out}\n", flush=True)
        if r_zr["exit"] != 0 or "ZIG_CD26_CHAIN_ALL_PASS" not in zig_out:
            return 2
        summary["engines"]["zig"] = {"build_s": r_zb["seconds"], "run_s": r_zr["seconds"], "pass": True}

        # 3. C++20 + OpenMP + x86-64 Inline ASM
        cpp_exe = tmp / "verify_cd26_cpp_asm.exe"
        r_pb = run([
            "g++", "-O3", "-std=c++20", "-fopenmp", "-mbmi2", "-mpopcnt", "-static",
            "-Wall", "-Wextra", "-Werror",
            str(HERE / "verify_cd26_cpp_asm.cpp"), "-o", str(cpp_exe),
        ])
        print(f"[3/5] C++20+OpenMP+ASM build: exit={r_pb['exit']} ({r_pb['seconds']}s)", flush=True)
        if r_pb["exit"] != 0:
            print(r_pb["stdout"], r_pb["stderr"])
            return 3
        r_pr = run([str(cpp_exe)])
        (RECEIPTS / "cpp20_asm_cd26_receipt.txt").write_text(r_pr["stdout"] + "\n", encoding="utf-8")
        print(f"[3/5] C++20+OpenMP+ASM run: exit={r_pr['exit']} ({r_pr['seconds']}s)\n{r_pr['stdout']}\n", flush=True)
        if r_pr["exit"] != 0 or "CPP20_ASM_CD26_CHAIN_ALL_PASS" not in r_pr["stdout"]:
            print(r_pr["stderr"])
            return 3
        summary["engines"]["cpp20_omp_x86_asm"] = {"build_s": r_pb["seconds"], "run_s": r_pr["seconds"], "pass": True}

        # 4. Compiled Eshkol v1.3.6-evolve Native LLVM AD
        eshkol_exe = tmp / "eshkol_cd26_ad.exe"
        r_eb = run([str(ESHKOL_RUN), "-o", str(eshkol_exe), str(HERE / "eshkol_cd26_ad.esk")], cwd=tmp)
        print(f"[4/5] Eshkol LLVM compile: exit={r_eb['exit']} ({r_eb['seconds']}s)", flush=True)
        if r_eb["exit"] != 0:
            print(r_eb["stdout"], r_eb["stderr"])
            return 4
        if not eshkol_exe.exists() and (tmp / "a.out.exe").exists():
            eshkol_exe = tmp / "a.out.exe"
        r_er = run([str(eshkol_exe)], cwd=tmp)
        esh_out = r_er["stdout"]
        (RECEIPTS / "eshkol_cd26_ad_receipt.txt").write_text(esh_out + "\n", encoding="utf-8")
        print(f"[4/5] Eshkol AD run: exit={r_er['exit']} ({r_er['seconds']}s)\n{esh_out}\n", flush=True)
        if r_er["exit"] != 0 or "ESHKOL_CD26_AD_ALL_PASS" not in esh_out:
            print(r_er["stderr"])
            return 4
        summary["engines"]["eshkol_ad"] = {"build_s": r_eb["seconds"], "run_s": r_er["seconds"], "pass": True}

        # 5. Quarantined C11 + Moonlab (libquantumsim.dll) + QGTL + tsotchke/quantum_rng
        qrng_obj = tmp / "quantum_rng.o"
        r_qo = run([
            "gcc", "-O3", "-std=gnu11", "-D_USE_MATH_DEFINES",
            f"-I{QRNG_DIR}", "-c", str(QRNG_DIR / "quantum_rng.c"), "-o", str(qrng_obj),
        ])
        if r_qo["exit"] != 0:
            print("quantum_rng.c compile failed:", r_qo["stdout"], r_qo["stderr"])
            return 5
        moon_exe = tmp / "moonlab_qgtl_qrng_cd26.exe"
        r_mb = run([
            "gcc", "-O3", "-std=c11", "-Wall", "-Wextra", "-Werror",
            f"-I{MOONLAB_ROOT / 'src' / 'quantum'}",
            f"-I{MOONLAB_ROOT / 'src'}",
            f"-I{QRNG_DIR}",
            str(HERE / "moonlab_qgtl_qrng_cd26.c"),
            str(qrng_obj),
            str(MOONLAB_LIB),
            "-lm", "-lbcrypt",
            "-o", str(moon_exe),
        ])
        print(f"[5/5] Moonlab+QGTL+QRNG build: exit={r_mb['exit']} ({r_mb['seconds']}s)", flush=True)
        if r_mb["exit"] != 0:
            print(r_mb["stdout"], r_mb["stderr"])
            return 5
        shutil.copy2(MOONLAB_DLL, tmp / "libquantumsim.dll")
        r_mr = run([str(moon_exe)], cwd=tmp)
        (RECEIPTS / "moonlab_qgtl_qrng_cd26_receipt.txt").write_text(r_mr["stdout"] + "\n", encoding="utf-8")
        print(f"[5/5] Moonlab+QGTL+QRNG run: exit={r_mr['exit']} ({r_mr['seconds']}s)\n{r_mr['stdout']}\n", flush=True)
        if r_mr["exit"] != 0 or "MOONLAB_QGTL_QRNG_CD26_ALL_PASS" not in r_mr["stdout"]:
            print(r_mr["stderr"])
            return 5
        summary["engines"]["moonlab_qgtl_qrng_quarantined"] = {"build_s": r_mb["seconds"], "run_s": r_mr["seconds"], "pass": True}

    summary["all_pass"] = True
    (RECEIPTS / "multilang_cd26_summary.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print("ALL 5 MULTI-LANGUAGE & TSOTCHKE ENGINES PASSED!")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
