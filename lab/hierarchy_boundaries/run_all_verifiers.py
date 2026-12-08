#!/usr/bin/env python3
"""Build, run, and cross-verify ALL 6 multi-language native engines for the
4-Link Exact Hierarchy Boundaries Chain (v0.22.0 / Paper 13).

Zero compiled binaries or decompressed scratch files are left in the workspace (Build Standard A24):
every binary compiles and every .bin.xz certificate decompresses inside `tempfile.TemporaryDirectory`,
and verbatim receipts are saved under `lab/hierarchy_boundaries/receipts/`.

Engines:
  1. ISO C11 + x86-64 Inline ASM (`popcntq`, `imulq`, `-O3 -std=c11 -mpopcnt -static -Wall -Wextra -Werror`):
       verify_hierarchy_asm_c11.c (Links 1-3 + exact __int128 Q8 dual N=12,40,49 & primal N=50 + tampers)
  2. Safe Rust (`#![forbid(unsafe_code)]`, `-O -D warnings`):
       verify_hierarchy_chain.rs (Links 1-3 + exact checked-i128 ALL 10 Q8 duals N=12..49 & primal N=50 + tampers)
  3. Zig (`-OReleaseSafe`):
       verify_hierarchy_chain.zig (Links 1-3 + exact i128 Q8 all-11 margins + tampers)
  4. ISO C++20 (`-O3 -std=c++20 -mbmi2 -mpopcnt -static -Wall -Wextra -Werror`):
       verify_localizing_and_q8.cpp (Jacobi spectral eigenvalues on H_3 & H_4 localizing matrices + exact __int128 Q8 + tampers)
  5. Compiled Eshkol v1.3.6-evolve LLVM AD (`eshkol-run.exe`):
       eshkol_hierarchy_ad.esk (exact AD slopes of R_1..R_4, cap-set separation, localizing margins, Q8 crossing)
  6. Strictly Quarantined ISO C11 + Moonlab (`libquantumsim.dll`) + QGTL + `tsotchke/quantum_rng` (`-Wall -Wextra -Werror`):
       moonlab_qgtl_hierarchy_probe.c (9-13 qubit entanglement & QGTL + 50v50 QRNG vs SplitMix64 RCT; ZERO mention in Paper 13)
"""
from __future__ import annotations

import json
import lzma
import os
import shutil
import subprocess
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

ALL_Q8_DUALS = [
    (12, 7),
    (19, 9),
    (23, 10),
    (25, 11),
    (29, 12),
    (31, 13),
    (35, 14),
    (39, 15),
    (40, 16),
    (49, 17),
]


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
    with tempfile.TemporaryDirectory(prefix="hierarchy_boundaries_native_") as tmp_s:
        tmp = Path(tmp_s)

        # Decompress all 10 dual .bin.xz + N=50 primal .bin.xz into temporary directory (zero repo clutter!)
        dual_bins: dict[int, Path] = {}
        for N, _tgt in ALL_Q8_DUALS:
            xz = RECEIPTS / f"q8_n{N}_sos_dual.bin.xz"
            raw_path = tmp / f"q8_n{N}_sos_dual.bin"
            raw_path.write_bytes(lzma.decompress(xz.read_bytes()))
            dual_bins[N] = raw_path
        primal_xz = RECEIPTS / "q8_n50_primal_pd.bin.xz"
        primal_bin = tmp / "q8_n50_primal_pd.bin"
        primal_bin.write_bytes(lzma.decompress(primal_xz.read_bytes()))
        print(f"[0/6] Decompressed all 11 Q8 lossless certificates into temp dir ({tmp.name})", flush=True)

        # 1. ISO C11 + x86-64 Inline ASM
        c_exe = tmp / "verify_hierarchy_asm_c11.exe"
        r_cb = run([
            "gcc", "-O3", "-std=c11", "-mpopcnt", "-static",
            "-Wall", "-Wextra", "-Werror",
            str(HERE / "verify_hierarchy_asm_c11.c"), "-o", str(c_exe),
        ])
        print(f"[1/6] C11+x86-64 ASM build: exit={r_cb['exit']} ({r_cb['seconds']}s)", flush=True)
        if r_cb["exit"] != 0:
            print(r_cb["stdout"], r_cb["stderr"])
            return 1
        r_cr = run([
            str(c_exe),
            str(dual_bins[12]), str(dual_bins[40]), str(dual_bins[49]), str(primal_bin),
        ])
        (RECEIPTS / "c11_asm_hierarchy_receipt.txt").write_text(r_cr["stdout"] + "\n", encoding="utf-8")
        print(f"[1/6] C11+ASM run: exit={r_cr['exit']} ({r_cr['seconds']}s)\n{r_cr['stdout']}\n", flush=True)
        if r_cr["exit"] != 0 or "HIERARCHY_C11_ASM_ALL_PASS" not in r_cr["stdout"]:
            print(r_cr["stderr"])
            return 1
        summary["engines"]["c11_x86_asm"] = {"build_s": r_cb["seconds"], "run_s": r_cr["seconds"], "pass": True}

        # 2. Safe Rust (#![forbid(unsafe_code)], -O -D warnings) — checks ALL 10 Q8 duals + N=50 primal!
        rs_exe = tmp / "verify_hierarchy_chain_rs.exe"
        r_rb = run(["rustc", "-O", "-D", "warnings", str(HERE / "verify_hierarchy_chain.rs"), "-o", str(rs_exe)])
        print(f"[2/6] Safe Rust build: exit={r_rb['exit']} ({r_rb['seconds']}s)", flush=True)
        if r_rb["exit"] != 0:
            print(r_rb["stdout"], r_rb["stderr"])
            return 2
        rs_args = [str(rs_exe)]
        for N, tgt in ALL_Q8_DUALS:
            rs_args.extend([str(dual_bins[N]), str(tgt)])
        rs_args.extend(["--primal", str(primal_bin)])
        r_rr = run(rs_args)
        (RECEIPTS / "rust_hierarchy_chain_receipt.txt").write_text(r_rr["stdout"] + "\n", encoding="utf-8")
        print(f"[2/6] Safe Rust run: exit={r_rr['exit']} ({r_rr['seconds']}s)\n{r_rr['stdout']}\n", flush=True)
        if r_rr["exit"] != 0 or "SAFE_RUST_HIERARCHY_CHAIN_ALL_PASS" not in r_rr["stdout"]:
            print(r_rr["stderr"])
            return 2
        summary["engines"]["safe_rust"] = {"build_s": r_rb["seconds"], "run_s": r_rr["seconds"], "pass": True}

        # 3. Zig (-OReleaseSafe)
        zig_exe = tmp / "verify_hierarchy_chain_zig.exe"
        r_zb = run(["zig", "build-exe", "-OReleaseSafe", f"-femit-bin={zig_exe}", str(HERE / "verify_hierarchy_chain.zig")])
        print(f"[3/6] Zig build: exit={r_zb['exit']} ({r_zb['seconds']}s)", flush=True)
        if r_zb["exit"] != 0:
            print(r_zb["stdout"], r_zb["stderr"])
            return 3
        r_zr = run([str(zig_exe)])
        zig_out = (r_zr["stdout"] + "\n" + r_zr["stderr"]).strip()
        (RECEIPTS / "zig_hierarchy_chain_receipt.txt").write_text(zig_out + "\n", encoding="utf-8")
        print(f"[3/6] Zig run: exit={r_zr['exit']} ({r_zr['seconds']}s)\n{zig_out}\n", flush=True)
        if r_zr["exit"] != 0 or "ZIG_HIERARCHY_CHAIN_ALL_PASS" not in zig_out:
            return 3
        summary["engines"]["zig"] = {"build_s": r_zb["seconds"], "run_s": r_zr["seconds"], "pass": True}

        # 4. ISO C++20 (-O3 -std=c++20 -mbmi2 -mpopcnt -static -Wall -Wextra -Werror)
        cpp_exe = tmp / "verify_localizing_and_q8.exe"
        r_pb = run([
            "g++", "-O3", "-std=c++20", "-mbmi2", "-mpopcnt", "-static",
            "-Wall", "-Wextra", "-Werror",
            str(HERE / "verify_localizing_and_q8.cpp"), "-o", str(cpp_exe),
        ])
        print(f"[4/6] C++20 build: exit={r_pb['exit']} ({r_pb['seconds']}s)", flush=True)
        if r_pb["exit"] != 0:
            print(r_pb["stdout"], r_pb["stderr"])
            return 4
        r_pr = run([
            str(cpp_exe),
            str(dual_bins[12]), str(dual_bins[40]), str(dual_bins[49]), str(primal_bin),
        ])
        (RECEIPTS / "cpp20_hierarchy_chain_receipt.txt").write_text(r_pr["stdout"] + "\n", encoding="utf-8")
        print(f"[4/6] C++20 run: exit={r_pr['exit']} ({r_pr['seconds']}s)\n{r_pr['stdout']}\n", flush=True)
        if r_pr["exit"] != 0 or "CPP20_HIERARCHY_CHAIN_ALL_PASS" not in r_pr["stdout"]:
            print(r_pr["stderr"])
            return 4
        summary["engines"]["cpp20"] = {"build_s": r_pb["seconds"], "run_s": r_pr["seconds"], "pass": True}

        # 5. Compiled Eshkol v1.3.6-evolve LLVM AD
        eshkol_exe = tmp / "eshkol_hierarchy_ad.exe"
        r_eb = run([str(ESHKOL_RUN), "-o", str(eshkol_exe), str(HERE / "eshkol_hierarchy_ad.esk")], cwd=tmp)
        print(f"[5/6] Eshkol LLVM compile: exit={r_eb['exit']} ({r_eb['seconds']}s)", flush=True)
        if r_eb["exit"] != 0:
            print(r_eb["stdout"], r_eb["stderr"])
            return 5
        if not eshkol_exe.exists() and (tmp / "a.out.exe").exists():
            eshkol_exe = tmp / "a.out.exe"
        r_er = run([str(eshkol_exe)], cwd=tmp)
        esh_out = r_er["stdout"]
        (RECEIPTS / "eshkol_hierarchy_ad_receipt.txt").write_text(esh_out + "\n", encoding="utf-8")
        print(f"[5/6] Eshkol AD run: exit={r_er['exit']} ({r_er['seconds']}s)\n{esh_out}\n", flush=True)
        if r_er["exit"] != 0 or "ESHKOL_HIERARCHY_AD_ALL_PASS" not in esh_out:
            print(r_er["stderr"])
            return 5
        summary["engines"]["eshkol_ad"] = {"build_s": r_eb["seconds"], "run_s": r_er["seconds"], "pass": True}

        # 6. Strictly Quarantined C11 + Moonlab (libquantumsim.dll) + QGTL + tsotchke/quantum_rng
        qrng_obj = tmp / "quantum_rng.o"
        r_qo = run([
            "gcc", "-O3", "-std=gnu11", "-D_USE_MATH_DEFINES",
            f"-I{QRNG_DIR}", "-c", str(QRNG_DIR / "quantum_rng.c"), "-o", str(qrng_obj),
        ])
        if r_qo["exit"] != 0:
            print("quantum_rng.c compile failed:", r_qo["stdout"], r_qo["stderr"])
            return 6
        moon_exe = tmp / "moonlab_qgtl_hierarchy_probe.exe"
        r_mb = run([
            "gcc", "-O3", "-std=c11", "-Wall", "-Wextra", "-Werror",
            f"-I{MOONLAB_ROOT / 'src' / 'quantum'}",
            f"-I{MOONLAB_ROOT / 'src'}",
            f"-I{QRNG_DIR}",
            str(HERE / "moonlab_qgtl_hierarchy_probe.c"),
            str(qrng_obj),
            str(MOONLAB_LIB),
            "-lm", "-lbcrypt",
            "-o", str(moon_exe),
        ])
        print(f"[6/6] Moonlab+QGTL+QRNG build: exit={r_mb['exit']} ({r_mb['seconds']}s)", flush=True)
        if r_mb["exit"] != 0:
            print(r_mb["stdout"], r_mb["stderr"])
            return 6
        shutil.copy2(MOONLAB_DLL, tmp / "libquantumsim.dll")
        r_mr = run([str(moon_exe)], cwd=tmp)
        (RECEIPTS / "moonlab_qgtl_hierarchy_receipt.txt").write_text(r_mr["stdout"] + "\n", encoding="utf-8")
        print(f"[6/6] Moonlab+QGTL+QRNG run: exit={r_mr['exit']} ({r_mr['seconds']}s)\n{r_mr['stdout']}\n", flush=True)
        if r_mr["exit"] != 0 or "MOONLAB_QGTL_QRNG_HIERARCHY_ALL_PASS" not in r_mr["stdout"]:
            print(r_mr["stderr"])
            return 6
        summary["engines"]["moonlab_qgtl_qrng"] = {"build_s": r_mb["seconds"], "run_s": r_mr["seconds"], "pass": True}

    summary["all_pass"] = True
    (RECEIPTS / "multilang_summary.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print("ALL 6 MULTI-LANGUAGE ENGINES PASSED!")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
