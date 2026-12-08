#!/usr/bin/env python3
"""Build & 6-Kernel Verify the Standalone Zero-Import Palomar Bundle
`lean/palomar_capset_deg6_sandwich/` + Live Negative Tamper Rejection.

SPDX-License-Identifier: Apache-2.0
"""
from __future__ import annotations

import json
import os
import subprocess
import tempfile
import time
from pathlib import Path

PAL_DIR = Path(__file__).resolve().parent
TOOLCHAIN_BIN = Path(Path.home() / '.elan' / 'toolchains' / 'leanprover--lean4---v4.35.0' / 'bin')
OUT_LIB = PAL_DIR / ".lake" / "build" / "lib" / "lean"

MODULES = ["Challenge", "Solution", "NonVacuity", "AdversarialTests"]
TARGETS = [
    "PalomarCapSetDeg6Sandwich.solve_capset_deg6_exp_gap_and_sandwich_bounds",
    "PalomarCapSetDeg6Sandwich.solve_f33_cap9_cap20_and_floor_separation",
    "PalomarCapSetDeg6Sandwich.solve_universal_coprime_sa2_nogo_all_k",
    "PalomarCapSetDeg6Sandwich.solve_odd_unit_det_and_h17_law",
    "PalomarCapSetDeg6Sandwich.nonvacuity_checks",
    "PalomarCapSetDeg6Sandwich.adversarial_checks",
]


def run_cmd(cmd: list[str], env: dict[str, str]) -> tuple[int, str, str, float]:
    t0 = time.perf_counter()
    res = subprocess.run(cmd, cwd=str(PAL_DIR), env=env, capture_output=True, text=True, encoding="utf-8", errors="replace")
    return res.returncode, res.stdout, res.stderr, time.perf_counter() - t0


def main() -> int:
    OUT_LIB.mkdir(parents=True, exist_ok=True)
    env = os.environ.copy()
    env["PATH"] = f"{TOOLCHAIN_BIN};" + env.get("PATH", "")
    env["LEAN_PATH"] = str(OUT_LIB)

    lines: list[str] = [
        "=== PALOMAR ZERO-IMPORT 6-KERNEL AUDIT: lean/palomar_capset_deg6_sandwich ===",
        "Toolchain: leanprover/lean4:v4.35.0 (zero external imports, zero Mathlib)",
        "",
    ]

    # [1/6] Compile all 4 modules with -DwarningAsError=true
    for mod in MODULES:
        rc, out, err, dt = run_cmd(
            [str(TOOLCHAIN_BIN / "lean.exe"), "-DwarningAsError=true", "-o", str(OUT_LIB / f"{mod}.olean"), str(PAL_DIR / f"{mod}.lean")],
            env,
        )
        msg = f"[1/6] lean -DwarningAsError=true {mod}.lean: exit={rc} ({dt:.2f}s)"
        print(msg, flush=True)
        lines.append(msg)
        if rc != 0:
            print(out, err)
            return 1

    # Axiom audit
    with tempfile.TemporaryDirectory() as td:
        tmp = Path(td)
        ax_f = tmp / "AuditPalomarAxioms.lean"
        ax_f.write_text(
            "import NonVacuity\nimport AdversarialTests\n\n" + "\n".join(f"#print axioms {t}" for t in TARGETS) + "\n",
            encoding="utf-8",
        )
        rc, out, err, dt = run_cmd([str(TOOLCHAIN_BIN / "lean.exe"), "-DwarningAsError=true", str(ax_f)], env)
        if rc != 0:
            print("FAIL axioms:", out, err)
            return 2
        comb = (out + "\n" + err).strip()
        for bad in ("sorryAx", "ofReduceBool", "trustCompiler"):
            if bad in comb:
                print(f"FORBIDDEN AXIOM {bad}!")
                return 3
        lines.append(f"[AXIOMS] 6/6 Palomar targets strictly standard axioms ({dt:.2f}s):")
        for ln in comb.splitlines():
            if ln.strip():
                lines.append("  " + ln.strip())
                print("  " + ln.strip(), flush=True)
        lines.append("")

        # [2/6] leanchecker & [3/6] leanchecker-paranoid
        for mod in MODULES:
            rc, out, err, dt = run_cmd([str(TOOLCHAIN_BIN / "leanchecker.exe"), mod], env)
            msg = f"[2/6] leanchecker {mod}: exit={rc} ({dt:.2f}s)"
            print(msg, flush=True)
            lines.append(msg)
            if rc != 0:
                print(out, err)
                return 4

            rc, out, err, dt = run_cmd([str(TOOLCHAIN_BIN / "leanchecker-paranoid.exe"), mod], env)
            msg = f"[3/6] leanchecker-paranoid {mod}: exit={rc} ({dt:.2f}s)"
            print(msg, flush=True)
            lines.append(msg)
            if rc != 0:
                print(out, err)
                return 5

        # Export NonVacuity (Solution + nonvacuity_checks) and AdversarialTests across con-leche, con-ron, nanoda_bin
        export_pairs = [
            ("NonVacuity", TARGETS[:5]),
            ("AdversarialTests", [TARGETS[5]]),
        ]
        for emod, etargets in export_pairs:
            exp_path = tmp / f"{emod}.ndjson"
            t0 = time.perf_counter()
            with open(exp_path, "wb") as fh:
                res = subprocess.run(
                    [str(TOOLCHAIN_BIN / "leanexport.exe"), emod, "--", *etargets],
                    cwd=str(PAL_DIR),
                    env=env,
                    stdout=fh,
                    stderr=subprocess.PIPE,
                )
            dt_e = time.perf_counter() - t0
            if res.returncode != 0:
                print(f"FAIL leanexport {emod}:", res.stderr.decode("utf-8", errors="replace"))
                return 7
            nbytes = exp_path.stat().st_size
            lines.append(f"  leanexport {emod} ({len(etargets)} targets): {nbytes:,} B ({dt_e:.2f}s)")

            # [4/6] con-leche
            rc, out, err, dt = run_cmd([str(TOOLCHAIN_BIN / "con-leche.exe"), "--verified", str(exp_path)], env)
            detail = (out.strip() or err.strip()).replace("\n", " | ")
            msg = f"[4/6] con-leche --verified {emod}: exit={rc} ({dt:.2f}s) {detail}"
            print(msg, flush=True)
            lines.append(msg)
            if rc != 0:
                return 8

            # [5/6] con-ron
            rc, out, err, dt = run_cmd([str(TOOLCHAIN_BIN / "con-ron.exe"), "--verified", str(exp_path)], env)
            detail = (out.strip() or err.strip()).replace("\n", " | ")
            msg = f"[5/6] con-ron --verified {emod}: exit={rc} ({dt:.2f}s) {detail}"
            print(msg, flush=True)
            lines.append(msg)
            if rc != 0:
                return 9

            # [6/6] nanoda_bin
            cfg = tmp / f"nanoda_{emod}.json"
            cfg.write_text(
                json.dumps(
                    {
                        "export_file_path": str(exp_path),
                        "use_stdin": False,
                        "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
                        "unpermitted_axiom_hard_error": True,
                        "nat_extension": True,
                        "string_extension": True,
                        "print_success_message": True,
                    },
                    indent=2,
                )
                + "\n",
                encoding="utf-8",
            )
            rc, out, err, dt = run_cmd([str(TOOLCHAIN_BIN / "nanoda_bin.exe"), str(cfg)], env)
            detail = (out.strip() or err.strip()).replace("\n", " | ")
            msg = f"[6/6] nanoda_bin {emod}: exit={rc} ({dt:.2f}s) {detail}"
            print(msg, flush=True)
            lines.append(msg)
            if rc != 0:
                return 10

    # Live negative tamper
    rc_t, out_t, err_t, dt_t = run_cmd([str(TOOLCHAIN_BIN / "lean.exe"), str(PAL_DIR / "NegativeTamperPalomar.lean")], env)
    if rc_t == 0:
        print("CRITICAL FAILURE: NegativeTamperPalomar passed!")
        return 99
    t_detail = (out_t.strip() or err_t.strip()).replace("\n", " | ")
    msg_t = f"[TAMPER] NegativeTamperPalomar.lean: REJECTED cleanly (exit={rc_t}, {dt_t:.2f}s) {t_detail}"
    print(msg_t, flush=True)
    lines.append(msg_t)
    lines.append("")
    lines.append("RESULT: ZERO-IMPORT PALOMAR BUNDLE (6/6 TARGETS) PASSED ALL 6/6 INDEPENDENT LEAN KERNELS + LIVE TAMPER REJECTION!")

    (PAL_DIR / "six_kernel_receipt.txt").write_text("\n".join(lines) + "\n", encoding="utf-8", newline="\n")
    print("SAVED", PAL_DIR / "six_kernel_receipt.txt")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
