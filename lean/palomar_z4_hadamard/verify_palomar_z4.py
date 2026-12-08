#!/usr/bin/env python3
"""6-Run / 5-Independent-Kernel Palomar Registry Certification for `palomar_z4_hadamard`."""
from __future__ import annotations

import json
import os
import subprocess
import tempfile
import time
from pathlib import Path

PKG_DIR = Path(__file__).resolve().parent
TOOLCHAIN_BIN = Path(Path.home() / '.elan' / 'toolchains' / 'leanprover--lean4---v4.35.0' / 'bin')
ELAN_BIN = Path(Path.home() / '.elan' / 'bin')
LAKE = str(TOOLCHAIN_BIN / "lake.exe")


def run_cmd(cmd: list[str], cwd: Path, env: dict[str, str]) -> tuple[int, str, str]:
    if cmd and cmd[0] == "lake":
        cmd = [LAKE, *cmd[1:]]
    res = subprocess.run(cmd, cwd=str(cwd), env=env, capture_output=True, text=True, encoding="utf-8", errors="replace")
    return res.returncode, res.stdout, res.stderr


def main() -> int:
    env = os.environ.copy()
    env["PATH"] = f"{TOOLCHAIN_BIN};{ELAN_BIN};" + env.get("PATH", "")
    receipt: dict[str, object] = {
        "package": "palomar_z4_hadamard",
        "toolchain": "leanprover/lean4:v4.35.0",
        "steps": [],
    }
    steps: list[dict[str, object]] = []

    t0 = time.perf_counter()
    rc, out, err = run_cmd(["lake", "build"], PKG_DIR, env)
    steps.append({"step": "lake_build", "exit": rc, "sec": round(time.perf_counter() - t0, 2)})
    print(f"[1/6] lake build: exit={rc} ({steps[-1]['sec']}s)", flush=True)
    if rc != 0:
        print(out, err)
        return rc

    # Strict warning-as-error check + #print axioms
    with tempfile.TemporaryDirectory() as tmpdir:
        tmp = Path(tmpdir)
        ax_file = tmp / "CheckAxioms.lean"
        ax_file.write_text(
            "import NonVacuity\n"
            "#print axioms PalomarZ4Hadamard.solution_half_hyperplane\n"
            "#print axioms PalomarZ4Hadamard.solution_hadamard_rank_bound\n"
            "#print axioms PalomarZ4Hadamard.solution_sub_half_collapse_all_ge_8\n"
            "#print axioms PalomarZ4Hadamard.solution_z4pow4_lower_128\n"
            "#print axioms PalomarZ4Hadamard.nonvacuity_concrete\n",
            encoding="utf-8",
        )
        t0 = time.perf_counter()
        rc, out, err = run_cmd(["lake", "env", "lean", "-DwarningAsError=true", str(ax_file)], PKG_DIR, env)
        ax_out = (out + "\n" + err).strip()
        for bad in ("sorryAx", "ofReduceBool", "trustCompiler"):
            if bad in ax_out:
                print(f"FORBIDDEN AXIOM {bad}")
                return 3
        steps.append({"step": "print_axioms", "exit": rc, "sec": round(time.perf_counter() - t0, 2), "axioms": ax_out.splitlines()})
        print(f"[2/6] #print axioms (-DwarningAsError=true): exit={rc}", flush=True)
        if rc != 0:
            print(ax_out)
            return rc

        for mod in ("Challenge", "Solution", "NonVacuity"):
            t0 = time.perf_counter()
            rc, out, err = run_cmd(["lake", "env", "leanchecker", mod], PKG_DIR, env)
            steps.append({"step": f"leanchecker_{mod}", "exit": rc, "sec": round(time.perf_counter() - t0, 2)})
            print(f"[3/6] leanchecker {mod}: exit={rc}", flush=True)
            if rc != 0:
                print(out, err); return rc

            t0 = time.perf_counter()
            rc, out, err = run_cmd(["lake", "env", "leanchecker-paranoid", mod], PKG_DIR, env)
            steps.append({"step": f"leanchecker_paranoid_{mod}", "exit": rc, "sec": round(time.perf_counter() - t0, 2)})
            print(f"[4/6] leanchecker-paranoid {mod}: exit={rc}", flush=True)
            if rc != 0:
                print(out, err); return rc

        export_path = tmp / "NonVacuity.ndjson"
        targets = [
            "PalomarZ4Hadamard.solution_half_hyperplane",
            "PalomarZ4Hadamard.solution_hadamard_rank_bound",
            "PalomarZ4Hadamard.solution_sub_half_collapse_all_ge_8",
            "PalomarZ4Hadamard.solution_z4pow4_lower_128",
            "PalomarZ4Hadamard.nonvacuity_concrete",
        ]
        with open(export_path, "wb") as fh:
            res = subprocess.run([LAKE, "env", "leanexport", "NonVacuity", "--", *targets], cwd=str(PKG_DIR), env=env, stdout=fh, stderr=subprocess.PIPE)
        if res.returncode != 0:
            print("leanexport failed:", res.stderr.decode("utf-8", errors="replace"))
            return res.returncode

        for tool, args in [("con-leche", ["--verified", str(export_path)]), ("con-ron", ["--verified", str(export_path)])]:
            t0 = time.perf_counter()
            rc, out, err = run_cmd(["lake", "env", tool, *args], PKG_DIR, env)
            msg = (out.strip() or err.strip()).replace("\n", " | ")
            steps.append({"step": tool, "exit": rc, "sec": round(time.perf_counter() - t0, 2), "msg": msg})
            print(f"[5/6] {tool}: exit={rc} {msg}", flush=True)
            if rc != 0:
                return rc

        ncfg = tmp / "nanoda.json"
        ncfg.write_text(json.dumps({
            "export_file_path": str(export_path),
            "use_stdin": False,
            "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
            "unpermitted_axiom_hard_error": True,
            "nat_extension": True,
            "string_extension": True,
            "print_success_message": True,
        }, indent=2), encoding="utf-8")
        t0 = time.perf_counter()
        rc, out, err = run_cmd(["lake", "env", "nanoda_bin", str(ncfg)], PKG_DIR, env)
        msg = (out.strip() or err.strip()).replace("\n", " | ")
        steps.append({"step": "nanoda_bin", "exit": rc, "sec": round(time.perf_counter() - t0, 2), "msg": msg})
        print(f"[5c/6] nanoda_bin: exit={rc} {msg}", flush=True)
        if rc != 0:
            return rc

        # [6/6] Live Negative Tamper Control MUST FAIL!
        t0 = time.perf_counter()
        rc_t, _, _ = run_cmd(["lake", "env", "lean", str(PKG_DIR / "Falsify" / "NegControlTamper129.lean")], PKG_DIR, env)
        if rc_t == 0:
            print("CRITICAL FAILURE: NegControlTamper129 unexpectedly succeeded!")
            return 99
        steps.append({"step": "neg_control_tamper_129", "exit": rc_t, "rejected": True, "sec": round(time.perf_counter() - t0, 2)})
        print(f"[6/6] NegControlTamper129.lean: REJECTED cleanly (exit={rc_t})", flush=True)

    receipt["steps"] = steps
    receipt["status"] = "ALL_6_KERNELS_AND_NEGATIVE_CONTROL_PASS"
    (PKG_DIR / "six_kernel_palomar_receipt.json").write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print("PALOMAR_Z4_HADAMARD_6_KERNELS_PASS")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
