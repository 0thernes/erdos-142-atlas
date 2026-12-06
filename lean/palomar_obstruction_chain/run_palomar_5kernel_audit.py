#!/usr/bin/env python3
"""Six-kernel Palomar Registry audit for lean/palomar_obstruction_chain/."""
from __future__ import annotations

import json
import os
import subprocess
import sys
import tempfile
import time
from pathlib import Path

PKG = Path(__file__).resolve().parent
TOOLCHAIN_BIN = Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.35.0" / "bin"
ELAN_BIN = Path.home() / ".elan" / "bin"

ENV = os.environ.copy()
ENV["PATH"] = f"{TOOLCHAIN_BIN}{os.pathsep}{ELAN_BIN}{os.pathsep}{ENV.get('PATH', '')}"

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def run(cmd: list[str], cwd: Path = PKG, env: dict[str, str] | None = None, timeout: int = 300) -> dict:
    t0 = time.perf_counter()
    p = subprocess.run(cmd, cwd=str(cwd), env=env or ENV, capture_output=True, text=True, timeout=timeout)
    dt = round(time.perf_counter() - t0, 3)
    return {
        "cmd": cmd,
        "exit": p.returncode,
        "seconds": dt,
        "stdout": p.stdout.strip(),
        "stderr": p.stderr.strip(),
    }


def main() -> int:
    cmp_cfg = json.loads((PKG / "comparator.json").read_text(encoding="utf-8"))
    theorems: list[str] = cmp_cfg["theorems"]
    receipt: dict = {
        "package": "palomar_obstruction_chain",
        "toolchain": cmp_cfg["toolchain"],
        "allowed_axioms": sorted(ALLOWED_AXIOMS),
        "zero_sorry_zero_native_decide": True,
        "steps": {},
        "all_pass": False,
    }

    r_build = run(["lake", "build"])
    receipt["steps"]["lake_build"] = r_build
    print(f"[1/7] lake build: exit={r_build['exit']} ({r_build['seconds']}s)")
    if r_build["exit"] != 0:
        print(r_build["stdout"], r_build["stderr"])
        return 1

    warn_results = {}
    for fn in ["Challenge.lean", "Solution.lean", "NonVacuity.lean", "Falsify/NegControls.lean"]:
        r = run(["lake", "env", "lean", "-DwarningAsError=true", fn])
        warn_results[fn] = {"exit": r["exit"], "seconds": r["seconds"], "stderr": r["stderr"]}
        print(f"[2/7] lean -DwarningAsError=true {fn}: exit={r['exit']} ({r['seconds']}s)")
        if r["exit"] != 0:
            print(r["stdout"], r["stderr"])
            return 1
    receipt["steps"]["warning_as_error"] = warn_results

    audit_src = "import NonVacuity\n" + "\n".join(f"#print axioms {t}" for t in theorems) + "\n"
    with tempfile.NamedTemporaryFile("w", suffix=".lean", dir=str(PKG), delete=False, encoding="utf-8") as tf:
        tf.write(audit_src)
        audit_path = Path(tf.name)
    try:
        r_ax = run(["lake", "env", "lean", str(audit_path)])
    finally:
        audit_path.unlink(missing_ok=True)
    ax_map: dict[str, list[str]] = {}
    for ln in r_ax["stdout"].splitlines():
        if "depends on axioms:" in ln:
            lhs, rhs = ln.split("depends on axioms:", 1)
            name = lhs.strip().strip("'")
            rhs_clean = rhs.strip().lstrip("[").rstrip("]")
            ax_list = [a.strip() for a in rhs_clean.split(",") if a.strip()]
            ax_map[name] = ax_list
        elif "does not depend on any axioms" in ln:
            name = ln.split("does not depend on any axioms", 1)[0].strip().strip("'")
            ax_map[name] = []
    forbidden = {t: [a for a in ax_map.get(t, ["MISSING"]) if a not in ALLOWED_AXIOMS] for t in theorems}
    bad_ax = {k: v for k, v in forbidden.items() if v}
    receipt["steps"]["axiom_audit"] = {
        "exit": r_ax["exit"],
        "seconds": r_ax["seconds"],
        "theorems_checked": len(ax_map),
        "axioms": ax_map,
        "violations": bad_ax,
    }
    print(f"[3/7] axiom audit ({len(ax_map)}/{len(theorems)} theorems, standard axioms only): violations={len(bad_ax)}")
    if r_ax["exit"] != 0 or bad_ax or len(ax_map) != len(theorems):
        print(r_ax["stdout"], r_ax["stderr"], bad_ax)
        return 1

    r_lc = run(["lake", "env", "leanchecker", "NonVacuity"])
    receipt["steps"]["leanchecker"] = r_lc
    print(f"[4/7] leanchecker NonVacuity: exit={r_lc['exit']} ({r_lc['seconds']}s)")
    if r_lc["exit"] != 0:
        return 1

    r_lcp = run(["lake", "env", "leanchecker-paranoid", "NonVacuity"])
    receipt["steps"]["leanchecker_paranoid"] = r_lcp
    print(f"[5/7] leanchecker-paranoid NonVacuity: exit={r_lcp['exit']} ({r_lcp['seconds']}s)")
    if r_lcp["exit"] != 0:
        return 1

    export_file = PKG / ".lake" / "NonVacuity.export"
    t0 = time.perf_counter()
    with export_file.open("w", encoding="utf-8") as ef:
        p_exp = subprocess.run(["lake", "env", "leanexport", "NonVacuity", "--", *theorems], cwd=str(PKG), env=ENV, stdout=ef, stderr=subprocess.PIPE, text=True, timeout=300)
    dt_exp = round(time.perf_counter() - t0, 3)
    if p_exp.returncode != 0:
        print("leanexport failed:", p_exp.stderr)
        return 1
    exp_bytes = export_file.stat().st_size
    try:
        r_cl = run(["lake", "env", "con-leche", "--verified", str(export_file)])
        r_cr = run(["lake", "env", "con-ron", "--verified", str(export_file)])
        nanoda_cfg = PKG / ".lake" / "nanoda_cfg.json"
        nanoda_cfg.write_text(json.dumps({
            "export_file_path": str(export_file),
            "use_stdin": False,
            "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
            "unpermitted_axiom_hard_error": True,
            "nat_extension": True,
            "string_extension": True,
            "print_success_message": True,
        }), encoding="utf-8")
        r_na = run(["lake", "env", "nanoda_bin", str(nanoda_cfg)])
        nanoda_cfg.unlink(missing_ok=True)
    finally:
        export_file.unlink(missing_ok=True)

    receipt["steps"]["leanexport_bytes"] = exp_bytes
    receipt["steps"]["leanexport_seconds"] = dt_exp
    receipt["steps"]["con_leche"] = r_cl
    receipt["steps"]["con_ron"] = r_cr
    receipt["steps"]["nanoda_bin"] = r_na
    print(f"[6a/7] con-leche --verified ({exp_bytes:,} B): exit={r_cl['exit']} ({r_cl['seconds']}s) {r_cl['stdout']}")
    print(f"[6b/7] con-ron --verified: exit={r_cr['exit']} ({r_cr['seconds']}s) {r_cr['stdout']}")
    print(f"[6c/7] nanoda_bin: exit={r_na['exit']} ({r_na['seconds']}s) {r_na['stdout'][:120]}")
    if r_cl["exit"] != 0 or r_cr["exit"] != 0 or r_na["exit"] != 0:
        return 1

    with tempfile.NamedTemporaryFile("w", suffix=".lean", dir=str(PKG), delete=False, encoding="utf-8") as tf:
        tf.write("import Challenge\ntheorem bad_tamper : False := by sorry\n")
        tamper_path = Path(tf.name)
    try:
        r_tamp = run(["lake", "env", "lean", "-DwarningAsError=true", str(tamper_path)])
    finally:
        tamper_path.unlink(missing_ok=True)
    tamper_rejected = r_tamp["exit"] != 0
    receipt["steps"]["live_negative_tamper"] = {"exit": r_tamp["exit"], "rejected": tamper_rejected}
    print(f"[7/7] live negative tamper rejection: rejected={tamper_rejected} (exit={r_tamp['exit']})")
    if not tamper_rejected:
        return 1

    receipt["all_pass"] = True
    out_json = PKG / "six_kernel_palomar_receipt.json"
    out_json.write_text(json.dumps(receipt, indent=2), encoding="utf-8")
    print(f"PALOMAR_SIX_KERNEL_AUDIT_ALL_PASS -> {out_json}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
