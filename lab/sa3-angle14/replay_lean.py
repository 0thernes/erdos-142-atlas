#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Compile the full Angle 14 chain, audit named declarations and run leanchecker."""
import os
from pathlib import Path
import re
import subprocess
import tempfile

BASE = Path(__file__).resolve().parent
LEAN = BASE.parents[1] / "lean"
AX = ("propext", "Classical.choice", "Quot.sound")
NAT = ("propext", "Quot.sound")
EXPECTED = {
    "Angle14.interval_upper": AX,
    "Angle14.strict_improvement": (),
    "Angle14Limit.fekete_limsup_le_ratio": NAT,
    "Angle14Limit.fekete_window_around_inf": NAT,
    "Angle14Limit.angle14_limit_le_7776_20165": AX,
    "Angle14Limit.angle14_subadditive_infimum_le": AX,
    "Angle14Limit.grid_block": AX,
    "Angle14Limit.integer_window": AX,
    "Angle14Limit.rounded_subadditive": AX,
    "Angle14Limit.rational_window": AX,
    "Angle14Limit.rational_cauchy": AX,
}


def check_reports(log):
    pattern = r"^'([^']+)' (?:depends on axioms: \[([^\]]+)\]|does not depend on any axioms)\s*$"
    reports = {}
    for name, deps in re.findall(pattern, log, re.MULTILINE):
        if name not in EXPECTED:
            continue
        if name in reports:
            raise ValueError("Duplicate report for " + name)
        reports[name] = tuple(d.strip() for d in deps.split(",")) if deps else ()
    for name, deps in EXPECTED.items():
        if reports.get(name) != deps:
            raise ValueError(f"Unexpected dependencies for {name}: {reports.get(name)}")


def main():
    version = subprocess.check_output(["lean", "--version"], cwd=LEAN, text=True)
    print(version.strip(), flush=True)
    if "version 4.35.0," not in version:
        raise RuntimeError("Use the Atlas Lean 4.35.0 toolchain")
    prefix = subprocess.check_output(["lean", "--print-prefix"], cwd=LEAN, text=True).strip()
    with tempfile.TemporaryDirectory(dir=BASE) as tmp:
        env = dict(os.environ, LEAN_PATH=tmp, LEAN_NUM_THREADS="2")
        env["PATH"] = str(Path(prefix)/"bin") + os.pathsep + env["PATH"]
        log = []
        for m in ("SAHierarchyExact", "RookFolnerSA", "Angle14", "SubadditiveLimit", "RationalWindow"):
            root = LEAN if m in ("SAHierarchyExact", "RookFolnerSA") else BASE
            src = root/(m + ".lean")
            print("Checking", m, flush=True)
            result = subprocess.run(
                ["lean", "-j2", "-s65536", "--root=" + str(root),
                 "-o", str(Path(tmp)/(m + ".olean")), str(src)],
                cwd=LEAN, env=env, text=True, encoding="utf-8", stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT)
            print(result.stdout, end="", flush=True)
            result.check_returncode()
            if "sorryAx" in result.stdout or "declaration uses 'sorry'" in result.stdout:
                raise ValueError("Unproved declaration in " + m)
            log.append(result.stdout)
        check_reports("\n".join(log))
        print("Verified all", len(EXPECTED), "named dependency reports.", flush=True)
        subprocess.run(["leanchecker", "--fresh", "RationalWindow"],
                       cwd=LEAN, env=env, check=True)
        print("Fresh kernel replay passed.", flush=True)


if __name__ == "__main__":
    main()

