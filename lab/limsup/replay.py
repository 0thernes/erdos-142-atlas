# SPDX-License-Identifier: Apache-2.0
"""Compile the six modules from source, check printed dependencies and replay the kernel."""
from __future__ import annotations

import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile


HERE = Path(__file__).resolve().parent
PIN = "56a005855ea17e0b0958f73ec801ae140b0a1679"
TOOLCHAIN = "leanprover/lean4:v4.35.0"
SOURCES = (
    "period_transfer/PeriodTransfer.lean",
    "fibre_growth/Exact.lean",
    "finite_windows/Run.lean",
    "finite_windows/Density.lean",
    "finite_windows/Finite.lean",
)
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mathlib", type=Path, help="Mathlib Git root with compiled oleans")
    parser.add_argument("--lab", type=Path, default=HERE.parent, help="root containing the prerequisite studies")
    args = parser.parse_args()
    ml = args.mathlib.resolve()
    lab = args.lab.resolve()
    if (ml / "lean-toolchain").read_text(encoding="utf-8").strip() != TOOLCHAIN:
        raise SystemExit("Expected Lean 4.35.0")
    pkg = ml / ".lake/packages"
    if not pkg.is_dir():
        # A package of a larger Lake project has its dependencies as siblings.
        pkg = ml.parent
    if not (pkg / "batteries").is_dir():
        raise SystemExit("Expected Mathlib dependencies under .lake/packages or alongside Mathlib")
    libs = [p / ".lake/build/lib/lean" for p in [ml, *sorted(pkg.iterdir())]
            if (p / ".lake/build/lib/lean").is_dir()]
    libs = list(dict.fromkeys(libs))
    if not (ml / ".lake/build/lib/lean/Mathlib/Topology/Order/LiminfLimsup.olean").exists():
        raise SystemExit("Build Mathlib or restore its cache first")
    sources = [lab / part for part in SOURCES] + [HERE / "Limsup.lean"]
    with tempfile.TemporaryDirectory(dir=HERE) as td:
        work = Path(td)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [work, *libs])),
                   ELAN_TOOLCHAIN=TOOLCHAIN, LEAN_NUM_THREADS="1",
                   GIT_OPTIONAL_LOCKS="0", TMP=td, TEMP=td, TMPDIR=td)

        def run(*cmd: str | Path) -> str:
            cp = subprocess.run(cmd, cwd=work, env=env, capture_output=True, encoding="utf-8")
            if cp.returncode != 0:
                raise SystemExit(cp.stdout + cp.stderr)
            return (cp.stdout + cp.stderr).strip()

        if run("git", "-C", ml, "rev-parse", "HEAD") != PIN:
            raise SystemExit("Expected Mathlib " + PIN)
        if run("git", "-C", ml, "status", "--porcelain", "--untracked-files=no"):
            raise SystemExit("Mathlib has tracked changes")
        lean = Path(run("elan", "which", "lean"))
        checker = lean.with_name("leanchecker" + lean.suffix)
        print(run(lean, "--version"), flush=True)
        print("Mathlib", PIN, flush=True)
        reports = 0
        for src in sources:
            shutil.copyfile(src, work / src.name)
            raw = (work / src.name).read_bytes()
            print("sha256", hashlib.sha256(raw).hexdigest(), src.name, flush=True)
            source = raw.decode("utf-8")
            if re.search(r"\b(?:axiom|sorry|admit|unsafe|native_decide)\b", source):
                raise SystemExit("Forbidden construct in " + src.name)
            expected = re.findall(r"^#print axioms (\S+)", source, re.MULTILINE)
            output = run(lean, "-j1", "-DwarningAsError=true", "-o", src.stem + ".olean", src.name)
            seen = []
            for line in output.splitlines():
                match = re.fullmatch(r"'PeriodTransfer\.(\w+)' depends on axioms: \[([^\]]*)\]", line)
                if not match or not set(match[2].split(", ")) <= ALLOWED:
                    raise SystemExit("Unexpected dependency report " + line)
                seen.append(match[1])
            if not expected or expected != seen:
                raise SystemExit("Missing declaration report for " + src.name)
            print(output, flush=True)
            reports += len(seen)
            run(checker, src.stem)
            print("leanchecker passed", src.stem, flush=True)
        print("checked", len(sources), "modules and", reports, "dependency reports")


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    main()
