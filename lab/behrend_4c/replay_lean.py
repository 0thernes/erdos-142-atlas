# SPDX-License-Identifier: Apache-2.0
"""Check the standalone Mathlib development, one file at a time."""
from pathlib import Path
import argparse
import os
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
MODULES = [
    "LogSeries", "NotchHeight", "GreenWolfMeasure", "GreenWolfTorus",
    "GreenWolfProduct", "Asymptotic", "GreenWolfAsymptotic",
    "GreenWolfHalfCircle", "TowerLimit",
]
PIN = "56a005855ea17e0b0958f73ec801ae140b0a1679"
ALLOWED = {"propext", "choice", "Classical.choice", "Quot.sound"}


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("packages", type=Path, help="Path to the project's .lake/packages directory")
    cli.add_argument("--lean", default="lean", help="Lean 4.35.0 executable")
    args = cli.parse_args()
    pkg = args.packages.resolve()
    rev = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=pkg/"mathlib", text=True)
    if rev.strip() != PIN:
        raise SystemExit("Expected mathlib revision " + PIN)
    version = subprocess.check_output([args.lean, "--version"], text=True)
    if "version 4.35.0," not in version:
        raise SystemExit(version)
    print(version.strip())
    libs = [p/".lake/build/lib/lean" for p in sorted(pkg.iterdir()) if p.is_dir()]
    with tempfile.TemporaryDirectory() as tmp:
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([tmp, *map(str, libs)]))
        for mod in MODULES:
            src = HERE/(mod+".lean")
            expected = src.read_text(encoding="utf8").count("#print axioms ")
            cmd = [args.lean, "-j1", "-o", str(Path(tmp)/(mod+".olean")), src.name]
            res = subprocess.run(cmd, cwd=HERE, env=env, capture_output=True, encoding="utf8")
            print(res.stdout, end="")
            if res.stderr:
                print(res.stderr, end="")
            res.check_returncode()
            groups = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", res.stdout)
            if len(groups) + res.stdout.count("does not depend on any axioms") != expected or not expected:
                raise SystemExit("Missing axiom report in " + src.name)
            for group in groups:
                if not {a.strip() for a in group.split(",")} <= ALLOWED:
                    raise SystemExit("Unexpected axiom dependency in " + src.name)


if __name__ == "__main__":
    main()
