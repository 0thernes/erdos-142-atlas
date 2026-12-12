"""Replay the affine rate bound in a clean output directory."""
from pathlib import Path
import argparse
import os
import re
import subprocess
import tempfile
import time

HERE = Path(__file__).resolve().parent
PIN = "56a005855ea17e0b0958f73ec801ae140b0a1679"
MODULES = ['Tight', 'Iteration', 'IntegratedTight', 'Setup', 'MixtureTight', 'Suffix', 'Layers', 'Shape', 'Operator', 'Notch', 'Budget', 'Mass', 'Feedback', 'Contraction', 'Ceiling']
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("packages", type=Path, help="Parent of Mathlib and its built dependencies")
    cli.add_argument("--lean", default="lean")
    args = cli.parse_args()
    pkg = args.packages.resolve()
    version = subprocess.check_output([args.lean, "--version"], text=True).strip()
    revision = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=pkg/"mathlib",
                                       text=True).strip()
    if "version 4.35.0," not in version or revision != PIN:
        raise SystemExit(f"Unexpected Lean or Mathlib version: {version}, {revision}")
    print(version, "Mathlib", revision, sep="\n", flush=True)
    libs = [p/".lake/build/lib/lean" for p in sorted(pkg.iterdir()) if p.is_dir()]
    checks = 0
    with tempfile.TemporaryDirectory() as tmp:
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([tmp, *map(str, libs)]))
        for mod in MODULES:
            src = (HERE/(mod+".lean")).read_text(encoding="utf8")
            expected = re.findall(r"^#print axioms (\S+)", src, flags=re.M)
            if not expected or re.search(r"\b(sorry|admit|native_decide|axiom)\b", src):
                raise SystemExit(f"Check declarations and axiom reports in {mod}")
            cmd = [args.lean, "-j1", "-DwarningAsError=true", "-o",
                   str(Path(tmp)/(mod+".olean")), mod+".lean"]
            for attempt in range(12):
                proc = subprocess.run(cmd, cwd=HERE, capture_output=True, encoding="utf8", env=env)
                # On Windows, memory mapping a dependency can fail transiently.
                output = proc.stdout + proc.stderr
                if (not proc.returncode or "failed to read file" not in output
                        or attempt == 11):
                    break
                print(f"Retrying {mod} after a dependency read error", flush=True)
                time.sleep(5)
            print(proc.stdout, end="", flush=True)
            if proc.stderr:
                print(proc.stderr, end="", flush=True)
            proc.check_returncode()
            groups = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", proc.stdout)
            count = len(groups) + proc.stdout.count("does not depend on any axioms")
            if count != len(expected):
                raise SystemExit(f"Missing axiom report for {mod}")
            for group in groups:
                if {a.strip() for a in group.split(",")} - ALLOWED:
                    raise SystemExit(f"Unexpected axiom dependency in {mod}")
            checks += count
    print(f"PASS {len(MODULES)} modules, {checks} axiom reports")


if __name__ == "__main__":
    main()
