"""Reproduce the angle-23 finite checks with stock Lean 4.35.0 and Python."""
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
STANDARD = {"propext", "Quot.sound", "Classical.choice"}
TARGETS = {
    "P23Doubling": ["witnesses", "arithmetic", "exact_doubling", "next_three", "separation"],
    "RothInterval59": [f"exact{n}" for n in range(51, 60)],
}


def main():
    for script in ("check_doubling.py", "extremizers.py"):
        subprocess.run([sys.executable, "-B", script], cwd=ROOT, check=True)
    lean = os.environ.get("LEAN", "lean")
    checker = os.environ.get("LEANCHECKER", "leanchecker")
    print(subprocess.check_output([lean, "--version"], text=True).strip(), flush=True)
    with TemporaryDirectory(dir=ROOT) as tmp:
        env = dict(os.environ, LEAN_PATH=tmp)
        for module, names in TARGETS.items():
            src = module + ".lean"
            shutil.copyfile(ROOT / src, Path(tmp) / src)
            result = subprocess.run(
                [lean, "-j1", "-M4608", "-DwarningAsError=true", "-o", module + ".olean", src],
                cwd=tmp, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                encoding="utf-8",
            )
            print(result.stdout, flush=True)
            result.check_returncode()
            reports = dict(re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", result.stdout))
            for name in names:
                full = ("RothInterval" if module == "RothInterval59" else module) + "." + name
                if full not in reports or set(reports[full].split(", ")) - STANDARD:
                    raise ValueError(f"Missing or unexpected axiom report for {full}")
            subprocess.run([checker, module], cwd=tmp, env=env, check=True)
            print(f"PASS {module} including kernel replay", flush=True)


if __name__ == "__main__":
    main()
