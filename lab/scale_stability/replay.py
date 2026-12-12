"""Clean Lean 4.35.0 build, dependency audit, kernel replay and finite tests."""
from pathlib import Path
import os
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
MODULES = ("Extremal", "Dyadic", "Decay", "Variation", "Bridge", "Equivalence",
           "Packing", "Five", "Outer", "FiveTransfer", "Inner", "Bound")
PIN = "+leanprover/lean4:v4.35.0"
PERMITTED = {"propext", "Classical.choice", "Quot.sound"}
REQUIRED = {"Five.five_bound", "Five.noFive", "Five.localLift", "Five.outer", "Five.inner",
            "Stability.budget", "Stability.reverse_budget", "Stability.slow_iff_stable",
            "Stability.converse", "Stability.criterion", "Dyadic.slow_iff_vanishes"}


def execute(args, cwd, env):
    result = subprocess.run(args, cwd=cwd, env=env, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, encoding="utf-8")
    if result.returncode:
        print(result.stdout)
        result.check_returncode()
    return result.stdout


def build():
    reports = {}
    with TemporaryDirectory(dir=ROOT) as tmp:
        path = Path(tmp)
        env = dict(os.environ, LEAN_PATH=tmp, PYTHONUTF8="1")
        version = execute(["lean", PIN, "--version"], path, env)
        if "version 4.35.0" not in version:
            raise ValueError(version)
        # Use only the listed source files, even in a directory with stale builds.
        for name in MODULES:
            src = name + ".lean"
            data = (ROOT / src).read_bytes()
            if re.search(rb"\b(sorry|admit|axiom|native_decide|unsafe)\b", data):
                raise ValueError(src)
            (path / src).write_bytes(data)
            out = execute(["lean", PIN, "-DwarningAsError=true", "-o", name + ".olean", src],
                          path, env)
            for thm, axioms in re.findall(r"'([^']+)' depends on axioms: \[([^\]]+)\]", out):
                deps = set(axioms.split(", "))
                if not deps <= PERMITTED or thm in reports:
                    raise ValueError((thm, deps))
                reports[thm] = sorted(deps)
            print("checked", src, flush=True)
        if REQUIRED - reports.keys() or len(reports) != 35:
            raise ValueError(("incomplete dependency reports", sorted(reports)))
        lines = [name + "  " + ", ".join(reports[name]) for name in sorted(reports)]
        audit = "\n".join(lines) + "\n"
        if "--write" in sys.argv:
            (ROOT / "axioms.txt").write_bytes(audit.encode())
        elif audit != (ROOT / "axioms.txt").read_text(encoding="utf-8"):
            raise ValueError("dependency reports changed")
        execute(["leanchecker", PIN, *MODULES], path, env)
        print(f"leanchecker passed for {len(MODULES)} files with {len(reports)} dependency reports.")
        for name in ("check_five.py", "optimal_five.py", "check_scales.py"):
            print(execute([sys.executable, "-B", str(ROOT / name)], path, env), end="")


if __name__ == "__main__":
    build()
