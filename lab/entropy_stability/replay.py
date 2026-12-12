"""Replay the standalone proof and exhaustive six-site comparisons."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
MODULE = "SharpAvoidance"


def run(command, cwd, env):
    result = subprocess.run(command, cwd=cwd, env=env, encoding="utf-8",
                            capture_output=True, check=False)
    if result.returncode:
        raise SystemExit(result.stdout + result.stderr)
    return result.stdout.strip()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bin", type=Path, help="Lean 4.35 bin directory")
    args = parser.parse_args()

    def tool(name):
        if args.bin is None:
            return name
        return str(args.bin.resolve() / (name + (".exe" if os.name == "nt" else "")))

    src = HERE / (MODULE + ".lean")
    text = src.read_text(encoding="utf-8")
    if re.findall(r"^import\s+(.+)$", text, re.M) != ["Std"]:
        raise SystemExit("Unexpected imports")
    if re.search(r"\b(sorry|admit|axiom|native_decide|unsafe)\b", text):
        raise SystemExit("Unexpected proof shortcut or unsafe code")
    with tempfile.TemporaryDirectory(dir=HERE) as root:
        work = Path(root)
        env = dict(os.environ, LEAN_PATH=str(work))
        local = work / src.name
        local.write_bytes(src.read_bytes())
        version = run([tool("lean"), "--version"], work, env)
        print(version)
        if "version 4.35.0," not in version:
            raise SystemExit("This replay pins Lean 4.35.0")
        reports = run([tool("lean"), "-j2", "-DwarningAsError=true", "-o",
                       MODULE + ".olean", local.name], work, env)
        seen = set()
        for line in reports.splitlines():
            match = re.fullmatch(r"'([^']+)' depends on axioms: \[(.*)\]", line.strip())
            if not match:
                raise SystemExit("Unexpected Lean output: " + line)
            names = set(match[2].split(", "))
            if names - {"propext", "Quot.sound", "Classical.choice"}:
                raise SystemExit("Unexpected dependency: " + line)
            seen.add(match[1])
        required = {"Rigidity.classification", "Rigidity.fair", "Stability.optimal_AP",
                    "Rigidity.triples_test", "HostPair.induced_edges",
                    "Stability.weighted_inverse", "Strict.equality_iff"}
        if len(seen) != text.count("#print axioms ") or not required <= seen:
            raise SystemExit("Missing theorem dependency reports")
        print(reports)
        print("Dependency reports", len(seen))
        run([tool("leanchecker"), MODULE], work, env)
        print("leanchecker PASS", MODULE)
    print(run([sys.executable, "-B", "-X", "utf8", "verify_stability.py"], HERE, os.environ))
    for f in [src.name, "verify_stability.py", "replay.py", "sharp-avoidance.tex",
              "sharp-avoidance.pdf"]:
        path = HERE / f
        if path.is_file():
            print(hashlib.sha256(path.read_bytes()).hexdigest(), f)


if __name__ == "__main__":
    main()
