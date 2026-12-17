"""Rebuild the AG(3,5) encoding supplement from source with Lean 4.35.0.

Run from lab/h5_five with python -B replay_encoding.py. All outputs are temporary.
The receipt comparison checks CNF fingerprints. LRAT streams are a separate input.
"""
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import os
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parent


def main():
    with TemporaryDirectory(prefix="encoding-") as tmp:
        work = Path(tmp)
        env = dict(os.environ, LEAN_PATH=str(work), LEAN_NUM_THREADS="1")
        # Resolve the pinned toolchain via the working directory for elan users.
        shutil.copyfile(ROOT / "lean-toolchain", work / "lean-toolchain")

        def run(*args):
            result = subprocess.run(args, cwd=work, env=env, check=True, stdout=subprocess.PIPE)
            return result.stdout.decode("utf-8").replace("\r\n", "\n")

        version = run("lean", "--version")
        if "version 4.35.0," not in version:
            raise RuntimeError(version)
        print(version.strip(), flush=True)
        modules = ("Counter", "Placement", "Sections", "Residual", "OrbitCover5Data", "ExportPairs")
        for name in modules:
            src = name + ".lean"
            shutil.copyfile(ROOT / src, work / src)
            print(name, flush=True)
            log = run("lean", "-j1", "-DwarningAsError=true", "-o", name+".olean", src)
            if any(token in log for token in ("sorryAx", "ofReduceBool", "ofReduceNat")):
                raise RuntimeError(log)
            print(log, end="", flush=True)
        # Residual imports Sections, Counter and Placement transitively.
        print(run("leanchecker", *modules[:4]), end="", flush=True)
        print("Four module replays passed. To include standard library dependencies,",
              "use leanchecker --fresh Residual after compiling locally.", flush=True)
        pairs = work / "pairs.txt"
        pairs.write_text(run("lean", "-j1", "--run", "ExportPairs.lean"), encoding="ascii", newline="\n")
        outcome = json.loads(run(sys.executable, "-B", str(ROOT / "audit_h5.py"),
                                 str(ROOT), "--lean-pairs", str(pairs), "--controls"))
        expected = json.loads((ROOT / "encoding-checks.json").read_text(encoding="utf-8"))
        if outcome != expected:
            raise ValueError("receipt reconstruction differs from encoding-checks.json")
        print("Matched", outcome["pair_classes"], "Lean pairs and",
              outcome["cnf_prefix_matches"], "CNF prefixes.")
        print("Rejected", len(outcome["negative_controls_rejected"]),
              "negative controls. No LRAT proofs replayed.")


if __name__ == "__main__":
    main()
