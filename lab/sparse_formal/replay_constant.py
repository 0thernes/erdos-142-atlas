"""Replay 555tery's constant improvement against an existing Mathlib checkout."""

import argparse
import hashlib
import os
from pathlib import Path
import subprocess
import sys
import tempfile
from urllib.request import urlopen

COMMIT = "b5741cbf519bfdd39a075be5c543ffe9eed05ffa"
SOURCE = f"https://raw.githubusercontent.com/555tery/quandle-orbit-series/{COMMIT}/lean/QuandleResearch/Proofs/Erdos142/Geometry.lean"
SOURCE_SHA256 = "35af684c9ea5c85d3d745ca10ddd6c5d94a0c643961156c769760a4a65ce1ba0"
THEOREMS = (
    "QuandleResearch.Erdos142.erdos142_cairn_target",
    "QuandleResearch.Erdos142.erdos142_leading_constant_improvement",
)
AXIOMS = "[propext, Classical.choice, Quot.sound]"
IMPORTS = (
    "Algebra.Field.ZMod", "Combinatorics.Additive.AP.Three.Defs",
    "Combinatorics.Pigeonhole", "Data.Fintype.BigOperators", "Data.Nat.Prime.Infinite",
    "Data.ZMod.Basic", "Analysis.SpecialFunctions.Log.Basic", "Analysis.Real.Sqrt",
    "Tactic.Abel", "Tactic.FieldSimp", "Tactic.GCongr", "Tactic.Linarith",
    "Tactic.NormNum", "Tactic.Positivity", "Tactic.Ring", "Tactic.IntervalCases",
)


def run(args, checkout, env=None):
    result = subprocess.run(args, cwd=checkout, env=env, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, encoding="utf-8")
    if result.returncode:
        raise RuntimeError(f"{args[0]} exited {result.returncode}\n{result.stdout}")
    return result.stdout.strip()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkout", type=Path, help="Lake project with built Mathlib")
    parser.add_argument("--source", type=Path, help="existing exact source for offline replay")
    parser.add_argument("--full-import", action="store_true",
                        help="retain the upstream umbrella import of all Mathlib")
    args = parser.parse_args()
    checkout = args.checkout.resolve()
    if args.source:
        source = args.source.read_bytes()
    else:
        with urlopen(SOURCE, timeout=60) as response:
            source = response.read()
    if hashlib.sha256(source).hexdigest() != SOURCE_SHA256:
        raise ValueError("source SHA-256 differs from the audited revision")
    print("source SHA-256", SOURCE_SHA256, flush=True)
    print(run(["lake", "env", "lean", "--version"], checkout), flush=True)
    # Obtain Lake's initialized search path before prepending the fresh module.
    with tempfile.TemporaryDirectory(prefix="erdos142-replay-") as temp:
        root = Path(temp).resolve()
        audit = root / "GeometryAudit.lean"
        commands = "".join(f"\n#print axioms {theorem}\n" for theorem in THEOREMS)
        if not args.full_import:
            header, sep, body = source.partition(b"\n")
            if header != b"import Mathlib" or not sep:
                raise ValueError("unexpected upstream import header")
            imports = "".join(f"import Mathlib.{name}\n" for name in IMPORTS)
            source = imports.encode("utf-8") + body
        print("imports:", "upstream Mathlib" if args.full_import else "16 focused modules", flush=True)
        audit.write_bytes(source + commands.encode("utf-8"))
        log = run(["lake", "env", "lean", f"--root={root}", "-o",
                   str(root / "GeometryAudit.olean"), str(audit)], checkout)
        compact = " ".join(log.split())
        for theorem in THEOREMS:
            expected = f"'{theorem}' depends on axioms: {AXIOMS}"
            if expected not in compact:
                raise ValueError(f"missing expected axiom report for {theorem}\n{log}")
            print(expected, flush=True)
        lean_path = run(["lake", "env", sys.executable, "-c",
                         "import os; print(os.environ['LEAN_PATH'])"], checkout)
        env = dict(os.environ, LEAN_PATH=str(root) + os.pathsep + lean_path)
        # elan selects the project toolchain from checkout; Lake's paths above
        # contain the matching compiled Mathlib imports.
        print(run(["leanchecker", "-v", "GeometryAudit"], checkout, env), flush=True)
        print("stock leanchecker GeometryAudit exited 0", flush=True)


if __name__ == "__main__":
    main()
