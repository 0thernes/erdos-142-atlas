"""Build the finite theorem from the checked-in raw sources in a fresh directory."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
IMPORTS = (
    "lean/Erdos142Core", "lean/IntervalMaximum", "lean/IntervalLaws",
    "lean/Order64Abelian", "lean/LeanLRAT", "lab/atlas_review_20261130/CutoffDensity",
    "lean/CutoffWindow", "lean/CertificateGap", "lean/Cutoff22Induction",
    "lab/cutoff22-future/BlockInduction", "lab/cutoff22-future/Compression",
    "lean/Cutoff23Plateau", "lean/Cutoff27Period35", "lean/Cutoff27Period54",
)
LOCAL = ("Cap27", "Cap27Witness", "Cycle54Parity", "Cycle54Formula", "Cycle54Bridge",
         "Cycle54Blocks", "Cycle54Tail12", "Cycle54Tail15", "Cycle54Tail8",
         "Cycle54Exact", "Cycle54Boundary")
EXPECTED = ("'Cycle54.boundaries' depends on axioms: "
            "[propext, Classical.choice, Quot.sound]")


def main(atlas):
    atlas = atlas.resolve(strict=True)
    env = os.environ.copy()
    env["ELAN_TOOLCHAIN"] = (atlas / "lean/lean-toolchain").read_text().strip()
    subprocess.run([sys.executable, "-B", str(HERE / "check_trace.py")], check=True)
    subprocess.run([sys.executable, "-B", str(HERE / "check_boundary.py")], check=True)
    subprocess.run(["lean", "--version"], cwd=atlas/"lean", env=env, check=True)
    with tempfile.TemporaryDirectory(prefix="cycle54-") as output:
        env["LEAN_PATH"] = output
        sources = [atlas / (module + ".lean") for module in IMPORTS]
        sources.extend(HERE / (module + ".lean") for module in LOCAL)
        for source in sources:
            print("Building", source.name, flush=True)
            target = Path(output) / (source.stem + ".olean")
            result = subprocess.run(
                ["lean", "-j1", "-s65536", "-o", str(target), source.name],
                cwd=source.parent, env=env, stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT, text=True, encoding="utf8",
            )
            print(result.stdout, end="", flush=True)
            result.check_returncode()
        if EXPECTED not in result.stdout.splitlines():
            raise ValueError("unexpected or missing axiom report for boundaries")
        print("Verified Cycle54.boundaries")


if __name__ == "__main__":
    main(Path(sys.argv[1]) if len(sys.argv) > 1 else HERE.parents[2])
