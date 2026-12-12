"""Replay the standard-library frontier proofs and a falsified walk claim in Lean."""
import os
import re
import subprocess
import tempfile
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
COMPILER = ["lean", "+leanprover/lean4:v4.35.0", "-DwarningAsError=true"]
SOURCES = (
    "lab/adjacent_windows/Windows.lean",
    "lab/adjacent_windows/Switch.lean",
    "lab/sparse_formal/LocalWindows.lean",
    "lab/sparse_formal/OneThreeDensity.lean",
    "lab/atlas_review_20261130/CutoffDensity.lean",
    "lab/comb042_replay/ReturnCone.lean",
    "lab/astra_heisenberg/FiveTerm.lean",
    "lab/astra_heisenberg/CosetCounterexample.lean",
    "lab/astra_heisenberg/CosetRelaxation.lean",
    "lab/astra_heisenberg/FiveTermIncrements.lean",
    "lab/atlas_review_20261130/CyclicDensity.lean",
)
STANDARD_AXIOMS = {"propext", "Quot.sound", "Classical.choice"}


def replay():
    scratch = ROOT / ".tmp"
    scratch.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="frontier-lean-", dir=scratch) as tmp:
        # These modules use only the pinned compiler's Std and modules built here.
        env = {**os.environ, "LEAN_PATH": tmp}
        for relative in SOURCES:
            source = ROOT / relative
            out = Path(tmp) / source.with_suffix(".olean").name
            result = subprocess.run([*COMPILER, "-o", str(out), source.name],
                                    cwd=source.parent, env=env, text=True,
                                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                    encoding="utf-8", errors="replace")
            print(result.stdout, end="", flush=True)
            result.check_returncode()
            audit = [line for line in result.stdout.splitlines()
                     if "depends on axioms:" in line or "does not depend on any axioms" in line]
            if not audit:
                raise ValueError(f"No declaration axiom report from {relative}")
            for line in audit:
                if "depends on axioms:" in line:
                    match = re.fullmatch(r".* depends on axioms: \[([^\]]*)\]", line)
                    if not match or set(match[1].split(", ")) - STANDARD_AXIOMS:
                        raise ValueError(f"Unexpected axiom report from {relative}: {line}")

        tamper = Path(tmp) / "BadReturn.lean"
        tamper.write_text("import ReturnCone\n"
                          "example : Comb042.returnNumerator (fun x => decide (x = 2)) 4 = 4 "
                          ":= by decide\n", encoding="utf-8")
        bad = subprocess.run([*COMPILER, tamper.name], cwd=tmp, env=env, text=True,
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                             encoding="utf-8", errors="replace")
        if bad.returncode == 0 or "is false" not in bad.stdout:
            raise ValueError(f"Expected Lean to reject the incorrect numerator.\n{bad.stdout}")
        print(f"Checked {len(SOURCES)} modules. Lean rejected the incorrect return numerator.")


if __name__ == "__main__":
    replay()
