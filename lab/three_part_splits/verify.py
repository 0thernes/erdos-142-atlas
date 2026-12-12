"""Rebuild the three-part estimate from source. No cached local oleans."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PIN = "56a005855ea17e0b0958f73ec801ae140b0a1679"
BASE = ("Extremal RampCriterion Cuts Curvature Envelopes Sampling Blocks "
        "Interval LogBudget Moment EverySplit Energy").split()
PROOFS = "Gluing Three LogStep Charge Ratios BlockSeven SmallSide Pair Endpoint".split()
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def need(ok, reason):
    if not ok:
        raise RuntimeError(reason)


def run(args, cwd, env):
    p = subprocess.run(args, cwd=cwd, env=env, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, encoding="utf8")
    need(p.returncode == 0, p.stdout or f"{args[0]} exited with {p.returncode}")
    return p.stdout


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mathlib", type=Path, required=True)
    parser.add_argument("--base", type=Path, default=HERE.parent/"dyadic_splits")
    args = parser.parse_args()
    env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1", PYTHONUTF8="1",
               ELAN_TOOLCHAIN="leanprover/lean4:v4.35.0")
    lib = args.mathlib.resolve()
    need(run(["git", "rev-parse", "HEAD"], lib, env).strip() == PIN, "Mathlib revision")
    need(not run(["git", "status", "--porcelain", "--untracked-files=no"], lib, env),
         "Mathlib has tracked edits")
    need("version 4.35.0," in run(["lean", "--version"], HERE, env), "Lean version")
    print("Lean 4.35.0 / Mathlib", PIN, flush=True)
    with tempfile.TemporaryDirectory(prefix="three-") as path:
        work = Path(path).resolve()
        paths = [work] + [p/".lake/build/lib/lean" for p in
                          [lib, *sorted((lib/".lake/packages").iterdir())]]
        env["LEAN_PATH"] = os.pathsep.join(str(p) for p in paths if p.is_dir())
        env["LEAN_SRC_PATH"] = str(work)
        names = set()
        for name in BASE + PROOFS:
            source = name + ".lean"
            raw = ((args.base if name in BASE else HERE)/source).read_bytes().replace(b"\r\n", b"\n")
            code = raw.decode()
            # RampCriterion discusses growth axioms in a documentation comment.
            need(not re.search(r"\b(?:sorry|admit|native_decide|unsafe|implemented_by|extern)\b"
                               r"|(?m:^\s*(?:(?:private|protected)\s+)?axiom\s)",
                               code), "unapproved declaration in " + source)
            (work/source).write_bytes(raw)
            out = run(["lean", "-j1", "-s65536", "-DwarningAsError=true",
                       "-o", name + ".olean", source], work, env)
            audits = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", out)
            audits += [(n, "") for n in re.findall(r"'([^']+)' does not depend on any axioms", out)]
            need(audits and len(audits) == code.count("#print axioms") and "sorryAx" not in out,
                 "missing or invalid dependencies " + out)
            for theorem, deps in audits:
                need(not deps or set(deps.split(", ")) <= ALLOWED, theorem + ": " + deps)
                need(theorem not in names, "duplicate " + theorem)
                names.add(theorem)
            print(source, hashlib.sha256(raw).hexdigest(), flush=True)
            print(out.strip(), flush=True)
        need({"Triple.improved", "Triple.issue_two", "Triple.sharp_linear",
              "Triple.small_side_pair", "Triple.recurrence"} <= names, "missing target")
        for script in [args.base/"Finite.py", HERE/"check.py"]:
            print(run([sys.executable, "-B", str(script.resolve())], work, env).strip())
        print(f"PASS | {len(BASE)} prerequisite modules | {len(PROOFS)} new modules | "
              f"{len(names)} distinct dependency reports")


if __name__ == "__main__":
    main()
