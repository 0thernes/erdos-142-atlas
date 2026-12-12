"""Rebuild and recheck all ten modules and reproduce the finite projection tests."""
from pathlib import Path
import os
import re
import subprocess
import sys
from tempfile import TemporaryDirectory
from shutil import copyfile

HERE = Path(__file__).resolve().parent
PIN = "56a005855ea17e0b0958f73ec801ae140b0a1679"
TOOL = "+leanprover/lean4:v4.35.0"
MODS = ["StrictProduct", "Capacity", "Rate", "SharpPlane", "MissingFibre", "Box", "Amplify", "CubeBounds",
        "PeriodTransfer", "Exact"]
ALLOWED = {"propext", "Quot.sound", "Classical.choice"}


def run(command, path, env):
    job = subprocess.run(command, cwd=path, env=env, capture_output=True,
                         encoding="utf-8", errors="replace")
    if job.returncode:
        raise SystemExit(job.stdout + job.stderr)
    return (job.stdout + job.stderr).strip()


def main(mathlib):
    root = mathlib.resolve()
    env = dict(os.environ, LEAN_NUM_THREADS="2", PYTHONUTF8="1")
    if run(["git", "rev-parse", "HEAD"], root, env) != PIN:
        raise SystemExit("Expected Mathlib revision " + PIN)
    if run(["git", "status", "--porcelain", "--untracked-files=no"], root, env):
        raise SystemExit("Mathlib has local tracked changes")
    libs = [str(p / ".lake/build/lib/lean") for p in
            [root, *sorted((root / ".lake/packages").iterdir())] if p.is_dir()]
    env.update(ELAN_TOOLCHAIN=TOOL[1:])
    lean = Path(run(["elan", "which", "lean"], HERE, env))
    checker = lean.with_name("leanchecker" + lean.suffix)
    print(run([lean, "--version"], HERE, env), flush=True)
    print("Mathlib", PIN, flush=True)
    with TemporaryDirectory(dir=HERE) as td:
        env.update(LEAN_PATH=os.pathsep.join([td, *libs]), TEMP=td, TMP=td, TMPDIR=td)
        for mod in MODS:
            src = mod + ".lean"
            folder = HERE
            if mod in ("StrictProduct", "Capacity", "Rate", "SharpPlane"):
                folder = HERE.parent / "strict_cube"
            if mod == "PeriodTransfer":
                folder = HERE.parent / "period_transfer"
            copyfile(folder / src, Path(td) / src)
            source = (folder / src).read_text(encoding="utf-8")
            if re.search(r"\b(?:axiom|sorry|admit|native_decide|unsafe)\b", source):
                raise SystemExit("Unexpected declaration or proof escape in " + src)
            expected = re.findall(r"^#print axioms (\S+)", source, re.MULTILINE)
            report = run([lean, "-j2", "-DwarningAsError=true", "-o", mod + ".olean", src], td, env)
            seen = []
            for line in report.splitlines():
                match = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]", line)
                if not match or not set(match[2].split(", ")) <= ALLOWED:
                    raise SystemExit("Unexpected axiom report " + line)
                seen.append(match[1].split(".")[-1])
            if seen != [s.split(".")[-1] for s in expected] or not seen:
                raise SystemExit("Axiom report mismatch in " + src)
            print(report, flush=True)
            run([checker, mod], td, env)
            print("leanchecker passed", mod, flush=True)
        result = run([sys.executable, "-I", "-B", "check_fibres.py"], HERE, env)
        if result != (HERE / "fibres.jsonl").read_text(encoding="utf-8").strip():
            raise SystemExit("Projection test differs from committed data")
        print(result.splitlines()[-1])


if __name__ == "__main__":
    main(Path(sys.argv[1]))
