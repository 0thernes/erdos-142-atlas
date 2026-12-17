"""Rebuild source modules, verify dependency reports and kernel replay, run finite controls."""
from pathlib import Path
import argparse
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PIN = "56a005855ea17e0b0958f73ec801ae140b0a1679"
TOOL = "leanprover/lean4:v4.35.0"
ALLOWED = {"propext", "Quot.sound", "Classical.choice"}
MODULES = {
    "StrictProduct": ["strict_cube"],
    "MissingFibre": ["fibre_growth"],
    "MatchingPair": [],
    "TwoFibres": [],
}


def run(command, path, env):
    job = subprocess.run(command, cwd=path, env=env, capture_output=True,
                         encoding="utf-8", errors="replace")
    if job.returncode:
        raise SystemExit(job.stdout + job.stderr)
    return (job.stdout + job.stderr).strip()


def mathlib_dirs(root, env):
    if not (root / ".lake/build/lib/lean").is_dir():
        raise SystemExit("Point to a compiled Mathlib v4.35.0 checkout")
    if (root / ".git").exists():
        if run(["git", "rev-parse", "HEAD"], root, env) != PIN:
            raise SystemExit("Expected Mathlib revision " + PIN)
        if run(["git", "status", "--porcelain", "--untracked-files=no"], root, env):
            raise SystemExit("Mathlib has local tracked changes")
        print("Mathlib Git revision", PIN)
    else:
        manifest = root.parents[2] / "lake-manifest.json"
        packages = json.loads(manifest.read_text(encoding="utf-8"))["packages"]
        if not any(p["name"] == "mathlib" and p["rev"] == PIN for p in packages):
            raise SystemExit("Missing or incompatible Mathlib lock entry")
        print("Mathlib dependency lock", PIN, "(cached build without .git)")
    roots = [root / ".lake/packages"]
    if root.parent.name == "packages":
        roots.append(root.parent)
    libs = [root / ".lake/build/lib/lean"]
    for folder in roots:
        if folder.is_dir():
            libs.extend(d / ".lake/build/lib/lean" for d in sorted(folder.iterdir()) if d != root)
    return [str(p) for p in libs if p.is_dir()]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("mathlib", type=Path)
    parser.add_argument("--lab", type=Path, default=HERE.parent)
    args = parser.parse_args()
    env = dict(os.environ, LEAN_NUM_THREADS="2", PYTHONUTF8="1", ELAN_TOOLCHAIN=TOOL,
               GIT_OPTIONAL_LOCKS="0")
    libs = mathlib_dirs(args.mathlib.resolve(), env)
    lean = Path(run(["elan", "which", "lean"], HERE, env))
    checker = lean.with_name("leanchecker" + lean.suffix)
    print(run([lean, "--version"], HERE, env), flush=True)
    with tempfile.TemporaryDirectory(dir=HERE) as td:
        env.update(LEAN_PATH=os.pathsep.join([td, *libs]), TEMP=td, TMP=td, TMPDIR=td)
        for mod, folders in MODULES.items():
            folder = args.lab / folders[0] if folders else HERE
            src = mod + ".lean"
            shutil.copyfile(folder / src, Path(td) / src)
            source = (Path(td) / src).read_text(encoding="utf-8")
            if re.search(r"\b(?:axiom|sorry|admit|native_decide|unsafe|sorryAx)\b", source):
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
        print(run([sys.executable, "-I", "-B", "check_two.py"], HERE, env), flush=True)


if __name__ == "__main__":
    main()
