"""Clean Lean replay against the pinned Mathlib checkout, followed by an axiom audit."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
PIN = "56a005855ea17e0b0958f73ec801ae140b0a1679"
MODULES = "Uniform Shifts Peak Thin Schedule Roth Limit Profile Cluster Sharp".split()
BASIS = {"propext", "Classical.choice", "Quot.sound"}


def run(cmd, cwd, env):
    p = subprocess.run(cmd, cwd=cwd, env=env, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, encoding="utf8")
    if p.returncode or re.search(r"(?mi)\b(warning|error):", p.stdout):
        raise RuntimeError(f"{cmd} exited {p.returncode}\n{p.stdout}")
    return p.stdout.strip()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mathlib", type=Path, help="built Mathlib 4 checkout")
    parser.add_argument("--lean", default="lean", help="path to the Lean 4.35.0 binary")
    args = parser.parse_args()
    lib = args.mathlib.resolve()
    env = dict(os.environ, LEAN_NUM_THREADS="1", PYTHONDONTWRITEBYTECODE="1")
    if run(["git", "rev-parse", "HEAD"], lib, env) != PIN:
        raise RuntimeError("Check the Mathlib revision")
    if run(["git", "status", "--porcelain", "--untracked-files=no"], lib, env):
        raise RuntimeError("Tracked files differ from the pinned Mathlib checkout")
    version = run([args.lean, "--version"], lib, env)
    if not re.search(r"version 4\.35\.0(?:\s|,|\))", version):
        raise RuntimeError(version)
    print("Lean 4.35.0 / Mathlib", PIN)
    finite = run([sys.executable, "-I", "-B", "-X", "utf8", "check.py"], ROOT, env)
    if finite != (ROOT / "finite.txt").read_text(encoding="utf8").strip():
        raise RuntimeError("Independent enumeration disagrees with finite.txt")
    print(finite)
    libs = [lib, *sorted(p for p in (lib / ".lake/packages").iterdir() if p.is_dir())]
    paths = [str(d / ".lake/build/lib/lean") for d in libs]
    with tempfile.TemporaryDirectory(dir=ROOT) as tmp:
        env.update(LEAN_PATH=os.pathsep.join([tmp] + paths), TEMP=tmp, TMP=tmp)
        names = []
        for m in MODULES:
            file = m + ".lean"
            data = (ROOT / file).read_bytes()
            code = data.decode("utf8")
            if re.search(r"\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern)\b", code):
                raise ValueError(f"Inspect {file}")
            prefix = "Uniform." if m in {"Uniform", "Sharp"} else "Peak."
            public = re.findall(r"^theorem\s+([\w'.]+)", code, re.M)
            if not public:
                raise ValueError(file)
            names.extend(prefix + name for name in public)
            (Path(tmp) / file).write_bytes(data)
            run([args.lean, "-j1", "-o", m + ".olean", file], tmp, env)
            print(hashlib.sha256(data).hexdigest(), file, len(public), flush=True)
        audit = "".join(f"import {m}\n" for m in MODULES)
        audit += "".join(f"#print axioms {name}\n" for name in names)
        (Path(tmp) / "Inspect.lean").write_text(audit, encoding="utf8")
        out = run([args.lean, "-j1", "Inspect.lean"], tmp, env)
        for name in names:
            row = re.search("'" + re.escape(name) +
                            r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", out)
            if not row or (row[1] and set(row[1].split(", ")) - BASIS):
                raise RuntimeError(name + "\n" + out)
        print(out)
        print(f"PASS {len(names)} public theorem declarations in {len(MODULES)} modules")


if __name__ == "__main__":
    main()
