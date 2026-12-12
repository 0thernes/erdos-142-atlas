"""Reproduce the finite calculations in a fresh temporary directory."""
from pathlib import Path
import argparse
import os
import re
import shutil
import subprocess as sp
import tempfile

HERE = Path(__file__).resolve().parent
REV = "56a005855ea17e0b0958f73ec801ae140b0a1679"
LEAN = "leanprover/lean4:v4.35.0"
MODULES = "Plane Lines Collinear Grid Constraints Triangle Main Quotient Rigidity Projection".split()
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
TRUST = "R7.grid_unsat._native.bv_decide.ax_1_5"


def run(cmd, work, env):
    p = sp.run(cmd, cwd=work, env=env, capture_output=True, encoding="utf8", errors="replace")
    if p.returncode:
        raise SystemExit(f"Failed {cmd} ({p.returncode})\n{p.stdout}\n{p.stderr}")
    return p.stdout.replace("\r", "").strip()


def lean(work, lib):
    lib = lib.resolve()
    if run(["git", "rev-parse", "HEAD"], lib, None) != REV:
        raise SystemExit("Expected Mathlib " + REV)
    paths = [str(d / ".lake/build/lib/lean")
             for d in [lib, *sorted((lib / ".lake/packages").iterdir())] if d.is_dir()]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(work), *paths]), LEAN_NUM_THREADS="2")
    n = 0
    for name in MODULES:
        src = HERE / (name + ".lean")
        code = src.read_text("utf8")
        if re.search(r"\b(sorry|admit|axiom|native_decide)\b", code):
            raise SystemExit("Unexpected placeholder or axiom declaration in " + name)
        shutil.copyfile(src, work / src.name)
        out = run(["lean", "+" + LEAN, "-j2", "-DwarningAsError=true",
                   "-o", name + ".olean", src.name], work, env)
        emitted = re.findall(r"'([^']+)' depends on axioms: \[([^]]+)\]", out, re.S)
        if name == "Projection":
            emitted = [(d, a) for d, a in re.findall(r"'([^']+)' (?:depends on axioms: \[([^]]+)\]|does not depend on any axioms)", out, re.S)]
        wanted = re.findall(r"^#print axioms (\S+)", code, re.M)
        if [a for a, _ in emitted] != wanted:
            raise SystemExit("Audit report mismatch in " + name + "\n" + out)
        for decl, axioms in emitted:
            deps = set(re.split(r",\s*", axioms)) if axioms else set()
            permitted = {TRUST} if name in {"Grid", "Triangle", "Main"} else set()
            if deps - ALLOWED != permitted:
                raise SystemExit(f"Unexpected trust base {decl} {deps}")
            print((decl + " " + ", ".join(sorted(deps))).rstrip(), flush=True)
            n += 1
        print("PASS", name, flush=True)
    print(f"Lean {len(MODULES)} modules, {n} axiom reports. Grid uses compiled LRAT.")


def cpp(work, native):
    for name in ["fibres", "stronger", "Projection"]:
        binary = work / (name + (".exe" if os.name == "nt" else ""))
        opts = (["-static"] if os.name == "nt" else []) + (["-march=native"] if native else [])
        run([os.environ.get("CXX", "g++"), "-std=c++20", "-O3", "-Wall", "-Wextra",
             "-Werror", "-pedantic", *opts, str(HERE / (name + ".cpp")), "-o", str(binary)], work, None)
        actual = run([str(binary)], work, None)
        expected = (HERE / (name + ".txt")).read_text("utf8").strip()
        def counts(s):
            s = "\n".join(line.rstrip() for line in s.splitlines())
            s = re.sub(r"(?m)finished, CPU [0-9.]+s", "finished", s)
            return re.sub(r"(?m)^(\d+) [0-9.]+s tested ", r"\1 tested ", s)
        if counts(actual) != counts(expected):
            raise SystemExit(f"Census mismatch {name}\n" + actual[-900:])
        print("PASS", name, "all counts agree", actual.splitlines()[-1], flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--mathlib", type=Path)
    p.add_argument("--cpp", action="store_true")
    p.add_argument("--march-native", action="store_true", help="Use the local CPU for C++ compilation.")
    opts = p.parse_args()
    if not opts.mathlib and not opts.cpp:
        p.error("specify --mathlib DIR, --cpp or both")
    with tempfile.TemporaryDirectory(prefix="r7-") as tmp:
        if opts.cpp:
            cpp(Path(tmp), opts.march_native)
        if opts.mathlib:
            lean(Path(tmp), opts.mathlib)
