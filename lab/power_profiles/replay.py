"""Replay the six modules with elan and the Python challenges, using no cached project objects."""
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
PIN = "+leanprover/lean4:v4.35.0"
TARGETS = {
    "Windows": ("AdjacentWindows", "positive subadd mono density transfer bad_cell power_windows"),
    "Fusion": ("PowerFusion", "diagonal fusion"),
    "Profile": ("PowerFusion", "low_back low_refine settled_refinable joint_profile exclusive jump common_windows"),
    "Transition": ("AdjacentTransition", "bridge ordered dichotomy"),
    "Drift": ("Drift", "bridge ordered dichotomy"),
    "Mass": ("ProfileMass", "finite_mass"),
}
FORBIDDEN = re.compile(r"\b(sorry|admit|axiom|axioms?_\w+|native_decide|unsafe|extern|implemented_by)\b")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def check(ok, problem):
    if not ok:
        raise RuntimeError(problem)


def source(module):
    filename = module + ".lean"
    if module != "Windows":
        return ROOT / filename
    candidates = [ROOT.parent / "adjacent_windows" / filename, ROOT / filename,
                  ROOT.parent / "atlas" / "lab" / "adjacent_windows" / filename]
    available = [p for p in candidates if p.is_file()]
    check(available, "Missing the adjacent_windows dependency")
    check(len({p.read_bytes().replace(b"\r\n", b"\n") for p in available}) == 1,
          "Conflicting Windows.lean sources")
    return available[0]


def replay():
    with tempfile.TemporaryDirectory(dir=ROOT) as tmp:
        work = Path(tmp)
        env = dict(os.environ, LEAN_PATH=tmp, LEAN_SRC_PATH=tmp)

        def run(tool, *args, negative=False):
            proc = subprocess.run([tool, PIN, *args], cwd=tmp, env=env,
                                  stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                  encoding="utf-8", errors="replace")
            if negative:
                check(proc.returncode != 0 and "decide" in proc.stdout and "false" in proc.stdout,
                      "Expected a rejected false inequality, got " + proc.stdout)
            else:
                check(proc.returncode == 0, proc.stdout)
            return proc.stdout

        print(run("lean", "--version").strip())
        names = []
        for module, (namespace, targets) in TARGETS.items():
            raw = source(module).read_bytes().replace(b"\r\n", b"\n")
            banned = FORBIDDEN.findall(raw.decode("utf-8"))
            check(not banned, (module, banned))
            filename = module + ".lean"
            (work / filename).write_bytes(raw)
            run("lean", "-DwarningAsError=true", "-o", module + ".olean", filename)
            print("compiled", filename, "sha256(LF)", hashlib.sha256(raw).hexdigest())
            names.extend(namespace + "." + item for item in targets.split())
        audit = "".join("import " + m + "\n" for m in TARGETS)
        audit += "".join("#print axioms " + name + "\n" for name in names)
        (work / "Audit.lean").write_bytes(audit.encode("utf-8"))
        lines = run("lean", "-DwarningAsError=true", "Audit.lean").splitlines()
        for name in names:
            prefix = "'" + name + "' depends on axioms: ["
            rows = [s for s in lines if s.startswith(prefix) and s.endswith("]")]
            if "'" + name + "' does not depend on any axioms" in lines:
                print(name, "[]")
                continue
            check(len(rows) == 1, (name, lines))
            check(set(rows[0][len(prefix):-1].split(", ")) <= ALLOWED, rows[0])
            print(rows[0])
        run("leanchecker", *TARGETS)
        print("leanchecker passed for", *TARGETS)
        # At equality the strict endpoint condition fails, even over naturals.
        (work / "FalseClaim.lean").write_bytes(
            b"import Transition\nexample : 4 * 2^3 * 1 * 32 < (32 : Nat) * 32 := by decide\n")
        run("lean", "-DwarningAsError=true", "FalseClaim.lean", negative=True)
        print("Negative control passed. Lean rejected the strict inequality at equality.")


if __name__ == "__main__":
    subprocess.run([sys.executable, "-B", str(ROOT / "tests.py")], check=True)
    replay()
