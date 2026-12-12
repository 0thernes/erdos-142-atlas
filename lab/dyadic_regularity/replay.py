"""Rebuild the paper from source in a new directory and audit Lean output."""
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import hashlib
import os
import re
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
PIN = "56a005855ea17e0b0958f73ec801ae140b0a1679"
TOOL = "leanprover/lean4:v4.35.0"
MODULES = ("Dyadic Budget Binary ShellSum Product Maximal Power Uniform "
           "Entropy Curvature Cutoffs").split()
ALLOWED = {"Classical.choice", "propext", "Quot.sound"}


def rebuild(mathlib):
    lib = mathlib.resolve()
    rev = subprocess.check_output(["git", "-C", str(lib), "rev-parse", "HEAD"],
                                  text=True).strip()
    if rev != PIN or (HERE / "lean-toolchain").read_text().strip() != TOOL:
        raise RuntimeError("Mathlib revision or Lean toolchain mismatch")
    libs = [x / ".lake/build/lib/lean"
            for x in [lib, *sorted((lib / ".lake/packages").iterdir())] if x.is_dir()]
    audit = ["Lean " + TOOL, "Mathlib " + PIN]
    if {x.stem for x in HERE.glob("*.lean")} != set(MODULES):
        raise RuntimeError("Unexpected source set")
    with TemporaryDirectory(dir=HERE, prefix="rebuild-") as tmp:
        env = dict(os.environ, LEAN_NUM_THREADS="1", TEMP=tmp, TMP=tmp,
                   LEAN_PATH=os.pathsep.join([tmp] + [str(x) for x in libs if x.is_dir()]))
        for module in MODULES:
            f = HERE / (module + ".lean")
            shutil.copyfile(f, Path(tmp) / f.name)
            body = f.read_text(encoding="utf-8")
            if re.search(r"\b(sorry|admit|axiom|native_decide|unsafe)\b", body):
                raise RuntimeError("Forbidden declaration or tactic in " + f.name)
            expected = re.findall(r"^#print axioms (\S+)", body, re.M)
            job = subprocess.run(["lean", "+" + TOOL, "-j1", "-DwarningAsError=true",
                                  "-o", module + ".olean", f.name], cwd=tmp, env=env,
                                 stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                 text=True, encoding="utf-8")
            if job.returncode:
                raise RuntimeError(f.name + "\n" + job.stdout)
            audit.append(hashlib.sha256(f.read_bytes()).hexdigest() + "  " + f.name)
            found = []
            for line in job.stdout.splitlines():
                if not line.strip():
                    continue
                m = re.fullmatch(r"'([^']+)' depends on axioms: \[([^]]*)\]", line)
                pure = re.fullmatch(r"'([^']+)' does not depend on any axioms", line)
                if m and set(m[2].split(", ")) <= ALLOWED:
                    name = m[1]
                elif pure:
                    name = pure[1]
                else:
                    raise RuntimeError("Unexpected output " + line)
                found.append(name)
                audit.append(line)
            if len(found) != len(expected) or any(
                    value not in (key, "Shell." + key) for value, key in zip(found, expected)):
                raise RuntimeError("Missing dependency report in " + f.name)
            print(f"{f.name} OK, {len(found)} reports", flush=True)
    return "\n".join(audit) + "\n"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mathlib", required=True, type=Path)
    parser.add_argument("--record", action="store_true", help="Write a fresh receipt")
    args = parser.parse_args()
    output = rebuild(args.mathlib)
    dest = HERE / "axioms.txt"
    if args.record:
        dest.write_bytes(output.encode("utf-8"))
    elif output != dest.read_text(encoding="utf-8"):
        raise SystemExit("Receipt differs from the source and dependency record")
    print(output, end="")
