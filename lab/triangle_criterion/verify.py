"""Replay in a fresh directory. Python >= 3.10 and Lean 4.35.0 (Std only)."""
from pathlib import Path
import hashlib
import os
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
MODULES = ("Triangle", "Budget", "Rectangle", "Count", "Board", "Nine")
EXPECTED = {"finiteRectConverse", "criterion", "reflectLower", "finiteConverse",
            "rectCriterion", "nearRectCriterion", "pow_rank", "boardCriterion",
            "weightedBoard", "Nine.separation", "meanCriterion", "denominator",
            "exactBudget", "budget"}
ALLOWED = {"propext", "Quot.sound", "Classical.choice"}


def check(ok, message):
    if not ok:
        raise ValueError(message)


def main():
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8", line_buffering=True)
    manifest = ROOT / "SHA256SUMS"
    if manifest.exists():
        names = set()
        for line in manifest.read_text(encoding="utf8").splitlines():
            digest, name = line.split("  ", 1)
            check(Path(name).name == name and name not in names, name)
            names.add(name)
            check(hashlib.sha256((ROOT / name).read_bytes()).hexdigest() == digest, name)
        check({m + ".lean" for m in MODULES} | {"finite.py", "finite.tsv", "paper.tex",
            "paper.pdf", "verify.py"} <= names, "incomplete manifest")
        print("SHA-256 verified for", len(names), "files")
    lean = os.getenv("LEAN_EXE", "lean")
    version = subprocess.check_output([lean, "--version"], cwd=ROOT, encoding="utf8").strip()
    check("version 4.35.0," in version, version)
    print(version)
    found = set()
    with tempfile.TemporaryDirectory(dir=ROOT) as tmp:
        env = dict(os.environ, LEAN_PATH=tmp, TEMP=tmp, TMP=tmp)
        for m in MODULES:
            src = ROOT / (m + ".lean")
            raw = src.read_text(encoding="utf8")
            check(not re.search(r"\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b", raw), m)
            shutil.copyfile(src, Path(tmp) / src.name)
            cmd = [lean, "-j1", "-DwarningAsError=true", "-o", m + ".olean", src.name]
            result = subprocess.run(cmd, cwd=tmp, env=env, stdout=subprocess.PIPE,
                                    stderr=subprocess.STDOUT, encoding="utf8")
            print(m, result.stdout.strip(), sep="\n")
            result.check_returncode()
            for name, axioms in re.findall(
                    r"'Triangle\.([^']+)' depends on axioms:\s*\[([^\]]*)\]", result.stdout):
                check(set(a.strip() for a in axioms.split(",")) <= ALLOWED, name)
                found.add(name)
        check(found == EXPECTED, "audit mismatch " + repr(found ^ EXPECTED))
        print("All", len(found), "declaration audits passed.")
    subprocess.run([sys.executable, "-B", "finite.py", "--check"], cwd=ROOT, check=True)
    print("PASS")


if __name__ == "__main__":
    main()
