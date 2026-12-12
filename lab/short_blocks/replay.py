"""Rebuild the finite proofs, replay the kernel and compare exact tests."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
MODULES = "Growth Blocks ShortBlocks ShortSum ShortPrefix ShortDefect ShortLimit".split()
EXTRA = "GapFamily TailNat ShortSphere ExactLimit".split()
PIN = "56a005855ea17e0b0958f73ec801ae140b0a1679"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def run(args, cwd, env):
    job = subprocess.run(args, cwd=cwd, env=env, stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT, encoding="utf-8")
    if job.returncode:
        raise SystemExit(job.stdout or f"Command failed: {args}")
    return job.stdout


def main():
    if not __debug__:
        raise SystemExit("Use Python without -O")
    env = dict(os.environ, LEAN_NUM_THREADS="1", PYTHONUTF8="1",
               ELAN_TOOLCHAIN=(HERE / "lean-toolchain").read_text().strip())
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mathlib", type=Path, help="include the exact lower-limit proof")
    parser.add_argument("--record", action="store_true", help="write fresh audit records")
    args = parser.parse_args()
    deps = []
    if args.mathlib:
        lib = args.mathlib.resolve()
        if run(["git", "rev-parse", "HEAD"], lib, env).strip() != PIN:
            raise SystemExit("Expected Mathlib revision " + PIN)
        if run(["git", "status", "--porcelain", "--untracked-files=no"], lib, env).strip():
            raise SystemExit("Tracked Mathlib files differ from the pinned revision.")
        for dep in [lib, *sorted((lib / ".lake/packages").iterdir())]:
            obj = dep / ".lake/build/lib/lean"
            if obj.is_dir():
                deps.append(str(obj))
        print("Full replay including Mathlib", PIN, flush=True)
    data = run([sys.executable, "-B", "check.py"], HERE, env)
    assert data == (HERE / "finite.txt").read_text(encoding="utf-8")
    print("Exact finite results match.", flush=True)
    lean = shutil.which("lean")
    if shutil.which("elan"):
        lean = run(["elan", "which", "lean"], HERE, env).strip()
    if not lean:
        raise SystemExit("Lean 4.35.0 is required")
    checker = Path(lean).with_name("leanchecker" + Path(lean).suffix)
    version = run([lean, "--version"], HERE, env)
    assert "version 4.35.0," in version, version
    report = ["Lean 4.35.0, warnings as errors, fresh build and leanchecker replay"]
    with tempfile.TemporaryDirectory() as td:
        path = Path(td)
        env["LEAN_PATH"] = os.pathsep.join([str(path), *deps])
        for name in MODULES + (EXTRA if args.mathlib else []):
            if name == EXTRA[0]:
                report.append("Exact lower limit with Mathlib " + PIN)
            src = HERE / (name + ".lean")
            raw = src.read_bytes()
            assert not re.search(rb"\b(?:sorry|admit|axiom|native_decide|unsafe)\b", raw)
            (path / src.name).write_bytes(raw)
            out = run([lean, "-j1", "-DwarningAsError=true", "-o", name + ".olean", src.name], path, env)
            reports = re.findall(r"'([^']+)' depends on axioms: \[([^\]]+)\]", out)
            assert len(reports) == raw.count(b"#print axioms"), out
            for declaration, used in reports:
                assert set(used.split(", ")) <= ALLOWED, (declaration, used)
            kernel = run([str(checker), name], path, env)
            assert "sorryAx" not in kernel and "sorryAx" not in out
            report.append(hashlib.sha256(raw).hexdigest() + "  " + src.name)
            report.extend(out.strip().splitlines())
            print(name, "PASS", flush=True)
    saved = "\n".join(report) + "\n"
    target = HERE / ("limit-axioms.txt" if args.mathlib else "axioms.txt")
    if args.mathlib:
        assert saved.startswith((HERE / "axioms.txt").read_text(encoding="utf8"))
    if args.record:
        target.write_bytes(saved.encode("utf8"))
    else:
        assert saved == target.read_text(encoding="utf8")
    print("All eleven Lean modules passed." if args.mathlib else
          "Seven core modules passed. Supply --mathlib to verify the lower limit.")


if __name__ == "__main__":
    main()
