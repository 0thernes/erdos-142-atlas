"""Rebuild the scale results in a fresh directory. See BUILD.md for setup."""

import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile


HERE = Path(__file__).resolve().parent
TOOLCHAIN = "leanprover/lean4:v4.35.0"
MATHLIB = "56a005855ea17e0b0958f73ec801ae140b0a1679"
PNT = "a4fb6989b07e9c76b511807ae93e33e25b820e9b"
ARCH = "9f3bb53916b9d6fa05b7777389e1844f82b1c9a6"
STRICT = ["-DwarningAsError=true"]
THEOREMS = (
    "chebyshev_asymptotic",
    "ScaleGrowth.supply",
    "ScaleGrowth.sharp_windows",
    "ScaleGrowth.sharp_doubling",
    "ScaleGrowth.sharp_infimum",
)
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def run(cmd, cwd, env=None):
    result = subprocess.run(cmd, cwd=cwd, env=env, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, encoding="utf8", errors="replace")
    if result.returncode:
        raise RuntimeError(f"{cmd} in {cwd} exited {result.returncode}\n{result.stdout}")
    return result.stdout.strip()


def check_pin(path, pin):
    head = run(["git", "rev-parse", "HEAD"], path)
    if head != pin:
        raise RuntimeError(f"{path} is at {head}, expected {pin}")
    changes = run(["git", "status", "--porcelain", "--untracked-files=normal"], path)
    if changes:
        raise RuntimeError(f"Dirty dependency {path}\n{changes}")
    print(f"{path.name} {head}", flush=True)


def sources(args):
    """Resolve the imports used at these pins in dependency order."""
    roots = {"PrimeNumberTheoremAnd": args.pnt, "Architect": args.arch}
    local = {
        "Growth": args.growth_dir / "Growth.lean",
        "Mesh": args.growth_dir / "Mesh.lean",
        "Intervals": HERE / "Intervals.lean",
        "Deliver": HERE / "Deliver.lean",
        "Limits": args.limits_dir / "Limits.lean",
        "Sharp": args.limits_dir / "Sharp.lean",
    }
    modules = {}
    targets = set()
    imports = re.compile(r"^(?:(?:public|meta) )*import (?:all )?([\w.]+)", re.M)

    def visit(path):
        for dep in imports.findall(path.read_text(encoding="utf8")):
            package = dep.partition(".")[0]
            if package in roots and dep not in modules:
                source = roots[package] / (dep.replace(".", "/") + ".lean")
                visit(source)
                modules[dep] = source
            elif package in {"Mathlib", "Batteries"}:
                targets.add(dep)

    for path in local.values():
        visit(path)
    modules.update(local)
    return modules, sorted(targets)


def check_axioms(report):
    rows = re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", report, re.M)
    if [name for name, _ in rows] != list(THEOREMS):
        raise RuntimeError("Missing, duplicate or unexpected theorem in axiom report")
    for name, entries in rows:
        if {entry.strip() for entry in entries.split(",")} != AXIOMS:
            raise RuntimeError(f"Unexpected axioms for {name}: {entries}")


def replay(args):
    if args.cache_targets:
        print(" ".join(sources(args)[1]))
        return
    for path, pin in [(args.mathlib, MATHLIB), (args.pnt, PNT), (args.arch, ARCH)]:
        check_pin(path, pin)
        if (path / "lean-toolchain").read_text(encoding="utf8").strip() != TOOLCHAIN:
            raise RuntimeError(f"Unexpected toolchain in {path}")

    manifest = json.loads((args.mathlib / "lake-manifest.json").read_text(encoding="utf8"))
    packages = [p["name"] for p in manifest["packages"]]
    for package in manifest["packages"]:
        check_pin(args.mathlib / manifest["packagesDir"] / package["name"], package["rev"])

    paths = []
    for base in [args.cache_overlay, args.mathlib]:
        if base is not None:
            dirs = [base] + [base / manifest["packagesDir"] / p for p in packages]
            paths.extend(d / ".lake/build/lib/lean" for d in dirs)
    paths = [p.resolve() for p in paths if p.is_dir()]
    modules, targets = sources(args)
    for target in targets:
        file = target.replace(".", "/") + ".olean"
        if not any((p / file).is_file() for p in paths):
            raise RuntimeError(f"Missing {target} in the cache. See BUILD.md.")

    lean = shutil.which(args.lean)
    if not lean:
        raise RuntimeError(f"Lean executable not found: {args.lean}")
    # Keep the name of the elan proxy intact, even if it is a symlink.
    lean = os.path.abspath(lean)
    env = dict(os.environ, ELAN_TOOLCHAIN=TOOLCHAIN, LEAN_NUM_THREADS="1")
    version = run([lean, "--version"], HERE, env)
    if "version 4.35.0," not in version:
        raise RuntimeError(f"Unexpected Lean version: {version}")
    print(version, flush=True)
    if args.check_only:
        print(f"Preflight only: {len(modules)} sources, {len(targets)} direct cache targets")
        return

    with tempfile.TemporaryDirectory(prefix="scale-", dir=args.scratch) as temp:
        root = Path(temp).resolve()
        env["LEAN_PATH"] = os.pathsep.join(map(str, [root, *paths]))
        for name, source in modules.items():
            dest = root / (name.replace(".", "/") + ".lean")
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(source, dest)
            if name.startswith("PrimeNumberTheoremAnd."):
                flags = ["-DautoImplicit=false", "-DrelaxedAutoImplicit=false"]
            elif name.partition(".")[0] == "Architect":
                flags = []
            else:
                flags = STRICT
            print(f"Building {name}", flush=True)
            src = dest.relative_to(root)
            log = run([lean, "-j1", *flags, "-o", src.with_suffix(".olean"), src], root, env)
            if log:
                print(log, flush=True)

        audit = "import Sharp\n" + "".join(f"#print axioms {n}\n" for n in THEOREMS)
        (root / "Audit.lean").write_text(audit, encoding="utf8")
        report = run([lean, "-j1", *STRICT, "Audit.lean"], root, env)
        print(report, flush=True)
        check_axioms(report)
        print(f"PASS: {len(modules)} modules built, {len(THEOREMS)} axiom reports checked")


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf8")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mathlib", type=Path, required=True)
    parser.add_argument("--pnt", type=Path, required=True)
    parser.add_argument("--arch", type=Path, required=True)
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--scratch", type=Path, help="existing parent for a fresh build directory")
    parser.add_argument("--growth-dir", type=Path, default=HERE.parent / "scale_growth")
    parser.add_argument("--limits-dir", type=Path, default=HERE)
    parser.add_argument("--cache-overlay", type=Path, help="optional matching partial cache tree")
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--check-only", action="store_true", help="preflight without compiling")
    modes.add_argument("--cache-targets", action="store_true", help="list direct imports for cache get")
    try:
        replay(parser.parse_args())
    except (OSError, RuntimeError) as exc:
        sys.exit(str(exc))
