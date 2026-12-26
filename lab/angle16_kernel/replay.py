"""Replay the two finite cyclic proofs from clean sources with Lean 4.35.0."""
import argparse
from copy import deepcopy
from fractions import Fraction
import gzip
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ORIGINAL = HERE.parent / "angle16"
SPECTRAL = HERE.parent / "neon_spectral_sos" / "lean" / "NeonSpectralSos"
THEORY = HERE.parents[1] / "lean" / "Lasserre3Theory.lean"
GENERATED = ("Kernel", "Digits", "Dominance", "Preflight", "Lower", "Squares", "Upper", "Gap")
NEON = ("CyclicCore", "CyclicFast", "CyclicTree", "CyclicWitness", "CyclicStream")
EXPECT = {
    23: (94875586135, 13750022385, 69208495, 166330204544, 6349, 6, 277, 245, 25, 28),
    29: (146822797541, 17499266953, 84286180, 70181066604, 18097, 8, 436, 395, 59, 67),
}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def load(file, name):
    spec = spec_from_file_location(name, file)
    module = module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


def must_fail(fn, reason):
    try:
        fn()
    except ValueError as exc:
        require(reason in str(exc), f"Wrong rejection: {exc}")
        return
    raise ValueError(f"Missed rejection: {reason}")


def independent(p):
    """Go back to ordinary dot products and the two original squares."""
    primal = load(ORIGINAL / "verify.py", "angle16_primal")
    anchor = load(ORIGINAL / "verify_anchors.py", "angle16_anchors")
    a = ORIGINAL / f"anchor{p}.json"
    d = ORIGINAL / f"primal{p}.json.gz"
    data = primal.parse(gzip.decompress(d.read_bytes()))
    dual = primal.parse(a.read_bytes())
    info = primal.check_primal(p, data)
    print(anchor.verify(dual, p), flush=True)
    n, q, v, slack, count, k, size, *_ = EXPECT[p]
    require(info == dict(D=10**7, S=10**5, obj_num=v, rows=size,
                         nonzero_moments=count, minimum_dd_margin=slack), "Primal mismatch")
    require(q == -dual["tot"][1] and n == q + (p-1)*dual["tot"][0], "Dual mismatch")
    gap = Fraction(v, 10**7) - Fraction(n, q)
    require(k < Fraction(n, q) < Fraction(v, 10**7) < k+1, "Order mismatch")
    print(f"{p}: {size} rows, minimum margin {slack}, gap >= {gap}", flush=True)
    for tag, mutate, reason in (
        ("primal", lambda x: x["L"][0].__setitem__(0, 10**14), "nonpositive diagonal"),
        ("primal", lambda x: x["mu"].__setitem__("7", 1), "nonzero AP moment"),
        ("primal", lambda x: x["mu"].__setitem__("0", 1), "normalization"),
        ("dual", lambda x: x["tot"].__setitem__(0, 1), "coefficient mismatch"),
        ("dual", lambda x: x["terms"][0].__setitem__(0, 1), "coefficient mismatch"),
        ("dual", lambda x: x["H"].pop(), "unexpected multiplier subgroup"),
    ):
        bad = deepcopy(data if tag == "primal" else dual)
        mutate(bad)
        if tag == "primal":
            must_fail(lambda: primal.check_primal(p, bad), reason)
        else:
            must_fail(lambda: anchor.verify(bad, p), reason)
    print("Six damaged inputs rejected for the intended reasons.", flush=True)


def normalized(path):
    return path.read_bytes().replace(b"\r\n", b"\n")


def check_digests():
    paths = set()
    for line in (HERE / "SHA256SUMS").read_text("utf8").splitlines():
        digest, rel = line.split("  ", 1)
        path = (HERE / rel).resolve()
        require(path.is_relative_to(HERE.parents[1]), "Path outside this repository")
        require(path not in paths, "Duplicate digest")
        paths.add(path)
        content = normalized(path) if path.suffix in {".lean", ".py", ".md", ".json", ".tex"} else path.read_bytes()
        require(sha256(content).hexdigest() == digest, "Digest mismatch for " + rel)
    required = {THEORY, ORIGINAL / "Angle16Primal.lean", ORIGINAL / "Angle16Cyclic.lean",
                ORIGINAL / "verify.py", ORIGINAL / "verify_anchors.py"}
    required.update(HERE.glob("*.lean"))
    required.update(HERE.glob("*.py"))
    required.update(SPECTRAL / f"Lasserre2{mod}.lean" for mod in NEON + ("Certs23", "Certs29"))
    for p in EXPECT:
        required.update((ORIGINAL / f"anchor{p}.json", ORIGINAL / f"primal{p}.json.gz"))
    require(required <= paths, "Incomplete source digest list")
    print(f"Verified {len(paths)} file digests.", flush=True)


def stage(p, work):
    lower = load(HERE / "generate_lower.py", "generate_lower")
    upper = load(HERE / "generate_upper.py", "generate_upper")
    lower.generate(ORIGINAL, work, p)
    meta = upper.generate(ORIGINAL, work, p)
    n, q, v, _, _, _, _, a, b, c = EXPECT[p]
    require(meta == dict(atoms=a, cycles=b, representatives=c, numerator=n, denominator=q,
                         objective=v, products=a*a, checked=a*b, weight=q*p*(p-1)),
            "Orbit manifest changed")
    for m in GENERATED:
        f = f"{m}{p}.lean"
        require((work / f).read_bytes() == normalized(HERE / f), f"Generation drift in {f}")
    print(f"All eight generated modules match. {a*b} orbit witnesses for {a*a} products.", flush=True)
    files = [THEORY, ORIGINAL / "Angle16Primal.lean", ORIGINAL / "Angle16Cyclic.lean",
             HERE / "PackedDot.lean", HERE / "Anchor.lean"]
    (work / "NeonSpectralSos").mkdir()
    for path in files:
        shutil.copyfile(path, work / path.name)
    modules = [path.stem for path in files]
    modules.extend(f"{m}{p}" for m in GENERATED)
    for mod in NEON + (f"Certs{p}",):
        name = "Lasserre2" + mod
        shutil.copyfile(SPECTRAL / (name+".lean"), work / "NeonSpectralSos" / (name+".lean"))
        modules.append("NeonSpectralSos." + name)
    for name in ("Transfer", f"Floor{p}", f"Controls{p}", f"Audit{p}"):
        shutil.copyfile(HERE / (name+".lean"), work / (name+".lean"))
        modules.append(name)
    shutil.copyfile(HERE / "lean-toolchain", work / "lean-toolchain")
    return modules


def check_reports(p, output):
    names = ["Angle16.Packed.digit", "Angle16.Packed.exact_dot", "Angle16.Packed.lower",
             "Angle16.Anchor.upper", "Angle16.Transfer.transfer"]
    names.extend("Kernel" + str(p) + "." + name for name in (
        "lower_bound", "upper_bound", "gap", "list_lower", "mask_upper", "rounding"))
    reports = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", output)
    require([r[0] for r in reports] == names, "Missing or reordered axiom report")
    for name, items in reports:
        require(set(items.split(", ")) <= {"propext", "Classical.choice", "Quot.sound"},
                "Additional axioms for " + name)


def replay(p, arithmetic_only):
    print(f"p = {p}", flush=True)
    independent(p)
    with TemporaryDirectory(prefix=f"cyclic{p}-") as tmp:
        work = Path(tmp)
        modules = stage(p, work)
        if arithmetic_only:
            print("Arithmetic and generation only. Lean was not run.", flush=True)
            return
        env = dict(os.environ, LEAN_PATH=str(work), LEAN_NUM_THREADS="1")
        def run(*args):
            print(" ".join(args), flush=True)
            task = subprocess.run(args, cwd=work, env=env, stdout=subprocess.PIPE,
                                  stderr=subprocess.STDOUT, encoding="utf8", errors="replace")
            if task.stdout:
                print(task.stdout, end="", flush=True)
            task.check_returncode()
            return task.stdout
        version = run("lean", "--version")
        require("version 4.35.0," in version or "version 4.35.0 " in version, "Use Lean 4.35.0")
        for module in modules:
            stem = module.replace(".", "/")
            log = run("lean", "-j1", "-s65536", "-DwarningAsError=true", "-o",
                      stem+".olean", stem+".lean")
            if module == f"Audit{p}":
                check_reports(p, log)
        # The audit imports both endpoints, the negative controls, and every
        # dependency above. --fresh checks the entire transitive closure.
        run("leanchecker", "--fresh", f"Audit{p}")
        print(f"p = {p}: {len(modules)} modules, 11 axiom reports, 8 negative controls, "
              "fresh replay passed.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--prime", choices=(23, 29), type=int, help="default: check both")
    parser.add_argument("--arithmetic-only", action="store_true",
                        help="run integer checks and regenerate the Lean sources without compiling")
    args = parser.parse_args()
    check_digests()
    for p in ([args.prime] if args.prime else EXPECT):
        replay(p, args.arithmetic_only)


if __name__ == "__main__":
    main()
