"""Replay the three-question study without modifying its source or published evidence."""
import argparse
import hashlib
import itertools
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import zipfile

STUDY = Path(__file__).resolve().parents[1] / "lab" / "three_questions"
TOOLCHAIN = "leanprover/lean4:v4.35.0"
ARCHIVE = "2f1aa29a9c919ee9758a0fc28103e1d04eb12e365338e2ef85bd45c70a63b1e3"
PAPERS = ("Sites212/Residues", "Sites365/TernarySplit", "D2/Interlace", "E1/PrimeBudget")
THEOREMS = {
    "D2/Cyclic": "Cyclic.criterion",
    "D2/Interlace": "Interlace.characterize Interlace.reverse_interlace",
    "D2/Matching": "Antipodes.clean Antipodes.bounds",
    "E1/PrimeBudget": "PrimeBudget.smooth_budget",
    "Sites212/Examples": "Examples212.fullRow42 Examples212.ergezer43",
    "Sites212/Residues": ("Residue212.free_iff Residue212.append_iff Residue212.forbidden_iff "
                          "Residue212.prune Residue212.cap43 Residue212.profile44"),
    "Sites365/TernarySplit": "TernarySplit.lowerWitness TernarySplit.profile",
}


def require(test, message):
    if not test:
        raise ValueError(message)


def run(args, cwd, **kwargs):
    return subprocess.run(args, cwd=cwd, check=True, stdout=subprocess.PIPE,
                          text=True, encoding="utf-8", **kwargs).stdout


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def manifest(lines):
    seen = set()
    for line in lines:
        h, sep, name = line.partition("  ")
        require(sep and re.fullmatch("[0-9a-f]{64}", h) and name not in seen, line)
        path = STUDY / name
        require(path.resolve().is_relative_to(STUDY) and path.is_file(), name)
        require(digest(path) == h, "Changed bytes in " + name)
        seen.add(name)
    actual = {p.relative_to(STUDY).as_posix() for p in STUDY.rglob("*")
              if p.is_file() and p != STUDY / "SHA256SUMS"}
    require(seen == actual, "Study inventory differs: " + str(seen ^ actual))
    for suffix, stems in [(".lean", THEOREMS), (".tex", PAPERS), (".pdf", PAPERS)]:
        require({x for x in seen if x.endswith(suffix)} == {s + suffix for s in stems}, suffix)
    require((STUDY / "lean-toolchain").read_text().strip() == TOOLCHAIN, "Toolchain drift")
    return len(seen)


def witness(points, length, largest):
    s = set(points)
    require(len(s) == len(points) == length and all(type(i) is int and 0 <= i < 212 for i in s),
            "Bad witness coordinates")
    require(max(sum(i % 3 == r for i in s) for r in range(3)) == largest, "Wrong row")
    require(all(2 * b - a not in s for a, b in itertools.combinations(sorted(s), 2)), "Found AP")


def validate_summary(data):
    witness(data["full_row_witness_zero_based"], 42, 21)
    witness(data["known_43_zero_based"], 43, 19)
    require(data["source_sha256"] == digest(STUDY / "Sites212/fast.cpp"), "Wrong source")
    expected = [list(t) for t in itertools.combinations_with_replacement(range(6, 20), 3)
                if sum(t) == 44]
    require(len(expected) == 21 and data["profiles_still_to_test"] == expected, "Bad profiles")
    require([data[k] for k in ("small_decisions", "positive_decisions", "shards", "cores")]
            == [282, 93, 34, 4168], "Control totals changed")
    rows = data["by_depth_entered_children_checked"]
    require(len(rows) == 13 and rows[0][0] == 8336 and rows[-1][1] == 0, "Incomplete search")
    for i, (entered, children, checked) in enumerate(rows):
        require(0 <= checked <= entered and children >= 0 and
                (not i or entered == rows[i - 1][1]), "Inconsistent depth counts")


def report(lines, names):
    parsed = {}
    for line in lines:
        match = re.fullmatch(r"'([\w.]+)' depends on axioms: \[([^]]*)\]", line)
        require(match, "Unexpected Lean output " + line)
        name, axioms = match.groups()
        deps = axioms.split(", ")
        require(name not in parsed and set(deps) <= {"propext", "Classical.choice", "Quot.sound"},
                "Duplicate report or unexpected dependency for " + name)
        parsed[name] = sorted(deps)
    require(set(parsed) == set(names), "Unexpected theorem inventory")
    return parsed


def lean(work):
    env = dict(os.environ, LEAN_PATH=str(work), LEAN_NUM_THREADS="1", ELAN_TOOLCHAIN=TOOLCHAIN)
    exe = Path(run(["elan", "which", "lean"], STUDY, env=env).strip())
    checker = exe.with_name("leanchecker" + exe.suffix)
    command = [str(exe), "-j1", "-DwarningAsError=true"]
    version = run([str(exe), "--version"], work, env=env)
    require(version.startswith("Lean (version 4.35.0,"), version)
    receipt = (STUDY / "verification.txt").read_text(encoding="utf-8").split("\n\n")[1:]
    expected = {r.splitlines()[0]: r.splitlines()[1:] for r in receipt if r.strip()}
    require(set(expected) == {x + ".lean" for x in THEOREMS}, "Missing receipt")
    for stem, declarations in THEOREMS.items():
        names = declarations.split()
        module = Path(stem).name
        shutil.copyfile(STUDY / (stem + ".lean"), work / (module + ".lean"))
        output = run(command + ["-o", module + ".olean", module + ".lean"], work, env=env)
        want = report(expected[stem + ".lean"], names)
        require(report(output.splitlines(), names) == want, "Source output differs for " + module)
        run([str(checker), module], work, env=env)
        # Ask for dependencies again from a fresh, independently generated import.
        driver = "import " + module + "\n" + "".join("#print axioms " + n + "\n" for n in names)
        (work / "Inspect.lean").write_text(driver, encoding="utf-8")
        fresh = run(command + ["Inspect.lean"], work, env=env)
        require(report(fresh.splitlines(), names) == want, "Import differs for " + module)
        print("Kernel replay and dependencies", stem, len(names), flush=True)


def papers(work):
    for stem in PAPERS:
        src = STUDY / (stem + ".tex")
        shutil.copyfile(src, work / src.name)
        run(["tectonic", "--untrusted", src.name], work)
        pdf = (work / src.with_suffix(".pdf").name).read_bytes()
        require(pdf.startswith(b"%PDF-") and b"%%EOF" in pdf[-1024:], "Malformed PDF")
        print("Typeset", stem, len(pdf), "bytes", flush=True)


def archive(path, work, summary):
    require(digest(path) == ARCHIVE, "Unexpected release digest")
    prefix = "ThreeQuestions-1.0.0/receipts/"
    with zipfile.ZipFile(path) as z:
        paths = ["controls.json"]
        for row, total in [(0, 3122), (2, 1046)]:
            for first in range(1, total + 1, 125):
                for suffix in ("source", "log"):
                    paths.append(f"proof20/{row}_{first}_{min(first+124,total)}.{suffix}")
        require(sorted(prefix + s for s in paths) == sorted(
            s for s in z.namelist() if s.startswith(prefix)), "Receipt inventory changed")
        (work / "proof20").mkdir()
        for name in paths:
            (work / name).write_bytes(z.read(prefix + name))
    for name in ["verify.py", "fast.cpp"]:
        shutil.copyfile(STUDY / "Sites212" / name, work / name)
    print(run([sys.executable, "-I", "-B", "verify.py", "--aggregate"], work).strip())
    require(json.loads((work / "summary.json").read_bytes()) == summary, "Shard replay differs")


def reject(fn, *args):
    try:
        fn(*args)
    except ValueError:
        return
    raise ValueError("Tampering accepted by " + fn.__name__)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true", help="Replay all seven modules and imports")
    parser.add_argument("--papers", action="store_true", help="Typeset the four papers in isolation")
    parser.add_argument("--archive", type=Path, help="Read the released ZIP and aggregate all shards")
    args = parser.parse_args()
    lines = (STUDY / "SHA256SUMS").read_text(encoding="utf-8").splitlines()
    print("Study files", manifest(lines), flush=True)
    summary = json.loads((STUDY / "Sites212/summary.json").read_bytes())
    validate_summary(summary)
    reject(manifest, ["0" * 64 + lines[0][64:], *lines[1:]])
    reject(manifest, lines[:-1])
    reject(witness, list(range(42)), 42, 14)
    reject(validate_summary, dict(summary, profiles_still_to_test=summary["profiles_still_to_test"][:-1]))
    reject(report, ["'T' depends on axioms: [sorryAx]"], ["T"])
    reject(report, [], ["T"])
    print("212 witnesses, 21 profiles and six rejection controls passed", flush=True)
    with tempfile.TemporaryDirectory(dir=STUDY.parent) as tmp:
        work = Path(tmp)
        py = [sys.executable, "-I", "-B", "verify.py"]
        print(run(py, STUDY / "Sites365").strip(), flush=True)
        result = json.loads(run(py, STUDY / "D2"))
        require(result == json.loads((STUDY / "D2/checks.json").read_bytes())
                and result["words"] == 512640, "D2 replay differs")
        print("D2 word and parameter checks", result["words"], flush=True)
        if args.archive:
            archive(args.archive, work, summary)
        if args.lean:
            lean(work)
        if args.papers:
            papers(work)
    print("Passed selected checks. No exhaustive C++ search was rerun.")


if __name__ == "__main__":
    main()
