"""Replay the exact order-19 obstruction with Python integers and Lean 4."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
BASE = "../ag3q_farkas_records/"
DEPS = ("Affine3DGeom", "AsymptoticBound", "ParityFarkasCerts", "ResidueEnvelope")
LOCAL = ("Barrier", "NoCertificate734", "NoParity734")
NAMES = (
    "extract", "cover_sum", "linear_nonneg", "end_negative", "reject", "witness",
    "support_facts", "no_integral_full_count",
    "no_dp_certificate_734", "no_residue_certificate_734", "pa_extract", "pa_coeff",
    "pa_budget", "pa_linear", "no_pa_certificate_734",
)
SOURCES = {name + ".lean": BASE + name + ".lean" for name in DEPS}
SOURCES.update({name + ".lean": name + ".lean" for name in LOCAL + ("VerifyBarrier",)})
SOURCES["lean-toolchain"] = BASE + "lean-toolchain"
FILES = set(SOURCES.values()) | {"AXIOMS.txt", "README.md", "Barrier734.pdf",
                                 "Barrier734.tex", "replay.py"}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def manifest():
    unseen = FILES.copy()
    for line in (HERE / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
        digest, name = line.split("  ", 1)
        require(name in unseen, "Unexpected or duplicate path " + name)
        unseen.remove(name)
        require(hashlib.sha256((HERE / name).read_bytes()).hexdigest() == digest,
                "SHA256 mismatch for " + name)
    require(not unseen, f"Unlisted inputs {sorted(unseen)}")
    print(f"Matched {len(FILES)} SHA256 digests, including the four upstream modules.")


def read_witness():
    source = (HERE / "NoCertificate734.lean").read_text(encoding="utf-8")
    header = re.findall(r"^def denominator : Nat := ([0-9]+)$", source, re.M)
    body = re.findall(r"^def patterns : List Block := \[\n(.*?)\]\n\nset_option",
                      source, re.M | re.S)
    require(len(header) == len(body) == 1, "Missing or ambiguous witness")
    rows = []
    for line in body[0].split(",\n"):
        m = re.fullmatch(r"  ⟨([0-9]+), ([0-9]+), \[([0-9]+(?:, [0-9]+)*)\]⟩", line)
        require(m, "Invalid literal in the witness")
        rows.append((int(m[1]), int(m[2]), tuple(map(int, m[3].split(", ")))))
    return int(header[0]), rows


def verify(d, rows):
    require(d > 0, "The denominator must be positive")
    require(len(rows) == 63 and sum(i == 0 for i, _, _ in rows) == 12,
            "Unexpected support")
    classes = [0] * 32
    pencils = [[0] * 20 for _ in classes]
    mass = [0] * 20
    seen = set()
    for i, z, xs in rows:
        require(0 <= i <= 19 and z > 0, "Bad group or mass")
        require(len(xs) == (19 if i == 0 else 20), "Bad length")
        require(sum(xs) == (31 if i == 0 else 19*i - 6), "Bad total excess")
        require(all(0 <= x <= 31 and (i == 0 or x <= 19*i - 6) for x in xs),
                "Forbidden size")
        key = i, tuple(sorted(xs))
        require(key not in seen, "Repeated support point")
        seen.add(key)
        mass[i] += z
        for x in xs:
            if i == 0:
                classes[x] += z
            else:
                pencils[x][i] += z
    q, b = 19, 734
    directions = q*q + q + 1
    target = (directions, (q+1)*b*(b-1), q*q*directions, b*directions, b*(b-1))
    computed = (mass[0], sum(z*(37+x)*(36+x) for x, z in enumerate(classes)),
                sum(mass[1:]), sum(i*z for i, z in enumerate(mass)),
                sum(i*(i-1)*z for i, z in enumerate(mass)))
    require(computed == tuple(d*t for t in target), "Global moments failed")
    strict = 0
    for x, m in enumerate(classes):
        s, t = 37+x, pencils[x]
        require(sum(t) == 380*m, f"Line total at {s}")
        require(sum(i*z for i, z in enumerate(t)) == 20*s*m, f"Point total at {s}")
        require(sum(i*(i-1)*z for i, z in enumerate(t)) == s*(s-1)*m,
                f"Ordered pair total at {s}")
        a = sum(t[s % 2::2]) - 20*m
        c = sum(t[i]*(i if s % 2 == 0 else 19-i) for i in range(2, 20, 2))
        c -= (s if s % 2 == 0 else 361-s)*m
        require(min(a, c) >= 0, f"Parity inequality failed at {s}")
        strict += (a > 0) + (c > 0)
    require(3*d < mass[19] < 4*d, "The full-line count must lie strictly between 3 and 4")
    return target, strict, sum(m > 0 for m in classes)


def arithmetic():
    d, rows = read_witness()
    target, strict, active = verify(d, rows)
    require(strict == 27, "Unexpected number of strict parity inequalities")
    g, z, xs = rows[0]
    # The last mutation preserves the row length, total excess and legal range.
    changed = list(xs)
    changed[changed.index(0)] += 1
    changed[changed.index(3)] -= 1
    controls = [(0, rows), (d+1, rows), (d, rows[:-1])]
    controls += [(d, [bad] + rows[1:]) for bad in
                 [(g, z+1, xs), (g, 0, xs), (20, z, xs), (g, z, xs[:-1]),
                  (g, z, xs[:-1]+(0,)), (g, z, tuple(changed))]]
    for n, data in controls:
        try:
            verify(n, data)
        except ValueError:
            continue
        raise ValueError("A damaged witness was accepted")
    print(f"12 parallel classes and 51 pencils. Global totals {target}.")
    print(f"{active} active sizes. 96 local equalities and 64 inequalities ({strict} strict).")
    print(f"Rejected all {len(controls)} damaged inputs.", flush=True)


def formal():
    with tempfile.TemporaryDirectory(prefix="affine734-") as tmp:
        work = Path(tmp)
        for dest, src in SOURCES.items():
            shutil.copyfile(HERE / src, work / dest)
        env = dict(os.environ, LEAN_PATH=str(work))

        def run(*args, capture=False):
            print(*args, flush=True)
            return subprocess.run(args, cwd=work, env=env, check=True,
                                  stdout=subprocess.PIPE if capture else None,
                                  text=True, encoding="utf-8").stdout

        require("version 4.35.0," in run("lean", "--version", capture=True),
                "Expected Lean 4.35.0")
        lean = ("lean", "-j2", "-s65536", "-DwarningAsError=true")
        for name in DEPS + LOCAL:
            run(*lean, "-o", name + ".olean", name + ".lean")
        report = run(*lean, "VerifyBarrier.lean", capture=True).splitlines()
        require(report == (HERE / "AXIOMS.txt").read_text(encoding="utf-8").splitlines(),
                "The axiom reports changed")
        require(len(report) == len(NAMES), "Incorrect report count")
        for name, line in zip(NAMES, report):
            entry = re.fullmatch(r"'AG3Q\.Barrier\.([^']+)' (?:depends on axioms: "
                                 r"\[([^\]]+)\]|does not depend on any axioms)", line)
            require(entry and entry[1] == name, "Unexpected declaration " + line)
            if entry[2]:
                require(set(entry[2].split(", ")) <= {"propext", "Classical.choice", "Quot.sound"},
                        "Unexpected axiom " + line)
        for name in DEPS + LOCAL:
            run("leanchecker", "--fresh", name)
        print(f"Checked {len(DEPS + LOCAL)} modules and {len(NAMES)} axiom reports.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--arithmetic-only", action="store_true",
                        help="Verify digests, integer identities and mutations without Lean")
    options = parser.parse_args()
    manifest()
    arithmetic()
    if not options.arithmetic_only:
        formal()
