"""Check the plane-profile extension over the integers, then replay Lean."""
import argparse
from collections import Counter
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
BASE = "../ag3q_farkas_records/"
PREV = "../ag3q_barrier/"
CORE = ("Affine3DGeom", "AsymptoticBound", "ParityFarkasCerts", "ResidueEnvelope")
SHARED = ("Barrier", "NoCertificate734")
DEPS = CORE + SHARED
LOCAL = ("PlaneProfiles", "ProfileWitness")
NAMES = (
    "incidence", "exterior_cut", "first_profile", "frequency_dilate",
    "scaled_not_extendible", "original_not_extendible", "upper_balanced",
    "all_incidents", "sizes", "no_plane_count", "strict_and_feasible",
)
SOURCES = {name + ".lean": BASE + name + ".lean" for name in CORE}
SOURCES.update({name + ".lean": PREV + name + ".lean" for name in SHARED})
SOURCES.update({name + ".lean": name + ".lean" for name in LOCAL + ("VerifyProfiles",)})
SOURCES["lean-toolchain"] = BASE + "lean-toolchain"
FILES = set(SOURCES.values()) | {"AXIOMS.txt", "README.md", "PlaneProfiles734.pdf",
                                 "PlaneProfiles734.tex", "replay.py"}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def manifest():
    unseen = FILES.copy()
    for line in (HERE / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
        digest, name = line.split("  ", 1)
        require(name in unseen, "Unexpected or repeated input " + name)
        unseen.remove(name)
        require(hashlib.sha256((HERE / name).read_bytes()).hexdigest() == digest,
                "SHA256 mismatch for " + name)
    require(not unseen, f"Missing inputs {sorted(unseen)}")
    print(f"Verified {len(FILES)} file digests.")


def rows(text, decl, typ, fields):
    marker = f"def {decl} : List {typ} := [\n"
    require(text.count(marker) == 1, f"Missing or repeated {decl}")
    body, suffix = text.split(marker)[1].split("]\n\n", 1)
    require(suffix.strip(), "Incomplete declaration")
    result = []
    for line in body.split(",\n"):
        match = re.fullmatch(r"  ⟨" + r"([0-9]+), "*fields +
                             r"\[([0-9]+(?:, [0-9]+)*)\]⟩", line)
        require(match, "Unrecognized row")
        result.append((*map(int, match.groups()[:-1]), tuple(map(int, match[fields+1].split(", ")))))
    return result


def upper_counts(upper):
    m, t, groups = Counter(), Counter(), Counter()
    for i, w, sizes in upper:
        require(0 <= i <= 19 and w > 0, "Bad upper group or weight")
        require(len(sizes) == (19 if i == 0 else 20), "Bad upper length")
        require(sum(sizes) == (31 if i == 0 else 19*i-6), "Bad upper sum")
        groups[i] += w
        for x in sizes:
            require(0 <= x <= 31, "Bad excess")
            if not i:
                m[x+37] += w
            else:
                t[x+37, i] += w
    return m, t, groups


def verify(d, upper, lower):
    require(d > 0 and len(upper) == 61 and len(lower) == 194, "Bad scale or row count")
    require(sum(i == 0 for i, _, _ in upper) == 14, "Class support changed")
    m, t, groups = upper_counts(upper)
    lines = range(1, 20)
    totals = (groups[0], sum(z*s*(s-1) for s, z in m.items()), sum(groups[i] for i in lines),
              sum(i*groups[i] for i in lines), sum(i*(i-1)*groups[i] for i in lines))
    require(totals == tuple(v*d for v in (381, 20*734*733, 361*381, 381*734, 734*733)),
            "Incorrect global totals")
    require(6272*d < m[37] < 6273*d, "Incorrect fractional plane count")
    families, incidence, summary = Counter(), Counter(), Counter()
    for x, k, z, hits in lower:
        s = x+37
        require(37 <= s <= 68 and 0 <= k <= 2 and z > 0, "Bad family or weight")
        require(len(hits) == (19 if k == 0 else 20), "Bad local length")
        require(sum(hits) == s + 19*(k == 2), "Bad local sum")
        families[s, k] += z
        summary[s, k] += 1
        for i in hits:
            require(i in lines, "Bad line occupancy")
            incidence[s, k, i] += z
    for s in range(37, 69):
        for k, degree in enumerate((20, 361-s, s)):
            require(families[s, k] == degree*m[s], f"Mass mismatch at {s}, family {k}")
            for i in lines:
                expected = (1, 19-i, i)[k]*t[s, i]
                require(incidence[s, k, i] == expected, f"Flag mismatch at {s}, {k}, {i}")
        checks = (sum(t[s, i] for i in lines), sum(i*t[s, i] for i in lines),
                  sum(i*(i-1)*t[s, i] for i in lines))
        require(checks == (380*m[s], 20*s*m[s], s*(s-1)*m[s]), f"Local moments at {s}")
        same = sum(t[s, i] for i in lines if i % 2 == s % 2)
        even = sum(t[s, i]*(i if s % 2 == 0 else 19-i) for i in range(2, 20, 2))
        require(same >= 20*m[s] and even >= (s if s % 2 == 0 else 361-s)*m[s],
                f"Parity test at {s}")
    return {s: tuple(summary[s, k] for k in range(3)) for s in range(37, 69) if m[s]}


def arithmetic():
    old = (HERE / PREV / "NoCertificate734.lean").read_text(encoding="utf-8")
    m, t, _ = upper_counts(rows(old, "patterns", "Block", 2))
    support = {i for i in range(1, 20) if t[66, i]}
    require(m[66] and support == {2, 5, 11} and all(i % 3 == 2 for i in support)
            and (20*2) % 3 != 66 % 3, "The old obstruction has changed")
    source = (HERE / "ProfileWitness.lean").read_text(encoding="utf-8")
    scale = re.findall(r"^def scale : Nat := ([0-9]+)$", source, re.M)
    require(len(scale) == 1, "Missing or duplicate scale")
    d = int(scale[0])
    upper, lower = rows(source, "upper", "Block", 2), rows(source, "lower", "Row", 3)
    summary = verify(d, upper, lower)
    totals = tuple(map(sum, zip(*summary.values())))
    require(len(summary) == 18 and totals == (62, 66, 66), "Unexpected local support")
    require(summary == verify(2*d, [(i, 2*z, a) for i, z, a in reversed(upper)],
                              [(x, k, 2*z, a) for x, k, z, a in reversed(lower)]),
            "Scaling or row permutation changed the solution")
    # Move one unit of weight between two distinct patterns of the same family.
    x, k, z, h = lower[0]
    xx, kk, zz, hh = lower[1]
    require((x, k) == (xx, kk) and z > 1 and Counter(h) != Counter(hh), "Test fixture changed")
    moved = [(x, k, z-1, h), (x, k, zz+1, hh)] + lower[2:]
    cases = [(0, upper, lower), (d+1, upper, lower), (d, upper[1:], lower),
             (d, upper, lower[:-1]), (d, upper, moved)]
    for bad in [(x, k, 0, h), (x, 3, z, h), (32, k, z, h), (x, k, z, h[:-1]),
                (x, k, z, (0,) + h[1:]), (x, k, z+1, h)]:
        cases.append((d, upper, [bad] + lower[1:]))
    for i, args in enumerate(cases):
        try:
            verify(*args)
        except ValueError as err:
            if i == 4:
                require("Flag mismatch" in str(err), "Weight move failed for the wrong reason")
            continue
        raise ValueError(f"Damaged input {i} accepted")
    print("The original witness fails at size 66 by reduction modulo 3.")
    print("14 classes, 47 pencils, 194 local rows. 96 family masses and 1,824 flag equations.")
    print(f"Positive plane sizes {sorted(summary)}. Local rows by family {totals}.")
    print(f"Scaled and reversed witness accepted. Rejected {len(cases)} damaged inputs.", flush=True)
    return summary


def formal():
    with tempfile.TemporaryDirectory(prefix="profiles734-") as tmp:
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
        report = run(*lean, "VerifyProfiles.lean", capture=True).splitlines()
        require(report == (HERE / "AXIOMS.txt").read_text(encoding="utf-8").splitlines(),
                "The axiom reports changed")
        require(len(report) == len(NAMES), "Incorrect report count")
        for name, line in zip(NAMES, report):
            entry = re.fullmatch(r"'AG3Q\.Profiles\.([^']+)' (?:depends on axioms: "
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
