"""Independent arithmetic checks, strict Lean compilation and kernel replay.

Run with Lean 4.35.0 and Python >=3.10. Use --lean to select a binary.
No project dependencies. Temporary objects are created beside this file.
"""
import argparse
from fractions import Fraction as Q
from itertools import combinations
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
DIGITS = {
    (3, 3): (0, 1),
    (3, 7): (0, 1, 3),
    (3, 25): (0, 1, 3, 4, 9, 10, 12),
    (3, 37): (0, 1, 3, 7, 17, 24, 25, 28, 29, 35),
    (4, 5): (0, 1, 2),
    (5, 5): (0, 1, 2, 3),
    (5, 9): (0, 1, 2, 3, 5),
}
COVERS = [
    (3, (3, 7, 37), Q(14, 15), 221),
    (3, (3, 7, 25), Q(41, 42), 38),
    (4, (3, 5), Q(5, 6), 8),
    (5, (5, 5, 9), Q(7, 10), 68),
]


def check(ok, item):
    if not ok:
        raise ValueError(item)


def good(a, k):
    return not any(all(x + i*(y-x) in a for i in range(2, k))
                   for x, y in combinations(sorted(a), 2))


def tests():
    cases = lifts = 0
    for (k, p), row in DIGITS.items():
        s = set(row)
        check(len(s) == len(row) and 0 < len(s) and s <= set(range(p)), row)
        for a in range(p):
            for d in range(1, p):
                check(any((a + i*d) % p not in s for i in range(k)), (k,p,a,d))
                cases += 1
        for mask in range(256):
            high = {j for j in range(8) if mask >> j & 1}
            if good(high, k):
                out = {x*p + t for x in high for t in s}
                check(len(out) == len(high)*len(s) and good(out, k), (p,k,mask))
                lifts += 1
    print(f"{cases} modular start/step pairs and {lifts} explicit lifts passed")
    for k, periods, goal, first in COVERS:
        volume = sum(Q(1,p) for p in periods)
        cost = sum(Q(1,len(DIGITS[min(k, p),p])) for p in periods)
        check(volume > Q(1,2) and cost == goal, (k, periods, volume, cost))
        # For n >= limit, sum(floor(2n/p)) >= 2n*volume - len(periods) >= n.
        limit = int(len(periods)/(2*volume-1))+1
        failures = [n for n in range(1, limit) if sum(2*n//p for p in periods) < n]
        check(failures[-1] + 1 == first, failures)
        print(f"k >= {k}, periods {periods}, volume {volume}, cost {cost}, "
              f"last failed doubling cover {first-1}")
    check(Q(1,3)+Q(1,7)+Q(1,25) == Q(271,525), "dilation")
    check(sum(440//p for p in (3,7,37)) == 219, "boundary")


def replay(lean):
    version = subprocess.check_output([lean, "--version"], text=True)
    check("version 4.35.0" in version, version)
    print(version.strip())
    checker = Path(lean).with_name("leanchecker" + (".exe" if os.name == "nt" else ""))
    if not checker.is_file():
        checker = Path(subprocess.check_output([lean, "--print-prefix"],
                                              text=True).strip()) / "bin" / checker.name
    with tempfile.TemporaryDirectory(dir=ROOT) as tmp:
        for name, number in [("Growth", 7), ("Mesh", 3), ("Adjacent", 3)]:
            src = ROOT / (name+".lean")
            check(not re.search(r"\b(sorry|admit|axiom|native_decide|unsafe)\b",
                                src.read_text(encoding="utf8")), name)
            shutil.copyfile(src, Path(tmp) / src.name)
            env = dict(os.environ, LEAN_PATH=tmp)
            cmd = [lean, "-j1", "-DwarningAsError=true", "-o", name+".olean", src.name]
            result = subprocess.run(cmd, cwd=tmp, env=env, encoding="utf8", stdout=subprocess.PIPE)
            log = result.stdout
            print(log.strip(), flush=True)
            result.check_returncode()
            rows = re.findall(r"depends on axioms: \[(.*?)\]", log)
            check(len(rows) == number, rows)
            for row in rows:
                check(set(row.split(", ")) <= {"propext","Classical.choice","Quot.sound"}, row)
            subprocess.run([checker, name], cwd=tmp, env=env, check=True)
            print(f"kernel replay passed for {name}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default=shutil.which("lean") or "lean")
    parser.add_argument("--arithmetic-only", action="store_true")
    options = parser.parse_args()
    tests()
    if not options.arithmetic_only:
        replay(options.lean)
