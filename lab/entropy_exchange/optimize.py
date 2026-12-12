"""Replay optimize.cpp and check optima.txt with independent exact arithmetic.

Run python optimize.py from any directory. Requires Python >=3.9 and a
C++17 compiler supporting GCC bit operations (set CXX for clang++).
"""
from fractions import Fraction
from functools import lru_cache
from hashlib import sha256
from itertools import combinations
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
N = 34
SMALL = 16
HEADER = "n r3 size edges distance optima least_mask"


def require(condition, message):
    if not condition:
        raise ValueError(message)


@lru_cache(None)
def score(s, m, t):
    return (1 << s) * Fraction(7, 8)**m * Fraction(50, 49)**t


def edges(points):
    return [sum(1 << x for x in triple)
            for triple in combinations(points, 3)
            if triple[0] + triple[2] == 2 * triple[1]]


def matching(triples):
    used = 0
    for e in triples:
        if e & used:
            return False
        used |= e
    return True


def check_host(row):
    n, r, s, m, t, count, mask = row
    require(0 < mask < 1 << n and 0 < count <= 1 << n, f"bounds at n={n}")
    points = [i for i in range(n) if mask >> i & 1]
    triples = edges(points)
    require((len(points), len(triples)) == (s, m), f"size or edges at n={n}")
    # Enumerate deletions in increasing order, independently of the C++ recursion.
    for d in range(s+1):
        for deleted in combinations(points, d):
            removed = sum(1 << i for i in deleted)
            if matching(e for e in triples if not (e & removed)):
                require(d == t, f"wrong deletion distance at n={n}, got {d}")
                val = score(s, m, d)
                require(2*d <= m and val >= 1 << r, f"score bounds at n={n}")
                for i in range(n):
                    bit = 1 << i
                    degree = sum(bool(e & bit) for e in triples) if mask & bit else (
                        len(edges(sorted(points + [i]))) - m)
                    require((degree <= 5) == bool(mask & bit), f"degree at n={n}, i={i+1}")
                print(f"n={n:2} mask={mask} size={s} m={m} t={d} score={val} "
                      f"delete={','.join(str(i+1) for i in deleted) or '-'}")
                return
    raise RuntimeError("deleting every vertex must suffice")


def exhaustive():
    # Mask order visits every proper subset first. A nonmatching host must
    # lose some vertex, so try every possible first deletion. No pruning.
    triples = edges(range(SMALL))
    distance = bytearray(1 << SMALL)
    rank = 0
    best = Fraction(1)
    fields = (0, 0, 0)
    count, witness = 1, 0  # empty host
    for mask in range(1, 1 << SMALL):
        s = bin(mask).count("1")
        present = [e for e in triples if mask & e == e]
        m = len(present)
        if m == 0:
            rank = max(rank, s)
        if not matching(present):
            distance[mask] = 1 + min(distance[mask ^ (1 << i)]
                                     for i in range(mask.bit_length()) if mask >> i & 1)
        t = distance[mask]
        val = score(s, m, t)
        if val > best:
            best, fields, count, witness = val, (s, m, t), 1, mask
        elif val == best:
            count += 1
        if not (mask & (mask+1)):
            yield (mask.bit_length(), rank, *fields, count, witness)


def main():
    table = HERE / "optima.txt"
    source = HERE / "optimize.cpp"
    for path in (source, table):
        print(f"{path.name} sha256={sha256(path.read_bytes()).hexdigest()}")
    lines = table.read_text(encoding="utf-8-sig").splitlines()
    require(len(lines) == N+1 and lines[0] == HEADER, "table length or header")
    rows = [tuple(map(int, line.split())) for line in lines[1:]]
    for n, row in enumerate(rows, 1):
        require(len(row) == 7 and row[0] == n, f"malformed row {n}")
        check_host(row)
    print(f"PASS independent witness checks n=1..{N}")
    brute = list(exhaustive())
    require(len(brute) == SMALL, "missing brute-force rows")
    for expected, observed in zip(rows, brute):
        require(expected == observed, f"brute force got {observed}, expected {expected}")
    print(f"PASS independent exhaustive search n=1..{SMALL}, {1 << SMALL} distinct masks, all fields")
    cxx = os.environ.get("CXX", "g++")
    print(subprocess.check_output([cxx, "--version"], text=True).splitlines()[0], flush=True)
    with TemporaryDirectory(dir=HERE) as tmp:
        exe = Path(tmp) / ("optimize.exe" if os.name == "nt" else "optimize")
        subprocess.run([cxx, "-O3", "-std=c++17", str(source), "-o", str(exe)], check=True)
        replay = subprocess.check_output([str(exe), str(N)], text=True).splitlines()
    require(replay == lines, "C++ replay differs from optima.txt")
    print(f"PASS fresh C++17 replay n=1..{N}, all fields")


if __name__ == "__main__":
    main()
