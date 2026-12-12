"""Verify the shape of the complete 3-AP-free coefficient rows for 0 <= n <= 80.

Run python check_rows.py --fetch [--replay replay64.csv] [--summary summary.csv].
Use --directory DIR in place of --fetch for local bNNNNNN.txt files.
OEIS A334892 and A334187 are due to Alois P. Heinz, with tables extended
by Fausto A. C. Cariboni. Their data are not bundled here.
"""

import argparse
import csv
import hashlib
import subprocess
from fractions import Fraction
from math import comb
from pathlib import Path

PINS = {
    "334892": "609e2b5696942e4808faeb3d5b821198a4015ef23ad2a89e27b623561f62d598",
    "334187": "6df3299d069acf38e7231b61975dd9afe79f8fe6741bf0901c60545bf68f59c1",
    "003002": "6efd1e6a5cb92fe76610b089d1b289628038e3b503873b52e4979cb1e499d971",
    "051013": "a604532bf118e62397ab8321d50d1d0eb3635b5d994597193d1711351485820d",
    "262347": "27fccd81512bc818f70cad24d80e15276e7471a54c2f341004a27245c81e158d",
}
EXPECTED = [(58,18,-33483), (59,18,-90448), (63,19,-40726),
            (64,19,-180412), (65,19,-439048), (74,21,-1882)]


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def bfile(seq, directory):
    name = f"b{seq}.txt"
    if directory is None:
        data = subprocess.check_output(["curl", "-fsSL", "--max-time", "30",
                                        f"https://oeis.org/A{seq}/{name}"])
    else:
        data = (directory / name).read_bytes()
    require(hashlib.sha256(data).hexdigest() == PINS[seq], f"A{seq} SHA-256 changed")
    values = []
    for line in data.decode("utf-8-sig").splitlines():
        if line.strip() and not line.lstrip().startswith("#"):
            index, value = map(int, line.split())
            require(index == len(values) and value >= 0, (seq, index))
            values.append(value)
    return values


def reconstruct(directory):
    diff, direct, ranks, totals, tops = (bfile(s, directory) for s in PINS)
    rows, pos = [], 0
    previous = []
    for n in range(81):
        r = ranks[n]
        end = pos + r + 1
        # A334892 counts sets containing n (row 0 is [1]). Sets
        # omitting n are precisely those of the previous interval.
        row = [x + (previous[k] if k < len(previous) else 0)
               for k, x in enumerate(diff[pos:end])]
        require(len(row) == r+1 and min(row) > 0, ("support", n))
        require(sum(row) == totals[n] and row[-1] == tops[n], ("margins", n))
        require(row[:3] == [comb(n,k) for k in range(min(n+1,3))], ("prefix", n))
        if r >= 3:
            require(row[3] == comb(n,3) - (n-1)**2//4, ("triples", n))
        if n <= 70:
            require(row == direct[pos:end], ("direct", n))
        if n == 70:
            require(end == len(direct), "direct length")
        rows.append(row)
        previous, pos = row, end
    require(pos == len(diff), "difference length")
    return rows


def check_replay(path, rows):
    # Check every index, including all terminal zeros output by rows.cpp.
    with path.open(encoding="ascii", newline="") as stream:
        reader = csv.reader(stream)
        require(next(reader) == ["n","k","count"], "replay header")
        for n, row in enumerate(rows[:65]):
            expected = row + ([0] if len(row) <= n else [])
            for k, value in enumerate(expected):
                require(list(map(int, next(reader, []))) == [n,k,value], ("replay",n,k))
        require(next(reader, None) is None, "trailing replay data")
    print("Matched all", sum(map(len, rows[:65])), "positive coefficients through n=64")


def audit(rows, summary):
    tests, failures, ties, interiors, normalized = 0, [], [], [], []
    report = [["n", "r", "first_mode", "last_mode", "min_interior_k",
               "min_interior_ratio", "top_determinant", "min_ulc_interior_k",
               "min_ulc_interior_ratio"]]
    for n, row in enumerate(rows):
        r = len(row)-1
        modes = [k for k,x in enumerate(row) if x == max(row)]
        left, right = modes[0], modes[-1]
        for k in range(r):
            a, b = row[k:k+2]
            if a == b:
                ties.append((n,k))
            require((a < b if k < left else a == b if k < right else a > b),
                    ("unimodality",n,k))
        interior, ulc, top = [], [], ""
        for k in range(1,r):
            a, b, c = row[k-1:k+2]
            gap = b*b - a*c
            tests += 1
            require(gap != 0, ("zero determinant",n,k))
            if gap < 0:
                failures.append((n,k,gap))
            # Ratio for T(n,k) / binom(n,k), computed exactly.
            ratio = Fraction(b*b*k*(n-k), a*c*(k+1)*(n-k+1))
            require((ratio == 1) == (k == 1), ("normalized equality",n,k))
            require((ratio < 1) == (gap < 0), ("normalized failure",n,k))
            if k == r-1:
                top = gap
            else:
                interior.append((Fraction(b*b,a*c),n,k))
                if k >= 2:
                    ulc.append((ratio,n,k))
        interiors.extend(interior)
        normalized.extend(ulc)
        ratio, _, index = min(interior) if interior else ("",n,"")
        u_ratio, _, u_index = min(ulc) if ulc else ("",n,"")
        report.append([n,r,left,right,index,ratio,top,u_index,u_ratio])
    require(ties == [(1,0),(3,1)], ties)
    require(failures == EXPECTED and tests == 1023, (failures,tests))
    require(len(interiors) == 944 and min(interiors)[0] > Fraction(13,10),
            "interior count or ratio")
    require(len(normalized) == 867 and min(normalized) == (Fraction(158,155),80,2),
            "normalized count or ratio")
    print("All rows unimodal. Adjacent ties (n,k):", ties)
    print(tests, "LC tests. Failures (n,k,gap):", failures)
    print(len(interiors), "interiors. Minimum (ratio,n,k):", min(interiors))
    print(len(normalized), "interiors k>=2. Normalized minimum:", min(normalized))
    if summary:
        with summary.open("w",encoding="ascii",newline="") as stream:
            csv.writer(stream,lineterminator="\n").writerows(report)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument("--directory",type=Path)
    source.add_argument("--fetch",action="store_true")
    parser.add_argument("--replay",type=Path,help="CSV from rows 64")
    parser.add_argument("--summary",type=Path,help="write one line of diagnostics per row")
    args = parser.parse_args()
    coefficients = reconstruct(args.directory)
    if args.replay:
        check_replay(args.replay, coefficients)
    audit(coefficients, args.summary)
