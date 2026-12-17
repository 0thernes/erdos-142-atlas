# SPDX-License-Identifier: MIT OR Apache-2.0
"""Standard-library cross-check and negative controls for ProjectedCounts.json.

This file neither imports the SAT code nor uses the singleton-word search.
"""
import argparse
import copy
import hashlib
import itertools
import json
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
PRIMES = (5, 7, 11, 13, 17, 19, 23)
CASES = list(itertools.product(PRIMES, range(3)))
SPECIAL = {(5, 1): (24, 3), (5, 2): (112, 27), (7, 2): (267, 8)}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def subsets(p, s):
    """Search increasing subsets directly, for p=5,7 only.

    Bit j records a progression, ordered by final site. The next selected
    site must be at most the earliest final site of any unhit progression.
    A final run of p unselected sites is also forbidden, as are internal
    gaps larger than p, giving the lower bound on the next site.
    """
    n = p * (p - 1) + s
    masks = [0] * (n + 1)
    ends = []
    for end in range(p, n + 1):
        for step in range(1, end):
            if end - (p - 1) * step < 1:
                break
            for j in range(p):
                masks[end - j * step] |= 1 << len(ends)
            ends.append(end)

    def visit(prefix, remaining, todo):
        if not remaining:
            if not todo:
                yield prefix
            return
        lo = max(prefix[-1] + 1 if prefix else 1, n + 1 - remaining * p)
        hi = n + 1 - remaining
        if todo:
            hi = min(hi, ends[(todo & -todo).bit_length() - 1])
        for x in range(lo, hi + 1):
            yield from visit(prefix + (x,), remaining - 1, todo & ~masks[x])

    return set(visit((), p - 1 + s, (1 << len(ends)) - 1))


def ordinary(p, s):
    """Construct every full-class solution.

    The only step divisible by p is p itself. Its progressions are the s
    long residue classes, each requiring one hit if not already included.
    """
    n = p * (p - 1) + s
    classes = [tuple(range(r, n + 1, p)) for r in range(1, p + 1)]
    return {tuple(sorted(full + rest))
            for full in classes
            for rest in itertools.product(*(c for c in classes[:s] if c != full))}


def fingerprint(rows):
    result = hashlib.sha256()
    for values in sorted(rows):
        result.update(b",".join(str(x).encode("ascii") for x in values) + b"\n")
    return result.hexdigest()


def check(rows, reference=None, announce=False):
    require([(row["p"], row["s"]) for row in rows] == CASES, "case coverage")
    transcript = []
    for row in rows:
        p, s = row["p"], row["s"]
        require((row["sites"], row["cardinality"]) == (p * (p - 1) + s, p - 1 + s),
                "domain")
        regular = ordinary(p, s)
        if p in (5, 7):
            total = subsets(p, s)
            require(regular <= total, "full class fails independent subset search")
        else:
            # Zero exceptions for larger primes is the prediction under test.
            # Only the SAT run tests exhaustiveness there.
            total = regular
        exceptions = sorted(total - regular)
        require(row["exceptions"] == [list(h) for h in exceptions], "exception list")
        counts = len(total), len(exceptions)
        require((row["total"], row["off_class"]) == counts, "totals")
        require(counts == SPECIAL.get((p, s), (len(regular), 0)), "issue prediction")
        require(row["off_class_sha256"] == fingerprint(exceptions), "exception digest")
        require(row["all_sha256"] == fingerprint(total), "projection digest")
        transcript.append(f"p={p}, s={s}, extremizers={len(total)}, off-class={len(exceptions)}")
        if announce and exceptions:
            print(f"p={p}, s={s}, total={len(total)}, exceptional={len(exceptions)}, "
                  f"SHA-256={row['off_class_sha256']}")
    if reference is not None:
        require(reference.splitlines() == transcript + ["PASS"], "reference transcript")


def controls(rows):
    """Mutate independent copies. Require the precise intended rejection."""
    for label, target, edit in [
        ("missing final case", "case coverage", lambda r: r.pop()),
        ("wrong total", "totals", lambda r: r[1].update(total=23)),
        ("duplicated exception", "exception list",
         lambda r: r[1]["exceptions"].__setitem__(1, r[1]["exceptions"][0])),
        ("false exception digest", "exception digest",
         lambda r: r[1].update(off_class_sha256="0" * 64)),
        ("false projection digest", "projection digest",
         lambda r: r[1].update(all_sha256="0" * 64)),
    ]:
        bad = copy.deepcopy(rows)
        edit(bad)
        try:
            check(bad)
        except ValueError as error:
            if str(error) != target:
                raise
            print(f"REJECTED {label}")
        else:
            raise RuntimeError(f"accepted negative control: {label}")


def check_lean_lists(rows, source):
    """Ensure the literal arrays in the proof and the census agree."""
    for row in rows:
        if row["off_class"]:
            name = f"p{row['p']}s{row['s']}"
            match = re.search(rf"def {name} : List \(List Nat\) :=\s*([\[\]\d,\s]+)",
                              source)
            require(match and json.loads(match[1]) == row["exceptions"],
                    f"Lean list mismatch for {name}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input", type=Path, default=HERE / "ProjectedCounts.json")
    parser.add_argument("--reference", type=Path, help="optional original Census.txt")
    parser.add_argument("--lean", type=Path, default=HERE / "ProjectedWitnesses.lean")
    args = parser.parse_args()
    rows = json.loads(args.input.read_text(encoding="ascii"))
    reference = args.reference.read_text(encoding="ascii") if args.reference else None
    check(rows, reference=reference, announce=True)
    check_lean_lists(rows, args.lean.read_text(encoding="utf-8"))
    controls(rows)
    print("PASS 21 cases, 6 direct subset searches, 5 negative controls")
    print("PASS 38 Lean witnesses match the JSON")
    if reference is not None:
        print("PASS original Census.txt comparison")


if __name__ == "__main__":
    main()
