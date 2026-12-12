#!/usr/bin/env python3
"""Serialize the archived integer cyclic duals for the Lean angle 16 checker.

Adapted from the translation basis and affine orbit ordering in the Atlas
lasserre3_agl/l3_agl_solver.py and gen_lasserre3_lean.py. No numeric solver
is needed. All affine and progression witnesses are checked again by Lean.
"""
import argparse
import json
from functools import lru_cache
from itertools import combinations, permutations
from pathlib import Path


def mask(points):
    return sum(1 << x for x in points)


def encode(p, entry):
    inv = [0] + [pow(a, -1, p) for a in range(1, p)]
    ids = {(): 0, (0,): 1, (0, 1): 2}

    def progression(points):
        for a, c in combinations(points, 2):
            b = (a + c) * inv[2] % p
            if b in points:
                return a, b, c
        return None

    def affine(points):
        # A lexicographically minimal image contains 0 and, if possible, 1.
        if len(points) == 1:
            return 1, (-points[0]) % p, 1
        best = None
        for x, y in permutations(points, 2):
            a = inv[(y - x) % p]
            b = (-a * x) % p
            image = tuple(sorted((a * z + b) % p for z in points))
            if best is None or image < best[0]:
                best = image, a, b
        image, a, b = best
        return a, b, ids.setdefault(image, len(ids))

    @lru_cache(maxsize=None)
    def witness(points):
        triple = progression(points)
        if triple is not None:
            return (0, *triple)
        return (1, *affine(points))

    def translate(points):
        return min(tuple(sorted((z - x) % p for z in points)) for x in points)

    reps = [(0,)] + [(0, d) for d in range(1, (p + 1) // 2)]
    reps += sorted({translate((0, a, b)) for a, b in combinations(range(1, p), 2)
                    if progression((0, a, b)) is None})
    m = len(reps)
    if entry["p"] != p or entry["m"] != m:
        raise ValueError("wrong prime or translation basis size")
    rep_wits = [affine(rep) for rep in reps]
    shifts = [[tuple((x + t) % p for x in r) for t in range(p)] for r in reps]
    pairs = []
    for i, left in enumerate(reps):
        left_set = set(left)
        for right in shifts[i:]:
            row = []
            for shifted in right:
                row.extend(witness(tuple(sorted(left_set.union(shifted)))))
            pairs.append(row)
    if len(ids) != entry["n_orbs"]:
        raise ValueError("wrong affine orbit count")

    # Each upper-triangular pair row contains p consecutive tagged quadruples.
    yield [p]
    yield inv
    yield list(map(mask, reps))
    yield list(map(mask, ids))
    yield from rep_wits
    yield from pairs
    for key in ("cos_int", "sin_int"):
        if len(entry[key]) != p:
            raise ValueError("wrong wave table length")
        yield entry[key]
    for t in entry["terms"]:
        if t["kind"] == "B0" and len(t["v"]) == m + 1:
            yield [0, t["w"], *t["v"]]
        elif t["kind"] == "B1" and len(t["a"]) == len(t["b"]) == m:
            yield [1, t["w"], *t["a"], *t["b"]]
        else:
            raise ValueError("malformed square")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    default = Path(__file__).resolve().parents[1] / "lasserre3_agl" / "l3_exact_certs.json"
    parser.add_argument("--source", type=Path, default=default)
    parser.add_argument("--p", type=int, choices=(23, 29), required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    entry = json.loads(args.source.read_text(encoding="utf-8"))["l3_int_sos_duals"][str(args.p)]
    lines = []
    for row in encode(args.p, entry):
        if not all(type(t) is int for t in row):
            raise ValueError("all certificate entries must be integers")
        lines.append(" ".join(map(str, row)))
    args.output.write_bytes(("\n".join(lines) + "\n").encode("ascii"))


if __name__ == "__main__":
    main()
