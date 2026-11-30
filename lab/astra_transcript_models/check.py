"""Exact extremizers of the two golden-ratio predicates in transcript object 19."""
from __future__ import annotations

import csv
from itertools import combinations
from math import isqrt
from pathlib import Path
import sys


def floor_phi_times(n: int) -> int:
    return (n + isqrt(5 * n * n)) // 2


def forbidden_edges(n: int, model: str) -> list[tuple[int, int, int]]:
    edges = []
    for a, b in combinations(range(1, n + 1), 2):
        u = b - a
        p = floor_phi_times(u)
        if model == "floor_offsets":
            offsets = range(p, floor_phi_times(u + 1) + 1)
        elif model == "successive_gap_tolerance":
            offsets = (u + p, u + p + 1)
        else:
            raise ValueError(model)
        edges.extend((a, b, a + v) for v in offsets if b < a + v <= n)
    return edges


def direct_edges(n: int, model: str) -> set[tuple[int, int, int]]:
    """Independent quadratic comparison with phi, across all distinct triples."""
    def sign_at(v: int, u: int) -> int:
        return v * v - u * v - u * u

    edges = set()
    for a, b, c in combinations(range(1, n + 1), 3):
        u = b - a
        if model == "floor_offsets":
            z = c - a
            forbidden = sign_at(z + 1, u) > 0 and sign_at(z, u + 1) < 0
        else:
            w = c - b
            forbidden = sign_at(w + 1, u) > 0 and sign_at(w - 1, u) < 0
        if forbidden:
            edges.add((a, b, c))
    return edges


def initial_bit(vertex: int) -> int:
    return 1 << (vertex - 1)


def optimum(n: int, edges: list[tuple[int, int, int]]) -> tuple[int, int, tuple[int, ...]]:
    endings = [[] for _ in range(n + 1)]
    for a, b, c in edges:
        endings[b].append((initial_bit(a), initial_bit(c)))
    best, count, witness = -1, 0, 0

    def visit(chosen: int, candidates: int, size: int) -> None:
        nonlocal best, count, witness
        if size + candidates.bit_count() < best:
            return
        if candidates == 0:
            if size > best:
                best, count, witness = size, 0, chosen
            count += 1
            return
        first = candidates & -candidates
        remaining = candidates ^ first
        allowed = remaining
        for earlier, later in endings[first.bit_length()]:
            if earlier & chosen:
                allowed &= ~later
        visit(chosen | first, allowed, size + 1)
        visit(chosen, remaining, size)

    visit(0, (1 << n) - 1, 0)
    vertices = tuple(v for v in range(1, n + 1) if initial_bit(v) & witness)
    return best, count, vertices


def brute_force(n: int, edges: set[tuple[int, int, int]]) -> tuple[int, int]:
    masks = [sum(initial_bit(v) for v in edge) for edge in edges]
    best, count = -1, 0
    for subset in range(1 << n):
        size = subset.bit_count()
        if size < best or any(subset & mask == mask for mask in masks):
            continue
        if size > best:
            best, count = size, 0
        count += 1
    return best, count


def check_corner_steps() -> None:
    for length in range(2, 257):
        denominator, numerator = 1, 1
        while denominator < length:
            denominator, numerator = denominator + numerator, denominator + 2 * numerator
        assert length <= denominator < 3 * length
        assert denominator < numerator <= 2 * denominator
        for step in range(1, length + 1):
            assert floor_phi_times(step * denominator) == step * numerator
        assert (length - 1) * (2 * denominator + numerator) < 12 * length * length


def enumerate_rows():
    for n in range(1, 33):
        for model in ("floor_offsets", "successive_gap_tolerance"):
            edges = forbidden_edges(n, model)
            direct = direct_edges(n, model)
            assert len(edges) == len(direct) and set(edges) == direct
            size, count, witness = optimum(n, edges)
            assert len(witness) == size
            assert all(not set(edge).issubset(witness) for edge in direct)
            if n <= 15:
                assert (size, count) == brute_force(n, direct)
            yield n, model, len(edges), size, count, " ".join(map(str, witness))


def main() -> None:
    check_corner_steps()
    rows = list(enumerate_rows())
    fields = ("N", "model", "forbidden_triples", "maximum", "maximizers", "example")
    table = Path(__file__).with_name("golden_ratio.tsv")
    if sys.argv[1:] == ["--write"]:
        with table.open("w", encoding="utf-8", newline="") as stream:
            writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
            writer.writerow(fields)
            writer.writerows(rows)
    elif sys.argv[1:]:
        raise SystemExit("usage: python check.py [--write]")
    with table.open(encoding="utf-8", newline="") as stream:
        saved = list(csv.reader(stream, delimiter="\t"))
    assert saved[0] == list(fields)
    assert saved[1:] == [list(map(str, row)) for row in rows]
    print(f"{len(rows)} exact rows verified, two edge encodings through N=32, "
          "independent all-subset optima and counts through N=15, "
          "corner transfer steps checked for L=2..256")


if __name__ == "__main__":
    main()
