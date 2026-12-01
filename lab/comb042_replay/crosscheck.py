"""Independently check the committed 40-site table by joining two 20-site halves."""

import csv
from fractions import Fraction
from pathlib import Path


def join_halves(size, halves, crossing):
    """Combine admissible halves whose union contains none of the crossing triples."""
    for left_size in range(size - 9, 10):
        for left in halves[left_size]:
            blocked = [right_part for left_part, right_part in crossing if left & left_part == left_part]
            for right in halves[size - left_size]:
                if all(right & mask != mask for mask in blocked):
                    mask = left | (right << 20)
                    yield tuple(site + 1 for site in range(40) if mask & (1 << site))


def enumerate_supports():
    split = 1 << 20
    triples = [(1 | 1 << gap | 1 << (2 * gap)) << start
               for gap in range(1, 20) for start in range(40 - 2 * gap)]
    internal = [mask for mask in triples if mask < split]
    crossing = [(mask % split, mask // split) for mask in triples if mask % split and mask >= split]
    halves = {size: [] for size in range(6, 11)}
    for mask in range(split):
        size = mask.bit_count()
        if size in halves and all(mask & triple != triple for triple in internal):
            halves[size].append(mask)
    # A larger subset has a ten-point subset. Any fifteen-point support must
    # therefore have at least six sites in each half, and at most nine.
    if halves[10] or next(join_halves(16, halves, crossing), None) is not None:
        raise ValueError("unexpected half maximum or size-16 support")
    return set(join_halves(15, halves, crossing))


def incoming_probabilities(sites):
    """Propagate incoming amplitudes on fixed arrays with unused zero edge cells."""
    origin = 41
    left = [0] * 83
    right = left.copy()
    left[origin] = right[origin] = 1
    for step in range(1, 41):
        next_left = [0] * len(left)
        next_right = next_left.copy()
        for j in range(origin - step, origin + step + 1):
            next_right[j] = left[j - 1] + right[j - 1]
            back = left[j + 1] - right[j + 1]
            next_left[j] = -back if j + 1 - origin in sites else back
        left, right = next_left, next_right

    denominator = 1 << 41
    masses = [a * a + b * b for a, b in zip(left, right)]
    return {
        "return_prob": Fraction(masses[origin], denominator),
        "participation": Fraction(denominator**2, sum(a**4 for a in left + right)),
        "second_moment": Fraction(sum(p * (j - origin)**2 for j, p in enumerate(masses)), denominator),
        "mass_within_5": Fraction(sum(masses[origin - 5:origin + 6]), denominator),
        "norm": Fraction(sum(masses), denominator),
    }


def main():
    supports = enumerate_supports()
    table = Path(__file__).with_name("extremal_supports.tsv")
    with table.open(encoding="ascii", newline="") as stream:
        rows = list(csv.DictReader(stream, delimiter="\t"))
    if len(rows) != 20 or len(supports) != 20:
        raise ValueError("unexpected support count")
    for row in rows:
        sites = tuple(map(int, row["sites"].split(",")))
        supports.remove(sites)  # rejects absent and repeated supports
        for field, value in incoming_probabilities(sites).items():
            if Fraction(row[field]) != value:
                raise ValueError(f"{sites} {field}: expected {value}, found {row[field]}")
    print("Independent half-interval census and incoming walk agree on all 20 supports and 100 exact values.")


if __name__ == "__main__":
    main()
