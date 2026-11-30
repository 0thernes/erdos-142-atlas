"""Read half_extension.json, independently enumerate both halves, and check upper bounds."""

import json
from collections import Counter
from pathlib import Path


def legal(mask, k, length):
    for step in range(1, (length - 1) // (k - 1) + 1):
        hits = mask
        # Keep the possible end points after growing the AP one term at a time.
        for _ in range(k - 1):
            hits = (hits << step) & mask
        if hits:
            return False
    return True


def pairs_above(candidates, k, m, limit):
    """A valid pair above limit disproves a claimed upper bound."""
    peak = candidates[0].bit_count()
    for left in candidates:
        size = left.bit_count()
        if size + peak <= limit:
            return
        for right in candidates:
            if size + right.bit_count() <= limit:
                break
            if legal(left | (right << m), k, 2 * m):
                raise ValueError(f"Upper bound {limit} exceeded by halves {left},{right}")


def mask_of(points, n):
    assert len(set(points)) == len(points) and all(1 <= p <= n for p in points)
    return sum(1 << (p - 1) for p in points)


def check(row):
    k, m = row["k"], row["m"]
    candidates = sorted((mask for mask in range(1 << m) if legal(mask, k, m)),
                        key=int.bit_count, reverse=True)
    optimum = candidates[0].bit_count()
    assert optimum == row["half_optimum"]
    prefixes = [mask for mask in candidates if mask.bit_count() == optimum]
    assert len(prefixes) == row["optimal_left_count"]
    witness = mask_of(row["full_witness"], 2 * m)
    assert legal(witness, k, 2 * m) and witness.bit_count() == row["full_optimum"]
    pairs_above(candidates, k, m, row["full_optimum"])
    histogram = Counter()
    for left in prefixes:
        right = next(mask for mask in candidates if legal(left | (mask << m), k, 2 * m))
        histogram[optimum + right.bit_count()] += 1
    assert histogram == {int(key): n for key, n in row["completion_histogram"].items()}
    for key, pair in row["witness_per_total"].items():
        full = mask_of(pair["full"], 2 * m)
        left = mask_of(pair["left"], m)
        assert full & ((1 << m) - 1) == left and left in prefixes
        assert legal(full, k, 2 * m) and full.bit_count() == int(key)
    if "template_test" in row:
        result = row["template_test"]
        submasks = set()
        for prefix in prefixes:
            mask = prefix
            while mask:
                submasks.add(mask)
                mask = (mask - 1) & prefix
        submasks.add(0)
        value = result["best_from_two_templates_after_any_deletions"]
        pairs_above(sorted(submasks, key=int.bit_count, reverse=True), k, m, value)
        full = mask_of(result["witness"], 2 * m)
        assert (full & ((1 << m) - 1)) in submasks and (full >> m) in submasks
        assert legal(full, k, 2 * m) and full.bit_count() == value


if __name__ == "__main__":
    rows = json.loads(Path(__file__).with_name("half_extension.json").read_text())
    expected = {(k, m) for k, stop in [(3, 20), (4, 16), (5, 14)]
                for m in range(1, stop + 1)}
    assert len(rows) == len(expected) == 50
    assert {(r["k"], r["m"]) for r in rows} == expected
    for row in rows:
        check(row)
    print(f"Verified all {len(rows)} interval optima, extension histograms, and witnesses.")
