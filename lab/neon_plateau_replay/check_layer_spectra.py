"""Check all occupied three-term progression steps in the score-96 family.

Python 3.10+ with the standard library suffices. For each candidate word,
a forbidden set S permits the word exactly when S misses its step spectrum.
Comparing spectra therefore covers every S on the tested words. This finite
check does not establish that the list of maximizers is exhaustive.
"""

import argparse


# Bit j represents position j, starting with position zero at the left edge.
# Build from occupied offsets independently of the string-based SAT replay.
T = sum(1 << j for j in (0, 1, 3, 4, 9, 10, 12, 13))
E = sum(1 << j for j in (0, 2, 3, 5, 9, 11, 12, 14))
C = sum(1 << j for j in (0, 1, 3, 4, 10, 11, 13, 14))


def spectrum(mask: int, n: int) -> set[int]:
    """Test every possible positive difference, including the last that fits."""
    return {d for d in range(1, (n - 1) // 2 + 1)
            if mask & (mask >> d) & (mask >> (2 * d))}


def middle_steps(q: int, i: int) -> set[int]:
    """Predicted spectrum when the extra zero follows block i (zero-based)."""
    steps = {27 * t + e for t in range(1, q // 2 + 1)
             for e in (-4, -1, 0, 1, 2, 5)}
    # For odd q, the central gap removes only the last of these extra steps.
    steps.update(27 * k + 14 for k in range(1, (q + 1) // 2)
                 if not (2 * k + 1 == q and i == k))
    return steps


def cases(q: int):
    standard = sum(T << (27 * j) for j in range(q + 1))
    echo = sum(E << (27 * j) for j in range(q + 1))
    common = {27 * t for t in range(1, q // 2 + 1)}
    yield "left", standard << 1, common
    yield "right", standard, common
    yield "echo", echo, common
    if q == 0:
        yield "C", C, set()
    for i in range(q):
        # Keep blocks 0 through i fixed and delay every subsequent block.
        fixed = standard & ((1 << (27 * (i + 1))) - 1)
        delayed = (standard ^ fixed) << 1
        yield f"middle({i})", fixed | delayed, middle_steps(q, i)


def check(q: int) -> int:
    n = 27 * q + 15
    seen = set()
    for label, mask, expected in cases(q):
        if mask in seen or mask.bit_length() > n or mask.bit_count() != 8 * (q + 1):
            raise AssertionError(f"q={q} {label} duplicate or malformed mask {mask:#x}")
        seen.add(mask)
        actual = spectrum(mask, n)
        if actual != expected:
            extra = actual - expected
            detail = ""
            if extra:
                d = min(extra)
                hits = mask & (mask >> d) & (mask >> (2 * d))
                a = (hits & -hits).bit_length() - 1
                detail = f" witness={(a, a + d, a + 2*d)}"
            raise AssertionError(f"q={q} {label} missing={sorted(expected - actual)} "
                                 f"unexpected={sorted(extra)}{detail}")
    if len(seen) != 3 + max(q, 1):
        raise AssertionError(f"q={q} wrong family size {len(seen)}")
    return len(seen)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-q", type=int, default=64, help="inclusive, default 64")
    args = parser.parse_args()
    if args.max_q < 0:
        parser.error("--max-q must be nonnegative")
    count = sum(check(q) for q in range(args.max_q + 1))
    print(f"q=0..{args.max_q}, lengths 15..{27 * args.max_q + 15} in steps of 27. "
          f"All {count} candidate spectra matched.")
