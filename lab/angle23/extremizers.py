"""Independent extremizer counts by span. No imported table of interval maxima."""
from __future__ import annotations

from collections import Counter
from collections.abc import Iterator


def anchored(length: int, size: int, spans: list[int]) -> Iterator[tuple[int, ...]]:
    """All three-free sets meeting both ends of [0,length), in increasing order."""
    last = length - 1
    chosen = [0]

    def visit(forbidden: int) -> Iterator[tuple[int, ...]]:
        remaining = size - len(chosen)
        if remaining == 1:
            if not (forbidden >> last) & 1:
                yield (*chosen, last)
            return

        # The suffix from the next point through last must hold 'remaining'
        # points. The prefix through that next point also needs enough room.
        start = max(chosen[-1] + 1, spans[len(chosen) + 1] - 1)
        for x in range(start, length - spans[remaining] + 1):
            if (forbidden >> x) & 1:
                continue
            blocked = forbidden
            for y in chosen:
                blocked |= 1 << (2 * x - y)
            if (blocked >> last) & 1:
                continue
            chosen.append(x)
            yield from visit(blocked)
            chosen.pop()

    yield from visit(0)


def verify() -> None:
    # A shortest set has both endpoints, and deleting its last point
    # establishes the strict increase in minimum lengths.
    spans = [0, 1]
    for k in range(2, 19):
        for length in range(spans[-1] + 1, 55):
            if next(anchored(length, k, spans), None) is not None:
                spans.append(length)
                break
        else:
            raise ValueError(f"No witness for size {k} up to 54")
    print("Minimum lengths for 1..18 points", spans[1:])
    if spans[-2:] != [51, 54]:
        raise ValueError("Unexpected jump locations")

    for n, k, expected in [(51, 17, 14), (52, 17, 50), (53, 17, 156), (54, 18, 2)]:
        seen = set()
        distribution = Counter()
        for length in range(spans[k], n + 1):
            for points in anchored(length, k, spans):
                for start in range(n - length + 1):
                    shifted = tuple(x + start for x in points)
                    if shifted in seen or len(set(shifted)) != k or not 0 <= shifted[0] <= shifted[-1] < n:
                        raise ValueError("Invalid enumeration")
                    if any(2*b-a in shifted for a in shifted for b in shifted if a < b):
                        raise ValueError("Progression found")
                    seen.add(shifted)
                    distribution[length] += 1
        reverse = {tuple(n - 1 - x for x in reversed(s)) for s in seen}
        if reverse != seen or len(seen) != expected:
            raise ValueError(f"Count or reflection mismatch at {n}")
        print(f"N={n}, maximum={k}, count={len(seen)}, by length={dict(distribution)}")


if __name__ == "__main__":
    verify()
