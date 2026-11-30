"""Finite checks for the disjoint packing lemma. Standard library only."""

from itertools import combinations, product
from pathlib import Path
import sys


def progression_masks(n, k):
    return [
        sum(1 << (start + index * step) for index in range(k))
        for step in range(1, (n - 1) // (k - 1) + 1)
        for start in range(n - (k - 1) * step)
    ]


def free_subsets(n, k):
    edges = progression_masks(n, k)
    return [all(mask & edge != edge for edge in edges) for mask in range(1 << n)]


def largest_inside(free):
    """Largest size of a free submask, via subset dynamic programming."""
    best = [0] * len(free)
    for mask in range(1, len(free)):
        if free[mask]:
            best[mask] = mask.bit_count()
        else:
            remaining = mask
            while remaining:
                bit = remaining & -remaining
                best[mask] = max(best[mask], best[mask ^ bit])
                remaining ^= bit
    return best


def extend(red, occupied, full, window, local_max, previous_colors, free):
    """Test the sum bound and return the largest surviving short translation."""
    size = red.bit_count()
    overlap_sum = 0
    best = 0
    for shift in range(1, window + 1):
        moved = red << shift
        overlap_sum += (moved & occupied).bit_count()
        assert (moved & ~full).bit_count() <= local_max
        remainder = moved & full & ~occupied
        assert free[remainder]
        if remainder.bit_count() > best.bit_count():
            best = remainder
    assert overlap_sum <= size * previous_colors * local_max
    assert best.bit_count() >= size - local_max - size * previous_colors * local_max // window
    return best


def check_translations():
    checked = 0
    summary = []
    for k in (3, 4, 5):
        local = [0]
        for n in range(1, 17):
            full = (1 << n) - 1
            free = free_subsets(n, k)
            best = largest_inside(free)
            size = best[full]
            local.append(size)
            optimal = [mask for mask in range(full + 1) if free[mask] and mask.bit_count() == size]
            for red in optimal:
                for window in range(1, n + 1):
                    blue = extend(red, red, full, window, local[window], 1, free)
                    assert blue.bit_count() <= best[full ^ red]
                    green = extend(red, red | blue, full, window, local[window], 2, free)
                    assert red & blue == red & green == blue & green == 0
                    checked += 1
            if n == 16:
                union = max(mask.bit_count() + best[full ^ mask] for mask in range(full + 1) if free[mask])
                weakest_blue = min(best[full ^ red] for red in optimal)
                summary.append(f"k={k} N=16 max_red={size} optimal_red_sets={len(optimal)} "
                               f"least_best_blue={weakest_blue} two_color_max_union={union}")
    return [f"all k=3..5, N=1..16: {checked} maximizer/window combinations, two extensions each", *summary]


def compare_equal_color_sizes():
    """Independent direct enumeration in a three-symbol alphabet for variants 6 and 24."""
    rows = []
    for n in range(1, 10):
        triples = [(x, y, z) for x, y, z in combinations(range(n), 3) if x + z == 2*y]
        ordinary = insulated = 0
        for colors in product((0, 1, 2), repeat=n):
            size = colors.count(1)
            if size != colors.count(2):
                continue
            if any(colors[x] and colors[x] == colors[y] == colors[z] for x, y, z in triples):
                continue
            ordinary = max(ordinary, size)
            if not any(colors[x] and colors[y] and colors[x] == colors[z] for x, y, z in triples):
                insulated = max(insulated, size)
        rows.append((ordinary, insulated))
    first = next(n for n, (a, b) in enumerate(rows, 1) if a != b)
    assert first == 6 and rows[first-1] == (3, 2)
    return f"balanced maxima (#24, #6), N=1..9: {rows}; first difference N={first}"


if __name__ == "__main__":
    lines = [*check_translations(), compare_equal_color_sizes()]
    output = ("\n".join(lines) + "\n").encode("utf-8")
    if "--verify" in sys.argv:
        if output != Path(__file__).with_name("expected.txt").read_bytes().replace(b"\r\n", b"\n"):
            raise SystemExit("replay differs from expected.txt")
    sys.stdout.buffer.write(output)
