"""Minimum maximal four-term-progression-free sets in intervals 1 through 20."""
import json
from pathlib import Path


def census(n):
    edges = [sum(1 << (start + j * step) for j in range(4))
             for step in range(1, (n - 1) // 3 + 1) for start in range(n - 3 * step)]
    full = (1 << n) - 1
    best, count, witness = n + 1, 0, None
    for mask in range(full + 1):
        size = mask.bit_count()
        if size > best:
            continue
        covered = mask
        for edge in edges:
            missing = edge & ~mask
            if missing == 0:
                break
            if missing.bit_count() == 1:
                covered |= missing
        else:
            if covered == full:
                if size < best:
                    best, count, witness = size, 0, mask
                count += 1
    sites = [a + 1 for a in range(n) if witness & (1 << a)]
    return dict(n=n, minimum=best, minimizers=count, witness=sites)


if __name__ == "__main__":
    rows = [census(n) for n in range(1, 21)]
    Path(__file__).with_suffix(".json").write_bytes((json.dumps(rows, indent=2) + "\n").encode())
