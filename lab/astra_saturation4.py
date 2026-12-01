"""Exact minimum size, count and least-mask witness for maximal 4-AP-free sets."""
import argparse
import json
from pathlib import Path


def scalar_census(n):
    """Original AS20 exhaustive method, retained as an independent verifier."""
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


def census(n, *, block_bits=16):
    """Classify a block of subsets at once. Each bit represents one subset."""
    if n < 0 or not 1 <= block_bits <= 18:
        raise ValueError("Require n >= 0 and 1 <= block_bits <= 18")
    low = min(n, block_bits)
    slots = 1 << low
    block = (1 << slots) - 1
    # Plane i is set at offset j precisely when j has site i selected.
    planes = []
    for i in range(low):
        run = 1 << i
        planes.append((block // ((1 << run) + 1)) << run)
    sizes = [block]
    for plane in planes:
        next_sizes = [0] * (len(sizes) + 1)
        for size, members in enumerate(sizes):
            next_sizes[size] |= members & ~plane
            next_sizes[size + 1] |= members & plane
        sizes = next_sizes
    edges = [(a, a+d, a+2*d, a+3*d)
             for d in range(1, (n-1)//3 + 1) for a in range(n - 3*d)]
    best, count, witness = n + 1, 0, 0
    for high in range(1 << (n - low)):
        fixed_size = high.bit_count()
        if fixed_size > best:
            continue
        selected = planes + [block if (high >> j) & 1 else 0 for j in range(n - low)]
        blocked = selected.copy()
        free = block
        for a, b, c, d in edges:
            left, right = selected[a] & selected[b], selected[c] & selected[d]
            free &= ~(left & right)
            blocked[a] |= selected[b] & right
            blocked[b] |= selected[a] & right
            blocked[c] |= left & selected[d]
            blocked[d] |= left & selected[c]
        # A free subset is maximal iff adding any absent site completes a progression.
        for choices in blocked:
            free &= choices
        for size, members in enumerate(sizes):
            score = fixed_size + size
            if score > best:
                break
            winners = free & members
            if winners:
                if score < best:
                    best, count = score, 0
                    witness = high * slots + (winners & -winners).bit_length() - 1
                count += winners.bit_count()
                break
    sites = [i + 1 for i in range(n) if witness & (1 << i)]
    return dict(n=n, minimum=best, minimizers=count, witness=sites)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--through", type=int, help="Print a census through N to stdout")
    parser.add_argument("--verify", action="store_true", help="Compare the two exact algorithms on every requested interval")
    args = parser.parse_args()
    through = 20 if args.through is None else args.through
    if through < 1:
        parser.error("The last interval length must be positive.")
    rows = [census(n) for n in range(1, through + 1)]
    if args.verify:
        for row in rows:
            if row != scalar_census(row["n"]):
                raise SystemExit(f"Independent census differs at n={row['n']}")
    serialized = json.dumps(rows, indent=2) + "\n"
    if args.through is None:
        Path(__file__).with_suffix(".json").write_bytes(serialized.encode())
    else:
        print(serialized, end="")
