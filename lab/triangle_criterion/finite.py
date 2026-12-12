"""Finite diagnostics for the triangular and rectangle criteria. Python 3.12.

Run 'python finite.py' to regenerate finite.tsv, or 'python finite.py --check'
to compare it byte for byte. Bit x represents the integer x in [0,n).
If several masks attain a maximum, keep the numerically smallest mask.
For rectangle ties, keep the smallest width. All comparisons are exact.
"""
from pathlib import Path
import sys

LIMIT = 22
BRUTE_LIMIT = 12
TABLE = Path(__file__).with_name("finite.tsv")
HEADER = (
    "k", "n", "rank", "ways", "peak", "peak_mask", "peak_size",
    "best_rank_weight", "best_rank_mask", "rect_capacity", "rect_width",
    "count_width", "count_max",
)


def require(condition, context):
    if not condition:
        raise ValueError(context)


def enumerate_prefixes(k, limit):
    """Search the tree of admissible binary prefixes, carrying size and weight."""
    # A newly completed progression has to end at the new site x.
    forbidden = [
        [sum(1 << (x - j * d) for j in range(1, k))
         for d in range(1, x // (k - 1) + 1)]
        for x in range(limit)
    ]
    ways = [0] * (limit + 1)
    # The two maximizations use separate orderings.
    weighted = [(-1, 0)] * (limit + 1)
    fullest = [(-1, -1, 0)] * (limit + 1)

    def visit(n, mask, size, weight):
        ways[n] += 1
        if (weight, -mask) > weighted[n]:
            weighted[n] = weight, -mask
        if (size, weight, -mask) > fullest[n]:
            fullest[n] = size, weight, -mask
        if n == limit:
            return
        # Extending [0,n) adds 2 to each existing weight. The new site weighs 1.
        extended = weight + 2 * size
        visit(n + 1, mask, size, extended)
        for prior in forbidden[n]:
            if mask & prior == prior:
                return
        visit(n + 1, mask | (1 << n), size + 1, extended + 1)

    visit(0, 0, 0, 0)
    return list(zip(ways, weighted, fullest))


def brute(k, n):
    """Independent reference by testing each mask and all starts and steps."""
    progressions = [
        set(range(start, start + k * d, d))
        for start in range(n) for d in range(1, n)
        if start + (k - 1) * d < n
    ]
    legal = []
    for mask in range(1 << n):
        sites = {x for x in range(n) if (mask >> x) & 1}
        if any(ap <= sites for ap in progressions):
            continue
        weight = sum(2 * n - 1 - 2 * x for x in sites)
        legal.append((len(sites), weight, -mask))
    return len(legal), max(z[1:] for z in legal), max(legal)


def rows(k):
    stats = enumerate_prefixes(k, LIMIT)
    for n in range(BRUTE_LIMIT + 1):
        require(stats[n] == brute(k, n), ("reference", k, n))
    for n in range(1, LIMIT + 1):
        ways, (peak, neg_mask), (rank, best, neg_full) = stats[n]
        widths = range((n + 1) // 2, n + 1)
        capacity, neg_width = max(((2*n-a) * stats[a][2][0], -a) for a in widths)
        count, neg_count_width = max((stats[a][0] ** (2*n-a), -a) for a in widths)
        # One-scale finite consequences, independent of any asymptotic hypothesis.
        require(1 << rank <= ways <= 1 << n, ("rank bound", k, n))
        require(n*rank <= best <= peak <= rank*(2*n-rank), ("weight", k, n))
        require(n*rank <= capacity <= peak, ("rectangle", k, n))
        require(max(1 << capacity, ways ** n) <= count, ("row count", k, n))
        for a in range(n + 1):
            w_a, _, (r_a, _, _) = stats[a]
            w_b, _, (r_b, _, _) = stats[n-a]
            require((2*n-a)*r_a <= peak, ("compression", k, n, a))
            require(r_a <= rank <= r_a+r_b, ("split rank", k, n, a))
            require(w_a <= ways <= w_a*w_b, ("split count", k, n, a))
        for m in range(1, n + 1):
            q, d = divmod(n, m)
            upper = m*(m+1)*q*stats[q][2][0] + 2*d*rank
            require(peak <= upper, ("block bound", k, n, m))
        yield (k, n, rank, ways, peak, hex(-neg_mask), (-neg_mask).bit_count(),
               best, hex(-neg_full), capacity, -neg_width, -neg_count_width, count)


def main():
    if sys.argv[1:] not in ([], ["--check"]):
        raise SystemExit("usage: python finite.py [--check]")
    data = [r for k in (3, 4, 5) for r in rows(k)]
    content = "".join("\t".join(map(str, r)) + "\n" for r in [HEADER, *data])
    if sys.argv[1:]:
        require(TABLE.read_bytes() == content.encode("ascii"), "finite.tsv differs")
    else:
        TABLE.write_bytes(content.encode("ascii"))
    print(f"Verified {len(data)} rows, full-mask reference through n={BRUTE_LIMIT}.")
    print("First strict example per k, or 'none' within the table.")
    for k in (3, 4, 5):
        for field, label in [(7, "best rank weight"), (9, "rectangle capacity")]:
            first = next((r for r in data if r[0] == k and r[4] > r[field]), None)
            print(k, "peak >", label, first if first else "none")


if __name__ == "__main__":
    main()
