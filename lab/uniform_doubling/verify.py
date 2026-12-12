"""Independent finite checks for Doubling.lean. Run with Python 3.9 or later.

The finite search supplements the general proof. All sets use zero-based
coordinates. A one-bit at position j denotes membership of j.
"""

from fractions import Fraction


# (minimum progression length, modulus, allowed digits)
PAIR = (3, 3, (0, 1))
TRIPLE = (3, 7, (0, 1, 3))
TEN = (3, 37, (0, 1, 4, 6, 10, 15, 17, 18, 23, 25))
FOUR_FREE = (4, 5, (0, 1, 2))
FIVE_FREE = (5, 5, (0, 1, 2, 3))
SEVEN_FREE = (7, 7, (0, 1, 2, 3, 4, 5))

# k, list of masks (with multiplicities), length sum, cost sum
CASES = (
    (3, (PAIR, TRIPLE, TEN), Fraction(391, 777), Fraction(14, 15)),
    (3, (PAIR, TRIPLE, (3, 25, (0, 1, 3, 4, 9, 10, 12))), Fraction(271, 525), Fraction(41, 42)),
    (4, (PAIR, FOUR_FREE), Fraction(8, 15), Fraction(5, 6)),
    (5, (PAIR, FIVE_FREE), Fraction(8, 15), Fraction(3, 4)),
    (5, (FIVE_FREE, FIVE_FREE, (5, 9, (0, 1, 2, 3, 5))), Fraction(23, 45), Fraction(7, 10)),
    (7, (FIVE_FREE, FIVE_FREE, SEVEN_FREE), Fraction(19, 35), Fraction(2, 3)),
    (7, (SEVEN_FREE,) * 3 + ((7, 13, (0, 1, 2, 3, 4, 5, 7, 9, 10)),), Fraction(46, 91), Fraction(11, 18)),
)


def check(condition, *details):
    if not condition:
        raise AssertionError(details)


def interval_free(word, k):
    """Intersect k translates for each possible positive difference."""
    for d in range(1, (word.bit_length() - 1) // (k - 1) + 1):
        starts = word
        for i in range(1, k):
            starts &= word >> (i * d)
            if not starts:
                break
        if starts:
            return False
    return True


def check_mask(s, m, digits):
    allowed = set(digits)
    check(len(allowed) == len(digits) and allowed <= set(range(m)), m, digits)
    for a in range(m):
        for d in range(1, m):
            check(any((a + i * d) % m not in allowed for i in range(s)),
                  "cyclic progression", s, m, a, d)
    for j in range(m + 1):
        check(m * sum(i < j for i in digits) >= j * len(digits),
              "prefix", s, m, j)

    # Test every short source set and every truncation of its final block.
    # The test includes an empty source, the empty prefix and a complete block.
    for q in range(6):
        for word in range(1 << (q + 1)):
            if not interval_free(word, s):
                continue
            image = sum(1 << (row * m + i) for row in range(q + 1)
                        if word & (1 << row) for i in digits)
            check(interval_free(image, s), "lift", s, m, q, word)
            for j in range(m + 1):
                taken = image & ((1 << (m * q + j)) - 1)
                full = bin(word & ((1 << q) - 1)).count("1")
                partial = (word >> q) * sum(i < j for i in digits)
                check(bin(taken).count("1") == full * len(digits) + partial,
                      "truncation", s, m, q, word, j)


def maxima(k, limit):
    """Visit each subset once, then take maxima over all permissible spans."""
    r = [0] * (limit + 1)
    for word in range(1 << limit):
        if interval_free(word, k):
            span = word.bit_length()
            r[span] = max(r[span], bin(word).count("1"))
    for n in range(1, limit + 1):
        r[n] = max(r[n - 1], r[n])
        check(r[n] == n if n < k else r[n] <= r[n - 1] + 1, k, n)
    check(r[k] == k - 1, k, r[k])
    return r


def main():
    limit = 20
    masks = {mask for _, group, _, _ in CASES for mask in group}
    for mask in sorted(masks):
        check_mask(*mask)
    print(f"Passed cyclic, prefix and lift checks for {len(masks)} masks.")
    for k, group, length, cost in CASES:
        check(all(s <= k for s, _, _ in group), "forbidden length", k)
        check(sum(Fraction(1, m) for _, m, _ in group) == length, "length", k)
        check(sum(Fraction(1, len(B)) for _, _, B in group) == cost, "cost", k)
        check(2 * length >= 1 and cost < 1, k)
        print(f"k >= {k}, length {length}, cost {cost}, growth {1 / cost}")

    pairs = 0
    lengths = sorted({case[0] for case in CASES})
    for k in lengths:
        r = maxima(k, limit)
        print(f"r_{k}(0..{limit}) = {r}")
        for s, group, length, cost in CASES:
            if k < s:
                continue
            for X in range(limit + 1):
                for _, m, digits in group:
                    q, j = divmod(X, m)
                    # Linear interpolation across a possible jump at q+1.
                    check(len(digits) * ((m - j) * r[q] + j * r[q + 1]) <= m * r[X],
                          "interpolation", k, m, X)
                for n in range(limit + 1):
                    if n <= length * X:
                        check(r[n] <= cost * r[X], "dilation", k, s, n, X)
                        pairs += 1
        print(f"Minimum doubling ratio through N={limit // 2} is "
              f"{min(Fraction(r[2*n], r[n]) for n in range(1, limit // 2 + 1))}")
    print(f"Passed {pairs} finite dilation tests over {len(lengths) * (1 << limit):,} subsets.")


if __name__ == "__main__":
    main()
