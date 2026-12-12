"""Check an integer certificate for the 5/3 dilation bound. Python 3.9+.

The symbolic cancellation uses arbitrary mesh values F_i. The exhaustive
checks below are separate diagnostics, independent of Lean and of any LP
solver. No floating-point arithmetic is used.
"""

from collections import Counter


# Each tuple is (positive weight, a, b). Each row has sign <= 0.
# Glue uses F_a + F_b - F_(2a+b) for a >= b.
GLUE = (
    (4, 14, 14), (4, 38, 38), (4, 42, 32), (8, 47, 24),
    (2, 102, 96), (30, 105, 90), (2, 108, 84), (2, 111, 78),
    (30, 112, 76), (2, 114, 72), (2, 115, 70), (30, 116, 68),
    (24, 118, 64), (8, 119, 62),
)
# Split uses F_(a+b) - F_a - F_b.
SPLIT = (
    (8, 24, 38), (2, 32, 32), (8, 47, 119), (8, 14, 166),
    (16, 62, 118), (26, 64, 116), (30, 68, 112), (2, 72, 108),
    (2, 78, 102), (2, 84, 96), (15, 90, 90), (2, 70, 111),
    (30, 76, 105),
)
# Monotonicity uses F_a - F_b for a <= b.
MONO = ((2, 114, 115), (32, 180, 181))
DEN = 300


def check(condition, *details):
    if not condition:
        raise AssertionError(details)


def rows():
    """Keep repeated indices, including the two occurrences in a diagonal row."""
    for w, a, b in GLUE:
        check(a >= b, "glue order", a, b)
        yield "glue", w, ((a, 1), (b, 1), (2*a+b, -1))
    for w, a, b in SPLIT:
        yield "split", w, ((a+b, 1), (a, -1), (b, -1))
    for w, a, b in MONO:
        check(a <= b, "monotone order", a, b)
        yield "monotone", w, ((a, 1), (b, -1))


def certificate():
    coefficients = Counter()
    check((len(GLUE), len(SPLIT), len(MONO)) == (14, 13, 2), "row counts")
    for kind, w, terms in rows():
        check(type(w) is int and w > 0, kind, w)
        for i, sign in terms:
            check(type(i) is int and 0 <= i <= DEN, kind, i)
            coefficients[i] += sign*w
    residual = {i: c for i, c in coefficients.items() if c}
    check(residual == {180: 133, 300: -132}, "unexpected residual", residual)
    print("14 glue + 13 split + 2 monotone rows give 133 F_180 - 132 F_300 <= 0.")


def maxima(k, limit):
    """Compute r_k on all prefixes by rejecting subsets containing a forbidden mask."""
    forbidden = [sum(1 << (a+i*d) for i in range(k))
                 for d in range(1, (limit-1)//(k-1)+1)
                 for a in range(limit-(k-1)*d)]
    r = [0]*(limit+1)
    for word in range(1 << limit):
        if all(word & mask != mask for mask in forbidden):
            n = word.bit_length()
            r[n] = max(r[n], bin(word).count("1"))
    for n in range(1, limit+1):
        r[n] = max(r[n], r[n-1])
        check(r[n] - r[n-1] in (0, 1), "increment", k, n)
    check(r[k-1] == r[k] == k-1, "first obstruction", k)
    return r


def interpolate(r):
    """Return 300 R(p/300) and verify both integer support formulas."""
    values = []
    for p in range(DEN*(len(r)-1)+1):
        q, j = divmod(p, DEN)
        value = DEN*r[q] if j == 0 else (DEN-j)*r[q]+j*r[q+1]
        lower = max(DEN*y - max(0, DEN*i-p) for i, y in enumerate(r))
        upper = min(DEN*y + max(0, p-DEN*i) for i, y in enumerate(r))
        check(lower == value == upper, "interpolation", p, lower, value, upper)
        values.append(value)
    return values


def main():
    certificate()
    limit = 16
    lengths = range(3, 8)
    comparisons = 0
    for k in lengths:
        r = maxima(k, limit)
        values = interpolate(r)
        for x in range(limit+1):
            # F_i = R(i*x/300), rescaled by 300 for integral arithmetic.
            F = [values[i*x] for i in range(DEN+1)]
            for kind, _, terms in rows():
                check(sum(c*F[i] for i, c in terms) <= 0, kind, terms, k, x)
            check(133*F[180] <= 132*F[300], "mesh", k, x)
            for n in range(3*x//5+1):
                check(133*r[n] <= 132*r[x], "dilation", k, n, x)
                comparisons += 1
    print(f"Checked {len(lengths)*(1 << limit):,} subsets for k=3..7, all "
          f"p/300 in [0,{limit}], and {comparisons} integer comparisons.")


if __name__ == "__main__":
    main()
