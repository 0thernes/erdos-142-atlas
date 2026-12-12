"""Finite controls for the short-block construction. Python 3.10+ standard library.

Bits are numbered from zero. Test every optimizer on four successive
shells, then every cut up to the start of the next occupied interval.
"""
from itertools import product

if not __debug__:
    raise RuntimeError("Run without -O to enable all checks.")


def free(bits, k):
    """Intersect translates, independently of the search's row masks."""
    for d in range(1, (bits.bit_length() - 1) // (k - 1) + 1):
        starts = bits
        for i in range(1, k):
            starts &= bits >> (d * i)
            if not starts:
                break
        if starts:
            return False
    return True


def exhaustive(m, k):
    best, winners = -1, set()
    for bits in range(1 << m):
        if free(bits, k):
            score = bits.bit_count()
            if score > best:
                best, winners = score, set()
            if score == best:
                winners.add(bits)
    return winners


def exact(k):
    """All optimizers for each length 0..32, pruning by exact suffix maxima."""
    rows = [[] for _ in range(32)]
    for x in range(32):
        for d in range(1, x // (k - 1) + 1):
            rows[x].append(sum(1 << (x - i*d) for i in range(1, k)))
    r, blocks = [0], {0: {0}}
    for m in range(1, 33):
        best, winners = r[-1], set()  # append a zero to a previous optimizer

        def extend(x, bits, size):
            nonlocal best, winners
            if x and size + r[m-x] < best:
                return
            if x == m:
                if size > best:
                    best, winners = size, set()
                winners.add(bits)
                return
            # A progression first becomes possible at its last occupied site.
            for row in rows[x]:
                if bits & row == row:
                    break
            else:
                extend(x+1, bits | (1 << x), size+1)
            extend(x+1, bits, size)

        extend(0, 0, 0)
        assert winners and all(b.bit_count() == best and free(b, k) for b in winners)
        r.append(best)
        blocks[m] = winners
    for m in range(18):
        assert blocks[m] == exhaustive(m, k), (k, m)
    return r, blocks


def check(k, n):
    r, blocks = exact(k)
    widths = (1, 2, 4, 8)
    # The next possible occupied site is 2*n*16. Later shells cannot
    # change any tested prefix [0, N), including the last one.
    end = 32*n
    upper = r.copy()
    for m in range(33, end+1):
        # Any free set restricts to free sets on both consecutive intervals.
        upper.append(min(upper[i] + upper[m-i] for i in range(1, m)))
    choices = []
    for w in widths:
        start = 2*n*w
        assert (n+2)*w <= start and start + 4*w == 2*(n+2)*w
        choices.append([b << start for b in blocks[4*w]])
    families, tight = 0, set()
    for pieces in product(*choices):
        bits = 15 + sum(pieces)
        assert bits.bit_count() == 4 + sum(r[4*w] for w in widths)
        assert free(bits, k), (k, n, bits)
        families += 1
        count = 0
        for m in range(1, end+1):
            count += (bits >> (m-1)) & 1
            slack = n*count - 2*upper[m]
            assert slack >= 0, (k, n, bits, m, count, upper[m])
            if m <= 32 and slack == 0:
                tight.add(m)
            if (k, n, m) == (11, 3, 6):
                assert (count, r[m]) == (4, 6)
                assert 3*count == 2*r[m] and 4*count < 3*r[m]
    assert tight == ({6} if k == 11 else set())
    print(f"k={k} n={n} exact maxima 4,8,16,32={[r[4*w] for w in widths]} "
          f"choices={[len(row) for row in choices]} families={families} "
          f"N=1..{end} cuts={families*end} exact equalities through 32={sorted(tight)}")
    return families, families*end


if __name__ == "__main__":
    cases = ((5, 6), (6, 5), (7, 4), (11, 3))
    results = [check(*pair) for pair in cases]
    print(f"Independent subsets through 17 inclusive (including length zero): "
          f"{len(cases)*((1 << 18)-1)}")
    print(f"Exact maxima and complete optimizer lists through 32 inclusive: "
          f"{33*len(cases)} length/parameter pairs including zero")
    print(f"Four-shell free sets: {sum(f for f, _ in results)}")
    print(f"Prefix comparisons: {sum(c for _, c in results)} "
          "(exact through 32, subadditive upper bounds thereafter)")
    print("Negative control k=11 n=3 N=6: 4/6 = 2/3, ruling out any larger "
          "uniform fraction for this construction, including 3/4.")
