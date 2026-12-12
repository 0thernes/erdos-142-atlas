"""Independent finite checks for SP46. Run with Python 3.10+ and no packages."""

from fractions import Fraction
from itertools import product

SEED_MAX = 17
HORIZON = 27


def require(ok, where):
    if not ok:
        raise AssertionError(where)


def low(n):
    return (1 << n) - 1


def free(bits):
    """A triple of difference d leaves a bit in the three-way intersection."""
    for d in range(1, (bits.bit_length() + 1) // 2):
        if bits & (bits >> d) & (bits >> (2 * d)):
            return False
    return True


def valid(bits, n, seed, m):
    return 0 <= bits <= low(n) and bits & low(m) == seed and free(bits)


def sites(bits):
    return tuple(i for i in range(bits.bit_length()) if bits & (1 << i))


def enumerate_forward():
    """Independent second method. Mark each future completion when taking a site."""
    r = [0] * (HORIZON + 1)
    total = [0] * (HORIZON + 1)

    def visit(n, reverse, banned, size):
        total[n] += 1
        if size > r[n]:
            r[n] = size
        if n == HORIZON:
            return
        visit(n + 1, reverse << 1, banned >> 1, size)
        if not banned & 1:
            # Bit n-1-y of reverse forbids site 2n-y measured from n+1.
            visit(n + 1, (reverse << 1) | 1, (banned >> 1) | reverse, size + 1)

    visit(0, 0, 0, 0)
    return r, total


def constrained(legal, r):
    """Compare direct prefix classes to backward optimization on the prefix tree."""
    cases = misses = 0
    for n, masks in enumerate(legal):
        best = {bits: bits.bit_count() for bits in masks}
        for m in range(n, -1, -1):
            direct = {}
            for bits in masks:
                seed = bits & low(m)
                direct[seed] = max(direct.get(seed, 0), bits.bit_count())
            require(best == direct and len(best) == len(legal[m]), (m, n))
            cases += len(best)
            misses += sum(v < r[n] for v in best.values())
            if m == 3 and n == 5:
                require(r[m] == 2 and best[0b101] == 3 and r[n] == 4, "seed")
            if m:
                best = {s: max(best[s], best.get(s | (1 << (m - 1)), 0))
                        for s in legal[m - 1]}
    print(f"Exact prefix optima for 0 <= M <= N <= {SEED_MAX}: {cases} cases, "
          f"{misses} below r(N) (including M=N).")
    print("The optimal seed {0,2} at M=3 reaches only 3 at N=5, where r(5)=4.")
    require(valid(0b01101, 5, 0b101, 3), "legal witness")
    require(not valid(0b11101, 5, 0b101, 3), "corrupted witness accepted")
    print("Corruption test passed. Adding site 4 creates the triple (0,2,4).")


def shifts(legal):
    instances = moves = deletions = 0
    for m, l in product(range(5), range(8)):
        for seed, donor in product(legal[m], legal[l]):
            old, new = sites(seed), sites(donor)
            budget = len(old) * len(new) ** 2
            buckets = [[] for _ in range(6)]
            for x, y, z in product(old, new, new):
                idx = max(0, x + z - 2 * y) - 2 * m
                if 0 <= idx < len(buckets):
                    buckets[idx].append(y)
            for t in range(1, 7):
                instances += 1
                winner = min(range(t), key=lambda i: len(buckets[i]))
                require(t * len(buckets[winner]) <= budget, "averaging")
                for i in range(t):
                    moves += 1
                    keep = donor
                    for y in buckets[i]:
                        keep &= ~(1 << y)
                    deletions += (donor ^ keep).bit_count()
                    u = seed | (keep << (2 * m + i))
                    require(valid(u, l + 2 * m + t, seed, m), (seed, donor, t, i))
                    if i == winner:
                        require(t * len(new) <= t * u.bit_count() + budget, "loss")
    print(f"Shift check for M=0..4, L=0..7, t=1..6: {instances} instances, "
          f"{moves} translations, {deletions} discarded sites across translations.")


def geometric(legal, r):
    lengths = (1, 3, 9)
    maxima = [[b for b in legal[l] if b.bit_count() == r[l]] for l in lengths]
    paths = set()
    reflected = 0
    worst = Fraction(1)
    for blocks in product(*maxima):
        # Reflect each block separately. Reflections can coincide with other choices.
        for flip in product((False, True), repeat=len(lengths)):
            bits = 1
            for l, b, f in zip(lengths, blocks, flip):
                if f:
                    b = sum(1 << (l - 1 - i) for i in sites(b))
                require(b in maxima[lengths.index(l)], "reflection")
                bits |= b << (2 * l)
            paths.add(bits)
            reflected += 1
            require(valid(bits, HORIZON, 1, 1), "cross-block triple")
            for n in range(1, HORIZON + 1):
                count = (bits & low(n)).bit_count()
                require(4 * count >= r[n], (bits, n))
                worst = min(worst, Fraction(count, r[n]))
    print(f"Geometric family through {HORIZON}: {len(paths)} distinct paths, "
          f"{reflected} orientations including repeats, minimum count/r(N) = {worst}.")


def main():
    r, total = enumerate_forward()
    legal = [[b for b in range(1 << n) if free(b)] for n in range(SEED_MAX + 1)]
    for n, masks in enumerate(legal):
        require(len(masks) == total[n] and max(map(int.bit_count, masks)) == r[n], n)
    print(f"Forward enumeration found {total[-1]} legal sets at N={HORIZON}.")
    print(f"r(0)..r({HORIZON}) =", *r)
    print(f"Independent bit checks on {sum(1 << n for n in range(SEED_MAX + 1))} "
          f"binary strings agree in counts and optima through {SEED_MAX}.")
    constrained(legal, r)
    shifts(legal)
    geometric(legal, r)
    print("All finite checks passed.")


if __name__ == "__main__":
    main()
