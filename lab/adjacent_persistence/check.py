"""Finite cross-checks for the adjacent-length transfer. Python 3.10+, stdlib."""
from itertools import combinations_with_replacement


def require(condition, data):
    if not condition:
        raise AssertionError(data)


def free(mask, k):
    """Common starting bits of a progression of k terms at a given spacing."""
    if k == 1:
        return mask == 0
    for d in range(1, (mask.bit_length() - 1) // (k - 1) + 1):
        starts = mask
        for i in range(1, k):
            starts &= mask >> (i * d)
            if not starts:
                break
        if starts:
            return False
    return True


def extremal_tables(nmax, kmax):
    legality, r = {}, {}
    for k in range(1, kmax + 1):
        # An n-bit subset occurs once in the largest ambient interval. Its
        # shortest possible prefix has length mask.bit_length(). Take prefix
        # maxima so every smaller mask is allowed at later lengths as well.
        flags = bytearray(free(mask, k) for mask in range(1 << nmax))
        legality[k] = flags
        counts = [0] * (nmax + 1)
        for mask, legal in enumerate(flags):
            if legal:
                n = mask.bit_length()
                counts[n] = max(counts[n], mask.bit_count())
        for n in range(1, nmax + 1):
            counts[n] = max(counts[n], counts[n - 1])
        r[k] = counts
    require(r[1] == [0] * (nmax + 1), r[1])
    require(r[2] == [0] + [1] * nmax, r[2])
    print(f"Exhaustive bit masks at N={nmax}, k=1..{kmax}: {kmax * (1 << nmax)} tests.")
    for k in range(3, kmax + 1):
        print(f"r_{k}(0..{nmax}):", *r[k])
    return legality, r


def transfer_checks(r, nmax, kmax):
    short = ordinary = positive = relevant = selectors = triggered = 0
    for k in range(1, kmax):
        for n in range(nmax + 1):
            for length in range((n + 1) // 2 + 1):
                width = max(0, 2 * length - 1)
                gain = r[k + 1][n] - r[k][n]
                surplus = r[k + 1][length] - r[k][width]
                require(gain >= surplus, ("short", k, length, n))
                short += 1
                positive += surplus > 0
                relevant += surplus > 0 and k >= 3
                if k >= 3 and 2 * length <= n:
                    require(gain >= r[k + 1][length] - 2 * r[k][length],
                            ("transfer", k, length, n))
                    ordinary += 1
    for K in range(4, kmax + 1):
        for length in range(nmax // 2 + 1):
            for b in range(1, nmax + 1):
                selectors += 1
                if 2 ** (K - 3) * (r[3][length] + b) <= r[K][length] + b:
                    triggered += 1
                    require(any(all(r[k][n] + b <= r[k + 1][n]
                                    for n in range(2 * length, nmax + 1))
                                for k in range(3, K)), ("selector", K, length, b))
    print(f"Short transfer: {short} triples, {positive} positive surpluses, {relevant} positive for k >= 3.")
    print(f"Ordinary transfer: {ordinary} triples with k >= 3 and 2L <= N.")
    print(f"Actual positive-gap selector hypotheses met: {triggered}/{selectors}.")


def glue_checks(legality, limit, kmax):
    cases = 0
    for k in range(1, kmax):
        for length in range((limit + 1) // 2 + 1):
            gap = max(0, length - 1)
            tails = [t for t in range(1 << length) if legality[k + 1][t]]
            for m in range(limit - gap - length + 1):
                for s in range(1 << m):
                    if legality[k][s]:
                        for t in tails:
                            mask = s | (t << (m + gap))
                            require(legality[k + 1][mask], ("glue", k, m, length, s, t))
                            cases += 1
    print(f"All legal block pairs with total length at most {limit}: {cases} joins.")
    # The k-1 equally spaced old points and the two new ones form an
    # arithmetic progression if the buffer loses one site. Neither block
    # alone is long enough to contain its forbidden progression.
    failures = 0
    for k in range(3, kmax):
        for length in range(2, 10):
            d = length - 1
            m = (k - 2) * d + 1
            s = sum(1 << (i * d) for i in range(k - 1))
            t = 1 | (1 << d)
            require(free(s, k) and free(t, k + 1), (k, length))
            require(free(s | (t << (m + length - 1)), k + 1), ("correct", k, length))
            require(not free(s | (t << (m + length - 2)), k + 1), ("shortened", k, length))
            failures += 1
    print(f"Negative controls: reducing L-1 to L-2 breaks {failures} constructed joins.")
    print("Example k=3, L=2, m=2, S=T={0,1}: {0,1,3,4} becomes {0,1,2,3}.")


def selector_model():
    """Exercise the arithmetic selector independently of sparse small examples."""
    checks = hits = positive = multi = 0
    for K in range(4, 9):
        factor = 2 ** (K - 3)
        for v in combinations_with_replacement(range(17), K - 2):
            best = max(y - 2 * x for x, y in zip(v, v[1:]))
            for b in range(17):
                checks += 1
                if factor * (v[0] + b) <= v[-1] + b:
                    require(best >= b, ("model", v, b))
                    hits += 1
                    positive += b > 0
                    multi += b > 0 and K > 4
    require(multi > 0, "No multistep positive threshold was exercised")
    print(f"Synthetic monotone vectors, K=4..8, entries and b in 0..16: {checks} tests.")
    print(f"Selector triggered {hits} times, {positive} positive, {multi} positive multistep.")
    print("Synthetic tests concern only the finite affine inequality.")


def main():
    nmax, kmax = 18, 8
    legality, r = extremal_tables(nmax, kmax)
    transfer_checks(r, nmax, kmax)
    glue_checks(legality, 14, kmax)
    selector_model()
    print("All finite checks passed. No asymptotic inference from enumeration.")


if __name__ == "__main__":
    main()
