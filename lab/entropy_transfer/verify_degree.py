"""Finite regression for the bounded-degree encoding. No external dependencies."""
from collections import Counter
from itertools import combinations
from math import comb


def sites(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask -= bit


def aps(n, k):
    return [sum(1 << (a + i*d) for i in range(k))
            for d in range(1, (n-1)//(k-1) + 1)
            for a in range(n - (k-1)*d)]


def encode(vertices, original, k, d, answers):
    """Query the smallest violating rank. The decoder passes the fingerprint as answers."""
    b = comb(k, 2)
    active = list(enumerate(original))
    start = vertices.bit_count()
    chosen = 0
    additions = Counter()
    charges = Counter()
    events = Counter()
    while True:
        degree = Counter((e.bit_count(), bit) for _, e in active for bit in sites(e))
        for (j, _), count in degree.items():
            if j < k:
                assert count <= d**(j-1) + b
        assert len(set(idx for idx, _ in active)) == len(active)
        assert all(e and e & vertices == e and original[idx] & e == e
                   and original[idx] & ~e & ~chosen == 0 for idx, e in active)
        pivot = min(((j, v) for (j, v), val in degree.items()
                     if j == 1 or val > d**(j-1)),
                    key=lambda item: (item[0], -degree[item], item[1]), default=None)
        if pivot is None:
            break
        j, v = pivot
        accept = bool(answers & v)
        if j == 1:
            assert not accept
            events["forced"] += 1
        new = []
        if accept:
            chosen |= v
            events["accepted"] += 1
        for idx, e in active:
            if not e & v:
                new.append((idx, e))
                continue
            r = e.bit_count()
            if r < k:
                charges[r] += 1
            if accept and j == r:
                additions[j-1] += 1
                new.append((idx, e ^ v))
        active = new
        vertices ^= v

    assert not (chosen & vertices)
    assert all(a & ~chosen for a in original)
    assert Counter(e for _, e in active if e.bit_count() == k) == Counter(
        e for e in original if e & vertices == e)
    assert all(count <= d**(k-1) for (i, _), count in degree.items() if i == k)
    for j in range(1, k):
        terminal = sum(e.bit_count() == j for _, e in active)
        assert additions[j] == charges[j] + terminal
        assert additions[j] <= start * (d**(j-1)+b)
    assert d * chosen.bit_count() <= (k-1)*(b+1)*start
    return chosen, vertices, events


def check(n, k, d):
    edges = aps(n, k)
    direct = [sum(1 << j for j in x) for x in combinations(range(n), k)
              if len({b-a for a, b in zip(x, x[1:])}) == 1]
    assert sorted(edges) == sorted(direct)
    pair = Counter((x, y) for e in edges for x, y in combinations(sites(e), 2))
    assert max(pair.values(), default=0) <= comb(k, 2)
    full = (1 << n) - 1
    leaves = {}
    counts = Counter()
    independent = [all(mask & e != e for e in edges) for mask in range(full+1)]
    for mask, ok in enumerate(independent):
        if not ok:
            continue
        s, rem, events = encode(full, edges, k, d, mask)
        assert s & mask == s and mask & ~(s | rem) == 0
        assert independent[mask ^ s]
        if s not in leaves:
            ds, dr, de = encode(full, edges, k, d, s)
            assert (s, rem, events) == (ds, dr, de)
            leaves[s] = rem
        assert leaves[s] == rem
        counts.update(events)

    # Subset zeta transform for the actual number of independent sets in each leaf.
    totals = list(map(int, independent))
    for bit in sites(full):
        for a in range(full+1):
            if bit & a:
                totals[a] += totals[a ^ bit]
    assert totals[-1] <= sum(totals[v] for v in leaves.values())
    # Every independent input contributes to a leaf with the same weight.
    for a, b in [(1, 1), (1, 2), (1, 4)]:
        value = sum(a**s.bit_count()*b**(n-s.bit_count())
                    for s, ok in enumerate(independent) if ok)
        bound = sum(a**s.bit_count()*(a+b)**v.bit_count()
                    * b**(n-v.bit_count()-s.bit_count()) for s, v in leaves.items())
        assert value <= bound
    return totals[-1], len(leaves), counts["accepted"], counts["forced"]


def profile(n, k):
    """Direct all-subset optimization, with integer arithmetic also for pressure."""
    full = (1 << n) - 1
    edges = aps(n, k)
    sizes = [a.bit_count() for a in range(full+1)]
    maximum, counts, ranks = [], [], []
    for mask in range(full+1):
        induced = [e for e in edges if e & mask == e]
        counts.append(len(induced))
        degree = Counter(v for e in induced for v in sites(e))
        maximum.append(max(degree.values(), default=0))
        ranks.append(max(ranks[mask ^ v] for v in sites(mask)) if induced else sizes[mask])
    for cap in range(1, n+1):
        m = (n+cap-1)//cap
        r_m = ranks[(1 << m)-1]
        v = max(s for s, delta in zip(sizes, maximum) if delta <= cap)
        assert n*r_m <= 4*m*v and m*v <= 5*n*r_m
    for a, b in ((1, 1), (1, 2), (2, 3), (1, 4)):
        denom = b**(k-1)
        score = [denom*s - a**(k-1)*e for s, e in zip(sizes, counts)]
        optimum = max(score)
        assert all(delta*a**(k-1) <= denom for val, delta in zip(score, maximum)
                   if val == optimum)
        # E rank(X_q) >= q sigma(q), with all Bernoulli probabilities scaled by b^n.
        rank_total = sum(r*a**s*(b-a)**(n-s) for r, s in zip(ranks, sizes))
        assert denom*rank_total >= a*optimum*b**(n-1)
        # Z(q) >= (1+q)^sigma(q) after clearing denominators and exponents.
        z = sum(a**s*b**(n-s) for s, e in zip(sizes, counts) if not e)
        assert z**denom >= (a+b)**optimum * b**(n*denom-optimum)
    return n, 4


def multistage(n, k):
    """Replay paths on the original induced edges and test the weighted cover."""
    full = (1 << n) - 1
    edges = aps(n, k)
    inputs = [a for a in range(full+1) if all(a & e != e for e in edges)]
    paths = {}
    for mask in inputs:
        remaining, fixed, history = full, 0, []
        for d in (4, 2, 1):
            induced = [e for e in edges if e & remaining == e]
            s, u, _ = encode(remaining, induced, k, d, mask & remaining)
            assert encode(remaining, induced, k, d, s)[:2] == (s, u)
            assert not fixed & (s | u)
            fixed |= s
            remaining = u
            history.append(s)
        assert mask & ~fixed & ~remaining == 0 and mask & fixed == fixed
        assert paths.setdefault(tuple(history), (fixed, remaining)) == (fixed, remaining)
    for a, b in ((1, 1), (1, 2), (2, 3), (1, 4)):
        def weight(s):
            return a**s * b**(n-s)
        target = sum(weight(mask.bit_count()) for mask in inputs)
        bound = sum(weight(f.bit_count()+mask.bit_count())
                    for f, u in paths.values() for mask in inputs if not mask & ~u)
        assert target <= bound
    return len(inputs), len(paths)


def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    rows = [check(n, k, d) for n in range(1, 13) for k in range(3, 6) for d in (1, 2)]
    assert all(sum(xs) for xs in zip(*rows))
    print("Cases", len(rows))
    print("Independent inputs, distinct branches per case summed, positive and forced pivots")
    print(*[sum(xs) for xs in zip(*rows)])
    # Two triples sharing a pivot. Both pairs remain tagged at termination.
    example = [0b00111, 0b11001]
    assert encode(31, example, 3, 1, 1)[:2] == (1, 30)
    instances = [(n, k) for n in range(1, 13) for k in (3, 4, 5)]
    checks = [profile(n, k) for n, k in instances]
    print("Degree caps and penalty/expectation/pressure comparisons")
    print(*[sum(xs) for xs in zip(*checks)])
    series = [multistage(n, k) for n, k in instances]
    print("Three-stage inputs and paths per case summed")
    print(*[sum(xs) for xs in zip(*series)])
    print("PASS")


if __name__ == "__main__":
    main()
