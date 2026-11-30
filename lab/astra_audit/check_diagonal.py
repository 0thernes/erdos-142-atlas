"""Exhaustive finite checks for the base-p digit bound in the diagonal-limits note."""
from fractions import Fraction
from itertools import product
import json
from math import isqrt


def layers(n, k, p):
    stop = (n - 1) // (k - 1)
    places = []
    power = 1
    while power <= stop:
        places.append(power)
        power *= p
    return places


def verify(n, k, survivors):
    for d in range(1, (n - 1) // (k - 1) + 1):
        for start in range(n - (k - 1) * d):
            assert any(start + i*d not in survivors for i in range(k))


def greedy(n, k, p, places):
    survivors = set(range(n))
    for power in places:
        counts = [0]*p
        for x in survivors:
            counts[(x // power) % p] += 1
        banned = counts.index(min(counts))
        survivors = {x for x in survivors if (x // power) % p != banned}
    verify(n, k, survivors)
    return len(survivors)


def main():
    cases = masks = extrema = 0
    for k in range(3, 14):
        for p in range(2, k+1):
            if any(p % q == 0 for q in range(2, isqrt(p)+1)):
                continue
            for n in range(1, 97):
                places = layers(n, k, p)
                estimate = n * Fraction(p-1, p)**len(places)
                assert greedy(n, k, p, places) >= estimate
                cases += 1
                if n <= 32:
                    total = 0
                    for banned in product(range(p), repeat=len(places)):
                        word = {x for x in range(n) if all((x//s) % p != b for s,b in zip(places,banned))}
                        verify(n, k, word)
                        total += len(word)
                        masks += 1
                    assert Fraction(total, p**len(places)) == estimate
    for k in range(3, 9):
        previous = 0
        for n in range(1, 15):
            triples = [sum(1 << (a+j*d) for j in range(k))
                       for d in range(1, (n-1)//(k-1)+1)
                       for a in range(n-(k-1)*d)]
            best = max(m.bit_count() for m in range(1 << n) if all(m&t != t for t in triples))
            assert best - previous in {0,1}
            for p in (2,3,5,7):
                if p <= k:
                    assert best >= n*Fraction(p-1,p)**len(layers(n,k,p))
            previous = best
            extrema += 1
    print(json.dumps(dict(greedy_cases=cases, all_small_masks=masks, exact_extrema=extrema), sort_keys=True))


if __name__ == "__main__":
    main()
