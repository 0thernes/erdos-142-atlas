"""Finite cross-checks for the eight bounded-step cutoffs, independent of Lean.

Run with Python 3.10+. Add --sat for a separate CNF check using python-sat
(tested with 1.9.dev25). All sites are zero-based. CaDiCaL's return value is
solver evidence, with no proof log. No external tables are read.
"""

import argparse
from itertools import combinations


def prefix(n, period=27, residues=(0, 1, 3, 4, 9, 10, 12, 13)):
    return {i for i in range(n) if i % period in residues}


def triples(sites, cutoff):
    return {(a, b, 2 * b - a) for a, b in combinations(sorted(sites), 2)
            if b - a <= cutoff and 2 * b - a in sites}


def check_14():
    # All possible steps fit in 1..6. Compare with the witness in site order.
    legal = 0
    heavy = []
    sizes = [0] * (1 << 14)
    for mask in range(1 << 14):
        if any(mask & (mask >> d) & (mask >> (2 * d)) for d in range(1, 7)):
            continue
        legal += 1
        sizes[mask] = mask.bit_count()
        if mask.bit_count() >= 8:
            heavy.append({i for i in range(14) if mask & (1 << i)})
    if heavy != [prefix(14)] or len(heavy[0]) != 8:
        raise AssertionError(heavy)
    print(f"n=14: 16384 words, {legal} legal, unique maximum 8.")

    # Max over submasks, one bit at a time. sizes[m] now gives the largest
    # legal subset of the available sites m in a 14-site window.
    for k in range(14):
        bit = 1 << k
        for mask in range(1 << 14):
            if mask & bit:
                sizes[mask] = max(sizes[mask], sizes[mask ^ bit])
    return sizes


def search_41(cutoff, sizes):
    def visit(chosen, free):
        if len(chosen) == 16:
            yield set(chosen)
            return
        while free:
            bit = free & -free
            k = bit.bit_length() - 1
            # Three windows cover the remaining sites. Ignoring triples
            # between windows gives an upper bound on any completion.
            room = sum(sizes[(free >> (k + j)) & 0x3fff] for j in (0, 14, 28))
            if room + len(chosen) < 16:
                return
            free ^= bit
            # If k is included, no later site may finish a triple (i,k,2k-i).
            forbidden = 0
            for i in chosen:
                if k - i <= cutoff:
                    forbidden |= 1 << (2 * k - i)
            yield from visit(chosen + [k], free & ~forbidden)

    # Any larger support would contain several distinct legal 16-subsets.
    found = visit([], (1 << 41) - 1)
    if next(found, None) != prefix(41) or next(found, None) is not None:
        raise AssertionError("Expected exactly the period-27 support.")
    print(f"n=41, D={cutoff}: direct search gives unique maximum 16.")


def sat_41(cutoff):
    from pysat.card import CardEnc, EncType
    from pysat.solvers import Solver

    sites = prefix(41)
    if len(sites) != 16 or triples(sites, cutoff):
        raise AssertionError(sites)
    # Variable i+1 represents site i. Each clause prohibits a single triple.
    cnf = [[-(i + 1), -(i + d + 1), -(i + 2*d + 1)]
           for d in range(1, cutoff + 1) for i in range(41 - 2*d)]
    count = len(cnf)
    cnf.extend(CardEnc.atleast(lits=list(range(1, 42)), bound=16,
                               encoding=EncType.seqcounter).clauses)
    witness = [i + 1 if i in sites else -(i + 1) for i in range(41)]
    with Solver(name="cadical195", bootstrap_with=cnf) as solver:
        if solver.solve(assumptions=witness) is not True:
            raise AssertionError("The witness must satisfy the threshold.")
        # Block exactly this assignment to the 41 sites, irrespective of the
        # counter's auxiliary variables. Larger supports remain candidates.
        solver.add_clause([-literal for literal in witness])
        if solver.solve() is not False:
            raise AssertionError("Expected UNSAT after blocking the witness.")
    print(f"n=41, D={cutoff}: {count} AP clauses, witness SAT, "
          "all other assignments of weight >=16 UNSAT.")


def check_endpoints():
    # D=18 admits a second word of weight 24 at n=68. At n=176 a translated
    # period-19 word even exceeds the proposed maximum of 56.
    other = prefix(68, 19, (0, 2, 3, 7, 8, 10))
    larger = prefix(176, 19, (1, 3, 4, 8, 9, 11))
    if other == prefix(68) or len(other) != 24 or len(larger) != 57:
        raise AssertionError("Incorrect period-19 controls.")
    for sites in (other, larger):
        if triples(sites, 18) or not triples(sites, 19):
            raise AssertionError("The first forbidden step should be 19.")
    print("D=18: distinct 24-site witness at n=68, 57 sites at n=176 "
          "(score 131 > 104).")

    sites = prefix(68)
    forbidden = {(a, a + 27, a + 54) for a in prefix(14)}
    if len(sites) != 24 or triples(sites, 26) or triples(sites, 27) != forbidden:
        raise AssertionError("The first forbidden step should be 27.")
    print("n=68: the period-27 witness is legal at D=26, "
          "with eight forbidden triples at D=27.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sat", action="store_true", help="also run CaDiCaL")
    args = parser.parse_args()
    maxima = check_14()
    for d in (19, 18):
        search_41(d, maxima)
        if args.sat:
            sat_41(d)
    check_endpoints()
