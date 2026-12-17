"""Finite checks of the score-96 family for the bounded-step 3-AP problem.

Run with Python 3.10+. Check the predicted words for all 128 choices
of optional steps 20 through 26. Add --sat to check exhaustiveness at
28 test points. Use --long-sat for four 96-site tests with a single
additional step above 26. Both flags can be combined and use python-sat
(tested with 1.9.dev25). Each CaDiCaL run starts from scratch. The
verdicts have no retained proof logs.
"""

import argparse
from itertools import combinations


T = "11011000011011"
E = "101101000101101"
C = "110110000011011"
REQUIRED = frozenset(range(1, 20))
OPTIONAL = range(20, 27)
TRIGGERS = {23, 26}


def candidates(q, forbidden):
    standard = T + ("0" * 13 + T) * q
    words = ["0" + standard, standard + "0", E + ("0" * 12 + E) * q]
    if q == 0:
        words.append(C)
    elif q == 1 or TRIGGERS.isdisjoint(forbidden):
        # Lengthen exactly one gap, immediately before the next copy of T.
        words.extend(standard[:k] + "0" + standard[k:]
                     for k in range(27, len(standard), 27))
    return words


def check_15():
    # All steps fit in 1..7. A bitwise intersection detects each triple.
    heavy = {format(m, "015b") for m in range(1 << 15)
             if m.bit_count() >= 8 and
             not any(m & (m >> d) & (m >> (2*d)) for d in range(1, 8))}
    if heavy != set(candidates(0, REQUIRED)):
        raise AssertionError(heavy)
    print("n=15: exhaustive search of 32768 masks gives four maxima of weight 8.")


def triple_steps(word):
    sites = {i for i, bit in enumerate(word) if bit == "1"}
    return {b - a for a, b in combinations(sorted(sites), 2) if 2*b - a in sites}


def check_family(q):
    # The isolated gap at q=1 is harmless. With at least two gaps the
    # boundary between lengths 13 and 14 creates triples of steps 23 and 26.
    words = candidates(q, REQUIRED)
    if len(set(words)) != len(words) or len(words) != 3 + max(1, q):
        raise AssertionError(words)
    for word in words:
        if len(word) != 27*q + 15 or word.count("1") != 8*(q + 1):
            raise AssertionError(word)
    steps = [triple_steps(word) for word in words]
    first = [min(ds, default=None) for ds in steps]
    expected = [None] * 4 if q <= 1 else [27] * 3 + [23] * q
    if first != expected:
        raise AssertionError((q, steps))
    for size in range(len(OPTIONAL) + 1):
        for extra in combinations(OPTIONAL, size):
            forbidden = REQUIRED.union(extra)
            legal = [w for w, ds in zip(words, steps) if ds.isdisjoint(forbidden)]
            if legal != candidates(q, forbidden):
                raise AssertionError((q, extra, legal))
    print(f"n={27*q + 15}: first triple steps {first}, "
          f"predictions matched for {2**len(OPTIONAL)} step sets.")


def sat(q, label, forbidden, *, words=None):
    from pysat.card import CardEnc, EncType
    from pysat.solvers import Solver

    n, target = 27*q + 15, 8*(q + 1)
    if words is None:
        words = candidates(q, forbidden)
    cnf = [[-(i + 1), -(i + d + 1), -(i + 2*d + 1)]
           for d in sorted(forbidden) for i in range(n - 2*d)]
    cnf.extend(CardEnc.atleast(lits=list(range(1, n + 1)), bound=target,
                               encoding=EncType.seqcounter).clauses)
    with Solver(name="cadical195", bootstrap_with=cnf) as solver:
        for word in words:
            bits = [i if bit == "1" else -i for i, bit in enumerate(word, 1)]
            if solver.solve(assumptions=bits) is not True:
                raise AssertionError((n, label, "rejected witness", word))
            # Block only this full site assignment. Counter variables remain
            # free and every strictly larger support is still a candidate.
            solver.add_clause([-lit for lit in bits])
        if solver.solve() is not False:
            raise AssertionError((n, label, "unexpected model", solver.get_model()))
    if words:
        print(f"n={n}, {label}: {len(words)} witnesses SAT, "
              f"all other assignments of weight >={target} UNSAT.")
    else:
        print(f"n={n}, {label}: weight >={target} UNSAT.")


def check_long_sat():
    # The three persistent words precede the three stretched gaps in
    # left-to-right order. Only the middle stretch escapes step 41.
    words = candidates(3, REQUIRED)
    persistent = words[:3]
    for d, expected in ((41, persistent + [words[4]]), (27, []),
                        (32, persistent), (40, words)):
        forbidden = REQUIRED | {d}
        legal = [w for w in words if triple_steps(w).isdisjoint(forbidden)]
        if legal != expected:
            raise AssertionError((d, legal, expected))
        sat(3, f"S=1..19+{{{d}}}", forbidden, words=expected)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sat", action="store_true", help="run 28 bounded-step SAT checks")
    parser.add_argument("--long-sat", action="store_true", help="test steps 41, 27, 32 and 40 separately at n=96")
    args = parser.parse_args()
    check_15()
    for q in range(4):
        check_family(q)
        if args.sat:
            for d in (19, 22, 23, 26):
                sat(q, f"D={d}", range(1, d + 1))
            # Maximal trigger-free set, then each minimal triggering set.
            sat(q, "S=1..22+{24,25}", [*range(1, 23), 24, 25])
            sat(q, "S=1..19+{23}", [*range(1, 20), 23])
            sat(q, "S=1..19+{26}", [*range(1, 20), 26])
    if args.long_sat:
        check_long_sat()
