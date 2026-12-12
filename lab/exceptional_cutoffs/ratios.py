"""Reproduce the v0.24.3 three-term doubling table and test the cyclic lift.

Run python -B ratios.py to regenerate ratios.tsv beside this file, or pass
--check to verify it without writing. Only the Python standard library is used.

Input provenance (fixed historical snapshot, independent of future updates)
  * Raff and Zeilberger, arXiv:0907.2831, give the three-term table through
    cutoff 17. The collective 0thernes/erdos-142-atlas extends it.
  * The Joint Fixed Point, 9 Dec 2026 PDF, Appendix K pp. 72-73, lists the
    constant runs through 51. Section 3, p. 11, gives the later runs from
    Cutoff52Plateau.lean, Cutoff65Plateau.lean and Cutoff69Plateau.lean.
    These supersede the preliminary bounds for 52-64 on pp. 73-75.
  * The Senior's Complete Lesson Plan, Field Guide & Verification Bible,
    pp. 9 and 11, records the CutoffFrontierV021 bounds at 85-90.
    The synced v0.24.3 Interactive Verification Lab already computes 1-42
    (D-Flow, Exact Doubling Ratios) and displays those numerator bounds.

Status: derived. The independent automaton below computes cutoffs 1-11.
Larger cutoffs are inputs. This script does not replay their optimality
certificates. Finite ratios do not settle slow variation or exceptional scales.
"""

import argparse
from fractions import Fraction
from itertools import product
from pathlib import Path


# Inclusive first and last cutoff, numerator and denominator of beta_3.
PLATEAUS = (
    (1, 2, 2, 3),
    (3, 3, 1, 2),
    (4, 8, 4, 9),
    (9, 9, 2, 5),
    (10, 10, 4, 11),
    (11, 11, 1, 3),
    (12, 12, 56, 177),
    (13, 18, 6, 19),
    (19, 26, 8, 27),
    (27, 27, 2, 7),
    (28, 28, 8, 29),
    (29, 36, 10, 37),
    (37, 38, 10, 39),
    (39, 51, 3, 13),
    (52, 64, 14, 65),
    (65, 68, 14, 69),
    (69, 84, 1, 5),
)
BOUNDS_85_TO_90 = (Fraction(17, 91), Fraction(5, 26))


def require(condition, message):
    if not condition:
        raise ValueError(message)


def table():
    beta = {}
    previous = Fraction(1)
    for first, last, num, den in PLATEAUS:
        value = Fraction(num, den)
        require(first == len(beta) + 1 and last >= first, "gap or overlap in cutoffs")
        require(0 < value < previous, "constant runs must strictly decrease")
        beta.update(dict.fromkeys(range(first, last + 1), value))
        previous = value
    require(len(beta) == 84, "expected 84 exact cutoff inputs")
    lo, hi = BOUNDS_85_TO_90
    require(0 < lo < hi < beta[84], "invalid frontier interval")

    rows = ["D\tbeta3_D\tbeta3_2D_lower\tbeta3_2D_upper\tratio_lower\tratio_upper\tstatus"]
    for d in range(1, 46):
        if 2 * d <= 84:
            low = high = beta[2 * d]
        else:
            low, high = lo, hi
        left, right = low / beta[d], high / beta[d]
        require(0 < left <= right <= 1, f"invalid ratio at D={d}")
        status = "exact" if left == right else "enclosure"
        fields = (d, beta[d], low, high, left, right, status)
        rows.append("\t".join(map(str, fields)))
    return beta, "\n".join(rows) + "\n"


def automaton_density(d):
    """Compute beta_3(d) from scratch by exact recurrence of path weights.

    A state remembers the last 2d bits, newest first from the low bit.
    Start from zeros and enumerate only reachable states. Appending a one
    is legal iff no pair at distances j and 2j is occupied for 1 <= j <= d.
    The vector v_n records the maximum weight of n future bits at each state.
    Its zero-state entry is the unrestricted optimum for length n at cutoff d.
    Adding a constant to every entry commutes with the update. Thus a repeated
    normalized vector forces an exact additive period at all later lengths.
    The common gain divided by the period is the limiting density.
    """
    mask = (1 << (2 * d)) - 1
    pairs = [(1 << (j - 1)) | (1 << (2 * j - 1)) for j in range(1, d + 1)]
    states = [0]
    index = {0: 0}
    edges = []
    for state in states:  # Traverse the growing queue in insertion order.
        zero = (state << 1) & mask
        can_add = all(state & pair != pair for pair in pairs)
        for nxt in (zero, zero + 1) if can_add else (zero,):
            if nxt not in index:
                index[nxt] = len(states)
                states.append(nxt)
        edges.append((index[zero], index[zero + 1] if can_add else None))

    v = [0] * len(states)
    seen = {}
    for n in range(512):  # Fail explicitly if this small-instance test changes.
        key = tuple(weight - v[0] for weight in v)
        if key in seen:
            start, initial = seen[key]
            return Fraction(v[0] - initial, n - start)
        seen[key] = n, v[0]
        v = [v[z] if o is None else max(v[z], 1 + v[o]) for z, o in edges]
    raise ValueError(f"no normalized vector repeated at D={d} within test budget")


def admissible(word, k, d):
    """Test the infinite periodic word, including steps with repeated residues."""
    return not any(
        all(word[(a + i * step) % len(word)] for i in range(k))
        for a in range(len(word)) if word[a]
        for step in range(1, d + 1)
    )


def check_lift():
    """Exhaust nonempty factors of periods 1..5, k=3..5 and D=1..3."""
    words = [w for n in range(1, 6) for w in product((0, 1), repeat=n) if any(w)]
    trials = 0
    for k in range(3, 6):
        cyclic = [b for b in words if admissible(b, k, len(b) - 1)]
        for d in range(1, 4):
            for a in words:
                if not admissible(a, k, d):
                    continue
                for b in cyclic:
                    lifted = tuple(x * y for x in a for y in b)
                    cutoff = len(b) * (d + 1) - 1
                    require(sum(lifted) == sum(a) * sum(b), "incorrect lift count")
                    require(admissible(lifted, k, cutoff), f"failed lift {k,d,a,b}")
                    trials += 1

    # Negative controls: half-turns count, and the next step can fail.
    require(not admissible((1, 0, 1, 0), 3, 2), "half-turn wrongly allowed")
    cantor = (1, 1, 0, 1, 1, 0, 0, 0, 0)  # A=B=110 at D=2, m=3
    require(admissible(cantor, 3, 8) and not admissible(cantor, 3, 9),
            "wrong endpoint on period-nine witness")
    return trials


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--check", action="store_true", help="verify TSV without writing")
    args = parser.parse_args()
    beta, expected = table()
    for d in range(1, 12):
        actual = automaton_density(d)
        require(actual == beta[d], f"automaton at D={d}: {actual} != {beta[d]}")
    trials = check_lift()
    out = Path(__file__).with_name("ratios.tsv")
    if args.check:
        if not out.is_file() or out.read_text(encoding="utf-8") != expected:
            raise SystemExit("ratios.tsv missing or inconsistent with inputs")
    else:
        out.write_bytes(expected.encode("utf-8"))
    print("Checked" if args.check else "Wrote", "ratios.tsv (42 exact, 3 enclosures)")
    print(f"Recomputed beta_3(1..11) by automaton, checked {trials} finite cyclic lifts")


if __name__ == "__main__":
    main()
