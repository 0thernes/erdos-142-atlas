"""Check optimal period-p densities for step cutoff 19 and all p up to 40."""
from fractions import Fraction

from half_extension import maximum_completions, predecessor_masks


def periodic_constraints(period):
    # Record each modular triple once, at its largest index in the word.
    # A repeated residue still represents distinct positions in the infinite word.
    predecessors = [set() for _ in range(period)]
    for start in range(period):
        for step in range(1, 20):
            positions = {start, (start + step) % period, (start + 2 * step) % period}
            last = max(positions)
            predecessors[last].add(sum(1 << i for i in positions if i != last))
    return predecessors


def main():
    # Within 40 consecutive positions, all three-term APs have step at most 19.
    # Therefore the unrestricted interval maxima are valid suffix upper bounds.
    caps = {0: 0}
    ordinary = predecessor_masks(3, 40)
    for length in range(1, 41):
        caps[length] = maximum_completions(0, 0, length, ordinary, caps)[0]
    maxima = []
    for period in range(20, 41):
        # Every nonempty periodic word has a rotation whose first bit is occupied.
        count, (word,) = maximum_completions(1, 1, period, periodic_constraints(period), caps)
        for start in range(period):
            for step in range(1, 20):
                assert not all(word & (1 << ((start + j * step) % period)) for j in range(3))
        maxima.append(count)
    expected = [5, 6, 6, 6, 6, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 9, 8, 10, 8, 10, 11]
    assert maxima == expected
    ratios = [Fraction(c, p) for p, c in enumerate(maxima, start=20)]
    assert max(ratios) == Fraction(8, 27) and ratios.count(max(ratios)) == 1
    print("Periods 1 through 19 allow only the empty word (step equal to period).")
    print("Maxima for periods 20 through 40:", maxima)
    print("Best density up through period 40 is 8/27, attained at period 27.")


if __name__ == "__main__":
    main()
