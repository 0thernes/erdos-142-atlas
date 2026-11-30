"""Verify explicit lower bounds and their first excluded steps by direct cyclic tests."""
from fractions import Fraction


def verify(period, residues):
    active = set(residues)
    assert all(0 <= a < period for a in active) and len(active) == len(residues)
    for step in range(1, period + 1):
        witnesses = [i for i in range(period)
                     if {i, (i + step) % period, (i + 2 * step) % period} <= active]
        assert len(witnesses) == (len(active) if step == period else 0), (period, step, witnesses)
    print(f"period {period}, density {Fraction(len(active), period)}, steps 1-{period-1} valid")


if __name__ == "__main__":
    verify(52, [0, 1, 3, 7, 8, 10, 18, 32, 37, 38, 41, 43])
    verify(65, [0, 3, 11, 12, 16, 23, 27, 28, 36, 39, 41, 47, 57, 63])
