"""Verify the strict decrease in five-term density at difference cutoff 25."""
from fractions import Fraction


CUTOFF = 25
# Bit zero is the previous site. Appending a one ends a 5-AP iff these four bits are set.
MASKS = [sum(1 << (j * d - 1) for j in range(1, 5)) for d in range(1, CUTOFF + 1)]
LOWER_WORD = "011001010111001101100110110"


def verify():
    # Keep the full word. Every nonempty surviving prefix starts with one.
    words = [0]
    visited = 1
    maximum = 0
    first_empty = None
    for n in range(1, 104):
        masks = MASKS[:(n - 1) // 4]
        next_words = []
        for word in words:
            surplus_zero = 8 * word.bit_count() - 5 * n
            if surplus_zero > 0:
                next_words.append(word << 1)
            if all(word & mask != mask for mask in masks):
                # A one increases the parent's surplus by 3, so the child is positive.
                next_words.append((word << 1) | 1)
                maximum = max(maximum, surplus_zero + 8)
        if not next_words:
            first_empty = n
            break
        visited += len(next_words)
        words = next_words
    if (visited, maximum, first_empty) != (1017956, 42, 103):
        raise ValueError(f"Unexpected traversal: {visited=}, {maximum=}, {first_empty=}")

    attaining = ("111101111011110111100000011110111101111011110000001111011110111101111"
                 "0000001111011110111101111")
    if (len(attaining), attaining.count("1")) != (94, 64):
        raise ValueError("Incorrect finite witness")
    for d in range(1, CUTOFF + 1):
        if any(all(attaining[x + t*d] == "1" for t in range(5)) for x in range(len(attaining) - 4*d)):
            raise ValueError("Forbidden progression in the finite witness")
    length = len(LOWER_WORD)
    published = {0, 1, 2, 3, 5, 6, 7, 8, 10, 11, 12, 13, 15, 17, 25}
    if {(17*x + 17) % length for x in published} != {i for i, bit in enumerate(LOWER_WORD) if bit == "1"}:
        raise ValueError("Period-27 support differs from the stated affine copy of the published witness")
    first = next(d for d in range(1, length + 1)
                 if any(all(LOWER_WORD[(x + t*d) % length] == "1" for t in range(5)) for x in range(length)))
    if first != 27 or Fraction(LOWER_WORD.count("1"), length) != Fraction(5, 9):
        raise ValueError("Incorrect periodic lower witness")
    print(f"{visited} positive-prefix words including empty; first empty level {first_empty}; maximum surplus {maximum}.")
    print("8 f_{5,25}(n) <= 5n+42, attained at n=94. Period 27 gives 5/9 <= beta_5(25) <= 5/8.")


if __name__ == "__main__":
    verify()
