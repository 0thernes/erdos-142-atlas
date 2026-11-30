"""Verify the seven-site Sherali–Adams identity in the Boolean polynomial quotient."""
from collections import Counter
from fractions import Fraction
from itertools import combinations


def upper_polynomial():
    # g_E = 2 - sum_{i in E} x_i, multiplied by x_3 or its complement.
    certificate = [((0,1,2), True), ((1,2,3), False), ((3,4,5), False),
                   ((4,5,6), True), ((0,3,6), False)]
    poly = Counter()
    for triple, complement in certificate:
        assert triple[1]-triple[0] == triple[2]-triple[1] > 0
        factors = [((), 1), ((3,), -1)] if complement else [((3,), 1)]
        g = [((), 2)] + [((v,), -1) for v in triple]
        for a, t in factors:
            for b, s in g:
                poly[tuple(sorted(set(a+b)))] += t*s
    return {m:c for m,c in poly.items() if c}


def main():
    target = {():4, **{(i,):-1 for i in range(7)}}
    assert upper_polynomial() == target
    witness = (0,1,4,5)
    assert all(a+c != 2*b for a,b,c in combinations(witness,3))
    # One omitted outside-complement row (1-x_6)(2-x_0-x_1-x_2).
    x, pair = Fraction(2,3), Fraction(1,3)
    omitted_row = 2 - 3*x - 2*x + 3*pair
    assert omitted_row == -Fraction(1,3)
    assert Fraction(7)*x == Fraction(14,3)
    print("Five valid rows sum to 4-sum(x_i). The four-point witness attains equality.")
    print("Uniform (2/3,1/3) gives -1/3 in the omitted row; its objective is 14/3.")


if __name__ == "__main__":
    main()
