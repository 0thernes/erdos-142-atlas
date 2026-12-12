# SPDX-License-Identifier: Apache-2.0
"""Exact small tests for the Fourier-masked order-three construction.

Run with Python 3.8+ (standard library only). Assertions must be enabled.
This exercises the proof's algebra on finite inputs. It does not check an
all-size theorem. We use the simple bounded-generator span mixture, not
any smaller family proposed for growing-order estimates.
"""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, permutations, product
from math import comb

if not __debug__:
    raise RuntimeError("Please run without -O")

R, N, P = 3, 6, 13  # P > 2N
EPS_DEN = 8 * R
V = tuple(range(N))
EMPTY = frozenset()
ROWS = [frozenset(z) for j in range(R + 1) for z in combinations(V, j)]
ALL = [frozenset(z) for j in range(N + 1) for z in combinations(V, j)]


def ap(S):
    return any(a + c == 2 * b for a, b, c in combinations(sorted(S), 3))


ACTIVE = [A for A in ROWS if not ap(A)]


def coeff(A):
    # Signed test vector, deliberately nonzero on the inactive rows too.
    return (1 + sum((i + 2) ** 2 for i in A) % 9) * (-1) ** sum(A)


def projective(u):
    first = next((x % P for x in u if x % P), 0)
    return tuple(x * pow(first, -1, P) % P for x in u) if first else ()


def cross(a, b):
    return tuple(a[i-2] * b[i-1] - b[i-2] * a[i-1] for i in range(3))


def dot(u, v):
    return sum(x * y for x, y in zip(u, v)) % P


# The r=3 subspaces are zero, lines, planes and the whole space.
# Represent a line by its direction and a plane by its normal.
LINES = {projective(v) for v in product(range(-2, 3), repeat=R)} - {()}
PLANES = {projective(cross(u, v)) for u, v in combinations(LINES, 2)}
assert () not in PLANES
NS = 2 + len(LINES) + len(PLANES)


@lru_cache(None)
def annihilators(w):
    # Sum of the character averages over equally weighted subspaces.
    if not any(w):
        return NS
    return 1 + sum(dot(u, w) == 0 for u in LINES) + (projective(w) in PLANES)


def check_span_closure():
    # All signed partial-copy maps on three coordinates, including
    # repetitions and deleted labels. It suffices to check generators.
    count = 0
    for choice in product(range(-R, R + 1), repeat=R):
        for u in LINES:
            image = projective(tuple((u[abs(c) - 1] if c > 0 else -u[abs(c) - 1])
                                     if c else 0 for c in choice))
            assert not image or image in LINES
            count += 1
    # Independent direct averaging over the parameter of each line.
    for u in LINES:
        for w in product(range(-2, 3), repeat=R):
            orbit = Counter((t * dot(u, w)) % P for t in range(P))
            assert orbit == (Counter({0: P}) if dot(u, w) == 0 else
                             Counter(range(P)))
    print(f"span mixture {NS} = 1 + {len(LINES)} + {len(PLANES)} + 1; "
          f"{count} signed generator checks")


def phase_monomials(xs):
    """Expand the product of 8r times each unscaled profile.

    Keys are exponents of independent fourth roots and coefficients of
    independent frequency coordinates. Equal labels still occur separately.
    """
    z = (0,) * R
    terms = {(z, z): 1}
    for x in xs:
        new = Counter()
        for (a, w), n in terms.items():
            new[a, w] += EPS_DEN * n
            for j in range(R):
                for s in (-1, 1):
                    b, v = list(a), list(w)
                    b[j] = (b[j] + s) % 4
                    v[j] = (v[j] + s * x) % P
                    new[tuple(b), tuple(v)] += n
        terms = new
    return terms


@lru_cache(None)
def profile_sum(xs):
    return sum(n * annihilators(w) for (a, w), n in phase_monomials(xs).items()
               if not any(a))


def moment_table(pden):
    # Common integer denominator D. Mix t=(r+j)/(2r), j=0,...,r.
    base = 2 * R * EPS_DEN * pden
    D = NS * (R + 1) * base ** (2 * R)
    y = {A: profile_sum(tuple(sorted(A))) * base ** (2 * R - len(A))
         * sum((R + j) ** len(A) for j in range(R + 1)) for A in ALL}
    assert y[EMPTY] == D
    assert all(4 * pden * y[frozenset([x])] == 3 * D for x in V)
    return y, D


def form(rows, y):
    return sum(coeff(A) * coeff(B) * y[A | B] for A, B in product(rows, repeat=2))


def baseline_variance(y):
    # For overlap H in the centered Bernoulli expansion, the product
    # is a square of the contraction times prod_{h in H} u_h(1-u_h).
    # Here u_i = p f_i. The inner expansion evaluates true repeated powers,
    # with NO Boolean identification of the u_i.
    base = 2 * R * EPS_DEN * 16

    @lru_cache(None)
    def repeat_value(xs):
        return (profile_sum(xs) * base ** (2 * R - len(xs)) *
                sum((R + j) ** len(xs) for j in range(R + 1)))

    parts = [0] * (R + 1)
    for H in ACTIVE:
        containing = [A for A in ACTIVE if H <= A]
        for A, B in product(containing, repeat=2):
            xs = list(A - H) + list(B - H) + list(H)
            w = sum((-1) ** len(J) * repeat_value(tuple(sorted(xs + list(J))))
                    for J in ROWS if J <= H)
            parts[len(H)] += coeff(A) * coeff(B) * w
    assert min(parts) > 0 and sum(parts) == form(ACTIVE, y)
    return parts


def leading_minors(rows, y):
    """Symmetric fraction-free elimination (Bareiss), stops at first failure."""
    A = [[y[I | J] for J in rows] for I in rows]
    n = len(rows)
    last = 1
    for k in range(n):
        pivot = A[k][k]
        if pivot <= 0:
            return k, pivot
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                num = pivot * A[i][j] - A[i][k] * A[k][j]
                A[i][j], rem = divmod(num, last)
                assert rem == 0
        last = pivot
    return n, last


def crossing_patterns(s, a, b):
    X, Y = range(s, s + a), range(s + a, s + a + b)
    tests = []
    for labels in combinations(range(s + a + b), 3):
        L = [x for x in labels if x in X]
        M = [x for x in labels if x in Y]
        if not L or not M:
            continue
        assert min(len(L), len(M)) == 1
        for mid in labels:
            c = tuple(-2 if i == mid else int(i in labels)
                      for i in range(s + a + b))
            tests.append(c)
    return tests


@lru_cache(None)
def signed_union(forms):
    # Inclusion-exclusion on AP predicates true for the given label tuple.
    # Evaluate 1 - prod(1-delta) by expanding only nonzero branches.
    # A branch with a logically forced later predicate cancels in full.
    def visit(k, basis):
        if k == len(forms):
            return (-1) ** len(basis), 1
        row = list(forms[k])
        for j, u in basis:
            row = [(a - row[j] * b) % P for a, b in zip(row, u)]
        if not any(row):
            return 0, 0
        j = next(i for i, x in enumerate(row) if x)
        v = projective(row)
        x, n = visit(k + 1, basis)
        y, m = visit(k + 1, basis + ((j, v),))
        return x + y, n + m

    result, count = visit(0, ())
    assert count <= sum(comb(len(forms), j) for j in
                        range(1 + min(len(forms), 2 * R)))
    return 1 - result


def mask_test(y):
    masked = {A: 0 if ap(A) else v for A, v in y.items()}
    loss = Counter()
    extra, multiple = 0, 0
    for H in ACTIVE:
        extensions = [A for A in ACTIVE if H <= A]
        for A, B in product(extensions, repeat=2):
            X, Y = sorted(A - H), sorted(B - H)
            key = (len(H), len(X), len(Y))
            labels = sorted(H) + X + Y
            hits = tuple(c for c in crossing_patterns(*key) if dot(labels, c) == 0)
            # Exclusions are independent additional deltas in the proof.
            matches = [1 for x in X for z in Y if x == z]
            exclusion = sum((-1) ** j * comb(len(matches), j)
                            for j in range(len(matches) + 1))
            detected = signed_union(hits) * exclusion
            extra += int(bool(matches))
            multiple += int(not matches and len(hits) >= 2)
            assert detected == int(A & B == H and ap(A | B))
            loss[key] += coeff(A) * coeff(B) * y[A | B] * detected
    assert extra and multiple
    assert sum(loss.values()) == form(ACTIVE, y) - form(ROWS, masked)
    return masked, extra, multiple




@lru_cache(None)
def earliest_toggle(forms):
    """Literal sign-reversing involution on all subsets of true forms.

    Any form forced by earlier true ones is itself true. Hence a false
    form can never be the pivot of a subset with nonzero evaluation.
    """
    pivots = {}
    total = 0
    kept = 0
    for bits in range(1 << len(forms)):
        basis = []
        for j, c in enumerate(forms):
            v = list(c)
            for idx, u in basis:
                v = [(x - v[idx] * y) % P for x, y in zip(v, u)]
            if not any(v):
                pivots[bits] = bits ^ (1 << j)
                break
            if bits & (1 << j):
                idx = next(i for i, x in enumerate(v) if x)
                basis.append((idx, projective(v)))
        else:
            assert len(basis) == bin(bits).count("1") <= 2 * R
            kept += 1
            total += (-1) ** bin(bits).count("1")
    for a, b in pivots.items():
        assert pivots[b] == a and (bin(a).count("1") - bin(b).count("1")) % 2 == 1
    assert kept + len(pivots) == 1 << len(forms)
    return 1 - total, len(pivots) // 2


def panel_test(y, masked):
    """No exclusion factors. H is any subset of the full intersection.

    Repeated labels in the two tails denote separate factors of u_i.
    Weight the H panel by prod_{i in H} u_i(1-u_i) times the tail products.
    """
    base = 2 * R * EPS_DEN * 16

    @lru_cache(None)
    def repeated(xs):
        return (profile_sum(xs) * base ** (2 * R - len(xs)) *
                sum((R + j) ** len(xs) for j in range(R + 1)))

    panels = repeated_labels = cancellations = 0
    loss = [0] * (R + 1)
    for A, B in product(ACTIVE, repeat=2):
        weights = 0
        for H in ROWS:
            if not H <= A & B:
                continue
            X, Y = sorted(A - H), sorted(B - H)
            labels = sorted(H) + X + Y
            hits = tuple(c for c in crossing_patterns(len(H), len(X), len(Y))
                         if dot(labels, c) == 0)
            value, pairs = earliest_toggle(hits)
            assert value == signed_union(hits) == int(bool(hits)) == int(ap(A | B))
            panels += 1
            repeated_labels += int(bool(set(X) & set(Y)))
            cancellations += pairs
            w = sum((-1) ** len(J) * repeated(tuple(sorted(labels + list(J))))
                    for J in ROWS if J <= H)
            weights += w
            loss[len(H)] += value * coeff(A) * coeff(B) * w
        assert weights == y[A | B]
    assert sum(loss) == form(ACTIVE, y) - form(ROWS, masked)
    assert repeated_labels and cancellations
    print(f"Unrestricted panels: {panels}, repeated tails: {repeated_labels}, "
          f"earliest-toggle pairs: {cancellations}, loss parts: {loss}")


def autocorrelation(d):
    out = Counter()
    for u, a in d.items():
        for v, b in d.items():
            out[(u - v) % P] += a * b
    return out


def parseval_test():
    # Count powers of a primitive Pth root. Two expressions are equal if
    # coefficient differences are constant, by 1+X+...+X^(P-1)=0.
    checks = 0
    for H in ACTIVE:
        for m in range(1, R - len(H) + 1):
            ordered = [t for t in permutations(V, m)
                       if not H.intersection(t) and H.union(t) in ACTIVE]
            if not ordered:
                continue
            for nu in [(0,) * m, (3,) * m, tuple(range(m)), tuple((-1)**i for i in range(m))]:
                for idx in range(m):
                    for sign in (1, -2):
                        rhs = Counter()
                        lhs = Counter()
                        for x in V:
                            fiber = Counter()
                            for t in ordered:
                                if t[idx] == x:
                                    fiber[dot(t, nu)] += coeff(H.union(t))
                            rhs.update(autocorrelation(fiber))
                        for k in range(P):
                            shifted = Counter()
                            for t in ordered:
                                shifted[(dot(t, nu) + k * sign * t[idx]) % P] += coeff(H.union(t))
                            lhs.update(autocorrelation(shifted))
                        assert len({lhs[u] - P * rhs[u] for u in range(P)}) == 1
                        checks += 1
    print(f"Parseval: {checks} exact one-coordinate shifts")


def lagrange(k, m):
    poly = [Fraction(1)]
    for j in range(R + 1):
        if j == k:
            continue
        s = Fraction(R + j, 2 * R)
        d = Fraction(k - j, 2 * R)
        poly = [((poly[i-1] if i else 0) - s * (poly[i] if i < len(poly) else 0)) / d
                for i in range(len(poly) + 1)]
    return poly[m]


def extraction_test():
    # Check Lagrange on the exact grid. Then check fourth-root extraction
    # coefficientwise before specializing the frequencies (including zero).
    for m, d in product(range(R + 1), repeat=2):
        assert sum(lagrange(k, m) * Fraction(R + k, 2 * R) ** d
                   for k in range(R + 1)) == int(m == d)
    checks = 0
    for A in ACTIVE:
        for H in ACTIVE:
            if not H <= A:
                continue
            xs = tuple(sorted(A - H))
            m = len(xs)
            phase = (1,) * m + (0,) * (R - m)
            extracted = Counter({w: n for (a, w), n in phase_monomials(xs).items()
                                 if a == phase})
            expected = Counter(t + (0,) * (R - m) for t in permutations(xs))
            assert extracted == expected
            checks += 1
    print(f"Lagrange and phase extraction: {checks} row/anchor pairs")


def main():
    check_span_closure()
    extraction_test()
    parseval_test()
    y, D = moment_table(16)
    parts = baseline_variance(y)
    masked, extra, multiple = mask_test(y)
    panel_test(y, masked)
    print(f"N={N}, r={R}, modulus={P}, p=1/16; scale={D}")
    print(f"Q0={sum(parts)}/{D}; anchored parts={parts}")
    print(f"Qmasked={form(ROWS, masked)}/{D}; extra overlaps={extra}, multiple APs={multiple}")
    n, det = leading_minors(ACTIVE, masked)
    assert n == len(ACTIVE) and det > 0
    print(f"All {n} active leading minors positive; {len(ROWS)-n} inactive rows zero")
    balanced = {A: 2 * masked[A] - y[A] for A in ALL}
    n, det = leading_minors(ACTIVE, balanced)
    assert n == len(ACTIVE) and det > 0
    print(f"All {n} active leading minors of 2 M_mask - M_unmasked positive")
    bad, _ = moment_table(2)
    n, det = leading_minors(ACTIVE, {A: 0 if ap(A) else v for A, v in bad.items()})
    assert det < 0
    print(f"Negative control p=1/2: leading minor {n+1} is negative")


if __name__ == "__main__":
    main()
