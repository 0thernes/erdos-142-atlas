"""Exact lifting tests on half-open rational windows. No floating point."""
from fractions import Fraction
from itertools import product

# (denominator, (low, high) per band). See the paper for normalization.
WINDOWS = {
    5: (6, [(0, 4), (0, 3)]),
    6: (15, [(0, 10), (3, 11)]),
    7: (14, [(0, 9), (2, 11)]),
    8: (24, [(0, 16), (4, 19)]),
    9: (6, [(0, 4), (1, 5)]),
    10: (240, [(0,156),(36,201),(0,156),(69,201),(0,189),(36,201)]),
    11: (240, [(0,160),(50,206),(0,170),(40,206),(0,160),(40,206)]),
    12: (240, [(0,160),(40,208),(0,160),(72,206),(0,192),(40,208)]),
    13: (240, [(0,140),(20,212),(0,140),(71,215),(4,191),(20,212)]),
    14: (240, [(3,192),(32,214),(0,152),(36,214),(0,156),(72,216)]),
    15: (240, [(0,175),(40,215),(0,160),(43,215),(0,163),(55,215)]),
    16: (240, [(39,192),(15,201),(0,194),(0,240),(74,159),(72,240)]),
}


def density(window):
    M, bands = window
    return Fraction(sum(u-l for l, u in bands), len(bands)*M)


def bad_path(k, window):
    """Return a feasible mixed carry path or None. Prune only empty intervals."""
    M, bands = window
    m = len(bands)
    if not all(0 <= l < u <= M for l, u in bands):
        raise ValueError(window)

    def explore(B, h, bounds, lo, hi, mask):
        j = len(bounds)
        a, b = bands[h % m]
        L, U = (h-j*B)*M + a, (h-j*B)*M + b
        for i, (Li, Ui) in enumerate(bounds):
            lo = max(lo, Fraction(L-Ui, j-i))
            hi = min(hi, Fraction(U-Li, j-i))
            if lo >= hi:
                return None
        here = bounds + [(L, U)]
        if j+1 == k:
            if mask == 3:
                slope = (lo+hi)/2
                base = max(l-i*slope for i, (l, _) in enumerate(here))
                return base/(M*m), (M*B+slope)/(M*m)
            return None
        for bit in (0, 1):
            fail = explore(B, h+B+bit, here, lo, hi, mask | (1 << bit))
            if fail is not None:
                return fail
        return None

    for h0, B in product(range(m), repeat=2):
        result = explore(B, h0, [], Fraction(0), Fraction(M), 0)
        if result is not None:
            return result
    return None


def alphabet(q, window):
    M, bands = window
    m = len(bands)
    if q % (m*M) != 1:
        raise ValueError(q)
    return {(m*x) % q for x in range(q)
            if any(q*(j*M+l) <= x*m*M < q*(j*M+u)
                   for j, (l, u) in enumerate(bands))}


def check():
    for k, window in WINDOWS.items():
        fail = bad_path(k, window)
        if fail is not None:
            raise ValueError((k, window, fail))
        M, bands = window
        q = len(bands)*M + 1
        digits = alphabet(q, window)
        if len(digits) != density(window)*(q-1) + int(bands[0][0] == 0):
            raise ValueError((k, len(digits)))
        # Independent check on the first radix, without path inequalities.
        for x in digits:
            for y in digits:
                if all((x+i*(y-x)) % q in digits for i in range(2, k)):
                    if not 0 <= x+(k-1)*(y-x) < q:
                        raise ValueError((k, q, x, y))
        print(k, density(window), q, len(digits), flush=True)
    # Negative control and restricted grid search.
    if bad_path(4, WINDOWS[5]) is None:
        raise ValueError("4-AP negative control missed")
    M = 24
    for k in (4, 5):
        tested = 0
        best = Fraction(0)
        for a in range(1, M+1):
            for c in range(1, M+1):
                for b in range(c):
                    W = M, [(0,a), (b,c)]
                    tested += 1
                    if bad_path(k, W) is None:
                        best = max(best, density(W))
        print("grid", k, tested, best)
        if best != {4: Fraction(1,2), 5: Fraction(7,12)}[k]:
            raise ValueError((k, best))


if __name__ == "__main__":
    check()
