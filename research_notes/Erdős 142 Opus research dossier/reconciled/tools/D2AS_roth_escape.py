# AI-assisted working document, not peer-reviewed.
# Prepared for the user by claude-sonnet-5-5 (delta update, delta reader astra), 2026-12-01 PT.
# Own check of seats/astra-claim-review.md MC4: c(p) = largest subset of Z/p with no occupied a, a+d, a+2d (d != 0 mod p,
# repeated residues allowed). Claim: max over p >= 13 of c(p)/p is 6/19 (at p = 19), below beta_3(12) = 56/177.
import sys
from fractions import Fraction
def cap(p):
    trip = {}
    for a in range(p):
        for d in range(1, p):
            t = frozenset(((a + j * d) % p) for j in range(3))
            for x in t: trip.setdefault(x, set()).add(sum(1 << y for y in t))
    best = [0]
    def go(v, mask, size):
        if size + (p - v) <= best[0]: return
        if v == p:
            best[0] = max(best[0], size); return
        nm = mask | (1 << v)
        if all((nm & t) != t for t in trip.get(v, ())): go(v + 1, nm, size + 1)
        go(v + 1, mask, size)
    go(0, 0, 0)
    return best[0]
top = int(sys.argv[1]) if len(sys.argv) > 1 else 26
res = {p: cap(p) for p in range(13, top + 1)}
for p, c in res.items(): print(p, c, Fraction(c, p), flush=True)
m = max(Fraction(c, p) for p, c in res.items())
print("max ratio", m, "attained at", [p for p, c in res.items() if Fraction(c, p) == m])
assert m == Fraction(6, 19) and Fraction(6, 19) < Fraction(56, 177)
