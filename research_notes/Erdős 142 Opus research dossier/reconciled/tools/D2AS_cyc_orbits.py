# AI-assisted working document, not peer-reviewed.
# Prepared for the user by claude-sonnet-5-5 (delta update, delta reader astra), 2026-12-01 PT.
# Own exhaustive count: subsets of Z/p of size 2p/7 with no occupied triple a, a+d, a+2d (d != 0 mod p,
# repeated residues allowed). A p-periodic word lifts to the integers with no triple of step <= 27 when
# p <= 28 (every nonzero residue is +-d for some d <= 14 <= 27); for p in {35,42} also (d <= 21 <= 27).
# Counts the rotation classes of density-2/7 periodic words at cutoff 27 for p = 7,14,21,28,35,42.
import sys, itertools, time
def run(p, k):
    trip = set()
    for a in range(p):
        for d in range(1, p):
            trip.add(frozenset(((a + j * d) % p) for j in range(3)))
    by = {}
    for t in trip:
        for x in t: by.setdefault(x, []).append(sum(1 << y for y in t))
    found = []
    def go(v, mask, size):
        if size == k:
            found.append(mask); return
        if size + (p - v) < k: return
        # try include v
        nm = mask | (1 << v)
        if all((nm & t) != t for t in by.get(v, [])):
            go(v + 1, nm, size + 1)
        go(v + 1, mask, size)
    go(0, 0, 0)
    def canon(m):
        best = m
        for s in range(p):
            r = ((m >> s) | (m << (p - s))) & ((1 << p) - 1)
            best = min(best, r)
        return best
    classes = {canon(m) for m in found}
    return len(found), len(classes), sorted(classes)
for p in [int(a) for a in sys.argv[1:]] or (7, 14, 21, 28, 35, 42):
    t = time.time(); n, c, cl = run(p, 2 * p // 7)
    print(p, "ones", 2 * p // 7, "sets", n, "rotation classes", c, [bin(x) for x in cl][:4], round(time.time() - t, 1), "s", flush=True)
