"""Independent integer checks for the interval growth paper. Python 3.10+, no dependencies."""
from collections import Counter


def mesh():
    splits = {8: (32, 36, 45, 44, 43, 34), 20: (42, 30), 24: (41, 28, 40)}
    packs = {8: ((14, 11), (14, 9), (14, 10), (37, 34), (43, 22),
                 (45, 18), (44, 20), (38, 32)), 20: ((42, 24), (39, 30)),
             24: ((40, 28), (41, 26)), 4: ((36, 36),), 12: ((13, 13),)}
    total = Counter()
    for w, indices in splits.items():
        for a in indices:
            total[54] += w
            total[a] -= w
            total[54-a] -= w
    for w, pairs in packs.items():
        for a, b in pairs:
            total[a] += w
            total[b] += w
            total[2*a+b] -= w
    total[12] += 20
    total[108] -= 5
    assert total == Counter({54: 160, 108: -137})
    for n in range(54):
        m = [(i*n+27)//54 for i in range(109)]
        assert m[54] == n and m[108] == 2*n
        assert all(m[a]+m[54-a] >= n for a in range(55))
        for a in range(55):
            for b in range(min(a, 108-2*a)+1):
                assert m[b] <= m[a] and 2*m[a]+m[b] <= m[2*a+b]+1
    print("Mesh: all 54 residue classes, weighted residual 160 f54 - 137 f108.")


def exact_small(k, cap):
    # Enumerate all subsets, classifying each by its largest element.
    bad = [sum(1 << (a+i*d) for i in range(k)) for a in range(cap)
           for d in range(1, 1+(cap-1-a)//(k-1))]
    r = [0]*(cap+1)
    for mask in range(1 << cap):
        n = mask.bit_length()
        if mask.bit_count() > r[n] and not any(mask & p == p for p in bad):
            r[n] = mask.bit_count()
    for j in range(cap):
        r[j+1] = max(r[j+1], r[j])
    return r


def descent():
    q = 10**200
    b = 5*q//8
    for _ in range(158):
        b = (q-1)*(q+b)//(2*q+b)
        assert 61*q <= 100*b <= 63*q
    assert b*b + q*b > q*q
    assert 3*39**158*2**211 <= 100**158
    assert (1+30*63**2)*2**159 < 64**30
    print("Final cut numerator =", b)
    print("Golden comparison, contraction, sphere count: passed.")
    for k in range(3, 10):
        r = exact_small(k, 18)
        for n in range(10):
            assert 160*r[n] <= 137*r[2*n]
        for m in range(1, 19):
            assert r[m] > r[b*m//q]
            for a in range(m+1):
                for c in range(a+1):
                    if 2*a+c <= m+1:
                        assert r[a]+r[c] <= r[m]
        print(f"k={k}, r(0..18) =", *r)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so the checks execute.")
    mesh()
    descent()
