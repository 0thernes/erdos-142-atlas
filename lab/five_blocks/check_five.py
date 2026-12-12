"""Independent integer checks for Five.tex, using only the Python standard library.

Run with Python 3.10 or newer, without -O. The general proof is in Lower.lean.
"""

from itertools import combinations


def geometry():
    # Affine forms c*a + d*s + e, in order of the blocks.
    left = [(0, 0, 0), (3, 2, 0), (5, 3, 0), (8, 6, 1), (10, 8, 1)]
    right = [(1, 0, -1), (4, 2, -1), (5, 4, 0), (9, 6, 0), (11, 8, 0)]
    difference = lambda x, y: tuple(a-b for a, b in zip(x, y))
    positive = lambda v: v[0] >= 0 and v[1] >= 0 and v[0]+v[2] > 0
    for i in range(4):
        gap = difference(left[i+1], right[i])
        assert positive(difference(gap, (1, 0, -1)))
        assert positive(difference(gap, (0, 1, 0)))
    signs, margins = [], []
    for i, h, k in combinations(range(5), 3):
        lo = tuple(x-2*y+z for x, y, z in zip(left[i], right[h], left[k]))
        hi = tuple(2*y-x-z for x, y, z in zip(right[i], left[h], right[k]))
        assert positive(lo) != positive(hi)
        signs.append('+' if positive(lo) else '-')
        margins.append(lo if positive(lo) else hi)
    assert ''.join(signs) == '-++-+-++--'
    assert margins == [(0, 0, 1), (0, 2, 3), (2, 4, 3), (0, 0, 1),
                       (0, 0, 1), (4, 4, 3), (1, 0, 1), (3, 2, 1),
                       (1, 2, 3), (0, 0, 2)], margins
    # Independent enumeration in the actual union of integer intervals.
    total = 0
    for a in range(1, 21):
        for s in range(21):
            start = [0, 3*a+2*s, 5*a+3*s, 8*a+6*s+1, 10*a+8*s+1]
            owner = {}
            for i, (z, w) in enumerate(zip(start, (a, a, s+1, a, a))):
                for x in range(z, z+w):
                    assert x not in owner
                    owner[x] = i
            assert max(owner)+1 == 11*a+8*s+1
            for x, y in combinations(sorted(owner), 2):
                z = 2*y-x
                if z in owner:
                    assert owner[x] == owner[y] == owner[z]
                total += 1
    print(f"Four gap and ten triple signs checked, {total:,} pairs in 420 packings.")


def exact(k, bound):
    # Each subset is indexed by a mask, and only newly completed
    # progressions ending at the largest bit must be inspected.
    endings = [[] for _ in range(bound+1)]
    for j in range(1, bound+1):
        for d in range(1, (j-1)//(k-1)+1):
            endings[j].append(sum(1 << (j-1-i*d) for i in range(k)))
    free = bytearray(1 << bound)
    free[0] = 1
    best = [0]*(bound+1)
    for mask in range(1, len(free)):
        j = mask.bit_length()
        if free[mask ^ (1 << (j-1))] and all(mask & t != t for t in endings[j]):
            free[mask] = 1
            best[j] = max(best[j], mask.bit_count())
    for j in range(1, bound+1):
        best[j] = max(best[j-1], best[j])
    return best


def step(m, n, x, y):
    assert 0 <= y <= x <= m
    if y >= n:
        return
    z = n-y
    assert 2*x+z <= m+1 and x+2*z <= m+1, (m, n, x, y)


def chain(m, n, s, j, x, *, midpoint_only=False):
    # Follow the backward phase, then the forward phase in reverse.
    assert n+s <= m < (1 << j)*(s+1)
    assert x <= m-n-s if not midpoint_only else x == (n+1)//2
    v = max(0, 2*n+s-m)
    for i in range(j, 0, -1):
        if x <= (n+1)//2:
            break
        assert (1 << i)*(m+1-n-x) > m
        y = max((n+1)//2, 2*x+n-m-1)
        step(m, n, x, y)
        x = y
    assert 2*x <= n+1
    for i in range(j, 0, -1):
        assert x+s+1 <= v+(1 << i)*(s+1)
        if x <= v:
            break
        y = min(x, v+((1 << (i-1))-1)*(s+1))
        step(m, n, x, y)
        x = y
    assert x <= v


def parameters(m, n, j, s=None):
    q = 1 << j
    if s is None:
        s = m//q
    assert 55*n+52*s+1 <= 34*m
    u = m-n-s
    v = max(0, n-u)
    a = max(0, v-max(0, u-v-s))
    assert n <= v+u and s+1 <= m < q*(s+1)
    assert not a or 11*a+8*s+1 <= m
    chain(m, n, s, j, u)
    if v:
        assert v+s <= u
        chain(u, v, s, j, (v+1)//2, midpoint_only=True)
    else:
        assert a == 0
    return u, v, a, s


def test():
    assert 500*450560 < 809*278476 and 809**2 < 500*809+500**2
    assert (1 << 13)*(1+2*13+8*13**2) == 11296768
    count = 0
    for j in [*range(1, 14), 20, 31, 50, 130]:
        q = 1 << j
        cases = set(range(1, 300))
        cases.update(q*i+h for i in [1, 2, 9, 55, q] for h in range(-55, 56))
        for m in sorted(x for x in cases if x > 0):
            s = m//q
            last = (34*m-52*s-1)//55
            assert 55*(last+1)+52*s+1 > 34*m
            for n in {0, 1, m//3, m//2, m*3//5, last-1, last}:
                if 0 <= n <= last:
                    parameters(m, n, j)
                    count += 1
    print(f"Rounding, packing and descent checked in {count:,} parameter cases.")
    count = 0
    for m in range(1, 76):
        for n in range(1+(34*m-1)//55):
            for s in range(1+(34*m-55*n-1)//52):
                # Least j with m < 2^j*(s+1).
                parameters(m, n, (m//(s+1)).bit_length(), s)
                count += 1
    print(f"All {count:,} feasible (m,n,s) through m=75 at minimum j checked.")
    for k in range(3, 9):
        f = exact(k, 18)
        assert f[k-1] == f[k] == k-1
        print(f"k = {k}, exact maxima through 18: {f}")
        for m in range(1, len(f)):
            for n in range(1+((34*m-1)//55)):
                j = 10
                u, v, a, s = parameters(m, n, j)
                delta = f[m]-f[n]
                assert f[u]-f[v] <= 2*j*delta
                assert f[v] <= 2*f[a]+2*j*(f[u]-f[v])
                assert 4*f[a]+f[s+1] <= f[m]
                assert f[m] <= (1 << j)*(1+2*j+8*j*j)*delta
    print("Checked 6 x 2^18 masks and the finite inequalities at those lengths.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Drop the -O option to enable the checks.")
    geometry()
    test()
