"""Independent integer and rational checks for the deletion-distance bound.

Run with Python 3.10 or later. No inputs, external packages or files are needed.
Coordinates start at zero. An edge is a nonconstant increasing k-AP.
"""
from fractions import Fraction as Q
from itertools import combinations
from math import isqrt


def check(condition, label):
    if not condition:
        raise ArithmeticError(label)


def aps(points, k):
    """The first two terms determine a positive common difference."""
    points = frozenset(points)
    result = set()
    for a, b in combinations(sorted(points), 2):
        d = b - a
        if all(a + j * d in points for j in range(2, k)):
            result.add(frozenset(a + j * d for j in range(k)))
    return result


def q(k):
    return 1 - Q(1, 2**k)


def prices(k):
    p = q(k)
    loss = (1 - p) * q(k - 1) / (p * p)
    return p, 1 - loss / 2, Q(239, 250) if k == 3 else 1 - loss / 3


def scalars(k):
    p, gamma, g = prices(k)
    x = p * g
    check(0 < gamma < g < 1 and x >= q(k - 1), ("prices", k))
    # The exact slack difference equals a nonnegative endpoint gap
    # plus the difference of slopes times p - x.
    for s in range(1, k):
        wings = Q(1, 2**s) * q(k - s)**2
        delta = (x + q(k - 1)**2)/2 - (q(s)*x + wings)
        endpoint = (1 - p)*q(s - 1)*q(k - s - 1)/2
        check(delta == endpoint + (q(s) - Q(1, 2))*(p - x) >= 0,
              ("bottleneck", k, s))
        gap = p**2 - q(s)*p - wings
        check(gap == (1 - p)*q(s)*q(k - s), ("identity", k, s))
        check(gap >= (1 - p)*q(k - 1)/2, ("slack", k, s))
        check(x**2 >= q(s)*x + wings, ("branch", k, s))


def triangle(k):
    length = k * (k - 1)
    base = 2 * length + 1
    horizontal = [i * (k - 1) for i in range(k + 1)]
    vertical = [length + base * y for y in horizontal]
    diagonal = [i * k * (base + 1) for i in range(k)]
    sides = (horizontal, vertical, diagonal)
    points = set().union(*sides)
    expected = {frozenset(side[i:i+k]) for side in sides
                for i in range(len(side) - k + 1)}
    check(len(points) == 3*k - 1, ("vertices", k))
    edges = aps(points, k)
    check(edges == expected, ("induced edges", k, edges ^ expected))
    return points, edges


def inclusion_exclusion(n, edges):
    return sum((-1)**i * 2**(n - len(set().union(*chosen)))
               for i in range(len(edges) + 1) for chosen in combinations(edges, i))


def minima(points, edges):
    """Enumerate vertex deletions, dropping all incident edges."""
    distance = None
    for size in range(len(points) + 1):
        for hits in combinations(sorted(points), size):
            left = [e for e in edges if e.isdisjoint(hits)]
            if distance is None and all(a.isdisjoint(b) for a, b in combinations(left, 2)):
                distance = size
            if not left:
                return size, distance
    raise ArithmeticError("no vertex cover")


def cycle(k, points, edges):
    check(len(edges) == 5, ("edge count", k))
    check(all(sum(bool(e & f) for f in edges if f != e) == 2 for e in edges),
          ("five-cycle", k))
    sizes = sorted(len(a & b) for a, b in combinations(edges, 2) if a & b)
    check(sizes == [1, 1, 1, k - 1, k - 1], ("intersections", k))
    supports = [a | b for a, b in combinations(edges, 2) if a & b]
    check(all(a & b for a, b in combinations(supports, 2)), ("packing", k))
    tau, t = minima(points, edges)
    check((tau, t) == (3, 2), ("minima", k, tau, t))
    count = inclusion_exclusion(len(points), edges)
    probability = Q(count, 2**len(points))
    p, gamma, g = prices(k)
    u = 1 - p
    check(probability == (p**2 + (1 - 2*u)**3)/2, ("count formula", k))
    check(probability - p**tau * gamma**t == u**2 * (1 - 2*u)/(4*p),
          ("rational gap", k))
    check(p**tau * gamma**t < probability <= p**tau * min(g**t, gamma),
          ("counterexample and upper bounds", k))
    return count


def endpoint_floor(v, tau, t):
    """Exact floor of 2^v (7/8)^tau ((2+sqrt(22))/7)^t for nonnegative integers."""
    # Work in Z[sqrt(22)]. Take the square-root floor after multiplying by
    # the entire integer numerator. A final integral division preserves it.
    a, b = (1 << v) * 7**tau, 0
    for _ in range(t):
        a, b = 2*a + 22*b, a + 2*b
    return (a + isqrt(22*b*b)) // (8**tau * 7**t)


def interval(n):
    """All induced 3-AP hosts in [0,n). Each mask denotes a vertex subset.

    For a hereditary property, if U fails it, the minimum deletion count
    equals 1 + min over all single-vertex deletions of the smaller count.
    Compute this separately for edgeless hosts and for matching hosts.
    The subset zeta transform counts independent subsets within each host.
    """
    size = 1 << n
    full = size - 1
    # Generate triples by midpoint, independently of aps().
    triples = [(b-d, b, b+d) for b in range(n) for d in range(1, min(b+1, n-b))]
    incident = [0] * n
    for j, edge in enumerate(triples):
        for v in edge:
            incident[v] |= 1 << j
    neighbors = [incident[a] | incident[b] | incident[c] for a, b, c in triples]
    induced = [0] * size
    induced[full] = (1 << len(triples)) - 1
    for mask in range(full - 1, -1, -1):
        bit = (mask + 1) & ~mask
        induced[mask] = induced[mask | bit] & ~incident[bit.bit_length() - 1]

    tau, dist = bytearray(size), bytearray(size)
    counts = [int(edges == 0) for edges in induced]
    for mask, edges in enumerate(induced):
        if edges == 0:
            continue
        clash = False
        while edges:
            e = edges & -edges
            edges ^= e
            if neighbors[e.bit_length() - 1] & edges:
                clash = True
                break
        vertices = mask
        a = b = n
        while vertices:
            bit = vertices & -vertices
            vertices ^= bit
            smaller = mask ^ bit
            if tau[smaller] < a:
                a = tau[smaller]
            if dist[smaller] < b:
                b = dist[smaller]
        tau[mask] = a + 1
        if clash:
            dist[mask] = b + 1
    for v in range(n):
        bit = 1 << v
        for start in range(bit, size, 2 * bit):
            for mask in range(start, start + bit):
                counts[mask] += counts[mask ^ bit]

    # Compare integer counts to the exact floors of the proposed bounds.
    p, gamma, g = prices(3)
    g = Q(47789, 50000)
    bounds = {}
    violations = stricter = 0
    first = smallest = None
    for mask, count in enumerate(counts):
        key = mask.bit_count(), tau[mask], dist[mask]
        if key not in bounds:
            v, a, b = key
            base = 2**v * p**a
            exact = endpoint_floor(v, a, b)
            coarse = int(base * g**b)
            check(int(base * Q(95577, 100000)**b) <= exact <= coarse, ("bracket", key))
            bounds[key] = int(base * gamma**b), exact, coarse
        strong, proved, coarse = bounds[key]
        stricter += proved < coarse
        check(count <= proved, ("deletion inequality", mask, key, count, proved))
        if count > strong:
            violations += 1
            if first is None:
                first = mask.bit_length()
            if smallest is None or key[0] < smallest:
                smallest = key[0]
    witness = sum(1 << i for i in (0, 1, 2, 3, 7, 9, 11, 18))
    check((counts[witness], tau[witness], dist[witness]) == (152, 3, 2),
          "independent interval check")
    print(f"3-AP hosts in [0,{n}): {size} checked, 0 violations at g = 47789/50000.")
    print(f"At (2+sqrt(22))/7: 0 violations, {stricter} hosts with a smaller integer upper bound.")
    print(f"At gamma = 46/49 per deletion: {violations} violations, "
          f"first interval length {first}, minimum vertices in this scan {smallest}.")


def main():
    for k in range(3, 129):
        scalars(k)
    print("Scalar checks passed for 3 <= k <= 128 and every 1 <= s < k.")
    def test(g):
        x = q(3)*g
        return 2*x*x - x - q(2)**2
    check(test(Q(95577, 100000)) < 0 < test(Q(47789, 50000)), "bracket")
    print("One-intersection test: 95577/100000 fails, 47789/50000 passes.")
    points = {0, 1, 2, 3, 7, 9, 11, 18}
    edges = aps(points, 3)
    check(cycle(3, points, edges) == 152, "eight-point witness")
    print("Eight-point witness: 152 independent sets, cover 3, deletion 2, packing 1.")
    for k in range(3, 33):
        count = cycle(k, *triangle(k))
        if k in (3, 4, 5, 8, 16, 32):
            print(f"k = {k}, triangle on {3*k-1} vertices: I = {count}")
    print("Induced triangle families and exact gaps passed for 3 <= k <= 32.")
    interval(19)


if __name__ == "__main__":
    main()
