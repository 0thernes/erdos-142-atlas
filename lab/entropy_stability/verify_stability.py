"""Finite stress test for the uniform-hypergraph deletion inequality.

Run with Python 3.9+ (standard library only): python verify_stability.py

Every simple labelled k-uniform hypergraph on six vertices, 2 <= k <= 6,
is checked at four rational biases. All comparisons use integers. The extra
equality-pattern check is a finite observation, not a general proof.
"""

from math import comb

N = 6
BIASES = ((1, 5), (1, 2), (4, 5), (9, 10))


def popcount(mask):
    return bin(mask).count("1")


def hypergraph_data(edges):
    """Index hosts by bitmasks of edges and vertices within an edge by bits."""
    size = 1 << len(edges)
    incidence = [sum(1 << j for j, e in enumerate(edges) if e & (1 << v))
                 for v in range(N)]
    neighbors = [sum(1 << j for j, f in enumerate(edges) if e != f and e & f)
                 for e in edges]
    distance = bytearray(size)
    shape = bytearray(size)
    shape[0] = 1
    counts = bytearray(size)
    for host in range(1, size):
        first = host & -host
        rest = host ^ first
        counts[host] = counts[rest] + 1

        # The induced host is a matching iff no vertex lies in two edges.
        # Otherwise minimize over every possible first nontrivial vertex
        # deletion, discarding all incident edges. Each submask is smaller.
        for mask in incidence:
            through_v = host & mask
            if through_v & (through_v - 1):
                distance[host] = 1 + min(distance[host & ~m]
                                         for m in incidence if host & m)
                break
        if 2 * distance[host] > counts[host]:
            raise ArithmeticError(("deletion distance", edges, host))

        # Separately recognize disjoint components consisting of one edge
        # or two edges whose intersection has size one. Ignore isolates.
        i = first.bit_length() - 1
        adj = neighbors[i] & host
        if not adj:
            shape[host] = shape[rest]
        elif not (adj & (adj - 1)):
            j = adj.bit_length() - 1
            if neighbors[j] & host == first and popcount(edges[i] & edges[j]) == 1:
                shape[host] = shape[rest ^ adj]
    return counts, distance, shape


def independent_weights(edges, a, b):
    """Entry complement(H) gives b**N times P_{a/b}(H is avoided)."""
    size = 1 << len(edges)
    weights = [0] * size
    for sample in range(1 << N):
        contained = sum(1 << i for i, e in enumerate(edges) if sample & e == e)
        s = popcount(sample)
        weights[contained] += a**s * (b - a)**(N - s)
    # Subset zeta transform. A sample is independent in H precisely when
    # its contained edges form a subset of the complement of H.
    for i in range(len(edges)):
        bit = 1 << i
        for start in range(0, size, 2 * bit):
            for j in range(start, start + bit):
                weights[j + bit] += weights[j]
    if weights[-1] != b**N:
        raise ArithmeticError("weights do not sum to the denominator")
    return weights


def check_bias(k, edges, counts, distance, shape, a, b):
    weights = independent_weights(edges, a, b)
    # For q=a/b, A/b**k = 1-q**k and B/b**(2*k) =
    # (1-q**k)**2 + q**(2*k-1)*(1-q). Cross-multiply P >=
    # (A/b**k)**(m-2*t) * (B/b**(2*k))**t. Cache by (m,t).
    A = b**k - a**k
    B = A**2 + a**(2*k - 1) * (b - a)
    rhs = [[b**N * A**(m - 2*t) * B**t for t in range(min(N, m // 2) + 1)]
           for m in range(len(edges) + 1)]
    factors = [b**(k*m) for m in range(len(edges) + 1)]
    full = len(weights) - 1
    equalities = 0
    for host, m in enumerate(counts):
        t = distance[host]
        left = weights[full ^ host] * factors[m]
        right = rhs[m][t]
        equal = left == right
        if left < right or equal != bool(shape[host]):
            present = [e for i, e in enumerate(edges) if host & (1 << i)]
            raise ArithmeticError(dict(k=k, bias=(a, b), edge_masks=present,
                                       m=m, t=t, left=left, right=right,
                                       expected_equality=bool(shape[host])))
        equalities += equal
    return len(counts), equalities


def main():
    hosts = checks = equalities = 0
    for k in range(2, N + 1):
        edges = [s for s in range(1 << N) if popcount(s) == k]
        counts, distance, shape = hypergraph_data(edges)
        hosts += len(counts)
        for a, b in BIASES:
            tested, equal = check_bias(k, edges, counts, distance, shape, a, b)
            checks += tested
            equalities += equal
            print(f"k={k} q={a}/{b} checked={tested} equalities={equal}", flush=True)
    expected = sum(1 << comb(N, k) for k in range(2, N + 1))
    if hosts != expected or checks != expected * len(BIASES):
        raise ArithmeticError(("incomplete run", hosts, checks))
    print(f"PASS n={N} hosts={hosts} checks={checks} equalities={equalities}")
    print("The equality pattern matched in every finite case. This is not a proof.")


if __name__ == "__main__":
    main()
