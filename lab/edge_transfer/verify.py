# SPDX-License-Identifier: Apache-2.0
"""Exact finite checks of the isolated-edge construction. Python 3.10+."""

from math import comb


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def context(k, t):
    """Use the least h with t <= 2**h in Context.lean."""
    h = (max(t, 1) - 1).bit_length()
    m = (3**h - 1) // 2
    start = 2 * k - 1 if k >= 4 else max(2 * k - 1, k + m)
    digits = [0]
    for _ in range(h):
        digits = [3 * a + b for a in digits for b in (0, 1)]
    return start + m + 1, [start + a for a in digits[:t]]


def progressions(n, k):
    return [sum(1 << (a + j * d) for j in range(k))
            for d in range(1, (n - 1) // (k - 1) + 1)
            for a in range(n - (k - 1) * d)]


def subsets(bits):
    mask = bits
    while True:
        yield mask
        if not mask:
            return
        mask = (mask - 1) & bits


def measure(k, t, edge, gate):
    """All sites outside edge and gate are set to zero."""
    a = 2 + (k - 2) * 2**(k - 1)
    background = a * (a + 1) * (2**t - 1)
    return {s | u: (1 + a * (-1)**(k - 1 - s.bit_count())
                    if u == gate else background)
            for s in range(edge) for u in subsets(gate)}


def moments(n, weights):
    """Superset zeta transform on all Boolean monomials of the interval."""
    z = [0] * (1 << n)
    for mask, mass in weights.items():
        z[mask] = mass
    for i in range(n):
        bit = 1 << i
        for mask in range(1 << n):
            if not mask & bit:
                z[mask] += z[mask | bit]
    return z


def psd_rank(matrix):
    """Exact rank for PSD. Return None if a negative direction is found.

    The trailing block at a positive pivot is its Schur complement
    multiplied by pivot/previous, a positive scalar. A zero pivot requires
    a zero residual row because a nonzero entry would give a negative
    principal 2-by-2 determinant. Only the upper triangle is used after
    the initial symmetry check. All divisions are checked for exactness.
    """
    rows = [row[:] for row in matrix]
    n = len(rows)
    require(all(len(row) == n for row in rows), "nonsquare")
    require(all(rows[i][j] == rows[j][i] for i in range(n) for j in range(i)),
            "asymmetric")
    previous = 1
    rank = 0
    for i, row in enumerate(rows):
        pivot = row[i]
        if pivot < 0:
            return None
        if pivot == 0:
            if any(row[i + 1:]):
                return None
            continue
        for j in range(i + 1, n):
            target = rows[j]
            cross = row[j]
            for l in range(j, n):
                value, remainder = divmod(pivot * target[l] - cross * row[l], previous)
                require(not remainder, "inexact Schur update")
                target[l] = value
        previous = pivot
        rank += 1
    return rank


def gram(z, active, d):
    # Every omitted row contains an inactive site and vanishes identically.
    basis = sorted((s for s in subsets(active) if s.bit_count() <= d),
                   key=lambda s: (s.bit_count(), s))
    return [[z[s | u] for u in basis] for s in basis]


def check(k, t):
    n, y = context(k, t)
    edge = (1 << k) - 1
    gate = sum(1 << i for i in y)
    active = edge | gate
    require(active < 1 << n and active.bit_count() == k + t, "bad labels")
    ap = progressions(n, k)
    require([e for e in ap if e & active == e] == [edge], "extra AP")
    w = measure(k, t, edge, gate)
    require(len(w) == edge * (1 << t) and min(w.values()) < 0, "bad support")
    require(all(s & e != e for s in w for e in ap), "AP on support")
    z = moments(n, w)
    total = sum(w.values())
    require(total == z[0] and total > 0, "bad total")
    for mask, value in enumerate(z):
        require(0 <= value <= total, "moment bounds")
        vanishes = bool(mask & ~active) or any(mask & e == e for e in ap)
        require((value == 0) == vanishes, "unexpected zero pattern")
    for mask in subsets(active):
        require(z[mask] == sum(v for s, v in w.items() if s & mask == mask),
                "incorrect transform")
    slack = (k - 1) * z[gate] - sum(z[gate | (1 << j)] for j in range(k))
    direct = sum(v * (k - 1 - (s & edge).bit_count())
                 for s, v in w.items() if s & gate == gate)
    require(slack == direct == -1, "localizing functional")
    d = t + (k + 1) // 2 - 1
    g = gram(z, active, d)
    rank = psd_rank(g)
    require(rank is not None, "PSD fails")
    # An extra degree must destroy PSD. Retaining only the gate slice
    # must also destroy PSD when the auxiliary set is nonempty.
    require(psd_rank(gram(z, active, d + 1)) is None, "degree control passed")
    if t:
        only_gate = {s: v for s, v in w.items() if s & gate == gate}
        require(psd_rank(gram(moments(n, only_gate), active, d)) is None,
                "background control passed")
        bad = (active & ~(1 << y[0])) | (1 << k)
        require(sum(e & bad == e for e in ap) > 1, "context control passed")
    full = sum(comb(n, i) for i in range(d + 1))
    print(k, t, n, ",".join(map(str, y)) or "-", len(ap), len(w), total, len(z),
          d, full, len(g), rank, slack)


def main():
    require(psd_rank([[0, 1], [1, 0]]) is None, "zero-pivot control")
    require(psd_rank([[1, 2], [2, 1]]) is None, "negative Schur pivot")
    require(psd_rank([[1, 1, 0], [1, 1, 0], [0, 0, 3]]) == 2, "singular PSD")
    print("k t n Y ambient_APs atoms total moments d full_rows active_rows rank slack")
    for k in range(3, 7):
        for t in range(3):
            if k + t <= 7:
                check(k, t)
    print("PASS all 11 cases, including all ambient moments and degree d PSD.")
    print("Controls rejected 11 higher degrees, 7 missing backgrounds, 7 altered contexts.")
    print("Elimination controls passed for two indefinite matrices and one singular PSD matrix.")


if __name__ == "__main__":
    main()
