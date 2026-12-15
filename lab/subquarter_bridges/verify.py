"""Independent computational sanity check for subquarter_bridges (Erdos #160 & Rankin k=17)."""
from math import comb, isqrt

# 1. Verify Erdos #160 exact reduction bound m = (2*N + 1) // 3 for N = 1..500
for N in range(1, 501):
    m = (2 * N + 1) // 3
    if m > 0:
        assert 3 * (m - 1) < 2 * N, f"failed bound at N={N}"
        # Exhaustively verify every 3-AP in [0, m) extends to a 4-AP in [0, N)
        for a in range(m):
            for d in range(1, (m - 1 - a) // 2 + 1):
                assert a + 2 * d < m and a + 3 * d < N, f"4-AP overflow at N={N}, a={a}, d={d}"
print("PASS Check 1: Erdos #160 exact 4-AP extension verified exhaustively for N = 1..500.")

# 2. Verify exponent separation 1/5 < 2/11? No: 2/11 < 1/5 < 11/50 < 1/4!
assert 2 * 5 < 11 * 1       # 2/11 < 1/5
assert 1 * 50 < 5 * 11      # 1/5 < 11/50
assert 11 * 4 < 50 * 1      # 11/50 < 1/4
print("PASS Check 2: Exact rational chain 2/11 < 1/5 < 11/50 < 1/4 verified.")

# 3. Verify discrete Leibniz rule and Rankin top-difference formula for degrees M = 1..8
def diff(r, f, j):
    if r == 0:
        return f(j)
    return diff(r - 1, f, j + 1) - diff(r - 1, f, j)

for M in range(1, 9):
    # Polynomial of exact degree M: p(x) = sum_{c=0}^M (c+1)*x^c
    p = lambda x, M=M: sum((c + 1) * (x ** c) for c in range(M + 1))
    assert diff(M + 1, p, 0) == 0
    lhs = diff(2 * M, lambda x: p(x) * p(x), 0)
    rhs = comb(2 * M, M) * (diff(M, p, 0) ** 2)
    assert lhs == rhs and rhs > 0
    assert diff(2 * M + 1, lambda x: p(x) * p(x), 0) == 0
print("PASS Check 3: Discrete Leibniz top-difference identity verified for M = 1..8.")

# 4. Verify Rankin k=17 asymptotic parameter inequalities for u = 7..200
for u in range(7, 201):
    assert (4 * u + 2).bit_length() <= u ** 4
    e2 = 4 * u ** 3 + 2 * u ** 2
    e3 = 8 * u ** 2 + 4 * u + 1
    e4 = 16 * u + 10
    assert u * u + 2 * (u + 1) ** 5 <= e2 * (u * u)
    assert u + 2 * e2 <= e3 * u
    assert u + 2 * e3 <= e4 * u
    assert 6 + 15 * u + (33 * u + 21) <= 49 * u + 30
print("PASS Check 4: Rankin k=17 telescoping parameter inequalities verified for u = 7..200.")

# 5. Verify exact scale evaluation L11_50(2^(v^50)) = v^11 > 49*v^10 + 30 at v = 50*A + 38
for A in [1, 2, 5, 10, 100]:
    v = 50 * A + 38
    u = v ** 10
    Ln = v ** 11
    assert Ln // A > 49 * u + 30
print("PASS Check 5: Tower contradiction L11_50(2^(v^50))/A > 49*v^10 + 30 verified.")
print("ALL 5 INDEPENDENT CHECKS PASSED!")
