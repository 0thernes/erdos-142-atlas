# AI-assisted working document, not peer-reviewed.
# Prepared for the user by claude-sonnet-5-5 (delta update, reader papers-white), 2026-12-01 PT.
# Cyclic capacity alpha(n, r) in the sense of Halbeisen-Halbeisen (Elem. Math. 60 (2005)): the largest
# A in Z_n containing no SET of the form {a, a+d, ..., a+(r-1)d}, 1 <= d < n (repeated terms allowed,
# so the SET may have fewer than r elements). Exhaustive DFS with translation symmetry (0 in A).
import sys, time
def edges(n, r):
    es = set()
    for a in range(n):
        for d in range(1, n):
            m = 0
            for j in range(r):
                m |= 1 << ((a + j * d) % n)
            es.add(m)
    # keep only minimal edges
    es = sorted(es, key=lambda m: bin(m).count("1"))
    mins = []
    for m in es:
        if not any((e & m) == e for e in mins):
            mins.append(m)
    return mins
def cap(n, r, target=None, tcap=300):
    es = edges(n, r)
    by = [[e for e in es if e >> v & 1] for v in range(n)]
    best = [0]
    t0 = time.time()
    nodes = [0]
    def ok(A, v):
        B = A | (1 << v)
        for e in by[v]:
            if (e & B) == e:
                return False
        return True
    def dfs(A, size, v):
        nodes[0] += 1
        if time.time() - t0 > tcap:
            raise TimeoutError
        if size > best[0]:
            best[0] = size
        if size + (n - v) <= best[0]:
            return
        for u in range(v, n):
            if size + (n - u) <= best[0]:
                return
            if ok(A, u):
                dfs(A | (1 << u), size + 1, u + 1)
    A0 = 1  # 0 in A
    try:
        dfs(A0, 1, 1)
        return best[0], nodes[0], "EXACT", round(time.time() - t0, 1)
    except TimeoutError:
        return best[0], nodes[0], "LOWER_ONLY_TIMEOUT", round(time.time() - t0, 1)
if __name__ == "__main__":
    for n, r in [(7, 3), (13, 3), (19, 3), (27, 3), (25, 5), (27, 5), (28, 3)]:
        print(n, r, cap(n, r), flush=True)
