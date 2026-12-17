"""Check saved rank witnesses and compare deterministic parts of replay logs."""
from pathlib import Path
import sys


def require(ok, context):
    if not ok:
        raise ValueError(context)


def read(name):
    return Path(name).read_text(encoding="utf-8-sig").splitlines()


def free(a):
    return all((x + z) % 2 or (x + z) // 2 not in a for x in a for z in a if x < z)


def ternary(d):
    a = {0}
    for j in range(d):
        a |= {i + 3**j for i in a}
    return a


def verify_census(name):
    # Jump indices in Dybizbanski 2012, Tables 1--3.
    jumps = (1, 2, 4, 5, 9, 11, 13, 14, 20, 24, 26, 30, 32, 36, 40, 41,
             51, 54, 58, 63, 71, 74, 82, 84, 92, 95, 100, 104, 111, 114, 121, 122)
    tokens = [row.split() for row in read(name)]
    require(len(tokens) == 103, "census row count")
    for n, row in enumerate(tokens[:101], start=22):
        j, r, nodes, leaves, mask, elapsed = row
        a = {i for i in range(128) if int(mask, 16) >> i & 1}
        require(int(j) == n and int(r) == sum(x <= n for x in jumps), ("rank", n))
        require(int(nodes) >= 1 and int(leaves) == int(n in jumps), ("jump", n))
        if n >= 24:
            require(max(a) < n and len(a) == int(r) and free(a), ("witness", n))
            if n in jumps:
                require(0 in a and n-1 in a, ("endpoints", n))
        else:
            require(not a, "no witness recorded before first jump")
        require(float(elapsed) >= 0, "runtime")
    require(tokens[101] == ["mask", f"{sum(1 << x for x in ternary(5)):032x}"], "sole optimum")
    require(tokens[102][:-1] == ["census", "122", "32", "47500019", "1"], "census")
    return [r[:-1] if r[0] != "mask" else r for r in tokens]


def verify_rows(name):
    rows = read(name)
    require(rows[0] == "seed " + f"{sum(1 << x for x in ternary(5)):032x}", "seed")
    require(len(rows) == 40 and rows[-1] == "EXHAUSTED", "complete search")
    totals = []
    for b in [1, 2]:
        start = 1 + 19 * (b - 1)
        require(rows[start] == f"B {b} C {3-b}", "order")
        profile = []
        for i in range(17):
            j, calls, branches, endings = map(int, rows[start+1+i].split())
            require(i == j and 0 <= branches <= calls and 0 <= endings <= calls, "depth")
            if i == 0:
                require(calls == 1 and endings == 0, "root")
            profile.append((calls, branches, endings))
        key, value = rows[start+18].split()
        require(key == "lastNodes" and int(value) >= sum(r[2] for r in profile), "last nodes")
        totals.append((b, *(sum(r[i] for r in profile) for i in range(3)), int(value)))
    print("b outerCalls branchingStates innerSearches innerCalls")
    for row in totals:
        print(*row)
    return rows


if __name__ == "__main__":
    c = verify_census("census.log")
    r = verify_rows("row.log")
    if len(sys.argv) > 1:
        require(len(sys.argv) == 3, "usage: python verify.py [ROW_LOG CENSUS_LOG]")
        require(verify_rows(sys.argv[1]) == r, "residual replay disagrees")
        require(verify_census(sys.argv[2]) == c, "census replay disagrees")
    s = ternary(6)
    require(len(s) == 64 and max(s) == 364 and free(s), "64-set")
    require([sum(x % 3 == b for x in s) for b in range(3)] == [32, 32, 0], "seed rows")
    print("PASS: saved ranks, jump witnesses, unique mask, residual log structure, 64-set.")
    print("The logs alone do not certify exhaustion. Rerun the C++ searches for that check.")
