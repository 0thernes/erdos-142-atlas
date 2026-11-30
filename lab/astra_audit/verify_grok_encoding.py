"""Reconstruct the interval CNF from mathematical definitions and match the Grok logs.

Uses only the standard library. See encoding-proof.md for both directions of
the sequential-counter equivalence. Run from any directory with Python 3.9+.
"""
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]


def counter(n, target):
    """Count zeros using a finite grid indexed by prefix length and threshold."""
    if not 1 <= target <= n:
        raise ValueError("The target must lie in [1,n]")
    if target == n:
        return [[i] for i in range(1, n + 1)], {}
    if target == 1:
        return [list(range(1, n + 1))], {}
    limit = n - target
    grid = {}
    clauses = []

    def cell(prefix, threshold):
        key = (prefix, threshold)
        if key not in grid:
            grid[key] = n + len(grid) + 1
        return grid[key]

    for i in range(1, target + 1):
        clauses.append([i, cell(i, 1)])
        for j in range(1, limit + 1):
            prefix = i + j - 1
            here = cell(prefix, j)
            if i < target:
                clauses.append([-here, cell(prefix + 1, j)])
            if j < limit:
                clauses.append([prefix + 1, -here, cell(prefix + 1, j + 1)])
            else:
                clauses.append([prefix + 1, -here])
    return clauses, grid


def formula(k, n, target):
    # Sort by common difference and then start to match the archived byte order.
    # The last term defines the stopping condition, independently of the solver.
    aps = []
    for d in range(1, n):
        for a in range(1, n + 1):
            last = a + (k - 1) * d
            if last > n:
                break
            aps.append([-i for i in range(a, last + 1, d)])
    clauses, grid = counter(n, target)
    rows = aps + clauses
    header = f"p cnf {n + len(grid)} {len(rows)}"
    body = [header] + [" ".join(map(str, row)) + " 0" for row in rows]
    return ("\n".join(body) + "\n").encode("ascii"), len(aps), len(clauses)


def small_checks():
    cases = 0
    for n in range(1, 10):
        for target in range(1, n + 1):
            clauses, grid = counter(n, target)
            for mask in range(1 << n):
                inputs = {i for i in range(1, n + 1) if mask & (1 << (i - 1))}
                # A true cell means the prefix contains at least threshold zeros.
                extension = inputs | {v for (p, j), v in grid.items()
                                      if p - sum(i <= p for i in inputs) >= j}
                canonical_ok = all(any((abs(lit) in extension) == (lit > 0) for lit in row)
                                   for row in clauses)
                if canonical_ok != (len(inputs) >= target):
                    raise ValueError((n, target, mask))
                if has_extension(n, inputs, clauses) != canonical_ok:
                    raise ValueError((n, target, mask, "auxiliary satisfiability"))
                cases += 1
    return cases


def has_extension(n, inputs, clauses):
    """After fixing x, the remaining Horn rules have a unique least closed set."""
    rules = []
    for row in clauses:
        if any(1 <= lit <= n and lit in inputs for lit in row):
            continue
        require = [-lit for lit in row if lit < 0]
        force = [lit for lit in row if lit > n]
        if len(force) > 1 or len(require) > 1:
            raise ValueError("Expected a unary Horn rule after fixing the inputs")
        rules.append((require[0] if require else None, force[0] if force else None))
    active = set()
    while True:
        size = len(active)
        for require, force in rules:
            if require is None or require in active:
                if force is None:
                    return False
                active.add(force)
        if len(active) == size:
            return True


def main():
    total_ap = total_counter = 0
    matches = trivial = 0
    for k, last in ((3, 77), (4, 67), (5, 102), (6, 80)):
        path = ROOT / "grok-dossier" / "lab" / f"g2_k{k}.jsonl"
        rows = [json.loads(line) for line in path.read_text("utf8").splitlines()]
        if [r["N"] for r in rows] != list(range(1, last + 1)):
            raise ValueError(f"Unexpected N coverage for k={k}")
        for r in rows:
            n, target = r["N"], r["claimed_r"] + 1
            if r["k"] != k or target <= 0:
                raise ValueError((k, n, target))
            if target > n:
                if r["unsat"] != "trivial (T>N)":
                    raise ValueError((k, n, "trivial record"))
                trivial += 1
                continue
            data, ap_count, counter_count = formula(k, n, target)
            if hashlib.sha256(data).hexdigest() != r["cnf_sha256"]:
                raise ValueError((k, n, "CNF digest"))
            matches += 1
            total_ap += ap_count
            total_counter += counter_count
    if (matches, trivial) != (312, 14):
        raise ValueError((matches, trivial))
    print(f"Matched {matches} historical CNF hashes, plus {trivial} trivial rows.")
    print(f"Reconstructed {total_ap} AP and {total_counter} cardinality clauses.")
    print(f"Checked {small_checks()} small input/target pairs by explicit extension and Horn closure.")


if __name__ == "__main__":
    main()

