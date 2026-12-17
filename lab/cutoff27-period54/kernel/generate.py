"""Reconstruct the two short-cycle and three period-54 formulas."""
from pathlib import Path
import subprocess
import sys


def rooted(n, minimum, anchors):
    k = n - minimum
    rows = [[x+1] for x in anchors]
    rows += [[-1 - (a+i*d) % n for i in range(4)]
             for a in range(n) for d in range(1, n//2 + 1)]
    # Sequential counter bounding the number of absent sites by k.
    def aux(i, j):
        return n + 1 + k*i + j
    rows.append([1, aux(0, 0)])
    rows.extend([[-aux(0, j)] for j in range(1, k)])
    for i in range(1, n-1):
        rows.extend([[i+1, aux(i, 0)], [-aux(i-1, 0), aux(i, 0)]])
        for j in range(1, k):
            rows.append([i+1, -aux(i-1, j-1), aux(i, j)])
            rows.append([-aux(i-1, j), aux(i, j)])
        rows.append([i+1, -aux(i-1, k-1)])
    rows.append([n, -aux(n-2, k-1)])
    return rows


def formula(tail):
    if tail in (2, 3):
        return rooted(27, 12, [0, 3, 3*tail, 12])
    if tail in (8, 12, 15):
        return rooted(54, 19, [0, 3, 6, 12, 15, 21, 3*tail])
    raise ValueError(tail)


def main():
    from pysat.solvers import Solver
    for tail in (2, 3, 8, 12, 15):
        rows = formula(tail)
        with Solver(name="glucose4", bootstrap_with=rows, with_proof=True) as solver:
            if solver.solve():
                raise ArithmeticError(solver.get_model())
            proof = solver.get_proof()
        file = Path(f"orbit-{tail}")
        nvars = max(abs(x) for row in rows for x in row)
        cnf = f"p cnf {nvars} {len(rows)}\n" + "".join(
            " ".join(map(str, c)) + " 0\n" for c in rows)
        file.with_suffix(".cnf").write_bytes(cnf.encode())
        file.with_suffix(".drup").write_bytes(("\n".join(proof)+"\n").encode())
        check = subprocess.run([sys.argv[1], file.with_suffix(".cnf"), file.with_suffix(".drup"),
                                "-L", file.with_suffix(".lrat")], capture_output=True, text=True)
        if check.returncode or "s VERIFIED" not in check.stdout.splitlines():
            raise RuntimeError((check.stdout[-500:], check.stderr[-500:]))
        print(tail, len(rows), len(proof), file.with_suffix(".lrat").stat().st_size, flush=True)


if __name__ == "__main__":
    main()
