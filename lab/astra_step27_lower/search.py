"""Seek a strict improvement over 2/7. Feasible words are checked directly."""

from fractions import Fraction
import argparse
from time import monotonic


def verify(period, residues):
    if len(set(residues)) != len(residues) or any(not 0 <= x < period for x in residues):
        raise ValueError("invalid residues")
    points = set(residues)
    for start in range(period):
        for step in range(1, 28):
            if all((start + i * step) % period in points for i in range(3)):
                raise ValueError((start, step))
    return Fraction(len(points), period)


def seek(period, target, seconds):
    from ortools.sat.python import cp_model

    model = cp_model.CpModel()
    bits = [model.new_bool_var(f"x_{i}") for i in range(period)]
    model.add(bits[0] == 1)
    edges = {tuple(sorted({i, (i + d) % period, (i + 2 * d) % period}))
             for i in range(period) for d in range(1, 28)}
    for edge in sorted(edges):
        model.add_bool_or([bits[i].Not() for i in edge])
    model.add(sum(bits) == target)
    solver = cp_model.CpSolver()
    solver.parameters.num_search_workers = 2
    solver.parameters.random_seed = 142
    solver.parameters.max_time_in_seconds = seconds
    status = solver.solve(model)
    if status in (cp_model.FEASIBLE, cp_model.OPTIMAL):
        points = [i for i in range(period) if solver.value(bits[i])]
        print(f"FOUND {period=} {target=} {points=} density={verify(period, points)}",
              flush=True)
    else:
        print(f"{period=} {target=} {solver.status_name(status)}", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verify-only", action="store_true")
    args = parser.parse_args()
    witness = [0, 1, 3, 4, 9, 10, 12, 13]
    print(f"Verified baseline {verify(28, witness)} modulo 28 with {witness}.", flush=True)
    if args.verify_only:
        raise SystemExit(0)
    # The 8/27 upper bound at the previous cutoff prunes impossible targets.
    candidates = [31, 34, 38, 41, 44, 45, 48, 51, 52, 54, 55,
                  58, 62, 65, 69, 76, 79, 82, 83, 86, 89, 90, 97, 110]
    stop = monotonic() + 65
    for p in candidates:
        t = (2 * p) // 7 + 1
        if monotonic() >= stop:
            break
        if Fraction(t, p) <= Fraction(8, 27):
            seek(p, t, min(5, max(0.01, stop - monotonic())))
