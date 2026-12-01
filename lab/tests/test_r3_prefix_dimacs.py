"""Compare r3_212/gen_cnf.py's emitted DIMACS to exhaustive subset enumeration."""

import io
import itertools
import runpy
import sys
import tempfile
import unittest
from contextlib import redirect_stdout
from pathlib import Path
from unittest.mock import patch


GENERATOR = Path(__file__).resolve().parents[2] / "grok-dossier/lab/r3_212/gen_cnf.py"


def avoids_triples(selected):
    return all(a + c != 2 * b for a, b, c in itertools.combinations(selected, 3))


def subsets(n):
    for size in range(n + 1):
        yield from itertools.combinations(range(1, n + 1), size)


def read_instance(folder, n, target, bounds):
    table = folder / "bounds.txt"
    output = folder / "instance.cnf"
    table.write_text("".join(f"{i} {bounds[i]}\n" for i in range(1, n)))
    args = [str(GENERATOR), str(n), str(target), str(table), str(output)]
    with patch.object(sys, "argv", args), redirect_stdout(io.StringIO()):
        runpy.run_path(str(GENERATOR), run_name="__main__")
    header, *lines = output.read_text().splitlines()
    kind, format_name, variable_count, clause_count = header.split()
    if (kind, format_name) != ("p", "cnf") or len(lines) != int(clause_count):
        raise ValueError(f"invalid DIMACS header: {header}")
    clauses = []
    for line in lines:
        *literals, end = map(int, line.split())
        if end != 0 or any(not 1 <= abs(lit) <= int(variable_count) for lit in literals):
            raise ValueError(f"invalid DIMACS clause: {line}")
        clauses.append(literals)
    return int(variable_count), clauses


def propagate(clauses, n, selected):
    """Fixed primary bits force all remaining variables by unit propagation."""
    assignment = {i: i in selected for i in range(1, n + 1)}
    while True:
        previous_size = len(assignment)
        for clause in clauses:
            if any(assignment.get(abs(lit)) == (lit > 0) for lit in clause):
                continue
            unknown = [lit for lit in clause if abs(lit) not in assignment]
            if not unknown:
                return None
            if len(unknown) == 1:
                lit = unknown[0]
                assignment[abs(lit)] = lit > 0
        if len(assignment) == previous_size:
            return assignment


class PrefixDimacsTest(unittest.TestCase):
    def test_projection_and_counts(self):
        maximum = [max(map(len, filter(avoids_triples, subsets(n)))) for n in range(8)]
        with tempfile.TemporaryDirectory() as tmp:
            for n in range(1, 8):
                for target in range(n + 2):
                    # Include deliberately restrictive tables so interval clauses
                    # can reject primary assignments independently of the AP clauses.
                    for bounds in (maximum, [0] * n):
                        nv, clauses = read_instance(Path(tmp), n, target, bounds)
                        any_model = False
                        for selected in subsets(n):
                            p = [sum(x <= i for x in selected) for i in range(n + 1)]
                            expected = (
                                avoids_triples(selected)
                                and len(selected) >= target
                                and p[n // 2] <= target // 2
                                and all(
                                    min(p[j], target) <= p[i] + bounds[j - i]
                                    for i in range(n)
                                    for j in range(i + 1, n + 1)
                                    if j - i < n
                                )
                            )
                            context = (n, target, bounds, selected)
                            model = propagate(clauses, n, selected)
                            self.assertEqual(model is not None, expected, context)
                            if model is None:
                                continue
                            any_model = True
                            self.assertEqual(len(model), nv, context)
                            expected_cells = [
                                p[i] >= v
                                for i in range(1, n + 1)
                                for v in range(1, min(i, target) + 1)
                            ]
                            self.assertEqual(
                                [model[var] for var in range(n + 1, nv + 1)],
                                expected_cells, context,
                            )
                        if bounds is maximum:
                            self.assertEqual(any_model, maximum[n] >= target, (n, target))


if __name__ == "__main__":
    unittest.main()
