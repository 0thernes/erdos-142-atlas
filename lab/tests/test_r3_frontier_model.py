"""Independent small-instance projection and malformed DIMACS controls."""
import importlib.util
import itertools
import json
import tempfile
import unittest
from pathlib import Path

SOURCE = Path(__file__).resolve().parents[2] / "grok-dossier/lab/r3_212/check_model.py"
SPEC = importlib.util.spec_from_file_location("r3_frontier_model", SOURCE)
model = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(model)


class FrontierModel(unittest.TestCase):
    def test_archived_total_models(self):
        expected = json.loads((SOURCE.parent / "model-replay.json").read_bytes())
        self.assertEqual(model.replay(), expected)

    def test_small_formulas_have_exactly_the_expected_models(self):
        # Enumerate every auxiliary bit as well as the occupied sites. This test
        # does not use the model builder or its clause evaluator.
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / "frontier.cnf"
            for n in range(1, 5):
                for target in range(n + 1):
                    model.generate(n, target, path)
                    lines = path.read_text(encoding="ascii").splitlines()
                    nvars = int(lines[0].split()[2])
                    clauses = [tuple(map(int, line.split()[:-1])) for line in lines[1:]]
                    accepted = []
                    for value in range(1 << nvars):
                        if all(any(bool(value & (1 << (abs(lit)-1))) == (lit > 0)
                                   for lit in clause) for clause in clauses):
                            accepted.append(value & ((1 << n) - 1))
                    expected = []
                    for support in range(1 << n):
                        sites = [i + 1 for i in range(n) if support & (1 << i)]
                        if (len(sites) >= target and sum(i <= n//2 for i in sites) <= target//2
                                and all(a+c != 2*b for a, b, c in itertools.combinations(sites, 3))):
                            expected.append(support)
                    # List equality also requires a unique counter extension for each support.
                    self.assertEqual(sorted(accepted), expected, (n, target))

    def test_all_exact_size_supports(self):
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / "frontier.cnf"
            for n in range(1, 8):
                for target in range(n + 1):
                    model.generate(n, target, path)
                    for sites in itertools.combinations(range(1, n + 1), target):
                        expected = all(a + c != 2*b for a, b, c in itertools.combinations(sites, 3))
                        bits = model.total_model(n, target, sites)
                        with self.subTest(n=n, target=target, sites=sites):
                            self.assertEqual(model.evaluate(path, bits)["false_clauses"] == 0, expected)

    def test_malformed_formula_and_wrong_counter(self):
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / "frontier.cnf"
            for formula in ("p cnf 2 1\n1 0\n", "p cnf 1 2\n1 0\n", "p cnf 1 1\n2 0\n",
                            "p cnf 1 1\n1 0 -1 0\n", "p cnf 1 1\n1\n"):
                path.write_bytes(formula.encode("ascii"))
                with self.subTest(formula=formula), self.assertRaises(ValueError):
                    model.evaluate(path, bytearray([0, 1]))
            model.generate(7, 3, path)
            bits = model.total_model(7, 3, [1, 4, 5])
            self.assertEqual(model.evaluate(path, bits)["false_clauses"], 0)
            bits[8] ^= 1
            self.assertGreater(model.evaluate(path, bits)["false_clauses"], 0)
