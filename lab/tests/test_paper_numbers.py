# SPDX-License-Identifier: Apache-2.0
"""Mutation controls for the finite-precision claims in the paper sources."""
import contextlib
import importlib.util
import io
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

SCRIPT = Path(__file__).resolve().parents[2] / "papers/suite/tools/check_numbers.py"
spec = importlib.util.spec_from_file_location("check_paper_numbers", SCRIPT)
checker = importlib.util.module_from_spec(spec)
spec.loader.exec_module(checker)


class PaperNumbers(unittest.TestCase):
    def scan(self, lines):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            path = root / "fixture.md"
            path.write_text(lines, encoding="utf-8")
            out = io.StringIO()
            with patch.object(checker, "SUITE", root), contextlib.redirect_stdout(out):
                result = checker.check_file(path)
            return result, out.getvalue()

    def test_exact_approximate_and_decimal_expansions(self):
        for text, valid in [
            ("1/8 = 0.125", True), ("1/3 = 0.3", False),
            (r"\frac{1}{3}\approx0.33", True), (r"\frac{1}{3}\approx0.34", False),
            (r"22829073/47500000=0.48061206\ldots", True),
            (r"22829073/47500000=0.48061207\ldots", False),
            ("−2/3 = −0.66…", True), ("−2/3 = −0.67…", False),
            (r"40007124496144471/(5\cdot10^{15})\approx8.00142", True),
            ("0/0 ≈ 0.0", False), ("1/8 ≈ 0.13", True),
        ]:
            with self.subTest(text=text):
                self.assertEqual(self.scan(text)[0], (int(not valid), 1))

    def test_table_bound_direction_precision_and_order(self):
        self.assertEqual(self.scan(r"| $[1/3,\,2/3]$ | [0.3, 0.7] |")[0], (0, 2))
        self.assertEqual(self.scan("| $[1/3,2/3]$ | [0.0, 1.0] |")[0], (2, 2))
        self.assertEqual(self.scan("| $[1/2,2/3]$ | [0.4, 0.6] |")[0], (2, 2))
        self.assertEqual(self.scan("| $[2/3,1/3]$ | [0.6, 0.4] |")[0], (1, 2))
        self.assertEqual(self.scan("| $[1/0,2/3]$ | [0.3, 0.7] |")[0], (1, 2))
        self.assertEqual(self.scan("| $1/0$ | 0.3 |")[0], (1, 1))
        self.assertEqual(self.scan("| $2/3$ | 0.6 |")[0], (1, 1))

    def test_per_site_uses_the_table_header_and_requires_ceiling(self):
        header = "| $N$ | $U(N)\\le$ | per site | producer |\n|---|---|---|---|\n"
        for row, failures in [
            ("| 3 | $1/1$ | 0.333334 |", 0), ("| 3 | $1/1$ | 0.333333 |", 1),
            ("| 3 | $1/1$ | 0.333335 |", 1), ("| 3 | $1/1$ | 0.34 |", 1),
            ("| 0 | $1/1$ | 0.500000 |", 1), ("| 2 | $1/0$ | 0.500000 |", 1),
            ("| 2 | $1000000/10^6$ | 0.500000 |", 0),
        ]:
            with self.subTest(row=row):
                self.assertEqual(self.scan(header + row)[0], (failures, 1))
        self.assertEqual(self.scan(header + "| 3 | missing | 0.333334 |")[0], (1, 0))
        self.assertEqual(self.scan(header + "\n| 3 | $1/3$ | 0.333333 |")[0], (0, 1))

    def test_audited_axiom_count_regression_guard(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            good = root / "good.md"
            bad = root / "bad.md"
            good.write_text("Backed by 411 + 39 audited axioms.\n", encoding="utf-8")
            bad.write_text("Backed by 411 + 43 audited axioms.\n", encoding="utf-8")
            out = io.StringIO()
            with patch.object(checker, "SUITE", root), contextlib.redirect_stdout(out):
                b_good, n_good = checker.stale([good])
                b_bad, n_bad = checker.stale([bad])
            self.assertEqual((b_good, n_good), (0, 2))
            self.assertEqual((b_bad, n_bad), (1, 2))
