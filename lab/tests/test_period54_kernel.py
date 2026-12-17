"""Replay the data accompanying the finite period-54 theorem on every lab run."""
from pathlib import Path
import re
import subprocess
import sys
import unittest


PACKAGE = Path(__file__).resolve().parents[1] / "cutoff27-period54" / "kernel"


class Period54Tests(unittest.TestCase):
    def test_source_order(self):
        # Reading additions in file order is valid only if the actual Lean
        # concatenations use all parts, in that order, exactly once.
        for tail in (8, 12, 15):
            source = (PACKAGE / f"Cycle54Tail{tail}.lean").read_text(encoding="utf8")
            parts = re.findall(r"^private def (tail\d+part\d+) :", source, re.M)
            groups = re.findall(r"^private def (block\d+) : List LRATStep := (.*)$",
                                source, re.M)
            self.assertTrue(parts and groups)
            self.assertEqual(parts, [f"tail{tail}part{i}" for i in range(len(parts))])
            self.assertEqual(parts, [p for _, expr in groups for p in expr.split(" ++ ")])
            trace = re.search(rf"^private def trace{tail} : List LRATStep :=\s*([^\n]+)",
                              source, re.M)
            self.assertIsNotNone(trace)
            order = trace.group(1).replace("(", "").replace(")", "").split(" ++ ")
            self.assertEqual(order, [name for name, _ in groups])
            self.assertEqual(order, [f"block{i}" for i in range(len(groups))])

    def check_program(self, program):
        return subprocess.run(
            [sys.executable, "-B", str(PACKAGE / program)], cwd=PACKAGE,
            stdout=subprocess.PIPE, text=True, encoding="utf8", check=True,
        ).stdout.splitlines()

    def test_rup(self):
        self.assertEqual(self.check_program("check_trace.py"), [
            "2 1146 85 3531",
            "3 1146 137 5498",
            "8 5193 3054 180872",
            "12 5193 2455 148965",
            "15 5193 2500 163607",
            "Verified five traces and rejected all fifteen negative controls.",
        ])

    def test_boundary(self):
        self.assertEqual(self.check_program("check_boundary.py"), [
            "Order-9 orbit sizes [54, 27]",
            "Crossing edges 243 excluded triples 531441",
            "Doubling gives 22 sites at cutoff 26 and 11 violations at 27.",
        ])


if __name__ == "__main__":
    unittest.main()
