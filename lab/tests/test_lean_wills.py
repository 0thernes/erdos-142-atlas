"""CI enforcement of the LEAN-WILL discipline.

Every finding, bound and certificate-inventory row must carry a disposition: the smallest
concrete move that closes, sharpens or retires it.  A row without one is a
question nobody owns.  The check is mechanical, so it belongs in the test suite
rather than in a reviewer's memory.
"""
from __future__ import annotations

import importlib.util
import pathlib
import unittest

ROOT = pathlib.Path(__file__).resolve().parent.parent.parent
SCRIPT = ROOT / "scripts" / "lean_wills.py"


def _load():
    spec = importlib.util.spec_from_file_location("lean_wills", SCRIPT)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


LW = _load()


class LeanWillTests(unittest.TestCase):
    def test_no_row_lacks_a_disposition(self) -> None:
        rows, gaps = LW.collect()
        self.assertGreater(len(rows), 0)
        self.assertEqual([], gaps, "rows with a placeholder disposition: %s" % gaps[:20])

    def test_ledger_is_a_fixed_point(self) -> None:
        self.assertTrue(LW.OUT.is_file(), "LEAN_WILLS.md is missing; run scripts/lean_wills.py")
        rows, gaps = LW.collect()
        self.assertEqual([], gaps)
        self.assertEqual(LW.OUT.read_text(encoding="utf-8"), LW.render(rows),
                         "LEAN_WILLS.md is stale; run scripts/lean_wills.py")

    def test_ledger_covers_every_register_row(self) -> None:
        rows, _ = LW.collect()
        expected = []
        for kind, path, delimiter in (
            ("finding", "FINDINGS.tsv", "\t"),
            ("bound", "BOUND_ZOO.csv", ","),
            ("certificate", "grok-dossier/certs/inventory.tsv", "\t"),
        ):
            with self.subTest(kind=kind):
                self.assertTrue((ROOT / path).is_file(), path)
                source = LW.read_rows(ROOT / path, delimiter)
                self.assertTrue(source, f"empty source register: {path}")
                expected.extend((kind, row["id"]) for row in source)
        self.assertCountEqual([(row["kind"], row["id"]) for row in rows], expected)

    def test_identifiers_are_unique(self) -> None:
        rows, _ = LW.collect()
        ids = [r["id"] for r in rows]
        self.assertEqual(len(ids), len(set(ids)))

    def test_bound_actions_use_the_named_source_and_evidence_status(self) -> None:
        row = {"shape": "power of a logarithm", "source": "Lemma 3", "label": "unverified"}
        self.assertIn("before upgrading", LW._bound_will(row))
        self.assertIn("Lemma 3", LW._bound_will(row))
        self.assertNotEqual(LW._bound_will(row), row["shape"])
        self.assertIn("replay", LW._bound_will({**row, "label": "proof-checked"}))


if __name__ == "__main__":
    unittest.main()
