"""CI enforcement of the LEAN-WILL discipline.

Each finding, bound and certificate must carry a disposition: the smallest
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
        for kind, source, delimiter in (
            ("finding", "FINDINGS.tsv", "\t"),
            ("bound", "BOUND_ZOO.csv", ","),
            ("certificate", "grok-dossier/certs/inventory.tsv", "\t"),
        ):
            with self.subTest(kind=kind):
                expected = [r["id"] for r in LW.read_rows(ROOT / source, delimiter)]
                self.assertTrue(expected, f"empty source register: {source}")
                self.assertCountEqual([r["id"] for r in rows if r["kind"] == kind], expected)

    def test_identifiers_are_unique(self) -> None:
        rows, _ = LW.collect()
        ids = [r["id"] for r in rows]
        self.assertEqual(len(ids), len(set(ids)))


if __name__ == "__main__":
    unittest.main()
