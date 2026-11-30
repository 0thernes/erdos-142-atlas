"""Ensure every canonical finding and bound has a usable ID and evidence label."""

import csv
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from lab.dedupe import VALID_CLASSES, VALID_LABELS, VALID_STATUSES


class RegistrySchemaTests(unittest.TestCase):
    def test_ids_and_vocabularies(self):
        tables = (
            ("FINDINGS.tsv", "\t", {"class": VALID_CLASSES, "label": VALID_LABELS, "status": VALID_STATUSES}),
            ("BOUND_ZOO.csv", ",", {"label": VALID_LABELS}),
        )
        seen = set()
        for filename, delimiter, columns in tables:
            with (ROOT / filename).open(encoding="utf-8", newline="") as handle:
                reader = csv.DictReader(handle, delimiter=delimiter)
                self.assertTrue({"id", *columns}.issubset(reader.fieldnames or []), filename)
                for row in reader:
                    identifier = row["id"]
                    with self.subTest(table=filename, identifier=identifier):
                        self.assertTrue(identifier.strip())
                        self.assertNotIn(identifier, seen)
                        seen.add(identifier)
                        for column, allowed in columns.items():
                            self.assertIn(row[column], allowed, column)


if __name__ == "__main__":
    unittest.main()
