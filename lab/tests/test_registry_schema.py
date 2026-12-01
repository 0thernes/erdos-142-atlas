"""Ensure every canonical finding and bound has a usable ID and evidence label."""

import csv
import json
import re
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from lab.dedupe import VALID_CLASSES, VALID_LABELS, VALID_STATUSES


class RegistrySchemaTests(unittest.TestCase):
    def test_markdown_register_preserves_every_cell(self):
        markdown = (ROOT / "CLAIMS.md").read_text(encoding="utf-8").splitlines()
        tables = (
            ("BOUND_ZOO.csv", ",", ("id", "object", "bound", "author_year", "label", "source")),
            ("FINDINGS.tsv", "\t", ("id", "class", "zone", "finding", "evidence", "status", "label")),
        )
        for name, delimiter, columns in tables:
            with (ROOT / name).open(encoding="utf-8", newline="") as stream:
                records = list(csv.DictReader(stream, delimiter=delimiter))
            ids = {record["id"] for record in records}
            actual = []
            for line in markdown:
                if line.startswith("| ") and line.partition(" | ")[0][2:] in ids:
                    cells = re.split(r"(?<!\\)\|", line)[1:-1]
                    actual.append([s.strip().replace(r"\|", "|") for s in cells])
            self.assertEqual(actual, [[row[column] for column in columns] for row in records], name)

    def test_mcode_cyclic_coverage_matches_the_archive(self):
        result_dir = ROOT / "mcode-lab" / "results"
        cache = json.loads((result_dir / "roth_caps_cache.json").read_text(encoding="utf-8"))
        report = json.loads((result_dir / "roth_escape.json").read_text(encoding="utf-8"))
        self.assertEqual(cache, report["roth_caps"])
        in_range = set(range(3, 61))
        self.assertEqual(set(map(int, cache)), in_range | {177})
        completed = {int(p) for p, value in cache.items() if type(value) is int}
        missing = {int(p) for p, value in cache.items() if value is None}
        self.assertEqual(completed | missing, in_range | {177})
        self.assertIn(177, missing)

        with (ROOT / "BOUND_ZOO.csv").open(encoding="utf-8", newline="") as handle:
            bound = next(r["bound"] for r in csv.DictReader(handle) if r["id"] == "MCB05")
        self.assertRegex(bound, rf"\b{len(completed)} of (?:the )?{len(in_range)}\b")
        null_sentence = next((s for s in bound.split(".") if "null" in s.lower()), "")
        self.assertEqual(set(map(int, re.findall(r"\b\d+\b", null_sentence))), missing)

        with (ROOT / "FINDINGS.tsv").open(encoding="utf-8", newline="") as handle:
            findings = {r["id"]: r["finding"] for r in csv.DictReader(handle, delimiter="\t")}
        self.assertRegex(findings["MC02"], rf"\b{len(completed)} numeric\b")
        self.assertRegex(findings["GR121"], rf"\b{len(completed)} numeric\b")
        self.assertRegex(findings["GR121"], r"\b177\b[^.]*\bnull\b")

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
