"""Check the public dossier's evidence and its periodic construction."""
import csv
import json
import tempfile
import unittest
from html.parser import HTMLParser
from pathlib import Path

import synthesis


ROOT = Path(__file__).resolve().parents[1]


class ExampleParser(HTMLParser):
    def __init__(self):
        super().__init__()
        self.cells = []
        self.links = []

    def handle_starttag(self, tag, attrs):
        attributes = dict(attrs)
        if tag == "li" and attributes.get("class") in {"occupied", "empty"}:
            self.cells.append(attributes["class"])
        if tag == "a":
            self.links.append(attributes["href"])


class DossierEvidence(unittest.TestCase):
    def test_attribution_and_period(self):
        text = synthesis.synthesis_html(ROOT, lambda path: path)
        register = json.loads((ROOT / "grok-dossier/pages/contributors.json").read_bytes())
        self.assertEqual(set(synthesis.EXAMPLES), {lane["name"] for lane in register["lanes"]})
        for lane in register["lanes"]:
            self.assertIn(lane["name"], text)
        for entry in register["platforms_not_separate_lanes"] + register["no_evidence"]:
            self.assertIn(entry["name"], text)
            self.assertNotIn(entry["name"], synthesis.EXAMPLES)
        parser = ExampleParser()
        parser.feed(text)
        self.assertTrue(all((ROOT / p).is_file() for p in parser.links))
        self.assertEqual(len(parser.cells), 27)
        self.assertEqual(parser.cells.count("occupied"), 11)
        start_positions = {i for i, cell in enumerate(parser.cells) if cell == "occupied"}
        steps = [d for d in range(1, 28)
                 if any(all((i + j*d) % 27 in start_positions for j in range(4)) for i in start_positions)]
        self.assertEqual(steps, [27])

    def test_invalid_period_same_weight(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            table = root / "neon4-dossier/tsotchke-bridge/results/beta4_D11_24_ladder.csv"
            table.parent.mkdir(parents=True)
            with table.open("w", newline="", encoding="utf-8") as stream:
                writer = csv.writer(stream)
                writer.writerows([["D", "witness"], [23, "1"*11 + "0"*16]])
            with self.assertRaisesRegex(ValueError, "forbidden progression of step 1"):
                synthesis.period_example(root, lambda path, label: label)


if __name__ == "__main__":
    unittest.main()
