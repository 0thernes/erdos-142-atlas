"""Check the public dossier's evidence and its periodic construction."""
import csv
import json
import tempfile
import unittest
from html.parser import HTMLParser
from pathlib import Path

import synthesis
import build_site
import live_status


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
        self.assertTrue(all((ROOT / p).is_file() for p in parser.links if not p.startswith("https://")))
        self.assertEqual(len(parser.cells), 27)
        self.assertEqual(parser.cells.count("occupied"), 11)
        start_positions = {i for i, cell in enumerate(parser.cells) if cell == "occupied"}
        steps = [d for d in range(1, 28)
                 if any(all((i + j*d) % 27 in start_positions for j in range(4)) for i in start_positions)]
        self.assertEqual(steps, [27])

    def test_frontier_witness_and_claim(self):
        facts = live_status.facts()
        text = build_site.finite_frontier_summary(facts)
        self.assertIn("∈ {43,44}", text)
        self.assertIn("552,951", text)
        self.assertIn("44-site threshold remains undecided", text)
        self.assertIn("B050", build_site.current_status_html())

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            path = root / "grok-dossier/lab/r3_212/model-replay.json"
            path.parent.mkdir(parents=True)
            record = dict(facts["r3_212_model"], false_clauses=1)
            path.write_text(json.dumps({"instances": [record]}), encoding="utf-8")
            self.assertIsNone(live_status.frontier_witness(root))
            facts["r3_212_model"] = None
            self.assertNotIn("satisfies all", build_site.finite_frontier_summary(facts))

    def test_period35_figure_and_front_page(self):
        figure = synthesis.period35_figure(ROOT, lambda path: path)
        parser = ExampleParser()
        parser.feed(figure)
        self.assertEqual(len(parser.cells), 35)
        occupied = {i for i, cell in enumerate(parser.cells) if cell == "occupied"}
        self.assertEqual(occupied, {0, 1, 2, 4, 5, 7, 9, 12, 14, 20, 22, 26, 29, 30})
        forbidden_steps = [d for d in range(1, 36)
                           if any(all((i + j*d) % 35 in occupied for j in range(4)) for i in occupied)]
        self.assertEqual(forbidden_steps, [35])
        self.assertIn("periods through 81", figure)
        self.assertIn("NW11B2", figure)
        self.assertIn("D = 35 remains open", figure)
        self.assertIn("NW11B2", build_site.current_status_html())
        self.assertIn("AST427B", build_site.current_status_html())
        self.assertIn('href="diagrams.html#period-35"', build_site.build()[0])
        self.assertIn('id="period-35"', build_site.page_diagrams())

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
