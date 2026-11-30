"""Keep quantifiers, hypotheses and refutations distinguishable after repeated merges."""
from dataclasses import replace
import csv
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from lab.dedupe import Claim, ROOT, check_idempotence, ingest_repo_claims, read_conflict_register


class AuditDedupeTests(unittest.TestCase):
    def test_registry_source_identity_and_independent_witnesses(self):
        with TemporaryDirectory() as temp:
            root = Path(temp)
            (root / "seats").mkdir()
            columns = ["id", "class", "zone", "finding", "evidence", "status", "label"]
            sources = {"A1": "docs/proof.lean;src:S02", "A2": "src:S02;docs/proof.lean",
                       "B1": "docs/independent.lean", "B2": "docs/proof.lean;src:S99",
                       "C1": "lab", "C2": "lab", "D1": "", "D2": "",
                       "Q1": "src:unknown", "Q2": "src:unknown"}
            with (root / "FINDINGS.tsv").open("w", encoding="utf-8", newline="") as stream:
                writer = csv.writer(stream, delimiter="\t")
                writer.writerow(columns)
                for key, evidence in sources.items():
                    writer.writerow([key, "issue", "Meta", "same", evidence, "open", "derived"])
            (root / "seats" / "opus-report.md").write_text(
                "| FO01 | issue | same | `docs/proof.lean`;src:S02 | check | derived |\n",
                encoding="utf-8")
            with patch("lab.dedupe.ROOT", root):
                claims, _ = ingest_repo_claims()
        scoped = [c for c in claims if c.id in {*sources, "FO01"}]
        template = scoped[0]
        extras = [replace(template, id="E1", witness_dep="separate:constructionA"),
                  replace(template, id="E2", witness_dep="separate:constructionB"),
                  replace(template, id="H", conditions="under H"),
                  replace(template, id="N", normalization="base2"),
                  replace(template, id="R", status="refuted"),
                  replace(template, id="P", proof_status="unverified"),
                  replace(template, id="X", contradicts=["Y"]), replace(template, id="Y")]
        stable, result, _ = check_idempotence(scoped + extras)
        self.assertTrue(stable)
        self.assertEqual(result["counts"]["duplicates_merged"], 2)
        self.assertEqual(result["id_remap"]["A2"], "A1")
        self.assertEqual(result["id_remap"]["FO01"], "A1")
        self.assertEqual({row["id"] for row in result["claims"]},
                         ({*sources} - {"A2"}) | {c.id for c in extras})
        self.assertEqual(result["conflicts"][0]["claim_b"], "Y")

    def test_serialized_conflict_register_round_trip(self):
        with TemporaryDirectory() as temp:
            path = Path(temp) / "rows.tsv"
            columns = ["status", "claim_a", "id", "claim_b", "type", "resolution", "extra"]
            rows = [["resolved", " A \t B ", "1", "B", "scope", "line 1\nline 2", ""],
                    ["refuted", "", "2", "quoted", "scope", 'quote "here"', "keep"]]
            with path.open("w", encoding="utf-8", newline="") as stream:
                writer = csv.writer(stream, delimiter="\t")
                writer.writerows([columns, *rows])
            register = read_conflict_register(path)
        self.assertEqual(register["columns"], columns)
        self.assertEqual(register["rows"], [dict(zip(columns, fields)) for fields in rows])
        self.assertEqual(register["status_counts"], {"resolved": 1, "refuted": 1})

        graph = json.loads((ROOT / "lab/out/dedupe.json").read_text(encoding="utf-8"))
        self.assertEqual(graph["conflict_register"], read_conflict_register(ROOT / "seats/CONFLICTS.tsv"))
        self.assertEqual(len(graph["conflict_register"]["rows"]), graph["counts"]["conflict_register_rows"])
        self.assertEqual(len(graph["conflicts"]), graph["counts"]["conflicts_retained"])

    def test_disagreement_can_share_wording_and_status(self):
        a = Claim(id="A", seat="Astra", zone="Meta", cls="issue", statement="same words",
                  evidence=["source A"], contradicts=["B"])
        b = replace(a, id="B", seat="Neon", evidence=["source B"], contradicts=[])
        stable, result, _ = check_idempotence([b, a])
        self.assertTrue(stable)
        self.assertEqual([(p["claim_a"], p["claim_b"]) for p in result["conflicts"]], [("A", "B")])

    def test_scope_and_refutations_survive_input_order(self):
        a = Claim(id="A", seat="Astra", zone="Meta", cls="issue", statement="f(N) < C",
                  evidence=["test"], status="accepted", proof_status="derived")
        rows = [a, replace(a, id="B", quantifiers="infinitely often"),
                replace(a, id="C", conditions="under H"), replace(a, id="D", status="refuted"),
                replace(a, id="E", proof_status="unverified"), replace(a, id="F", statement="f(n) < c")]
        for order in (rows, list(reversed(rows))):
            stable, result, _ = check_idempotence(order)
            self.assertTrue(stable)
            self.assertEqual({row["id"] for row in result["claims"]}, set("ABCDEF"))
            self.assertIn("D", result["fixed_point"]["out_ids"])
