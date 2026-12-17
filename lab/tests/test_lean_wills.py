"""CI enforcement of the LEAN-WILL discipline.

Every row of every register that records an open item must carry a disposition:
the smallest concrete move that closes, sharpens or retires it.  A row without
one is a question nobody owns.  The check is mechanical, so it belongs in the
test suite rather than in a reviewer's memory.

The ledger reaches beyond the findings and bounds registers into the Lean
coverage table, the open Lean propositions, both SAT trace families, the issue
sweep, the errata, the owner-only actions, the round-6 checklist and the
paper-suite risk register.  Where a source belongs to another seat, the ledger
assigns the disposition rather than editing that seat's file.
"""
from __future__ import annotations

import importlib.util
import pathlib
import unittest
from collections import Counter

ROOT = pathlib.Path(__file__).resolve().parent.parent.parent
SCRIPT = ROOT / "scripts" / "lean_wills.py"


def _load():
    spec = importlib.util.spec_from_file_location("lean_wills", SCRIPT)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


LW = _load()

# The registers the ledger must cover, and the file each one is read from.
SOURCES = {
    "finding": "FINDINGS.tsv",
    "bound": "BOUND_ZOO.csv",
    "certificate": "grok-dossier/certs/inventory.tsv",
    "lean-coverage": "grok-dossier/lean-coverage/coverage.tsv",
    "lean-challenge": "grok-dossier/lean-ci/proofs/GrokChallenges.lean",
    "sat-trace": "grok-dossier/lab/verified_sat/results.jsonl",
    "sweep": "grok-dossier/open_issues_sweep.tsv",
    "errata": "grok-dossier/errata_status.tsv",
    "owner-action": "grok-dossier/alex_only.tsv",
    "round6": "grok-dossier/ROUND6_PROGRESS.md",
    "paper-risk": "papers/suite/p5/src/05_risks.md",
    "conflict": "seats/CONFLICTS.tsv",
    "lean-missing": "grok-dossier/lean-coverage/missing_inventory.tsv",
    "resolution": "grok-dossier/resolutions.tsv",
    "conflict-proposed": "grok-dossier/CONFLICTS_PROPOSED.tsv",
    "finding-proposed": "grok-dossier/FINDINGS_PROPOSED.tsv",
}


class LeanWillTests(unittest.TestCase):
    def test_covered_proofs_keep_replay_instructions(self) -> None:
        for status in ("proved", "decide"):
            for gap in ("none", "", "-", "—"):
                with self.subTest(status=status, gap=gap):
                    row = {"in_coverage": "yes", "lean_status": status,
                           "gap": gap, "note": "See the checked declaration."}
                    self.assertEqual(LW._missing_will(row), LW._coverage_will(
                        {"status": status, "note": row["note"]}))
                    self.assertTrue(LW._missing_will(row).startswith("keep"))

    def test_covered_proof_can_have_a_separate_open_gap(self) -> None:
        row = {"in_coverage": "yes", "lean_status": "proved",
               "gap": "paper lower bound not in Lean"}
        action = LW._missing_will(row)
        self.assertTrue(action.startswith("close"))
        self.assertIn(row["gap"], action)
        self.assertTrue(LW._missing_will({**row, "in_coverage": "no"}).startswith("add"))

    def test_cutoff19_coverage_has_a_dated_proof_and_no_remaining_gap(self) -> None:
        ident = "BETA3_8_27"
        covered, = [row for row in LW.read_rows(ROOT / SOURCES["lean-coverage"], "\t")
                    if row["id"] == ident]
        inventory, = [row for row in LW.read_tsv_loose(ROOT / SOURCES["lean-missing"])
                      if row["id"] == ident]
        self.assertEqual((covered["status"], covered["since"]), ("proved", "99c27579"))
        self.assertIn("Cutoff19Rigidity.density", covered["lean"])
        self.assertEqual((inventory["in_coverage"], inventory["lean_status"], inventory["gap"]),
                         ("yes", "proved", "none"))
        self.assertIn("Cutoff19Rigidity.density", LW._missing_will(inventory))
        script = (ROOT / SOURCES["lean-coverage"]).with_name("lean_coverage.py")
        spec = importlib.util.spec_from_file_location("lean_coverage", script)
        assert spec is not None and spec.loader is not None
        coverage = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(coverage)
        self.assertIsNone(coverage.BEFORE[ident])

    def test_portfolio_verbs_count_their_own_rows(self) -> None:
        rows, _ = LW.collect()
        expected = Counter(LW.verb_of(row["next"]) for row in rows)
        table = LW.render(rows).split("| leading verb | rows |\n|---|---:|\n", 1)[1]
        counts = []
        for line in table.split("\n\n", 1)[0].splitlines():
            verb, count = line.strip("|").split("|")
            counts.append((verb.strip(), int(count)))
        self.assertEqual(counts, sorted(expected.items(), key=lambda item: (-item[1], item[0])))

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
        per_kind = {}
        for row in rows:
            per_kind[row["kind"]] = per_kind.get(row["kind"], 0) + 1
        for kind, source in SOURCES.items():
            self.assertIn(kind, per_kind, "the ledger no longer covers %s" % source)
            self.assertGreater(per_kind[kind], 0, "%s contributed no rows" % source)

    def test_every_finding_bound_and_certificate_is_represented(self) -> None:
        rows, _ = LW.collect()
        for kind, delimiter in (("finding", "\t"), ("bound", ","), ("certificate", "\t")):
            source = LW.read_rows(ROOT / SOURCES[kind], delimiter)
            self.assertTrue(source, f"empty source register: {SOURCES[kind]}")
            self.assertCountEqual([row["id"] for row in source],
                                  [row["id"] for row in rows if row["kind"] == kind])

    def test_open_count_uses_the_findings_status(self) -> None:
        rows, _ = LW.collect()
        findings = [row for row in rows if row["kind"] == "finding"]
        count = sum(row["status"] == "open" for row in findings)
        sections = [line for line in LW.render(rows).splitlines() if line.startswith("## ")]
        self.assertIn(f"## finding - {len(findings)} rows, {count} marked open", sections)
        self.assertFalse(any("open" in h for h in sections if h.startswith("## bound -")))
        self.assertTrue(all("Source: " in row["next"] for row in rows if row["kind"] == "bound"))

    def test_lean_challenge_witnesses_have_their_checked_disposition(self) -> None:
        by_id = {row["id"]: row for row in LW.challenge_rows()}
        for name in ("Lemma5_12", "U_subadditive", "r3_le_U"):
            row = by_id[name]
            self.assertEqual((row["status"], row["label"]), ("fixed", "proof-checked"))
            self.assertIn("GrokU.", row["next"])
        corrections = {
            "Thm5_13": ("proof-checked", "GrokU.grokU_not_below_half"),
            "beta4_27_eq": ("computer-assisted", "Cutoff27Plateau.lean"),
            "Erdos142_regularly_varying": ("derived", "CountDoubling.frequent"),
        }
        for name, (label, source) in corrections.items():
            with self.subTest(challenge=name):
                row = by_id[name]
                self.assertEqual((row["cls"], row["status"], row["label"]),
                                 ("lean-correction", "refuted", label))
                self.assertIn(source, row["next"])
        self.assertEqual(by_id["r3_212_in_window"]["status"], "open")

    def test_identifiers_are_unique_within_a_kind(self) -> None:
        """Two registers may share an identifier; one register may not."""
        rows, _ = LW.collect()
        seen = set()
        for row in rows:
            key = (row["kind"], row["id"])
            self.assertNotIn(key, seen, "duplicate identifier in %s: %s" % key)
            seen.add(key)

    def test_identifier_collisions_are_declared(self) -> None:
        """A shared identifier must be visible in the ledger, not silently merged."""
        rows, _ = LW.collect()
        clash = LW.collisions(rows)
        text = LW.OUT.read_text(encoding="utf-8")
        self.assertIn("## Identifier collisions", text)
        for ident, kinds in clash:
            self.assertIn("| %s | %s |" % (ident, ", ".join(kinds)), text,
                          "collision %s is not declared in LEAN_WILLS.md" % ident)

    def test_every_row_names_its_source(self) -> None:
        rows, _ = LW.collect()
        for row in rows:
            self.assertTrue((row.get("src") or "").strip(),
                            "row %s (%s) names no source register" % (row["id"], row["kind"]))

    def test_sat_traces_are_counted_from_the_archives(self) -> None:
        """The SAT traces are read from the archives, never hard-coded."""
        rows, _ = LW.collect()
        traces = [r for r in rows if r["kind"] == "sat-trace"]
        self.assertGreater(len(traces), 300, "the SAT archive was not read")
        for row in traces:
            self.assertIn(row["status"], ("verified", "unverified"))

    def test_the_conflict_register_is_covered(self) -> None:
        """A conflict is one of the ten classes, so the conflict register is in."""
        rows, _ = LW.collect()
        conflicts = [r for r in rows if r["kind"] == "conflict"]
        source = LW.read_tsv_loose(ROOT / "seats" / "CONFLICTS.tsv")
        self.assertEqual(len(source), len(conflicts))
        for row in conflicts:
            self.assertTrue(row["next"].startswith(("apply", "decide", "keep")),
                            "conflict %s has no usable disposition" % row["id"])

    def test_every_unsettled_proposed_row_carries_its_move(self) -> None:
        """A row another lane proposed but did not merge is still an open item."""
        rows, _ = LW.collect()
        for kind in ("conflict-proposed", "finding-proposed", "lean-missing", "resolution"):
            subset = [r for r in rows if r["kind"] == kind]
            self.assertTrue(subset, "the ledger no longer covers %s" % kind)
            for row in subset:
                self.assertTrue(row["next"].strip(),
                                "%s row %s has no disposition" % (kind, row["id"]))

    def test_bound_actions_use_the_named_source_and_evidence_status(self) -> None:
        row = {"shape": "power of a logarithm", "source": "Lemma 3", "label": "unverified"}
        self.assertIn("before upgrading", LW._bound_will(row))
        self.assertIn("Lemma 3", LW._bound_will(row))
        self.assertNotEqual(LW._bound_will(row), row["shape"])
        self.assertIn("replay", LW._bound_will({**row, "label": "proof-checked"}))


if __name__ == "__main__":
    unittest.main()
