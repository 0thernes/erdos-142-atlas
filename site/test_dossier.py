"""The dossier page's generated numbers must match the registers they come from."""
import copy
import csv
import json
import re
import unittest
from collections import Counter
from fractions import Fraction
from html import unescape
from pathlib import Path
from unittest.mock import patch

import build_site
import dossier

ROOT = Path(__file__).resolve().parents[1]
NOTES = ROOT / "research_notes" / "Erdős 142 Opus research dossier"


def text_of(page: str) -> str:
    page = re.sub(r"<(script|style)\b.*?</\1>", "", page, flags=re.S)
    return re.sub(r"\s+", " ", unescape(re.sub(r"<[^>]+>", " ", page)))


class DossierNumbers(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.page, cls.fragment, _ = build_site.build("dossier")
        cls.text = text_of(cls.page)

    def test_ternary_bound_against_both_searches(self):
        folder = ROOT / "lab" / "attack18"
        table = (folder / "halves-14.txt").read_text(encoding="utf-8")
        rust = (folder / "halves-14-rust-replay.txt").read_text(encoding="utf-8")
        self.assertEqual(rust.partition("\n\n")[2], table)
        lines = table.splitlines()
        self.assertEqual(lines[-1], "EXHAUSTED")
        budget = int(lines[0].split()[1])
        self.assertEqual(budget, 14)
        rows = [list(map(int, r.split())) for r in lines[2:-1]]
        self.assertEqual([r[0] for r in rows], list(range(budget + 1)))
        self.assertIn(f"at most {64 - budget - 1} of the 64 seed points", self.text)
        self.assertIn('href="https://github.com/0thernes/erdos-142-frontier-dossier/tree/bf25d5e9db0012b72dc66ac0d3280ca39b691421/lab/ternary365"', self.page)
        self.assertIn("at most 48 of the 64 seed points", self.text)
        self.assertIn("delete at least 16 seed points and add at least 17 others", self.text)
        self.assertIn(f"delete at least {budget + 1} seed points", self.text)
        self.assertIn(f"add at least {budget + 2} others", self.text)
        self.assertIn(f"{sum(r[3] for r in rows):,} right completions", self.text)
        self.assertIn(f"agree on all {len(rows)} rows", self.text)
        parts = (folder / "halves-14-classes.txt").read_text(encoding="utf-8").splitlines()
        cells = [list(map(int, line.split())) for line in parts[1:]]
        self.assertEqual([(c[0], c[1]) for c in cells],
                         [(m, k) for m in range(32) for k in range(10, budget + 1)])
        self.assertTrue(all(len(c) == 6 and min(c) >= 0 for c in cells))
        for row in rows[10:]:
            totals = [sum(c[i] for c in cells if c[1] == row[0]) for i in range(2, 6)]
            self.assertEqual(totals, row[1:])
        self.assertIn(f"{len(cells)} counts by partition", self.text)
        self.assertIn("lab/szekeres365-neighborhood/README.md", self.page)
        for path in ("README.md", "halves-14-classes.txt", "PrefixPacking.pdf",
                     "PrefixPacking.lean", "ternary_faces/TernaryFaces.pdf",
                     "ternary_faces/TernaryObstruction.lean"):
            self.assertTrue((folder / path).is_file())
            self.assertIn("lab/attack18/" + path, self.page)

    def test_formula_scope_and_inherited_admission(self):
        self.assertNotIn("none could: the problem has no faithful formal target", self.text)
        self.assertIn("three-term specialization inherits that admission", self.text)
        for filename in ("Erdos142Core.lean", "Erdos142Patched.lean"):
            self.assertIn("lean/" + filename, self.page)
        with (ROOT / "docs/LEAN_FENCE.tsv").open(encoding="utf-8", newline="") as fh:
            counts = {row["path"]: int(row["sorry"]) for row in csv.DictReader(fh, delimiter="\t")}
        self.assertEqual(counts["lean/Erdos142Core.lean"], 0)
        self.assertEqual(counts["lean/Erdos142Patched.lean"], 1)

    def test_group_maximum_and_open_cutoffs(self):
        theorem = "z4Pow_complete_zero_gap_phase_transition"
        source = (ROOT / "lean/Z4PowZeroGapPhaseTransition.lean").read_text(encoding="utf-8")
        self.assertIn("(Z4Pow 4).ExactMax 128", source.split("theorem " + theorem, 1)[1])
        self.assertIn(theorem, self.page)
        self.assertIn("The exact maximum is 128", self.text)
        self.assertNotIn("tighten order-256", self.text)
        self.assertNotIn("triple-crown open cutoff breaks", self.text)

    def test_heisenberg_search_obligations(self):
        proof = (ROOT / "lean/HeisenbergH5.lean").read_text(encoding="utf-8")
        statement = proof.split("theorem h5_exact_42", 1)[1].split(":= by", 1)[0]
        for premise in ("no_43_ge11", "no_43_eq10"):
            self.assertIn("(" + premise + " :", statement)
            self.assertIn(premise, self.text)
        self.assertIn("lab/heisenberg_h5/README.md", self.page)
        self.assertIn("two external search hypotheses", self.text)
        self.assertNotIn("= 42 exact self-contained", self.text)

    def test_game_thresholds_and_scope(self):
        main, _, _ = build_site.build()
        for html in (main, self.page):
            text = re.sub(r"[\s_]+", "", text_of(html))
            self.assertIn("MMF(5)=28", text)
            self.assertIn("MBF(5)=32", text)
            self.assertNotIn("31≤MBF(5)≤", text)
            self.assertNotIn("closeMBF(5)in[31,37]", text)
        receipt = ROOT / "lab/v023_frontier_chain/receipts/mbf5_eq_32_strict_audit_receipt.txt"
        self.assertIn("M_BF(5) = 32 EXACTLY VERIFIED", receipt.read_text(encoding="utf-8"))
        self.assertIn("boundary32 assumes those two finite outcomes", self.text)
        self.assertIn("lab/mb5_boundary/README.md", self.page)
        self.assertIn("lab/mb5_boundary/BreakerFirst.lean", self.page)
        source = (ROOT / "lab/mb5_boundary/BreakerFirst.lean").read_text(encoding="utf-8")
        statement = source.split("theorem boundary32", 1)[1].split(":= by", 1)[0]
        for argument in ("(lower :", "(upper :", "Threshold 32"):
            self.assertIn(argument, statement)

    def test_fixed_steps_and_doubling_corrections(self):
        for item in ("FixedCutoff.pdf", "FixedCutoff.lean", "verification.txt"):
            self.assertIn("lab/fixed_cutoff/" + item, self.page)
        for item in ("Disposition.md", "CountDoubling.lean"):
            self.assertIn("docs/research/interrupted-audit/" + item, self.page)
        self.assertIn("The density question remains open", self.text)
        self.assertIn("12/13 for k = 15", self.text)

    def test_real_pair_lift(self):
        for item in ("FullLimit.pdf", "FullLimit.lean", "FullLimit.txt", "check_full.py"):
            for page in (self.page, self.fragment):
                self.assertIn("docs/research/interrupted-audit/" + item, page)
        for phrase in ("real optimum per site tends to 6/13",
                       "infimum over positive lengths is also 6/13",
                       "restricted model allows at least 4/7"):
            self.assertIn(phrase, self.text)

    def test_four_term_cyclic_comparison(self):
        for item in ("Escape.pdf", "Escape.lean", "REVIEW.md"):
            self.assertIn("docs/research/interrupted-audit/" + item, self.page)
        for statement in ("including steps that repeat a residue",
                          "period-56 word reaches 27/56",
                          "period-140 word reaches 33/70", "1/1190",
                          "first four-term progression has step 14"):
            self.assertIn(statement, self.text)

    def test_companion_repository_links(self):
        base = 'https://github.com/0thernes/erdos-142-frontier-dossier'
        for path in ('', '/blob/main/docs/RESEARCH_GUIDE.md', '/blob/main/REPLICATION.md'):
            self.assertIn('href="' + base + path + '"', self.page)

    def test_coefficient_units_and_two_state_evidence(self):
        import math
        self.assertIn(f"{2*math.sqrt(2*math.log(2)):.6f}", self.text)
        self.assertNotIn("2.474820", self.text)
        part = self.page.split('<h3 id="reflection-doubling">', 1)[1].split('<h3', 1)[0]
        for path in ("lab/reflection_doubling/README.md", "lab/reflection_doubling/audit6.py",
                     "lab/reflection_transfer/README.md"):
            self.assertIn(path, part)
            self.assertTrue((ROOT / path).is_file())
        for code in ("CONE6A", "CONE6B", "DELD6", "POK61"):
            self.assertIn(code, self.text)
        self.assertIn("4,227,201", part)
        self.assertIn("145,134", part)
        self.assertIn("remains reported", part)

    def test_scale_windows_scope(self):
        self.assertIn("Maximal sets and dyadic density losses", self.text)
        self.assertIn("N^(7/12)", self.text)
        self.assertIn("The sharp counting application is conditional", self.text)
        for item in ("Slots.pdf", "Windows.pdf", "README.md", "AUDIT.md"):
            self.assertIn("lab/scale_windows/" + item, self.page)
            self.assertTrue((ROOT / "lab/scale_windows" / item).is_file())

    def test_counting_and_p9_evidence_is_in_the_right_section(self):
        studies = {
            'adjacent-coefficients': ('adjacent_coefficients', 'Bulk.pdf', 'README.md', 'verification.json'),
            'p9': ('p9', 'P9.pdf', 'README.md', 'HigherLengths.md'),
            'counting-exchanges': ('entropy_exchange', 'exchange.pdf', 'ExchangeBounds.lean', 'checks.txt'),
            'sharp-avoidance': ('entropy_stability', 'sharp-avoidance.pdf', 'SharpAvoidance.lean', 'checks.txt'),
        }
        for section, (folder, *names) in studies.items():
            part = self.page.split('<h3 id="' + section + '">', 1)[1].split('<h3', 1)[0]
            for name in names:
                rel = 'lab/' + folder + '/' + name
                self.assertIn(rel, part)
                self.assertTrue((ROOT / rel).is_file())
            if section == 'adjacent-coefficients':
                self.assertIn('logarithmic density zero', part)
                self.assertIn('universal unimodality remain unresolved', part)
                self.assertIn('asymptotic argument is paper-only', part)

    def test_rounded_model_scope_and_evidence(self):
        self.assertIn("Doubling losses in the rounded model", self.text)
        self.assertIn("[0, log(2)/100]", self.text)
        self.assertIn("local inequality remains open for the progression-free extremal function", self.text)
        for name in ("Dips.lean", "RampCriterion.lean", "Doubling.pdf", "README.md"):
            self.assertIn("lab/angle28/" + name, self.page)
            self.assertTrue((ROOT / "lab/angle28" / name).is_file())

    def test_counts_are_recounted_independently(self):
        with (ROOT / "FINDINGS.tsv").open(encoding="utf-8", newline="") as fh:
            findings = list(csv.DictReader(fh, delimiter="\t"))
        with (NOTES / "95_conflicts_register.csv").open(encoding="utf-8", newline="") as fh:
            conflicts = list(csv.DictReader(fh))
        with (NOTES / "94_gaps_registry.csv").open(encoding="utf-8", newline="") as fh:
            gaps = list(csv.DictReader(fh))
        counts = dossier.register_counts()
        self.assertEqual(counts["findings"]["rows"], len(findings))
        self.assertEqual(counts["findings"]["status"], dict(Counter(r["status"] for r in findings)))
        self.assertEqual(counts["conflicts"]["status"], dict(Counter(r["status"] for r in conflicts)))
        open_gaps = sum(r["status"] in ("open", "unknown") for r in gaps)
        self.assertEqual(counts["gaps"]["open_or_unknown"], open_gaps)
        opened = Counter(r["status"] for r in findings)["open"]
        self.assertIn("%d open rows of %d in FINDINGS.tsv" % (opened, len(findings)), self.text)
        self.assertIn("%d open conflicts of %d" % (Counter(r["status"] for r in conflicts)["open"], len(conflicts)), self.text)
        self.assertIn("%d gaps open or unknown of %d" % (open_gaps, len(gaps)), self.text)

    def test_the_disposition_ledger_is_read_completely(self):
        # The page reports how many rows the disposition ledger holds. Every
        # section of the ledger carries a count, and the ledger states its own
        # total, so the page must agree with both. A register whose name holds
        # a digit, such as round6, must not be dropped while reading the
        # headings.
        ledger = (ROOT / "LEAN_WILLS.md").read_text(encoding="utf-8").replace("\r\n", "\n")
        sections = [int(m.group(1)) for m in
                    re.finditer(r"^## [a-z0-9-]+ - (\d+) rows", ledger, re.M)]
        self.assertTrue(sections, "no ledger sections were found")
        stated = re.search(r"Total rows with a stated lean will: \*\*(\d+)\*\*", ledger)
        self.assertIsNotNone(stated, "the ledger states no total")
        self.assertEqual(sum(sections), int(stated.group(1)))
        counts = dossier.register_counts()
        self.assertEqual(counts["ledger"]["rows"], sum(sections))
        self.assertEqual(counts["ledger"]["rows"], int(stated.group(1)))
        self.assertIn("%d registers, every row with a disposition" % len(sections), self.text)

    def test_the_lean_source_index_is_reported(self):
        # The Lean source index counts the Lean files in the tree and the real
        # sorry holes in them. The page must report the counts from the index.
        with (ROOT / "docs" / "LEAN_FENCE.tsv").open(encoding="utf-8", newline="") as fh:
            fence = list(csv.DictReader(fh, delimiter="\t"))
        counts = dossier.register_counts()
        self.assertEqual(counts["lean_fence"]["files"], len(fence))
        self.assertEqual(counts["lean_fence"]["declarations"],
                         sum(int(r["declarations"] or 0) for r in fence))
        real_projects = len({(r["project"] or "").strip() for r in fence
                             if r["in_lake_project"] == "yes"})
        self.assertEqual(counts["lean_fence"]["projects"], real_projects)
        self.assertIn("%d Lean files, %d named projects" % (len(fence), real_projects), self.text)

    def test_opus_seat_conflicts_distinct_from_atlas_seat_conflicts(self):
        with (ROOT / "seats" / "CONFLICTS.tsv").open(encoding="utf-8", newline="") as fh:
            atlas_conflicts = list(csv.DictReader(fh, delimiter="\t"))
        with (ROOT / "seats" / "opus" / "CONFLICTS.tsv").open(encoding="utf-8", newline="") as fh:
            opus_conflicts = list(csv.DictReader(fh, delimiter="\t"))
        counts = dossier.register_counts()
        self.assertEqual(counts["seat_conflicts"]["rows"], len(atlas_conflicts))
        self.assertEqual(counts["opus_seat_conflicts"]["rows"], len(opus_conflicts))
        self.assertNotEqual(len(atlas_conflicts), len(opus_conflicts))
        self.assertIn(f"seats/opus/CONFLICTS.tsv {len(opus_conflicts)}", self.text)

    def test_embedding_uses_the_same_two_part_dossier_body(self):
        body = self.page.split("<body>\n", 1)[1].rsplit("</body>", 1)[0]
        self.assertEqual(self.fragment.split("</style>\n", 1)[1], body)
        for identifier in ("part-i", "part-ii"):
            self.assertIn(f'id="{identifier}"', body)

    def test_ladder_values_match_their_registers(self):
        lad = dossier.ladder()
        with (ROOT / "lab" / "out" / "beta3.csv").open(encoding="utf-8") as fh:
            beta3 = {int(r["D"]): Fraction(r["beta"]) for r in csv.DictReader(fh)}
        zoo = dossier.zoo()
        kl = json.loads((ROOT / "grok-dossier/beta_ladder/k_ladder.json").read_text(encoding="utf-8"))
        k4 = {r["D"]: Fraction(r["beta"]) for r in kl["rows"] if r["k"] == 4}
        for k, segments in lad.items():
            covered = []
            for s in segments:
                covered.extend(range(s["lo"], s["hi"] + 1))
                for d in range(s["lo"], s["hi"] + 1):
                    if k == 3 and d in beta3:
                        self.assertEqual(s["low"], beta3[d])
                    if k == 4 and d in k4:
                        self.assertEqual(s["low"], k4[d])
                if s["source"] == "BOUND_ZOO.csv":
                    bound = zoo[s["ref"]]["bound"].replace(" ", "")
                    self.assertIn(dossier.fr(s["high"]), bound)
                    self.assertEqual(zoo[s["ref"]]["label"], s["label"])
                shown = dossier.fr(s["low"]) if s["exact"] else dossier.fr(s["high"])
                self.assertIn(shown, self.text)
            self.assertEqual(covered, sorted(set(covered)), "overlapping cutoffs for k=%d" % k)
        self.assertEqual({k: dossier.last_consecutive_exact(v) for k, v in lad.items()},
                         dossier.addendum_last_exact())

    def test_dflow17_exact_cutoff_and_remaining_bounds(self):
        lad = dossier.ladder()
        for k, lo, hi, lower, upper in (
            (3, 85, 90, "17/91", "5/26"),
            (4, 35, 54, "21/55", "5/13"),
            (5, 25, 26, "5/9", "11/19"),
            (6, 12, 12, "0", "154/237"),
        ):
            last = lad[k][-1]
            self.assertFalse(last["exact"])
            self.assertEqual((last["lo"], last["hi"]), (lo, hi))
            self.assertEqual((last["low"], last["high"]), (Fraction(lower), Fraction(upper)))
        self.assertEqual(dossier.last_consecutive_exact(lad[6]), 11)
        self.assertEqual(lad[6][-2]["low"], Fraction(58, 89))
        self.assertEqual(lad[6][-2]["ref"], "DF17B1")
        self.assertIn("lab/dflow17/README.md", self.page)
        self.assertIn("periods 105, 73 and 55", self.text)

    def test_a_changed_register_stops_the_build(self):
        changed = copy.deepcopy(dossier.zoo())
        changed["AST422"]["bound"] = "15/39"
        with patch.object(dossier, "zoo", lambda root=ROOT: changed):
            with self.assertRaisesRegex(SystemExit, "AST422"):
                dossier.ladder()

    def test_every_named_system_has_provenance(self):
        for name in dossier.OWNER_NAMED:
            self.assertRegex(self.page, r"<td>%s</td><td>" % re.escape(name))
        self.assertIn("no evidence in the repository", self.text)
        self.assertIn("platform", self.text)

    def test_p11_construction(self):
        self.assertIn('id="scale-stability"', self.page)
        self.assertIn('5.419597', self.page)
        self.assertIn('lab/scale_stability/Stability.pdf', self.page)
        self.assertIn('id="p11"', self.page)
        self.assertIn("5.517446", self.text)
        for name in ("README.md", "paper.pdf"):
            path = "lab/p11_staircase/" + name
            self.assertIn("/main/" + path, self.page)
            self.assertTrue((ROOT / path).is_file())

    def test_cube_and_interval_scope(self):
        for anchor in ("cube74", "window12", "fibres74"):
            self.assertIn('id="' + anchor + '"', self.page)
        for name in ("strict_cube/Cube.pdf", "period_transfer/PeriodTransfer.pdf"):
            self.assertIn("/main/lab/" + name, self.page)
        self.assertIn("Remark 7.4", self.text)
        self.assertIn("Slow variation remains open", self.text)

    def test_cap_set_candidate(self):
        self.assertIn('id="cap32"', self.page)
        self.assertIn("2.22965686417", self.text)
        self.assertIn("conditional on Lu", self.text)
        for name in ("paper.pdf", "verify_walk.py"):
            self.assertIn("/main/lab/capacity32/" + name, self.page)

    def test_exchange_counts_and_scope(self):
        part = self.page.split('<h3 id="counting-exchanges">', 1)[1].split('<h3', 1)[0]
        for phrase in ('125 to 124', 'at most six points', 'Seven is the first',
                       'counting question remains open', 'lab/partition_law/coverage.md'):
            self.assertIn(phrase, part)
        rows = (ROOT / 'lab/partition_law/coverage.md').read_text(encoding='utf-8')
        self.assertEqual(re.findall(r'^\| (\d+) \|', rows, re.M), list(map(str, range(8, 29))))

    def test_avoidance_equality(self):
        self.assertIn('id="sharp-avoidance"', self.page)
        self.assertIn("50/49", self.text)
        self.assertIn("all equality cases", self.text)
        for name in ("sharp-avoidance.pdf", "SharpAvoidance.lean", "checks.txt"):
            path = "lab/entropy_stability/" + name
            self.assertIn("/main/" + path, self.page)
            self.assertTrue((ROOT / path).is_file())

    def test_degree_cap_update(self):
        self.assertIn('id="sp43"', self.page)
        self.assertIn("SP-43 remains open", self.text)
        self.assertIn("maximum degree five", self.text)
        for name in ("degree-transfer.pdf", "degree-five.csv"):
            path = "lab/entropy_transfer/" + name
            self.assertIn("/main/" + path, self.page)
            self.assertTrue((ROOT / path).is_file())

    def test_torus7_scope(self):
        self.assertIn('id="torus7"', self.page)
        self.assertIn("The resulting area bound is 163/441", self.text)
        for filename in ("Torus.pdf", "README.md", "Roadmap.md"):
            path = "lab/torus7/" + filename
            self.assertIn("/main/" + path, self.page)
            self.assertTrue((ROOT / path).is_file())

    def test_p9_upper_bound_scope(self):
        self.assertIn('id="p9"', self.page)
        self.assertIn("The analytic argument is paper-only", self.text)
        for filename in ("P9.pdf", "README.md", "HigherLengths.md"):
            path = "lab/p9/" + filename
            self.assertIn("/main/" + path, self.page)
            self.assertTrue((ROOT / path).is_file())

    def test_sampled_interval_update(self):
        self.assertIn('id="sp42"', self.page)
        self.assertIn("SP-43", self.text)
        self.assertIn("paper-only", self.text)
        for path in ("lab/entropy_transfer/random-hosts.pdf", "lab/entropy_transfer/README.md",
                     "seats/codex-sp42.md"):
            self.assertIn("/main/" + path, self.page)
            self.assertTrue((ROOT / path).is_file())

    def test_status_and_new_preprints(self):
        self.assertIn("AI-assisted working document, not peer-reviewed", self.text)
        self.assertIn("is open", self.text)
        self.assertIn("arXiv:2611.40206v1", self.text)
        for register_id in ("ERB01", "ERB02", "YAB01"):
            self.assertIn(register_id, self.text)
        self.assertIn("2.17035", self.text)
        self.assertIn("STR01, STR02", self.text)
        self.assertIn("Natural-log coefficient C′ ≈ 2.219927 (base-2 coefficient C ≈ 2.666404)",
                      self.text)
        self.assertNotIn("not yet in BOUND_ZOO", self.text)
        self.assertIn("arXiv:2611.39808v1", self.text)
        title = re.search(r"<title>(.*?)</title>", self.page).group(1)
        self.assertEqual(unescape(title), "Erdős #142 Research Dossier")
        self.assertNotIn("Opus", title)
        self.assertLess(len(self.page.encode("utf-8")), 1_500_000)

    def test_current_review_status_is_limited_to_atlas_records(self):
        current = self.page.split('id="part-i"', 1)[1].split('id="part-ii"', 1)[0]
        plain = text_of(current)
        self.assertIn("the atlas records neither a complete review", plain)
        self.assertNotIn("unread by any human", plain)

    def test_raw_register_notation_is_typeset(self):
        part_one = self.page[self.page.index('id="part-i"'):self.page.index('id="part-ii"')]
        plain = text_of(part_one)
        for raw in ("<=", ">=", "beta_", "sqrt(", "$\\"):
            self.assertNotIn(raw, plain)


if __name__ == "__main__":
    unittest.main()
