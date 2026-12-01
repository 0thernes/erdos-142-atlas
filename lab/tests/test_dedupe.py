"""Regression tests for the corecursive claim-graph deduplication engine (lab/dedupe.py)."""
from __future__ import annotations

import csv
from dataclasses import replace
import json
import sys
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from lab.dedupe import (
    Claim,
    check_idempotence,
    ingest_repo_claims,
    run_54_202_demo,
    run_dedupe_pipeline,
)


class CorecursiveDedupeTests(unittest.TestCase):
    def test_duplicate_merge_and_6key_separation(self) -> None:
        c1 = Claim(
            id="C1", seat="Astra", zone="Everything", cls="gap",
            statement="r(3, N) <= N exp(-c (log N)^{1/6})",
            proof_status="verified", evidence=["src:S1"],
            host_group="Z", length_regime="k=3", forbidden_steps="all",
            normalization="natural", error_guarantee="exponent", witness_dep="Raghavan",
        )
        c2 = Claim(
            id="C2", seat="Neon", zone="Everything", cls="gap",
            statement="r_3(N) <= N exp(-c (log N)^{1/6})",
            proof_status="verified", evidence=["src:S2"],
            host_group="Z", length_regime="k=3", forbidden_steps="all",
            normalization="natural", error_guarantee="exponent", witness_dep="Raghavan",
        )
        # Same text, DIFFERENT host group -> MUST NOT MERGE!
        c3 = Claim(
            id="C3", seat="Neon", zone="Opposite", cls="gap",
            statement="r_3(N) <= N exp(-c (log N)^{1/6})",
            proof_status="verified", evidence=["src:S3"],
            host_group="Z/NZ", length_regime="k=3", forbidden_steps="all",
            normalization="natural", error_guarantee="exponent", witness_dep="Raghavan",
        )
        res = run_dedupe_pipeline([c1, c2, c3])
        self.assertEqual(res["counts"]["merged_claims"], 2)
        self.assertEqual(res["counts"]["duplicates_merged"], 1)
        kept_ids = {c["id"] for c in res["claims"]}
        self.assertEqual(kept_ids, {"C1", "C3"})
        c1_out = [c for c in res["claims"] if c["id"] == "C1"][0]
        self.assertEqual(c1_out["merged_from"], ["C2"])
        self.assertEqual(c1_out["evidence"], ["src:S1", "src:S2"])

    def test_subsumption_strength_lattice(self) -> None:
        c_rel = Claim(
            id="S_REL", seat="Neon", zone="Everything", cls="gap",
            statement="r_3(N) / F(N) tends to 1",
            proof_status="conjecture", evidence=["src:E1"],
            error_guarantee="relative", witness_dep="w1",
            comparison_target="r_3(N) versus F(N)=N exp(-sqrt(log N))",
            bound_direction="two-sided", quantifiers="as N tends to infinity", conditions="none",
        )
        c_exp = Claim(
            id="S_EXP", seat="Neon", zone="Everything", cls="gap",
            statement="the logarithmic defect exponents for r_3(N) and F(N) agree",
            proof_status="conjecture", evidence=["src:E1"],
            error_guarantee="exponent", witness_dep="w2",
            comparison_target=c_rel.comparison_target, bound_direction=c_rel.bound_direction,
            quantifiers=c_rel.quantifiers, conditions=c_rel.conditions,
        )
        res = run_dedupe_pipeline([c_rel, c_exp])
        self.assertEqual(res["counts"]["merged_claims"], 2)  # weaker kept!
        subs = {(e["stronger"], e["weaker"]) for e in res["subsumptions"]}
        self.assertIn(("S_REL", "S_EXP"), subs)
        self.assertTrue(check_idempotence([c_rel, c_exp])[0])
        for changed in ({"comparison_target": ""}, {"comparison_target": "r_3(N) versus 1"},
                        {"bound_direction": "upper"}, {"bound_direction": ""},
                        {"conditions": "N is even"}, {"quantifiers": "along a subsequence"}):
            with self.subTest(changed=changed):
                self.assertFalse(run_dedupe_pipeline([c_rel, replace(c_exp, **changed)])["subsumptions"])
        for field in ("quantifiers", "conditions", "comparison_target"):
            unstated = [replace(c, **{field: "unspecified"}) for c in (c_rel, c_exp)]
            self.assertFalse(run_dedupe_pipeline(unstated)["subsumptions"], field)

    def test_directed_grounding_and_blocked_cycles(self) -> None:
        def node(key, **fields):
            return Claim(id=key, seat="audit", zone="Meta", cls="gap", statement=key, **fields)

        rows = [
            node("E", evidence=["cited proof"], supports=["A", "R", "G"]),
            node("A", supports=["B"]), node("B", supports=["A", "C"]), node("C"),
            node("reverse", supports=["E"]), node("unrooted", supports=["unrooted"]),
            node("R", status="refuted", evidence=["old proof"], supports=["after_R"]),
            node("after_R"), node("G", cycle_hint="corecursive", formula_class_guarded=False,
                                  evidence=["cited proof"], supports=["G", "after_G"]),
            node("after_G"), node("D", cycle_hint="definitional", supports=["from_D"]),
            node("from_D"),
        ]
        stable, result, _ = check_idempotence(rows)
        self.assertTrue(stable)
        fp = result["fixed_point"]
        self.assertEqual(set(fp["in_ids"]), {"E", "A", "B", "C", "D", "from_D"})
        self.assertEqual(set(fp["out_ids"]), {"G", "R", "unrooted"})
        self.assertEqual(set(fp["unknown_ids"]), {"reverse", "after_R", "after_G"})
        self.assertEqual(fp["iterations"], 4)
        cycle = next(c for c in result["cycles"] if c["nodes"] == ["A", "B"])
        self.assertEqual(cycle["cycle_type"], "benign")
        self.assertTrue(cycle["has_grounded_support_path"])

    def test_conflict_retention(self) -> None:
        a = Claim(
            id="A1", seat="Fable", zone="Uncanny Valley", cls="error",
            statement="Salem-Spencer limsup is 1.2915",
            proof_status="verified", evidence=["E6"], contradicts=["N1"], witness_dep="wA",
        )
        b = Claim(
            id="N1", seat="Neon", zone="Uncanny Valley", cls="error",
            statement="Salem-Spencer limsup is 1.5486",
            proof_status="verified", evidence=["probe"], contradicts=["A1"], witness_dep="wN",
        )
        res = run_dedupe_pipeline([a, b])
        self.assertEqual(res["counts"]["merged_claims"], 2)
        self.assertEqual(res["counts"]["conflicts_retained"], 1)
        self.assertEqual(res["fixed_point"]["lattice_counts"]["conflict"], 2)

    def test_cycle_taxonomy_and_trivial_fill_gauge(self) -> None:
        claims = [
            # Definitional self-loop
            Claim(id="D1", seat="GLM", zone="Meta", cls="issue", statement="r_k def",
                  proof_status="verified", evidence=[], supports=["D1"], cycle_hint="definitional", witness_dep="d1"),
            # Corecursive unguarded trivial fill (answer <-> r)
            Claim(id="G1", seat="GLM", zone="Meta", cls="hole", statement="answer := sorry",
                  proof_status="verified", evidence=["142.lean"], supports=["G2"],
                  cycle_hint="corecursive", formula_class_guarded=False, witness_dep="g1"),
            Claim(id="G2", seat="GLM", zone="Meta", cls="hole", statement="r ~ answer",
                  proof_status="verified", evidence=["142.lean"], supports=["G1"],
                  cycle_hint="corecursive", formula_class_guarded=False, witness_dep="g2"),
            # Vicious cycle (zero external evidence)
            Claim(id="V1", seat="GLM", zone="Psycho", cls="error", statement="A assumes B",
                  proof_status="unverified", evidence=[], supports=["V2"], witness_dep="v1"),
            Claim(id="V2", seat="GLM", zone="Psycho", cls="error", statement="B assumes A",
                  proof_status="unverified", evidence=[], supports=["V1"], witness_dep="v2"),
            # Benign cycle (externally grounded)
            Claim(id="B1", seat="Neon", zone="Distorted", cls="gap", statement="Flow A",
                  proof_status="verified", evidence=["certA"], supports=["B2"], witness_dep="b1"),
            Claim(id="B2", seat="Neon", zone="Distorted", cls="gap", statement="Flow B",
                  proof_status="verified", evidence=["certB"], supports=["B1"], witness_dep="b2"),
        ]
        res = run_dedupe_pipeline(claims)
        by_type = {c["cycle_type"]: c for c in res["cycles"]}
        self.assertIn("definitional", by_type)
        self.assertIn("corecursive", by_type)
        self.assertIn("vicious", by_type)
        self.assertIn("benign", by_type)
        self.assertTrue(by_type["corecursive"]["trivial_fill_alert"])
        # Vicious & unguarded trivial-fill nodes must be excluded (`out`) from fixed point!
        out_ids = set(res["fixed_point"]["out_ids"])
        self.assertTrue({"G1", "G2", "V1", "V2"}.issubset(out_ids))
        in_ids = set(res["fixed_point"]["in_ids"])
        self.assertTrue({"D1", "B1", "B2"}.issubset(in_ids))

    def test_idempotence(self) -> None:
        claims = [
            Claim(id="X1", seat="Neon", zone="Opposite", cls="gap", statement="s_3(4^t) <= 2^t",
                  proof_status="proof-checked", evidence=["Base4Saturation.lean"], witness_dep="x1"),
            Claim(id="X2", seat="Neon", zone="Opposite", cls="gap", statement="s_3(4^t) <= 2^t",
                  proof_status="proof-checked", evidence=["Base4Saturation.lean"], witness_dep="x1"),
        ]
        ok, _, _ = check_idempotence(claims)
        self.assertTrue(ok)

    def test_54_202_lattice_merge(self) -> None:
        demo = run_54_202_demo(ROOT / "erdos142-codex-computation" / "constraint_cores.json")
        self.assertEqual(demo["naive_value_merge_minimal_count"], 1)
        self.assertEqual(demo["corecursive_6key_minimal_count"], 13)
        self.assertEqual(demo["corecursive_6key_maximal_count"], 19)
        self.assertEqual(len(demo["dilate_dual_links"]), 2)

    def test_historical_b028_fixed_index_error(self) -> None:
        with TemporaryDirectory() as directory:
            root = Path(directory)
            with (root / "BOUND_ZOO.csv").open("w", encoding="utf-8", newline="") as stream:
                writer = csv.writer(stream)
                writer.writerow(["id", "bound", "label"])
                writer.writerow(["B028", "r_3/r_4 -> 0 for some fixed j in {3,...,64}", "derived"])
            with patch("lab.dedupe.ROOT", root):
                _, violations = ingest_repo_claims()
        self.assertEqual([(row["id"], row["errors"]) for row in violations], [
            ("B028", ["math_error:B028_states_r3_over_r4_instead_of_r_j_over_r_j_plus_1"]),
        ])

    def test_gr83_class_correction_preserves_seat_claim_and_evidence_label(self) -> None:
        claims, _ = ingest_repo_claims()
        opus = {c.id: c for c in claims if c.seat == "Fable/Opus"}
        original = (ROOT / "seats/opus-report.md").read_text(encoding="utf-8")
        corrected = {f"FO{i:02d}" for i in (5, 6, 7, 9, 21, 25, 26, 28)}
        checked = set()
        for line in original.splitlines():
            fields = [p.strip() for p in line.strip("|").split("|")]
            if fields[0] not in corrected:
                continue
            cid, authored_class, statement, _, _, label = fields[:6]
            claim = opus[cid]
            self.assertIn(authored_class, {"derived", "speculation"})
            self.assertIn(claim.cls, {"gap", "problem", "concern", "blindspot"})
            self.assertEqual((claim.statement, claim.proof_status), (statement, label))
            checked.add(cid)
        self.assertEqual(checked, corrected)

    def test_live_outputs_exist_and_pass_audits(self) -> None:
        p = ROOT / "lab" / "out" / "dedupe.json"
        if not p.exists():
            self.skipTest("run python lab/dedupe.py first")
        data = json.loads(p.read_text(encoding="utf-8"))
        self.assertTrue(data["meta"]["idempotent"])
        self.assertEqual(data["state_identity_V_eq_I3_2D_D1_19"]["verified_count"], 19)
        self.assertEqual(data["state_identity_V_eq_I3_2D_D1_19"]["max_V_equals_I3_38"], 14273328)
        self.assertEqual(data["state_identity_V_eq_I3_2D_D1_19"]["predicted_V_D26_equals_I3_52"], 1278115032)
        claims, bound_violations = ingest_repo_claims()
        self.assertEqual(data["schema_violations_bound_zoo"], bound_violations)
        self.assertEqual(data["schema_violations_claims"], run_dedupe_pipeline(claims)["schema_violations"])
        with (ROOT / "FINDINGS.tsv").open(encoding="utf-8", newline="") as stream:
            astra_ids = {row["id"] for row in csv.DictReader(stream, delimiter="\t")
                         if row["id"].rstrip("0123456789") in {"AS", "ASPB"}}
        self.assertTrue(astra_ids)
        seats_by_id = {claim["id"]: claim["seat"] for claim in data["claims"]}
        self.assertEqual({seats_by_id[cid] for cid in astra_ids}, {"Astra"})
        grok_ids = [cid for cid in seats_by_id if cid.startswith("GR") and cid[2:].isdigit()]
        self.assertTrue(grok_ids)
        self.assertEqual({seats_by_id[cid] for cid in grok_ids}, {"Grok"})
        self.assertFalse(any("alpha_{3,19}" in cell or "[19]" in cell
                             for cell in data["empty_cells_status"]["remaining_open_empty_cells"]))


if __name__ == "__main__":
    unittest.main()
