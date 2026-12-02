#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Regression tests and SB38 negative-control tamper suite for Neon4 Verified-LRAT SAT Engine.

Runs with ZERO external dependencies and ZERO solver binaries required:
  1. Re-verifies EVERY saved compact `.cnf` + `.lrat` certificate from scratch with `lrat_checker.py`,
     checking SHA-256 digests against `results/lrat_certificates.jsonl`.
  2. Executes the full SB38 negative-control tamper suite:
     - Truncated LRAT proof (missing final empty clause) -> MUST REJECT
     - Corrupted hint ID -> MUST REJECT
     - Flipped literal in a derived clause -> MUST REJECT
     - Reuse of a deleted clause ID -> MUST REJECT
     - Duplicate clause ID -> MUST REJECT
     - Malformed DIMACS CNF header -> MUST REJECT
  3. Verifies dual-encoder (`seq` vs `tot`) receipt consistency across every `rk_dual_encoder` case.
"""
from __future__ import annotations

import hashlib
import json
import unittest
from pathlib import Path

from lrat_checker import verify_lrat

HERE = Path(__file__).resolve().parent
CERT_DIR = HERE / "certificates"
RESULTS_JSONL = HERE / "results" / "lrat_certificates.jsonl"


class VerifiedLratCertificateTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.records = [
            json.loads(line)
            for line in RESULTS_JSONL.read_text(encoding="utf-8").splitlines()
            if line.strip()
        ]

    def test_all_saved_certificates_replay_and_match_sha256(self) -> None:
        saved = [r for r in self.records if r.get("saved_lrat")]
        self.assertGreaterEqual(len(saved), 20, "expected at least 20 saved compact LRAT certificates")
        for rec in saved:
            cnf_p = HERE / rec["saved_cnf"]
            lrat_p = HERE / rec["saved_lrat"]
            self.assertTrue(cnf_p.is_file(), f"missing {cnf_p}")
            self.assertTrue(lrat_p.is_file(), f"missing {lrat_p}")
            cnf_bytes = cnf_p.read_bytes()
            lrat_bytes = lrat_p.read_bytes()
            self.assertEqual(hashlib.sha256(cnf_bytes).hexdigest(), rec["cnf_sha256"], rec["tag"])
            self.assertEqual(hashlib.sha256(lrat_bytes).hexdigest(), rec["lrat_sha256"], rec["tag"])
            res = verify_lrat(cnf_bytes.decode("ascii"), lrat_bytes.decode("ascii"))
            self.assertTrue(res.verified, f"{rec['tag']} failed replay: {res.reason}")
            self.assertEqual(res.original_clauses, rec["orig_clauses"], rec["tag"])
            self.assertEqual(res.added_clauses, rec["lrat_added"], rec["tag"])

    def test_dual_encoder_agreement(self) -> None:
        by_pair: dict[tuple[int, int], dict[str, dict]] = {}
        for rec in self.records:
            if rec["family"] == "rk_dual_encoder":
                by_pair.setdefault((rec["k"], rec["N"]), {})[rec["encoder"]] = rec
        self.assertGreaterEqual(len(by_pair), 15)
        for (k, n), encs in by_pair.items():
            self.assertIn("seq", encs, f"missing seq for r_{k}({n})")
            self.assertIn("tot", encs, f"missing tot for r_{k}({n})")
            self.assertEqual(encs["seq"]["exact"], encs["tot"]["exact"])
            self.assertEqual(encs["seq"]["verdict"], "VERIFIED UNSAT")
            self.assertEqual(encs["tot"]["verdict"], "VERIFIED UNSAT")
            self.assertTrue(encs["seq"]["witness_verified"])
            self.assertTrue(encs["tot"]["witness_verified"])

    def test_six_families_present_and_verified(self) -> None:
        fams = {r["family"] for r in self.records}
        self.assertEqual(fams, {"rk_dual_encoder", "saturation", "cyclic_cap", "vdw", "group_and_capset", "bounded_diff"})
        for r in self.records:
            self.assertEqual(r["verdict"], "VERIFIED UNSAT", r["tag"])
            self.assertTrue(r["witness_verified"], r["tag"])


class SatNegativeControlTamperTests(unittest.TestCase):
    """SB38: fail-closed tamper tests for the LRAT proof checker."""

    def _load_sample(self) -> tuple[str, str]:
        cnf = (CERT_DIR / "r4_N7_tot.cnf").read_text(encoding="ascii")
        lrat = (CERT_DIR / "r4_N7_tot.lrat").read_text(encoding="ascii")
        return cnf, lrat

    def test_control_valid_baseline_passes(self) -> None:
        cnf, lrat = self._load_sample()
        res = verify_lrat(cnf, lrat)
        self.assertTrue(res.verified, res.reason)

    def test_tamper_truncated_proof_rejected(self) -> None:
        cnf, lrat = self._load_sample()
        lines = [ln for ln in lrat.splitlines() if ln.strip()]
        truncated = "\n".join(lines[:-1]) + "\n"
        res = verify_lrat(cnf, truncated)
        self.assertFalse(res.verified, "truncated LRAT proof must be rejected")

    def test_tamper_corrupted_hint_rejected(self) -> None:
        cnf, lrat = self._load_sample()
        lines = [ln for ln in lrat.splitlines() if ln.strip()]
        # Replace final empty-clause hint with a bogus nonexistent clause id 9999999
        last_toks = lines[-1].split()
        bad_last = f"{last_toks[0]} 0 9999999 0"
        res = verify_lrat(cnf, "\n".join(lines[:-1] + [bad_last]) + "\n")
        self.assertFalse(res.verified, "bogus hint ID must be rejected")

    def test_tamper_wrong_final_clause_rejected(self) -> None:
        cnf, lrat = self._load_sample()
        lines = [ln for ln in lrat.splitlines() if ln.strip()]
        # Replace empty clause with a unit clause [1] (never derives empty clause)
        last_toks = lines[-1].split()
        bad_last = f"{last_toks[0]} 1 " + " ".join(last_toks[1:])
        res = verify_lrat(cnf, "\n".join(lines[:-1] + [bad_last]) + "\n")
        self.assertFalse(res.verified, "proof without empty clause must be rejected")

    def test_tamper_reuse_deleted_clause_rejected(self) -> None:
        # Tiny 2-clause UNSAT formula: (1) and (-1), delete 1, then try to cite 1 -> MUST REJECT!
        cnf = "p cnf 1 2\n1 0\n-1 0\n"
        good = "3 0 1 2 0\n"
        self.assertTrue(verify_lrat(cnf, good).verified)
        bad = "3 d 1 0\n4 0 1 2 0\n"
        res = verify_lrat(cnf, bad)
        self.assertFalse(res.verified, "reusing deleted clause id must be rejected")

    def test_tamper_duplicate_clause_id_rejected(self) -> None:
        cnf = "p cnf 1 2\n1 0\n-1 0\n"
        bad = "2 0 1 2 0\n"
        res = verify_lrat(cnf, bad)
        self.assertFalse(res.verified, "duplicate clause id must be rejected")

    def test_tamper_malformed_cnf_rejected(self) -> None:
        cnf = "p cnf 1 5\n1 0\n-1 0\n"
        res = verify_lrat(cnf, "3 0 1 2 0\n")
        self.assertFalse(res.verified, "clause count mismatch in CNF header must be rejected")


if __name__ == "__main__":
    unittest.main(verbosity=2)
