#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Verification-ladder tests for the Erdos #142 atlas.

These implement the Build Standard items that this repository can actually satisfy by
construction:

  B03 determinism          the registers regenerate byte-identically
  B08 golden / snapshot   the D-flow table matches a golden copy
  B11 differential        two independent routes agree
  B12 oracle              a reference implementation is the test oracle
  B14 metamorphic         relations that must hold under dilation and monotone cuts
  B20 numeric stability   every density is an exact rational, not a float

They read committed artefacts only; nothing here is computed from the network.
"""
from __future__ import annotations

import csv
import hashlib
import json
import subprocess
import sys
import unittest
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent.parent
LAB = ROOT / "lab" / "out"
CODEX = ROOT / "erdos142-codex-computation"

# The certified values, as published in the codex finite-range certificates.
GOLDEN_BETA3 = {
    1: "2/3", 2: "2/3", 3: "1/2", 4: "4/9", 5: "4/9", 6: "4/9", 7: "4/9",
    8: "4/9", 9: "2/5", 10: "4/11", 11: "1/3", 12: "56/177", 13: "6/19",
}


def indexed_digest(rel: str) -> str:
    """Digest of the staged/committed blob, which is what MANIFEST.sha256 hashes.

    Falls back to the working tree outside a git checkout.
    """
    try:
        blob = subprocess.run(["git", "show", ":" + rel], cwd=str(ROOT),
                              capture_output=True, check=True).stdout
        return hashlib.sha256(blob).hexdigest()
    except Exception:
        return hashlib.sha256((ROOT / rel).read_bytes()).hexdigest()


def beta3_rows() -> list[dict]:
    with (LAB / "beta3.csv").open(encoding="utf-8") as fh:
        return list(csv.DictReader(fh))


class DeterminismTests(unittest.TestCase):
    """B03: regenerating the registers must be byte-identical."""

    def test_behrend_v2_distribution_bytes(self):
        """The two Windows transcripts must match the original package digests."""
        base = ROOT / "lab" / "behrend_4c_world_record_v2"
        manifest = (base / "CHECKSUMS.sha256").read_text(encoding="utf-8")
        lines = [line.split(maxsplit=1) for line in manifest.splitlines()]
        checks = {name: digest for digest, name in lines}
        self.assertEqual(len(lines), len(checks))
        self.assertEqual(len(checks), 19)
        self.assertTrue({"VERIFICATION_RECEIPT.txt", "INDEPENDENT_RECEIPT.txt"} <= checks.keys())
        for name, expected in checks.items():
            with self.subTest(name=name):
                raw = (base / name).read_bytes()
                self.assertEqual(hashlib.sha256(raw).hexdigest(), expected)

    def test_gen_tables_is_deterministic(self):
        before = {}
        for rel in ("FINDINGS.tsv", "BOUND_ZOO.csv", "ZONES.csv", "PORTALS.csv"):
            p = ROOT / rel
            if p.exists():
                before[rel] = hashlib.sha256(p.read_bytes()).hexdigest()
        subprocess.run([sys.executable, "scripts/gen_tables.py"], cwd=str(ROOT),
                       capture_output=True, text=True, check=True)
        for rel, digest in before.items():
            after = hashlib.sha256((ROOT / rel).read_bytes()).hexdigest()
            self.assertEqual(digest, after, rel + " changed on regeneration")

    def test_committed_manifest_matches_content(self):
        man = ROOT / "MANIFEST.sha256"
        self.assertTrue(man.exists(), "MANIFEST.sha256 missing")
        rows = {}
        for line in man.read_text(encoding="utf-8").splitlines():
            if not line.strip():
                continue
            digest, rel = line.split("  ", 1)
            rows[rel] = digest
        for rel in ("FINDINGS.tsv", "BOUND_ZOO.csv", "ZONES.csv", "PORTALS.csv"):
            self.assertIn(rel, rows, rel + " absent from the manifest")
            self.assertEqual(rows[rel], indexed_digest(rel),
                             rel + " digest mismatch")


class GoldenTableTests(unittest.TestCase):
    """B08: the D-flow table matches a golden copy."""

    def test_beta3_matches_golden(self):
        rows = {int(r["D"]): r for r in beta3_rows()}
        for d, want in GOLDEN_BETA3.items():
            self.assertIn(d, rows)
            self.assertEqual(rows[d]["beta"], want, "D=%d" % d)

    def test_beta3_periods_match_golden_witnesses(self):
        rows = {int(r["D"]): r for r in beta3_rows()}
        expected_period = {1: 3, 2: 3, 3: 4, 4: 9, 9: 10, 10: 11, 11: 12, 12: 177, 13: 19}
        for d, period in expected_period.items():
            self.assertEqual(int(rows[d]["period"]), period, "D=%d period" % d)


class DifferentialOracleTests(unittest.TestCase):
    """B11 and B12: a second, independent implementation is the oracle."""

    def test_beta3_matches_the_codex_certificates(self):
        certs = json.loads((CODEX / "certificates.json").read_text(encoding="utf-8"))
        oracle = {r["cutoff"]: r["density"] for r in certs if r["k"] == 3}
        rows = {int(r["D"]): r for r in beta3_rows()}
        for d, want in oracle.items():
            if d not in rows:
                continue
            self.assertEqual(rows[d]["beta"], want, "D=%d differs from the oracle" % d)

    def test_first_progression_step_matches_the_oracle(self):
        certs = json.loads((CODEX / "certificates.json").read_text(encoding="utf-8"))
        oracle = {r["cutoff"]: r["first_progression"]["positive_step"]
                  for r in certs if r["k"] == 3}
        rows = {int(r["D"]): r for r in beta3_rows()}
        for d, step in oracle.items():
            if d not in rows:
                continue
            self.assertEqual(int(rows[d]["first_progression_step"]), step, "D=%d" % d)


class MetamorphicTests(unittest.TestCase):
    """B14: relations that must hold under transformation of the input."""

    def test_beta3_is_non_increasing_in_D(self):
        rows = sorted(beta3_rows(), key=lambda r: int(r["D"]))
        prev = None
        for r in rows:
            cur = Fraction(r["beta"])
            if prev is not None:
                self.assertLessEqual(cur, prev, "beta_3 rose at D=%s" % r["D"])
            prev = cur

    def test_dilation_preserves_the_density(self):
        """Dilation invariance: beta_3({2,4,6,8}) == beta_3({1,2,3,4}).

        Dilating the forbidden set by 2 only rescales the problem, so the certified
        density must be identical.  The extremal WORDS need not be: the dilated problem
        lives on a cycle of twice the length and may have a different maximiser.  This
        is exactly the kind of relation that catches a bug in the constraint-graph
        construction, so it is asserted here even though the word differs.
        """
        cores = json.loads((CODEX / "constraint_cores.json").read_text(encoding="utf-8"))
        families = {}
        for row in cores["minimal_upper_bound_families"]:
            families[tuple(sorted(row["steps"]))] = row
        base = (1, 2, 3, 4)
        dilate = tuple(sorted(2 * s for s in base))
        self.assertIn(dilate, families, "the dilate family is not recorded")
        self.assertIn(base, families, "the base family is not recorded")
        self.assertEqual(families[base]["certificate"]["density"],
                         families[dilate]["certificate"]["density"],
                         "a dilation changed the certified density")
        self.assertEqual(families[base]["certificate"]["density"], "4/9")
        w_base = families[base]["certificate"]["periodic_word"]
        w_dil = families[dilate]["certificate"]["periodic_word"]
        self.assertEqual(w_base.count("1") / len(w_base),
                         w_dil.count("1") / len(w_dil),
                         "the dilated witness has a different density")

    def test_sandwich_holds_at_every_cutoff(self):
        """beta_3(D) <= delta(L_D) <= (1 + D/L_D) beta_3(D), L_D = 2D+1."""
        res = json.loads((LAB / "results.json").read_text(encoding="utf-8"))
        rows = {int(r["D"]): r for r in beta3_rows()}
        delta = res.get("exact", {})
        for d in sorted(rows):
            beta = Fraction(rows[d]["beta"])
            l_d = 2 * d + 1
            n = l_d
            entry = delta.get(str(n))
            if entry is None:
                continue
            value = Fraction(entry["value"]) if isinstance(entry, dict) and "value" in entry else None
            if value is None:
                continue
            dens = value / n
            self.assertLessEqual(beta, dens + Fraction(1, 10**9), "lower sandwich at D=%d" % d)
            self.assertLessEqual(dens, (1 + Fraction(d, l_d)) * beta + Fraction(1, 10**9),
                                 "upper sandwich at D=%d" % d)


class NumericStabilityTests(unittest.TestCase):
    """B20: densities are exact rationals; the float column is a rendering, not the value."""

    def test_every_density_is_exact_rational(self):
        for r in beta3_rows():
            frac = Fraction(r["beta"])
            self.assertIsInstance(frac, Fraction)
            self.assertLess(abs(float(frac) - float(r["beta_float"])), 1e-9,
                            "D=%s float rendering drifted" % r["D"])

    def test_no_density_is_zero_or_one(self):
        for r in beta3_rows():
            frac = Fraction(r["beta"])
            self.assertGreater(frac, 0)
            self.assertLess(frac, 1)


if __name__ == "__main__":
    unittest.main()
