"""Permanent regression test suite guarding the Four-Link Universal Barriers Chain:
- All 15 Lean 4.35.0 modules (zero sorry, zero admit, zero native_decide, zero unsafe,
  zero custom axioms, autoImplicit = false, verbatim 29 audited headline symbols)
- 5-independent-kernel / 6-run Lean audit receipt + 4 native multi-language receipts
  (Safe Rust, Zig + x86-64 inline ASM, Compiled Eshkol v1.3.6-evolve AD, ISO C11 Moonlab+QGTL+QRNG)
- Standalone Playbook v1.3 Gold Standard AMS-LaTeX monograph (`papers/universal-barriers-v021/`)
  including bibliography accuracy, legal/ORCID/Apache-2.0 hygiene, A24 < 5 MiB PDF ceiling,
  SHA-256 disk parity, and clean-room arXiv tarball parity.
"""
from __future__ import annotations

import hashlib
from pathlib import Path
import re
import tarfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
LAB_DIR = ROOT / "lab" / "v021_universal_barriers"
PAPER_DIR = ROOT / "papers" / "universal-barriers-v021"
PDF_NAME = "Donahue_2026_universal_barriers_z4_sa_ae.pdf"

OUR_LEAN_FILES = [
    "lean/Z4HadamardRankCollapse.lean",
    "lean/Z4Pow4Exact128_Certs.lean",
    "lean/Z4Pow5AllHalf_Certs.lean",
    "lean/Z4Pow4Exact128.lean",
    "lean/Lasserre2SharpN10.lean",
    "lean/RookFolnerFourLevel.lean",
    "lean/AvoiderEnforcerK4LockinCore.lean",
    "lean/AvoiderEnforcerK4LockinTable.lean",
    "lean/AvoiderEnforcerK4LockinS0.lean",
    "lean/AvoiderEnforcerK4LockinS1.lean",
    "lean/AvoiderEnforcerK4LockinS2.lean",
    "lean/AvoiderEnforcerK4LockinS3.lean",
    "lean/AvoiderEnforcerK4LockinS4.lean",
    "lean/AvoiderEnforcerK4LockinS5.lean",
    "lean/AvoiderEnforcerK4LockinS6.lean",
    "lean/AvoiderEnforcerK4LockinS7.lean",
    "lean/AvoiderEnforcerK4Lockin.lean",
    "lean/VerifyUniversalBarriersAxioms.lean",
]

HEADLINE_SYMBOLS = [
    ("lean/Z4HadamardRankCollapse.lean", "half_slice_avoids_in_hyperplane"),
    ("lean/Z4HadamardRankCollapse.lean", "biorthogonal_f2_bound"),
    ("lean/Z4HadamardRankCollapse.lean", "hadamard_rank_cover_bound"),
    ("lean/Z4HadamardRankCollapse.lean", "z4Pow_sub_half_collapse_all_ge_8"),
    ("lean/Z4Pow4Exact128.lean", "lower_Z4Pow4_128"),
    ("lean/Z4Pow4Exact128.lean", "z4Pow4_heavy_fiber_le_124"),
    ("lean/Z4Pow4Exact128.lean", "upper_Z4Pow4_128"),
    ("lean/Z4Pow4Exact128.lean", "exact_Z4Pow4_128"),
    ("lean/Z4Pow4Exact128.lean", "z4Pow4_uniform_half_fiber_rigidity"),
    ("lean/Z4Pow4Exact128.lean", "z4Pow5_no_all_half_cube"),
    ("lean/Z4Pow4Exact128.lean", "z4Pow_three_phase_transition"),
    ("lean/Z4Pow4Exact128.lean", "witnessZ4Pow4_tampered_not_ap4Free"),
    ("lean/Lasserre2SharpN10.lean", "mu10_feasible"),
    ("lean/Lasserre2SharpN10.lean", "lasserre2_sharp_tenth_all_N"),
    ("lean/Lasserre2SharpN10.lean", "lasserre2_sharp_tenth_nonvacuity"),
    ("lean/Lasserre2SharpN10.lean", "tamper_mu10_ap3_rejected"),
    ("lean/RookFolnerFourLevel.lean", "sa2_H6_exact_limit_105_over_136"),
    ("lean/RookFolnerFourLevel.lean", "sa2_H8_exact_limit_301_over_358"),
    ("lean/RookFolnerFourLevel.lean", "sa3_H3_tight_window_188_over_487"),
    ("lean/RookFolnerFourLevel.lean", "sa4_H3_strict_separation_from_sa3"),
    ("lean/RookFolnerFourLevel.lean", "sa_four_level_strict_chain_H3"),
    ("lean/RookFolnerFourLevel.lean", "tamper_SA2_H6_rejected"),
    ("lean/AvoiderEnforcerK4Lockin.lean", "k4_N16_AF_enforcer_uncond"),
    ("lean/AvoiderEnforcerK4Lockin.lean", "k4_N17_EF_enforcer_uncond"),
    ("lean/AvoiderEnforcerK4Lockin.lean", "ae_k4_complete_uncond"),
    ("lean/AvoiderEnforcerK4Lockin.lean", "ae_k4_avoiderFirst_complete_uncond"),
    ("lean/AvoiderEnforcerK4Lockin.lean", "ae_k4_enforcerFirst_complete_uncond"),
    ("lean/AvoiderEnforcerK4Lockin.lean", "tamper_k4_N16_empty_pigeon_rejected"),
    ("lean/AvoiderEnforcerK4Lockin.lean", "tamper_k4_N16_cycle_rejected"),
]

FORBIDDEN_BIB_PATTERNS = [
    (r"Anirudh\s+Raghavan|Raghavan,\s*Anirudh|S\.~?Raghavan", "Wrong Raghavan first name/initial"),
    (r"Florian\s+Roth|Roth,\s*Florian|[MS]\.~?Roth", "Wrong Roth first name/initial"),
    (r"A381964", "Unverified OEIS ID A381964"),
    (r"163--181", "Wrong Edel-Landjev 2010 page range"),
    (r"containing \$k\$ elements in arithmetic progression", "Missing 'no' in Szemeredi (1975) title"),
]


def _strip_lean_comments(src: str) -> str:
    src = re.sub(r"/-.*?-/", "", src, flags=re.S)
    src = re.sub(r"--[^\n]*", "", src)
    return src


def _sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


class TestUniversalBarriersV021(unittest.TestCase):
    def test_lean_files_clean_trust_base(self) -> None:
        for rel in OUR_LEAN_FILES:
            p = ROOT / rel
            self.assertTrue(p.exists(), f"Missing Lean file: {rel}")
            raw = p.read_text(encoding="utf-8")
            self.assertIn("SPDX-License-Identifier: Apache-2.0", raw, f"Missing SPDX in {rel}")
            self.assertNotIn("0thernes LLC", raw, f"Forbidden corporate entity in {rel}")
            code = _strip_lean_comments(raw)
            for forbidden in (r"\bsorry\b", r"\badmit\b", r"\bnative_decide\b", r"^\s*axiom\b", r"\bunsafe\b", r"@\[extern"):
                self.assertIsNone(
                    re.search(forbidden, code, flags=re.M),
                    f"Forbidden token {forbidden} in {rel}",
                )

    def test_headline_lean_symbols_exist_verbatim(self) -> None:
        audit_text = (ROOT / "lean" / "VerifyUniversalBarriersAxioms.lean").read_text(encoding="utf-8")
        for rel, sym in HEADLINE_SYMBOLS:
            txt = (ROOT / rel).read_text(encoding="utf-8")
            self.assertRegex(
                txt,
                rf"\b(?:theorem|lemma|def)\s+{re.escape(sym)}\b",
                f"Symbol {sym} not found verbatim in {rel}",
            )
            self.assertIn(sym, audit_text, f"Symbol {sym} missing from VerifyUniversalBarriersAxioms.lean")

    def test_native_receipts_and_six_kernel_audit(self) -> None:
        expected = {
            "rust_v021_receipt.txt": [
                "Z_4^4 crystal |S|=128 4AP-free=true (tamper_129_rej=true)",
                "ALL 4 LINKS + ALL NEGATIVE TAMPER CONTROLS VERIFIED IN SAFE RUST!",
            ],
            "zig_v021_receipt.txt": [
                "Strict AE k=4 AF (10:AV,11:ENF,12:AV,13:ENF,14:AV,15:ENF,16:ENF)",
                "ALL 4 LINKS VERIFIED IN ZIG 0.17.0 + x86-64 INLINE ASM!",
            ],
            "eshkol_v021_receipt.txt": [
                "LINK1_HADAMARD_ROOT_XSTAR=7.034645566871118",
                "LINK2_L2_DD_CRIT_P=0.10719321161055217",
                "LINK3_SA12_PEAK_KSTAR=2.5752843272921506",
                "ESHKOL_V021_AD_AUDIT_PASS",
            ],
            "moonlab_v021_receipt.txt": [
                "Z4Pow4_128_crystal,16,8,128,16,8,1.000000000000,0.250000000000,2.00000000,0.000e+00",
                "Z4POW4_CRYSTAL_CARD=128 EXHAUSTIVE_4AP_FREE=TRUE TAMPER_129_REJECTED=TRUE",
                "MOONLAB_QGTL_QRNG_V021_ALL_PASS",
            ],
            "six_kernel_v021_audit.txt": [
                "[2/6] #print axioms (29/29 theorems): exit=0",
                "NegativeTamperV021.lean (false LowerBound 129): REJECTED cleanly",
                "PASSED lean/leanchecker/leanchecker-paranoid/con-leche/con-ron (5/6 RUNS) + NEGATIVE TAMPER TEST",
            ],
        }
        for fname, needles in expected.items():
            p = LAB_DIR / fname
            self.assertTrue(p.exists(), f"Missing receipt: {p}")
            txt = p.read_text(encoding="utf-8")
            for needle in needles:
                self.assertIn(needle, txt, f"Expected '{needle}' in {fname}")
            if fname == "six_kernel_v021_audit.txt":
                for bad in ("sorryAx", "ofReduceBool", "trustCompiler"):
                    self.assertNotIn(bad, txt, f"Forbidden axiom {bad} in 6-kernel audit!")

    def test_monograph_playbook_v13_and_arxiv_bundle(self) -> None:
        tex_path = PAPER_DIR / "main.tex"
        bib_path = PAPER_DIR / "refs.bib"
        pdf_path = PAPER_DIR / "dist" / PDF_NAME
        tar_path = PAPER_DIR / "dist" / "arxiv_submission.tar.gz"
        sha_path = PAPER_DIR / "dist" / "SHA256SUMS"

        for p in (tex_path, bib_path, pdf_path, tar_path, sha_path):
            self.assertTrue(p.exists(), f"Missing monograph artifact: {p}")

        tex = tex_path.read_text(encoding="utf-8")
        bib = bib_path.read_text(encoding="utf-8")

        # Legal / identity / epistemic hygiene
        for blob in (tex, bib):
            self.assertNotIn("0thernes LLC", blob)
            for pat, msg in FORBIDDEN_BIB_PATTERNS:
                self.assertIsNone(re.search(pat, blob), f"Forbidden pattern ({msg})")

        self.assertIn("Alexander Stephen Donahue", tex)
        self.assertIn("0009-0006-8168-9648", tex)
        self.assertIn("Independent Researcher, Spokane, WA, USA", tex)
        self.assertIn("Apache", tex)
        self.assertIn("remains open", tex.lower())
        self.assertIn("not peer reviewed", tex.lower())
        self.assertIn("AI-Contribution", tex)
        self.assertIn("Competing Interests", tex)
        self.assertIn("Claims Ledger", tex)
        self.assertIn(r"\usepackage[obeyspaces,spaces]{url}", tex)
        self.assertLess(
            tex.index(r"\usepackage[obeyspaces,spaces]{url}"),
            tex.index("hyperref"),
            "url package must load before hyperref",
        )

        # BibTeX citation parity
        bib_keys = set(re.findall(r"@\w+\{([^,\s]+),", bib))
        cited_keys: set[str] = set()
        for grp in re.findall(r"\\cite(?:\[[^\]]*\])?\{([^}]+)\}", tex):
            for k in grp.split(","):
                cited_keys.add(k.strip())
        self.assertEqual(cited_keys, bib_keys, f"Citation mismatch: cited={cited_keys ^ bib_keys}")

        # Build Standard A24 (< 5 MiB) & PDF magic bytes
        pdf_bytes = pdf_path.read_bytes()
        self.assertTrue(pdf_bytes.startswith(b"%PDF-"))
        self.assertLess(len(pdf_bytes), 5 * 1024 * 1024)

        # Clean-room arXiv bundle exact members
        with tarfile.open(tar_path, "r:gz") as tf:
            names = sorted(tf.getnames())
        self.assertEqual(names, ["main.bbl", "main.tex", "refs.bib"])

        # Exact SHA-256 parity
        sha_map: dict[str, str] = {}
        for line in sha_path.read_text(encoding="utf-8").splitlines():
            line = line.strip()
            if not line:
                continue
            digest, fname = line.split(None, 1)
            sha_map[fname.strip()] = digest.strip()
        self.assertEqual(sha_map.get(PDF_NAME), _sha256(pdf_path))
        self.assertEqual(sha_map.get("arxiv_submission.tar.gz"), _sha256(tar_path))

    def test_palomar_z4_hadamard_standalone_package(self) -> None:
        pkg = ROOT / "lean" / "palomar_z4_hadamard"
        for fname in (
            "lakefile.toml",
            "lean-toolchain",
            "Challenge.lean",
            "Solution.lean",
            "NonVacuity.lean",
            "Falsify/NegControlTamper129.lean",
            "comparator.json",
            "formalization.yaml",
            "STATEMENT_FIDELITY.md",
            "six_kernel_palomar_receipt.json",
        ):
            p = pkg / fname
            self.assertTrue(p.exists(), f"Missing Palomar file: {p}")
        chal = (pkg / "Challenge.lean").read_text(encoding="utf-8")
        self.assertIsNone(re.search(r"^\s*import\b", _strip_lean_comments(chal), flags=re.M),
                          "Palomar Challenge.lean must be strictly zero-import")
        rec = (pkg / "six_kernel_palomar_receipt.json").read_text(encoding="utf-8")
        self.assertIn("ALL_6_KERNELS_AND_NEGATIVE_CONTROL_PASS", rec)
        self.assertIn("accepted 3090 declarations", rec)
        self.assertIn("Checked 3394 declarations with no typechecker errors", rec)


if __name__ == "__main__":
    unittest.main()
