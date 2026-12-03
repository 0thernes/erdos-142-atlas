"""Permanent regression tests guarding Playbook v1.3 Gold Standard integrity,
Crossref/arXiv bibliography accuracy, AMS-LaTeX hygiene, legal hygiene, and A24
file-size bounds across all seven standalone AMS-LaTeX monographs."""

import hashlib
from pathlib import Path
import re
import tarfile
import unittest

ROOT = Path(__file__).resolve().parents[2]

MONOGRAPHS = [
    ("papers/four-pillar-frontier/four_pillar_frontier.tex",
     "papers/four-pillar-frontier/four_pillar_frontier.pdf"),
    ("papers/nonabelian_staircase/erdos142_commutator_staircase.tex",
     "papers/nonabelian_staircase/erdos142_commutator_staircase.pdf"),
    ("papers/affine-folner-chain/main.tex",
     "papers/affine-folner-chain/dist/Donahue_2026_erdos142_affine_folner_chain.pdf"),
    ("papers/exact-barriers-order64-saturation/erdos142_barriers_sat_order64.tex",
     "papers/exact-barriers-order64-saturation/erdos142_barriers_sat_order64.pdf"),
    ("papers/frontier_chain/erdos142_q14_q9_k6_frontier.tex",
     "papers/frontier_chain/erdos142_q14_q9_k6_frontier.pdf"),
    ("papers/chained_frontier/erdos142_chained_breakthroughs.tex",
     "papers/chained_frontier/erdos142_chained_breakthroughs.pdf"),
    ("lab/neon_spectral_sos/paper/main.tex",
     "lab/neon_spectral_sos/paper/Donahue_2026_erdos142_spectral_sos_frontier.pdf"),
]

BIB_FILES = [
    "papers/affine-folner-chain/refs.bib",
]

FORBIDDEN_BIB_PATTERNS = [
    (r"Anirudh\s+Raghavan|Raghavan,\s*Anirudh|S\.~?Raghavan", "Wrong Raghavan first name/initial (must be Rushil / R. Raghavan)"),
    (r"Florian\s+Roth|Roth,\s*Florian|[MS]\.~?Roth", "Wrong Roth first name/initial (must be Arnd / A. Roth)"),
    (r"A381964", "Unverified OEIS ID A381964"),
    (r"163--181", "Wrong Edel-Landjev 2010 page range (Crossref: 163--175)"),
    (r"containing \$k\$ elements in arithmetic progression", "Missing 'no' in Szemeredi (1975) title"),
    (r"Sparse sequences avoiding arithmetic progressions of bounded difference", "Paraphrased Raff-Zeilberger (2009) title"),
    (r"Bounded-difference arithmetic-progression-free sets", "Paraphrased Raff-Zeilberger (2009) title"),
    (r"On the density of sets of integers avoiding arithmetic progressions of bounded difference", "Paraphrased Raff-Zeilberger (2009) title"),
    (r"On the maximal size of a cap in", "Paraphrased Edel-Landjev (2010) title"),
    (r"On the saturation number of \$k\$-term", "Paraphrased Csajbok-Nagy (2025) title"),
]


class MonographIntegrityTests(unittest.TestCase):
    def _all_sources(self):
        out = []
        for tex_rel, _ in MONOGRAPHS:
            p = ROOT / tex_rel
            self.assertTrue(p.exists(), f"Missing monograph TeX: {tex_rel}")
            out.append((tex_rel, p.read_text(encoding="utf-8")))
        for bib_rel in BIB_FILES:
            p = ROOT / bib_rel
            self.assertTrue(p.exists(), f"Missing monograph BibTeX: {bib_rel}")
            out.append((bib_rel, p.read_text(encoding="utf-8")))
        return out

    def test_01_zero_hallucinated_citations_or_unverified_oeis(self):
        for rel, txt in self._all_sources():
            for pat, reason in FORBIDDEN_BIB_PATTERNS:
                self.assertIsNone(
                    re.search(pat, txt),
                    f"{rel}: forbidden citation pattern ({reason})",
                )

    def test_02_legal_hygiene_and_orcid_identity(self):
        for tex_rel, _ in MONOGRAPHS:
            txt = (ROOT / tex_rel).read_text(encoding="utf-8")
            self.assertIn("0009-0006-8168-9648", txt, f"{tex_rel}: missing author ORCID")
            for ln in txt.splitlines():
                if re.search(r"0thernes\s+LLC", ln, re.I):
                    self.assertRegex(
                        ln,
                        r"(?i)no |never|zero|false|not ",
                        f"{tex_rel}: unauthorized corporate claim: {ln}",
                    )

    def test_03_playbook_v13_gold_standard_sections_present(self):
        for tex_rel, _ in MONOGRAPHS:
            txt = (ROOT / tex_rel).read_text(encoding="utf-8")
            self.assertRegex(txt, r"(?i)Claims\s+Ledger|Claims\s+Table|Claims\s+and\s+Evidence", f"{tex_rel}: missing Claims Ledger")
            self.assertRegex(txt, r"(?i)Glossary|Summary\s+of\s+Notation|Notation,\s*Constants", f"{tex_rel}: missing Notation/Algorithm Glossary")
            self.assertRegex(txt, r"(?i)Limitations|Threats\s+to\s+Validity", f"{tex_rel}: missing Limitations/Threats to Validity")
            self.assertRegex(txt, r"(?i)CRediT|AI[- ]Contribution|Competing\s+Interests", f"{tex_rel}: missing CRediT/AI/COI disclosure")

    def test_04_ams_latex_and_playbook_tone_hygiene(self):
        hype_rx = re.compile(r"\b(breakthroughs?|groundbreaking|revolutionary|game[- ]changing|unprecedented)\b", re.I)
        dotdot_rx = re.compile(r"\$[^$\n]*\.\.[^$\n]*\$")
        cli_dash_rx = re.compile(r"\\texttt\{[^}]*--[^}]*\}")
        for tex_rel, _ in MONOGRAPHS:
            txt = (ROOT / tex_rel).read_text(encoding="utf-8")
            prose = re.sub(r"%.*", "", txt)
            prose = re.sub(r"\\(?:url|href|path|code|codesm|nolinkurl)\{[^}]*\}", "", prose)
            self.assertIsNone(hype_rx.search(prose), f"{tex_rel}: hype wording found")
            self.assertIsNone(dotdot_rx.search(prose), f"{tex_rel}: ASCII '..' inside math span")
            self.assertIsNone(cli_dash_rx.search(prose), f"{tex_rel}: unescaped '--' inside \\texttt")
            self.assertNotIn(r"\usepackage{xurl}", txt, f"{tex_rel}: uses xurl instead of url+UrlBreaks")

    def test_05_all_seven_compiled_pdfs_present_and_a24_compliant(self):
        max_bytes = 5 * 1024 * 1024
        for _, pdf_rel in MONOGRAPHS:
            p = ROOT / pdf_rel
            self.assertTrue(p.exists(), f"Missing compiled monograph PDF: {pdf_rel}")
            sz = p.stat().st_size
            self.assertGreater(sz, 40_000, f"Suspiciously tiny PDF: {pdf_rel} ({sz} B)")
            self.assertLessEqual(sz, max_bytes, f"A24 >5 MiB violation: {pdf_rel} ({sz} B)")

    def test_06_local_monograph_manifests_match_disk(self):
        manifest_pairs = [
            ROOT / "papers/affine-folner-chain/dist/SHA256SUMS",
            ROOT / "papers/exact-barriers-order64-saturation/MANIFEST.sha256",
        ]
        for mf in manifest_pairs:
            self.assertTrue(mf.exists(), f"Missing manifest: {mf}")
            for line in mf.read_text(encoding="utf-8").splitlines():
                line = line.strip()
                if not line:
                    continue
                digest, fname = line.split(None, 1)
                target = mf.parent / fname.strip()
                self.assertTrue(target.exists(), f"Manifest target missing: {target}")
                actual = hashlib.sha256(target.read_bytes()).hexdigest()
                self.assertEqual(actual, digest, f"SHA-256 mismatch in {mf.name} for {fname}")

    def test_07_zero_uncited_and_zero_missing_citations(self):
        for tex_rel, _ in MONOGRAPHS:
            p = ROOT / tex_rel
            body = "\n".join(re.sub(r"(?<!\\)%.*", "", ln) for ln in p.read_text(encoding="utf-8").splitlines())
            cites = set()
            for m in re.finditer(r"\\cite(?:\[[^\]]*\])?\{([^}]+)\}", body):
                for key in m.group(1).split(","):
                    cites.add(key.strip())
            bibs = set(re.findall(r"\\bibitem(?:\[[^\]]*\])?\{([^}]+)\}", body))
            if not bibs and (p.parent / "refs.bib").is_file():
                btxt = (p.parent / "refs.bib").read_text(encoding="utf-8")
                bibs = set(re.findall(r"@\w+\{([^,]+),", btxt))
            self.assertTrue(bibs, f"{tex_rel}: no bibliography entries found")
            self.assertEqual(sorted(bibs - cites), [], f"{tex_rel}: uncited bibliography entries")
            self.assertEqual(sorted(cites - bibs), [], f"{tex_rel}: undefined citation keys")

    def test_08_ams_map_colons_diacritics_and_no_prose_iff(self):
        map_colon_rx = re.compile(r"[A-Za-z0-9\}]\s+:\s+[^$\n]*\\(?:to|rightarrow|longrightarrow)\b")
        unbraced_bb_rx = re.compile(r"\\mathbb\s+[A-Z]")
        bad_diac_rx = re.compile(r"\b(?:Folner|Renyi-2)\b")
        prose_iff_rx = re.compile(r"(?<![\\A-Za-z_])iff(?![A-Za-z_])")
        for tex_rel, _ in MONOGRAPHS:
            txt = (ROOT / tex_rel).read_text(encoding="utf-8")
            body = "\n".join(re.sub(r"(?<!\\)%.*", "", ln) for ln in txt.splitlines())
            body = re.sub(r"\\(?:url|href|path|code|codesm|nolinkurl)\{[^}]*\}", "", body)
            self.assertIsNone(map_colon_rx.search(body), f"{tex_rel}: bare map ':' before arrow (use \\colon)")
            self.assertIsNone(unbraced_bb_rx.search(body), f"{tex_rel}: unbraced \\mathbb")
            self.assertIsNone(bad_diac_rx.search(body), f"{tex_rel}: missing diacritic (Folner/Renyi-2)")
            self.assertIsNone(prose_iff_rx.search(body), f"{tex_rel}: prose 'iff' abbreviation")

    def test_09_affine_folner_arxiv_tarball_members(self):
        tar_p = ROOT / "papers/affine-folner-chain/dist/arxiv_submission.tar.gz"
        self.assertTrue(tar_p.is_file(), "Missing affine-folner-chain arXiv bundle")
        with tarfile.open(tar_p, "r:gz") as tf:
            members = sorted(m.name for m in tf.getmembers())
        self.assertEqual(members, ["main.bbl", "main.tex", "refs.bib"])

    def test_10_negative_tamper_controls_nonvacuous(self):
        self.assertTrue(any(re.search(p, r"S.~Raghavan and M.~Roth") for p, _ in FORBIDDEN_BIB_PATTERNS))
        self.assertTrue(any(re.search(p, r"Raghavan, Anirudh and Roth, Florian") for p, _ in FORBIDDEN_BIB_PATTERNS))
        self.assertFalse(any(re.search(p, r"R.~Raghavan and A.~Roth") for p, _ in FORBIDDEN_BIB_PATTERNS))
        map_colon_rx = re.compile(r"[A-Za-z0-9\}]\s+:\s+[^$\n]*\\(?:to|rightarrow|longrightarrow)\b")
        prose_iff_rx = re.compile(r"(?<![\\A-Za-z_])iff(?![A-Za-z_])")
        self.assertIsNotNone(map_colon_rx.search(r"\Phi : 2^V \longrightarrow \F_2^n"))
        self.assertIsNone(map_colon_rx.search(r"\Phi \colon 2^V \longrightarrow \F_2^n"))
        self.assertIsNotNone(prose_iff_rx.search(r"Maker wins iff $N \ge 13$."))
        self.assertIsNone(prose_iff_rx.search(r"A \iff B and maker_iff_check"))


    def test_11_four_pillar_readme_sha_and_zero_deprecated_inputenc_or_hbang(self):
        fp_pdf = ROOT / "papers/four-pillar-frontier/four_pillar_frontier.pdf"
        fp_readme = (ROOT / "papers/four-pillar-frontier/README.md").read_text(encoding="utf-8")
        actual_sha = hashlib.sha256(fp_pdf.read_bytes()).hexdigest()
        actual_sz = f"{fp_pdf.stat().st_size:,} B"
        self.assertIn(actual_sha, fp_readme, "four-pillar-frontier/README.md PDF SHA-256 drift")
        self.assertIn(actual_sz, fp_readme, "four-pillar-frontier/README.md PDF byte-size drift")
        for tex_rel, _ in MONOGRAPHS:
            txt = (ROOT / tex_rel).read_text(encoding="utf-8")
            self.assertNotIn(r"\usepackage[utf8]{inputenc}", txt, f"{tex_rel}: deprecated inputenc under XeTeX/Tectonic")
            self.assertNotIn(r"\begin{table}[h!]", txt, f"{tex_rel}: fragile [h!] float specifier (use [ht])")


    def test_12_zero_unverified_oeis_or_hallucinated_authors_in_registers(self):
        for rel in ("scripts/gen_tables.py", "BOUND_ZOO.csv", "CLAIMS.md"):
            txt = (ROOT / rel).read_text(encoding="utf-8")
            for pat, reason in FORBIDDEN_BIB_PATTERNS[:3]:
                self.assertIsNone(re.search(pat, txt), f"{rel}: forbidden register pattern ({reason})")


    def test_13_sg163_cross_monograph_consistency(self):
        """Guard the order-16 isomorphism erratum: commutator staircase & README must
        agree with NonAbelianOrder16Atlas.lean (genuine SG(16,3) has alpha_4 = 12,
        whereas Extraspecial3APEscape.G16_SG16_3 is isomorphic to D_8 * Z_4 = SG(16,13))."""
        stair_tex = (ROOT / "papers/nonabelian_staircase/erdos142_commutator_staircase.tex").read_text(encoding="utf-8")
        stair_readme = (ROOT / "lab/order64_staircase/README.md").read_text(encoding="utf-8")
        self.assertNotIn(r"\alpha_4(\mathrm{SG}(16,3)) = \alpha_4(D_8 * \Z_4) = 10", stair_tex)
        self.assertNotRegex(stair_tex, r"\\mathrm\{SG\}\(16,3\)[^\n]*\\textbf\{10\}")
        self.assertIn("rem:sg163-erratum", stair_tex)
        self.assertIn("NonAbelianOrder16Atlas.lean", stair_tex)
        self.assertIn("NonAbelianOrder16Atlas.lean", stair_readme)
        self.assertNotIn("`SG(16,3)`, `D_8 * Z_4` at `10 < 12", stair_readme)

    def test_14_social_preview_unclipped_margins(self):
        """Guard scripts/make_social_preview.py against right-edge clipping and
        verify docs/media/social-preview.png has exact 1280x640 PNG dimensions."""
        src = (ROOT / "scripts/make_social_preview.py").read_text(encoding="utf-8")
        m_stats = re.search(r'ax\.text\([^)]*line,\s*color="#58a6ff",\s*fontsize=([0-9.]+)', src)
        m_front = re.search(r"Order-64 Staircase[^\n]*fontsize=([0-9.]+)", src)
        self.assertIsNotNone(m_stats, "Could not parse stats line fontsize in make_social_preview.py")
        self.assertIsNotNone(m_front, "Could not parse frontier line fontsize in make_social_preview.py")
        self.assertLessEqual(float(m_stats.group(1)), 15.0, "Stats line fontsize > 15 clips right edge")
        self.assertLessEqual(float(m_front.group(1)), 14.5, "Frontier line fontsize > 14.5 clips right edge")
        png = (ROOT / "docs/media/social-preview.png").read_bytes()
        self.assertEqual(png[:8], b"\x89PNG\r\n\x1a\n", "social-preview.png is not a valid PNG")
        width = int.from_bytes(png[16:20], "big")
        height = int.from_bytes(png[20:24], "big")
        self.assertEqual((width, height), (1280, 640))


    def test_15_all_seven_monographs_have_apache2_and_readme(self):
        apache_rx = re.compile(r"Apache(?:[- ]License[~ ]|-)2\.0")
        for tex_rel, _ in MONOGRAPHS:
            tex_path = ROOT / tex_rel
            txt = tex_path.read_text(encoding="utf-8")
            self.assertIsNotNone(apache_rx.search(txt), f"{tex_rel}: missing Apache-2.0 repository license notice")
            readme = tex_path.parent / "README.md"
            self.assertTrue(readme.exists(), f"Missing monograph README: {readme.relative_to(ROOT)}")


if __name__ == "__main__":
    unittest.main()
