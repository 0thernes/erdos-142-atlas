"""Regression tests for an internally consistent edition that has drifted from its sources."""
import hashlib
from io import BytesIO
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from zipfile import ZipFile

from lxml import etree

from verify_academic_pack import (
    FORMATS, STEM, check_all_chapters, check_distribution_files, check_edition, check_equations,
    check_html_navigation, check_pdf_navigation,
    check_index_files, zip_check,
)


class FormulaRenderingTests(unittest.TestCase):
    def test_citation_with_code_label_and_literal_markdown(self):
        from build_white_paper import md_to_html, source_links

        example = "[`lab/astra_cyclic27`](lab/astra_cyclic27/README.md)"
        literal = "`[literal](missing.md)`\n\n```md\n[another](missing.md)\n```"
        doc = etree.HTML(md_to_html(source_links(example + "\n\n" + literal)))
        self.assertEqual(doc.xpath("//a/@href"), [
            "https://github.com/0thernes/erdos-142-atlas/blob/main/lab/astra_cyclic27/README.md"])
        self.assertEqual(doc.xpath("//a/code/text()"), ["lab/astra_cyclic27"])
        self.assertIn("[another](missing.md)", doc.xpath("//pre/code/text()")[0])

    def test_contents_link_must_reach_its_named_heading(self):
        from build_white_paper import md_to_html

        doc = etree.HTML(md_to_html('## Contents\n\n- [Part I — The atlas](#atlas-part-i)\n\n'
                                    '## Part I — The atlas\n\n<a name="atlas-part-i"></a>\n\nBody.\n'))
        self.assertEqual(check_html_navigation(doc, ["Part I — The atlas"]), [("atlas-part-i", "Part I — The atlas")])
        doc.xpath('//li/a')[0].set("href", "#other")
        with self.assertRaisesRegex(ValueError, "Contents destination"):
            check_html_navigation(doc, ["Part I — The atlas"])

    def test_pdf_bookmark_must_reach_the_printed_link_position(self):
        from pypdf import PdfReader, PdfWriter
        from pypdf.generic import Fit

        name, title = "atlas-part-i", "Part I — The atlas"
        for top in (65, 42):
            writer = PdfWriter()
            writer.add_blank_page(200, 150)
            writer.add_blank_page(200, 150)
            writer.add_named_destination(name, 1, fit=Fit.xyz(0, 65, 0))
            writer.add_outline_item(title=title, page_number=1, fit=Fit.xyz(0, top, 0))
            writer.add_annotation(0, {"/Type": "/Annot", "/Subtype": "/Link", "/Rect": [10, 10, 20, 20],
                                      "/A": {"/S": "/GoTo", "/D": name}})
            stream = BytesIO()
            writer.write(stream)
            pdf = PdfReader(stream)
            if top == 65:
                check_pdf_navigation(pdf, [(name, title)])
            else:
                with self.assertRaisesRegex(ValueError, "bookmark destination differs"):
                    check_pdf_navigation(pdf, [(name, title)])

    def test_table_math_code_currency_and_changed_denominator(self):
        from build_white_paper import md_to_html

        source = r"""A $5 fee, escaped \$2, and [source](https://example.org/proof).

| Variable | Value |
|---|---|
| \(x_2\) | $\frac{3}{7}$ |

```text
$$x_9$$
```
"""
        doc = etree.HTML(md_to_html(source))
        self.assertEqual(doc.xpath("//a/@href"), ["https://example.org/proof"])
        self.assertIn("A $5 fee, escaped $2", doc.xpath("//p")[0].text)
        self.assertEqual(doc.xpath("//pre/code/text()"), ["$$x_9$$\n"])
        self.assertEqual(len(doc.xpath("//td/math//msub")), 1)
        self.assertEqual(check_equations(source, doc), 2)
        doc.xpath("//mfrac/*[2]//mn")[0].text = "8"
        with self.assertRaisesRegex(ValueError, "Typeset equations"):
            check_equations(source, doc)

    def test_display_equations_inside_prose_and_lists(self):
        from build_white_paper import md_to_html

        source = r"""The prize is $10,000. Compare $f_{k,D}(n) \ge \sqrt{n}$.

1. A bound with a distinct negated sign:
   $$\ell_i \not\leq \frac{15}{20} \le 1.$$

For an independent control,
$$
\sum_{v\in A} d(v).
$$
End of control. Literal code `$$x_i$$`.
"""
        document = etree.HTML(md_to_html(source))
        inline = document.xpath('//math[@display="inline"]')
        display = document.xpath('//math[@display="block"]')
        self.assertEqual((len(inline), len(display)), (1, 2))
        self.assertTrue(inline[0].xpath('.//msub') and inline[0].xpath('.//msqrt'))
        self.assertEqual([''.join(n.itertext()) for n in display[0].xpath('.//mfrac/*')], ['15', '20'])
        self.assertEqual(''.join(display[0].xpath('.//msub')[0].itertext()), 'ℓi')
        operators = display[0].xpath('.//mo/text()')
        self.assertIn('≰', operators)
        self.assertIn('≤', operators)
        self.assertIn('∑', ''.join(display[1].itertext()))
        self.assertEqual(document.xpath('//code/text()'), ['$$x_i$$'])
        prose = ''.join(document.xpath('//body//text()[not(ancestor::math) and not(ancestor::code)]'))
        self.assertIn('$10,000', prose)
        self.assertNotIn('$$', prose)


class EditionTests(unittest.TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.repo = Path(temp.name)
        (self.repo / "scripts").mkdir()
        (self.repo / "docs").mkdir()
        (self.repo / "VERSION").write_text("1.2.3")
        (self.repo / "CITATION.cff").write_text('version: "1.2.3"\ndate-released: 2026-12-01\n')
        self.meta = {"version": "1.2.3", "date": "2026-12-01"}
        self.front = "**Version:** 1.2.3 · **Date:** 2026-12-01  \n\n## Abstract\n"
        self.index = self.repo / "INDEX.md"
        self.index.write_text("Version 1.2.3 · 2026-12-01 · 4 findings and 2 bounds.\n", encoding="utf-8")
        (self.repo / "ATLAS.md").write_text("# The atlas\n\nMain body.\n", encoding="utf-8")
        (self.repo / "scripts/white_paper_sources.json").write_text(json.dumps([
            ["docs/one.md", "Appendix A"], ["docs/two.md", "Appendix B"],
        ]))
        (self.repo / "docs/one.md").write_text("# One\n\n[Proof](two.md#proof).", encoding="utf-8")
        (self.repo / "docs/two.md").write_text("# Two\n\nCertificate text.", encoding="utf-8")
        link = "https://github.com/0thernes/erdos-142-atlas/blob/main/docs/two.md#proof"
        self.raw = ("## Part I — The atlas\n\nMain body.\n\n---\n\n# Appendix A\n\n"
                    f"[Proof]({link}).\n\n---\n\n# Appendix B\n\nCertificate text.\n\n---\n")

    def edition(self):
        check_edition(self.repo, self.repo, self.meta, self.front, 4, 2)

    def test_stale_edition(self):
        self.edition()
        self.meta["version"] = "1.2.2"
        with self.assertRaisesRegex(ValueError, "edition and checkout"):
            self.edition()

    def test_date_or_index_drift(self):
        self.front = self.front.replace("2026-12-01", "2026-11-30")
        with self.assertRaisesRegex(ValueError, "Markdown edition"):
            self.edition()
        self.front = self.front.replace("2026-11-30", "2026-12-01")
        self.index.write_text(self.index.read_text(encoding="utf-8").replace("4 findings", "3 findings"), encoding="utf-8")
        with self.assertRaisesRegex(ValueError, "Index edition"):
            self.edition()

    def test_all_chapters_and_citation_destinations(self):
        self.assertEqual(check_all_chapters(self.repo, self.raw), 3)
        for changed, message in [
            (self.raw.replace("Certificate text.", "Old text."), "Full source text"),
            (self.raw.replace("two.md#proof", "two.md#other"), "Citations"),
            (self.raw.replace("Main body.", "Changed body."), "ATLAS.md"),
            (self.raw.replace("# Appendix A", "# Removed"), "Expected one heading"),
            (self.raw.replace("# Appendix A", "# Swap").replace("# Appendix B", "# Appendix A").replace("# Swap", "# Appendix B"), "out of order"),
        ]:
            with self.subTest(message=message), self.assertRaisesRegex(ValueError, message):
                check_all_chapters(self.repo, changed)

    def test_archive_and_directory_both_omit_finalization_record(self):
        with ZipFile(self.repo / f"{STEM}.zip", "w"):
            pass
        with self.assertRaisesRegex(ValueError, "Final edition lacks"):
            zip_check(self.repo, True)

    def test_index_format_digest_and_size(self):
        rows = []
        for ext in sorted(FORMATS):
            artifact = self.repo / f"{STEM}.{ext}"
            payload = ext.encode()
            artifact.write_bytes(payload)
            prefix = hashlib.sha256(payload).hexdigest()[:16]
            rows.append(f"| [{artifact.name}]({artifact.name}) | {len(payload)} | `{prefix}` |")
        self.index.write_text("\n".join(rows), encoding="utf-8")
        check_index_files(self.repo)
        (self.repo / f"{STEM}.txt").write_bytes(b"bad")
        with self.assertRaisesRegex(ValueError, "Index entry for ERDOS_142_ATLAS.txt"):
            check_index_files(self.repo)

    def test_archive_attribution_matches_source(self):
        guide = self.repo / "white-paper"
        pack = self.repo / "export"
        guide.mkdir()
        pack.mkdir()
        for name, parent in (("README.md", guide), ("LICENSE", self.repo), ("NOTICE", self.repo)):
            (parent / name).write_text(name)
            (pack / name).write_text(name)
        check_distribution_files(self.repo, pack)
        (pack / "NOTICE").write_text("old attribution")
        with self.assertRaisesRegex(ValueError, "Distributed copy of NOTICE"):
            check_distribution_files(self.repo, pack)


if __name__ == "__main__":
    unittest.main()
