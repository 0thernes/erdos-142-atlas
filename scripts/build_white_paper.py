#!/usr/bin/env python3
"""Build, finalize and verify the academic edition in this checkout's white-paper folder.

Outputs (white-paper/):
  ERDOS_142_ATLAS.md  .html  .pdf  .txt
  ERDOS_142_ATLAS.csv .json .xml .xsd .yaml .xlsx
  INDEX.md  CHANGELOG.md  HARDENING_LOG.md  LINK_STATUS.tsv  .zip  MANIFEST.sha256

The prose paper is ATLAS.md + the live appendices; the data formats export the
findings/bounds/sections registers so the pack is both readable and machine-checkable.
"""
from __future__ import annotations

import argparse
import csv
import hashlib
import html
import json
import os
import posixpath
import re
import shutil
import subprocess
import sys
import tempfile
import time
import unicodedata
import zipfile
from collections import Counter
from contextlib import ExitStack, contextmanager
from html.parser import HTMLParser
from pathlib import Path
from urllib.parse import quote, unquote, urlsplit
from xml.etree import ElementTree as ET

sys.stdout.reconfigure(encoding="utf-8", errors="replace")

import markdown
import yaml
from latex2mathml.converter import convert as mathml
from markdown.extensions.tables import TableProcessor
from markdown.inlinepatterns import InlineProcessor
from markdown.util import AtomicString
from paper_snapshot import PaperSnapshot, paper_snapshot

ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / "white-paper"

TITLE = "Erdős #142 — The Joint Fixed Point"
SUBTITLE = "Progression-free sets in intervals: asymptotic bounds, exact finite results and machine-checked proofs"
AUTHOR = "Alexander Stephen Donahue (0thernes) · Independent Researcher, Spokane, Washington · ORCID 0009-0006-8168-9648"


def strip_first_heading(text: str) -> str:
    lines = text.splitlines()
    while lines and (lines[0].startswith("# ") or not lines[0].strip()):
        lines.pop(0)
    return "\n".join(lines).lstrip()


def source_links(text: str, parent: str = ".", snapshot: PaperSnapshot | None = None) -> str:
    """Resolve each chapter's relative links before moving it into the export."""
    def inline(match):
        code, link, target, bare = match.groups()
        if code:
            return code
        if bare:
            return "<" + bare + ">"
        dest = target.strip("<>")
        if dest.startswith(("#", "/")) or urlsplit(dest).scheme:
            return match.group(0)
        parsed = urlsplit(dest)
        path = posixpath.normpath(posixpath.join(parent, unquote(parsed.path)))
        if snapshot is None:
            if not (ROOT / path).exists():
                raise ValueError(f"Broken local source link: {dest}")
            kind = "tree" if (ROOT / path).is_dir() else "blob"
            ref = "main"
        else:
            kind = snapshot.paths.get(path)
            if kind not in ("tree", "blob"):
                raise ValueError(f"Broken source link at {snapshot.commit}: {dest}")
            ref = snapshot.commit
        suffix = ("?" + parsed.query if parsed.query else "") + ("#" + parsed.fragment if parsed.fragment else "")
        return link + f"(https://github.com/0thernes/erdos-142-atlas/{kind}/{ref}/" + quote(path, safe="/:@~") + suffix + ")"
    # A citation can begin before the code span in its label. Tokenize the whole
    # citation before moving on to the next span, preserving literal code samples.
    pattern = (r"(^```[^\n]*\n[\s\S]*?^```[ \t]*$|`[^`\n]+`)|"
               r"(\[[^\]\n]+\])\((<[^>\n]+>|[^()\s]+)\)|(?<![<(])\b(https?://[^\s<>|)]+(?<![.,;:]))")
    return re.sub(pattern, inline, text, flags=re.M)


def build_text(snapshot: PaperSnapshot, version, date, appendices, chapters, findings) -> str:
    def load(name):
        return (snapshot.root / name).read_text(encoding="utf-8")

    atlas = strip_first_heading(load("ATLAS.md"))
    # Include only verification records present in the selected historical edition.
    verification_sources = {
        "CDXBLOCK": (
            "The native readers discharge the two numerical checkpoint obligations. "
            "[Formal implications](lean/Cutoff23Plateau.lean) · "
            "[Compression theorem](lab/cutoff22-future/Compression.lean) · "
            "[Numerical certificates](lab/cutoff23-26/README.md)"
        ),
        "CDXMODEL": (
            "Existence of a 44-site solution at length 212 remains open. "
            "[Full-assignment replay](grok-dossier/lab/r3_212/model-replay.json) · "
            "[Independent assignment checks](grok-dossier/lab/r3_212/check_model.py)"
        ),
    }
    verification_notes = []
    for row in findings:
        if row["id"] in verification_sources:
            verification_notes.extend([
                f"**{row['id']}** (`{row['label']}`). {row['finding']} "
                f"{verification_sources[row['id']]}",
                "",
            ])
    parts = [
        f"# {TITLE}",
        f"### {SUBTITLE}",
        "",
        f"**Author:** {AUTHOR}",
        "",
        f"**Version:** {version} · **Date:** {date}",
        "",
        f"**Research input revision:** `{snapshot.commit}`",
        "",
        "**Distribution:** Original atlas material is available under Apache-2.0. Sequence data from The Online Encyclopedia of Integer Sequences and adaptations retain CC BY-SA 4.0. [OEIS](https://oeis.org/) · [Source and third-party terms](NOTICE)",
        "",
        "**Status:** Unrefereed working paper. Erdős #142 remains open.",
        "",
        "**Contributions:** The owner directed the project. OpenCode Go, Astra, Fable/Opus, Neon, MiniMax and Grok contributed drafts, computations or reviews. Appendices S and U identify the evidence for individual contributions. Formal proofs, executable certificates and literature reports have separate evidence labels.",
        "",
        *verification_notes,
        "## Abstract",
        "",
        source_links(load("docs/research/ATLAS_ABSTRACT.md").strip(), "docs/research", snapshot),
        "",
        "## Contents",
        "",
        *[f"- [{heading}](#{anchor})" for anchor, heading in chapters],
        "",
        "---",
        "",
        "## Part I — The atlas",
        "",
        '<a name="atlas-part-i"></a>',
        "",
        atlas,
        "",
        "---",
        "",
    ]
    parts = [source_links("\n".join(parts), snapshot=snapshot)]
    for (path, heading), (anchor, _) in zip(appendices, chapters[1:]):
        body = load(path)
        body = re.sub(r"^# .*\n", "", body, count=1)
        parts.append(f"# {heading}")
        parts.append("")
        parts.append(f'<a name="{anchor}"></a>')
        parts.append("")
        parts.append(source_links(body.strip(), posixpath.dirname(path), snapshot))
        parts.append("")
        parts.append("---")
        parts.append("")
    return "\n".join(parts)


class ParagraphDisplayMath(InlineProcessor):
    """A display equation can also occur inside a paragraph or a numbered item."""

    def handleMatch(self, match, data):
        element = ET.Element("span", {"class": "atlas-display-math"})
        element.text = AtomicString(match["dollars"] or match["brackets"])
        return element, match.start(), match.end()


class CheckedTableProcessor(TableProcessor):
    """Catch excess source cells before Python-Markdown discards their contents."""

    def _build_row(self, row, parent, align):
        width = len(self._split_row(row))
        if width > len(align):
            raise ValueError(f"Table row has {width} cells under {len(align)} headers: {row[:140]}")
        # GitHub Flavored Markdown treats an unescaped pipe as a delimiter
        # even in inline code. Disagreement would move text to another cell.
        gfm_width = 1 + sum(match[5] is not None for match in self.RE_CODE_PIPES.finditer(row))
        if self.border:
            gfm_width -= int(row.startswith("|")) + int(self.RE_END_BORDER.search(row) is not None)
        if gfm_width != width:
            raise ValueError(f"Table cell boundaries differ in GitHub Markdown: {row[:140]}")
        super()._build_row(row, parent, align)


def md_to_html(text: str) -> str:
    renderer = markdown.Markdown(
        extensions=["tables", "fenced_code", "toc", "sane_lists", "pymdownx.arithmatex"],
        extension_configs={"pymdownx.arithmatex": {
            "generic": True, "tex_inline_wrap": ["", ""], "tex_block_wrap": ["", ""],
        }},
    )
    processors = renderer.parser.blockprocessors
    processors.register(CheckedTableProcessor(renderer.parser, processors["table"].config), "table", 75)
    # Inline code runs at priority 190 and Arithmatex's single-dollar rule at 189.9.
    renderer.inlinePatterns.register(ParagraphDisplayMath(
        r"(?<!\\)(?:\$\$(?P<dollars>.+?)(?<!\\)\$\$|\\\[(?P<brackets>.+?)\\\])"),
        "paragraph-display-math", 189.95)
    body = renderer.convert(text)
    # Keep each public Markdown anchor on the heading in the printed edition.
    body = re.sub(r'(</h[12]>)\s*<p>(<a name="atlas-(?:part-i|appendix-[a-z]+)"></a>)</p>',
                  r'\2\1', body)

    def typeset(match):
        # Arithmatex has already distinguished prose math from code and currency.
        tex = html.unescape(match[3]).strip()
        display = "block" if match[1] == "div" or match[2] == "atlas-display-math" else "inline"
        markup = mathml(tex, display=display)
        visible = "".join(ET.fromstring(markup).itertext())
        if re.search(r"\\[a-zA-Z]+", visible):
            raise ValueError(f"Unconverted TeX command in equation: {tex}")
        return markup.replace("<math ", f'<math data-tex="{html.escape(tex, quote=True)}" ', 1)

    body = re.sub(r'<(span|div) class="(arithmatex|atlas-display-math)">(.*?)</\1>', typeset, body, flags=re.S)
    return f"""<!doctype html>
<html lang="en"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>{html.escape(TITLE)}</title>
<style>
:root {{ --ink:#17252b; --muted:#4b6571; --accent:#125b69; --rule:#d7e1e5; }}
* {{ box-sizing:border-box; }}
body {{ margin:0; background:#f6f8f8; color:var(--ink); font:16px/1.6 Georgia, 'Times New Roman', serif; }}
main {{ max-width: 920px; margin: 0 auto; padding: 48px 28px 96px; background:#fff; box-shadow:0 0 0 1px var(--rule); }}
h1 {{ font: 600 34px/1.2 'Segoe UI', Calibri, sans-serif; color:#193948; margin: 0 0 6px; }}
h2 {{ font: 600 24px/1.3 'Segoe UI', Calibri, sans-serif; color:#193948; margin-top: 2.2em; border-top:1px solid var(--rule); padding-top:.7em; }}
h3 {{ font: 600 19px/1.3 'Segoe UI', Calibri, sans-serif; color:#193948; margin-top: 1.6em; }}
h4 {{ font: 600 16px/1.3 'Segoe UI', Calibri, sans-serif; color:#193948; }}
p, li {{ color:var(--ink); }}
math, math * {{ font-family:"Noto Sans Math", "Cambria Math", "DejaVu Sans", sans-serif !important; }}
blockquote {{ border-left:3px solid var(--accent); margin:1.2em 0; padding:.4em 1em; color:var(--muted); background:#f2f7f8; }}
code {{ font: 13px/1.4 Consolas, monospace; background:#eef3f4; padding:1px 4px; border-radius:3px; }}
pre {{ background:#0f1c20; color:#e8f1f2; padding:14px 16px; border-radius:6px; overflow:auto; }}
pre code {{ background:none; color:inherit; }}
table {{ border-collapse:collapse; width:100%; margin:1.2em 0; font:14px/1.45 'Segoe UI', Calibri, sans-serif; }}
th {{ background:#e8f1f2; text-align:left; }}
th, td {{ border:1px solid var(--rule); padding:6px 8px; vertical-align:top; }}
hr {{ border:0; border-top:1px solid var(--rule); margin:2em 0; }}
a {{ color:var(--accent); }}
.small {{ color:var(--muted); font-size:14px; }}
main {{ overflow-wrap:anywhere; }}
pre {{ white-space:pre-wrap; overflow-wrap:anywhere; }}
table {{ table-layout:fixed; }}
@page {{ size:A4; margin:16mm 14mm 17mm; }}
@media print {{
  body,main {{ background:white; margin:0; padding:0; box-shadow:none; }}
  main {{ max-width:none; }}
  body {{ font-size:10.5pt; line-height:1.38; }}
  h1 {{ font-size:20pt; }} h2 {{ font-size:15pt; margin-top:1.15em; }}
  h3,h4 {{ font-size:12pt; margin-top:1em; }}
  h1:not(:first-child) {{ break-before:page; }}
  h1,h2,h3,h4 {{ break-after:avoid; }}
  p {{ orphans:2; widows:2; }}
  table {{ font-size:8pt; line-height:1.25; }}
  th,td {{ padding:3pt; }} tr {{ break-inside:avoid; }}
  code,pre {{ font-size:0.94em; font-family:Consolas,'DejaVu Sans Mono','Cambria Math',monospace; }}
  pre {{ color:var(--ink); background:#f4f6f7; }}
}}
</style></head><body><main>
{body}
</main></body></html>
"""


def to_txt(text: str) -> str:
    out = []
    in_code = False
    for line in text.splitlines():
        if line.startswith("```"):
            in_code = not in_code
            continue
        if in_code:
            out.append("    " + line)
            continue
        if re.fullmatch(r'<a name="atlas-(?:part-i|appendix-[a-z]+)"></a>', line):
            continue
        line = re.sub(r"^- \[([^\]]+)\]\(#atlas-(?:part-i|appendix-[a-z]+)\)$", r"- \1", line)
        line = re.sub(r"^#{1,6}\s*", "", line)
        fragments = re.split(r"(`[^`\n]+`)", line)
        fragments[::2] = [re.sub(r"\*\*(.+?)\*\*", r"\1", x) for x in fragments[::2]]
        fragments[1::2] = [x[1:-1] for x in fragments[1::2]]
        line = "".join(fragments)
        # Table delimiters and the bars in e.g. |A| are both valid plain text.
        out.append(line)
    return "\n".join(out) + "\n"


def structure(text: str, version: str, date: str) -> dict:
    sections = []
    current = {"heading": "Preamble", "body": []}
    for line in text.splitlines():
        if line.startswith("# "):
            sections.append(current)
            current = {"heading": line[2:].strip(), "body": []}
        elif line.strip() == "---":
            continue
        else:
            current["body"].append(line)
    sections.append(current)
    sections = [s for s in sections if "".join(s["body"]).strip() or s["heading"] != "Preamble"]
    return {
        "meta": {"title": TITLE, "subtitle": SUBTITLE, "version": version, "date": date, "author": AUTHOR,
                 "status": "working white paper, not peer reviewed", "language": "en"},
        "sections": [{"heading": s["heading"], "body": "\n".join(s["body"]).strip()} for s in sections],
    }


def read_registers(source: Path):
    with (source / "FINDINGS.tsv").open(encoding="utf-8", newline="") as f:
        findings = list(csv.DictReader(f, delimiter="\t"))
    with (source / "BOUND_ZOO.csv").open(encoding="utf-8", newline="") as f:
        bounds = list(csv.DictReader(f))
    return findings, bounds


def write_csv(path: Path, rows: list[dict], fields: list[str]) -> None:
    with path.open("w", newline="", encoding="utf-8") as f:
        w = csv.DictWriter(f, fieldnames=fields, extrasaction="raise", lineterminator="\n")
        w.writeheader()
        w.writerows(rows)


def write_xml(path: Path, data: dict, findings: list[dict], bounds: list[dict]) -> None:
    root = ET.Element("erdos142atlas", attrib={k: data["meta"][k] for k in ("version", "date")})
    meta = ET.SubElement(root, "meta")
    for k, v in data["meta"].items():
        ET.SubElement(meta, k).text = str(v)
    secs = ET.SubElement(root, "sections")
    for s in data["sections"]:
        el = ET.SubElement(secs, "section")
        ET.SubElement(el, "heading").text = s["heading"]
        ET.SubElement(el, "body").text = s["body"]
    fs = ET.SubElement(root, "findings")
    for r in findings:
        el = ET.SubElement(fs, "finding", attrib={k: str(r.get(k, "")) for k in ("id", "class", "status", "label")})
        ET.SubElement(el, "text").text = r.get("finding", "")
        ET.SubElement(el, "evidence").text = r.get("evidence", "")
        ET.SubElement(el, "zone").text = r["zone"]
        ET.SubElement(el, "next").text = r["next"]
    bs = ET.SubElement(root, "bounds")
    for r in bounds:
        el = ET.SubElement(bs, "bound", attrib={k: str(r.get(k, "")) for k in ("id", "type", "label")})
        ET.SubElement(el, "object").text = r.get("object", "")
        ET.SubElement(el, "statement").text = r.get("bound", "")
        for field in ("author_year", "shape", "source"):
            ET.SubElement(el, field).text = r[field]
    tree = ET.ElementTree(root)
    ET.indent(tree, space="  ")
    path.write_bytes(ET.tostring(root, encoding="utf-8", xml_declaration=True))


XSD = """<?xml version="1.0" encoding="UTF-8"?>
<xs:schema xmlns:xs="http://www.w3.org/2001/XMLSchema" elementFormDefault="qualified">
  <xs:element name="erdos142atlas">
    <xs:complexType>
      <xs:sequence>
        <xs:element name="meta" type="xs:anyType"/>
        <xs:element name="sections">
          <xs:complexType><xs:sequence>
            <xs:element name="section" maxOccurs="unbounded">
              <xs:complexType><xs:sequence>
                <xs:element name="heading" type="xs:string"/>
                <xs:element name="body" type="xs:string"/>
              </xs:sequence></xs:complexType>
            </xs:element>
          </xs:sequence></xs:complexType>
        </xs:element>
        <xs:element name="findings">
          <xs:complexType><xs:sequence>
            <xs:element name="finding" maxOccurs="unbounded">
              <xs:complexType mixed="true">
                <xs:sequence>
                  <xs:element name="text" type="xs:string"/>
                  <xs:element name="evidence" type="xs:string"/>
                  <xs:element name="zone" type="xs:string"/>
                  <xs:element name="next" type="xs:string"/>
                </xs:sequence>
                <xs:attribute name="id" type="xs:string" use="required"/>
                <xs:attribute name="class" type="xs:string"/>
                <xs:attribute name="status" type="xs:string"/>
                <xs:attribute name="label" type="xs:string"/>
              </xs:complexType>
            </xs:element>
          </xs:sequence></xs:complexType>
        </xs:element>
        <xs:element name="bounds">
          <xs:complexType><xs:sequence>
            <xs:element name="bound" maxOccurs="unbounded">
              <xs:complexType mixed="true">
                <xs:sequence>
                  <xs:element name="object" type="xs:string"/>
                  <xs:element name="statement" type="xs:string"/>
                  <xs:element name="author_year" type="xs:string"/>
                  <xs:element name="shape" type="xs:string"/>
                  <xs:element name="source" type="xs:string"/>
                </xs:sequence>
                <xs:attribute name="id" type="xs:string" use="required"/>
                <xs:attribute name="type" type="xs:string"/>
                <xs:attribute name="label" type="xs:string"/>
              </xs:complexType>
            </xs:element>
          </xs:sequence></xs:complexType>
        </xs:element>
      </xs:sequence>
      <xs:attribute name="version" type="xs:string"/>
      <xs:attribute name="date" type="xs:string"/>
    </xs:complexType>
  </xs:element>
</xs:schema>
"""


def col_letter(n: int) -> str:
    s = ""
    n += 1
    while n:
        n, r = divmod(n - 1, 26)
        s = chr(65 + r) + s
    return s


def xl_escape(s: str) -> str:
    return html.escape(s, quote=False).replace("\r", " ")


def write_xlsx(path: Path, sheets: list[tuple[str, list[list]]]) -> None:
    ns = 'xmlns="http://schemas.openxmlformats.org/spreadsheetml/2006/main"'
    ct = ['<?xml version="1.0" encoding="UTF-8" standalone="yes"?>',
          '<Types xmlns="http://schemas.openxmlformats.org/package/2006/content-types">',
          '<Default Extension="rels" ContentType="application/vnd.openxmlformats-package.relationships+xml"/>',
          '<Default Extension="xml" ContentType="application/xml"/>',
          '<Override PartName="/xl/workbook.xml" ContentType="application/vnd.openxmlformats-officedocument.spreadsheetml.sheet.main+xml"/>']
    for i in range(len(sheets)):
        ct.append(f'<Override PartName="/xl/worksheets/sheet{i+1}.xml" ContentType="application/vnd.openxmlformats-officedocument.spreadsheetml.worksheet+xml"/>')
    ct.append('</Types>')
    rels = ('<?xml version="1.0" encoding="UTF-8" standalone="yes"?>'
            '<Relationships xmlns="http://schemas.openxmlformats.org/package/2006/relationships">'
            '<Relationship Id="rId1" Type="http://schemas.openxmlformats.org/officeDocument/2006/relationships/officeDocument" Target="xl/workbook.xml"/>'
            '</Relationships>')
    wb = [f'<?xml version="1.0" encoding="UTF-8" standalone="yes"?>', f'<workbook {ns}><sheets>']
    for i, (name, _) in enumerate(sheets):
        wb.append(f'<sheet name="{xl_escape(name[:31])}" sheetId="{i+1}" r:id="rId{i+1}" xmlns:r="http://schemas.openxmlformats.org/officeDocument/2006/relationships"/>')
    wb.append('</sheets></workbook>')
    wb_rels = ['<?xml version="1.0" encoding="UTF-8" standalone="yes"?>',
               '<Relationships xmlns="http://schemas.openxmlformats.org/package/2006/relationships">']
    for i in range(len(sheets)):
        wb_rels.append(f'<Relationship Id="rId{i+1}" Type="http://schemas.openxmlformats.org/officeDocument/2006/relationships/worksheet" Target="worksheets/sheet{i+1}.xml"/>')
    wb_rels.append('</Relationships>')

    def sheet_xml(rows):
        out = [f'<?xml version="1.0" encoding="UTF-8" standalone="yes"?>', f'<worksheet {ns}><sheetData>']
        for r, row in enumerate(rows, start=1):
            out.append(f'<row r="{r}">')
            for c, val in enumerate(row):
                ref = f"{col_letter(c)}{r}"
                if isinstance(val, (int, float)):
                    out.append(f'<c r="{ref}"><v>{val}</v></c>')
                else:
                    out.append(f'<c r="{ref}" t="inlineStr"><is><t xml:space="preserve">{xl_escape(str(val))}</t></is></c>')
            out.append('</row>')
        out.append('</sheetData></worksheet>')
        return "".join(out)

    # ZIP's stored method keeps identical XML identical across zlib versions.
    with zipfile.ZipFile(path, "w", zipfile.ZIP_STORED) as z:
        def member(name, content):
            info = zipfile.ZipInfo(name, date_time=(1980, 1, 1, 0, 0, 0))
            info.create_system = 0
            z.writestr(info, content)
        member("[Content_Types].xml", "".join(ct))
        member("_rels/.rels", rels)
        member("xl/workbook.xml", "".join(wb))
        member("xl/_rels/workbook.xml.rels", "".join(wb_rels))
        for i, (_, rows) in enumerate(sheets):
            member(f"xl/worksheets/sheet{i+1}.xml", sheet_xml(rows))



def math_sign_counts(text: str) -> Counter:
    """Recognize canonically equivalent Unicode signs, never discard math symbols.

    Chromium can map a single not-identical glyph to U+2261 + U+0338 in the
    PDF ToUnicode map. NFC restores U+2262; a missing overlay or a detached
    overlay still fails the sign-count guard.
    """
    return Counter(c for c in unicodedata.normalize("NFC", text)
                   if ord(c) > 127 and unicodedata.category(c) == "Sm")


class ContentAudit(HTMLParser):
    """Collect the hyperlinks and mathematical signs that must reach the printed pages."""
    def __init__(self):
        super().__init__()
        self.in_body = False
        self.links = set()
        self.fragments = set()
        self.signs = Counter()

    def handle_starttag(self, tag, attrs):
        if tag == "body":
            self.in_body = True
        if tag == "a":
            href = dict(attrs).get("href")
            if href:
                if href.startswith("#"):
                    self.fragments.add(href[1:])
                else:
                    self.links.add(href)

    def handle_endtag(self, tag):
        if tag == "body":
            self.in_body = False

    def handle_data(self, text):
        if self.in_body:
            self.signs.update(math_sign_counts(text))


def normalize_table_ids(writer) -> None:
    """Keep Chromium's accessible table-header references stable across print processes."""
    from pypdf.generic import ArrayObject, DictionaryObject, TextStringObject

    tree = writer.root_object.get("/StructTreeRoot")
    if tree is None:
        return
    seen = set()
    locations = []
    def collect(obj):
        obj = obj.get_object()
        if id(obj) in seen or not isinstance(obj, (ArrayObject, DictionaryObject)):
            return
        seen.add(id(obj))
        if isinstance(obj, ArrayObject):
            entries = enumerate(obj)
        else:
            entries = ((key, obj.raw_get(key)) for key in
                       ("/K", "/Kids", "/A", "/IDTree", "/Names", "/Limits", "/Headers", "/ID")
                       if key in obj)
        for key, child in entries:
            value = child.get_object()
            if isinstance(value, TextStringObject) and re.fullmatch(r"node[0-9]+", value):
                locations.append((obj, key, str(value)))
            else:
                collect(child)
    collect(tree)
    # Monotone renaming preserves the sort order of the tagged PDF's ID name tree.
    names = {old: TextStringObject(f"node{n:08d}")
             for n, old in enumerate(sorted({old for _, _, old in locations}), 1)}
    from pypdf.generic import NameObject
    for container, key, old in locations:
        container[NameObject(key) if isinstance(key, str) else key] = names[old]


def write_pdf(path: Path, rendered_html: str, chapters, date: str) -> None:
    """Print the same HTML as the reader sees, retaining Unicode math and portable links."""
    from pypdf import PdfReader, PdfWriter
    from pypdf.generic import Fit, NameObject, TextStringObject

    browsers = [
        os.environ.get("CHROME_BIN"), shutil.which("chromium"), shutil.which("chromium-browser"),
        shutil.which("google-chrome"), shutil.which("chrome"), shutil.which("msedge"),
        Path(os.environ.get("ProgramFiles", "C:/Program Files")) / "Google/Chrome/Application/chrome.exe",
        Path(os.environ.get("ProgramFiles(x86)", "C:/Program Files (x86)")) / "Microsoft/Edge/Application/msedge.exe",
        Path("/Applications/Google Chrome.app/Contents/MacOS/Google Chrome"),
    ]
    browser = next((str(p) for p in browsers if p and Path(p).is_file()), None)
    if not browser:
        raise RuntimeError("Set CHROME_BIN to an installed Chromium, Chrome, or Edge executable.")

    # Printing a local file can suppress file links or record the builder's absolute paths.
    # Give relative links a temporary HTTPS origin, then restore document-relative PDF URIs.
    marker = "https://atlas-links.invalid/"
    expected = ContentAudit()
    expected.feed(rendered_html)
    def portable(match):
        dest = html.unescape(match.group(1))
        if dest.startswith("#") or urlsplit(dest).scheme:
            return match.group(0)
        return 'href="' + marker + quote(dest, safe="") + '"'

    with tempfile.TemporaryDirectory(dir=path.parent, prefix="print-") as directory:
        temp = Path(directory)
        source, printed = temp / "atlas.html", temp / "atlas.pdf"
        source.write_text(re.sub(r'href="([^"]+)"', portable, rendered_html), encoding="utf-8")
        args = [browser, "--headless", "--disable-gpu", "--disable-extensions",
                "--no-first-run", "--no-default-browser-check", "--disable-background-networking",
                f"--user-data-dir={temp / 'profile'}", "--no-pdf-header-footer",
                f"--print-to-pdf={printed}", source.as_uri()]
        subprocess.run(args, check=True, capture_output=True, timeout=180,
                       env={**os.environ, **dict.fromkeys(("TMP", "TEMP", "TMPDIR"), str(temp))})
        reader = PdfReader(printed)
        if not reader.pages:
            raise ValueError("Browser produced an empty PDF.")
        signs = Counter()
        for page in reader.pages:
            signs.update(math_sign_counts(page.extract_text() or ""))
        if expected.signs - signs:
            raise ValueError(f"Mathematical signs lost in print: {expected.signs - signs}")
        writer = PdfWriter()
        writer.append(reader)
        destinations = {str(name).lstrip("/"): dest for name, dest in reader.named_destinations.items()}
        linked_chapters = [(anchor, title) for anchor, title in chapters if anchor in expected.fragments]
        if linked_chapters:
            writer.root_object.pop("/Outlines", None)
        for anchor, title in linked_chapters:
            if anchor not in destinations:
                raise ValueError(f"Chapter has no printed destination: {title}")
            destination = destinations[anchor]
            page = reader.get_destination_page_number(destination)
            writer.add_outline_item(title=title, page_number=page,
                                    fit=Fit(destination.typ, destination.dest_array[2:]))
        links = set()
        for page in writer.pages:
            for ref in page.get("/Annots", []):
                action = ref.get_object().get("/A")
                if action is None:
                    continue
                action = action.get_object()
                uri = action.get("/URI", "")
                if uri.startswith(marker):
                    uri = unquote(uri[len(marker):])
                    action[NameObject("/URI")] = TextStringObject(uri)
                if uri:
                    links.add(uri)
        if links != expected.links:
            raise ValueError(f"PDF links differ from HTML: {links ^ expected.links}")
        normalize_table_ids(writer)
        # Chromium's current clock otherwise changes the content digest on every run.
        metadata = dict(reader.metadata or {})
        for field in ("/CreationDate", "/ModDate"):
            metadata[field] = "D:" + date.replace("-", "") + "000000Z"
        writer.metadata = metadata
        for page in writer.pages:
            page.compress_content_streams(level=9)
        writer.compress_identical_objects(remove_duplicates=True, remove_unreferenced=True)
        with path.open("wb") as out:
            writer.write(out)

def sha256(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()



def cutoff_totals(addendum: str) -> tuple[list[int], int]:
    """Count (k, D) pairs from the consecutive ranges in the pinned frontier table."""
    # Raff and Zeilberger, arXiv:0907.2831v2, p. 2. Row D=5, column k=6 gives 22/30.
    printed = {3: 17, 4: 8, 5: 5, 6: 5}
    last = {}
    rows = re.findall(r"^\| ([3-6]) \| (\d+) \| (\d+) \| (\d+) \|", addendum, re.M)
    for cells in rows:
        k, previous, current, extra = map(int, cells)
        if k in last or previous != printed[k] or current - previous != extra:
            raise ValueError(f"Inconsistent frontier comparison for k={k}")
        last[k] = current
    if last.keys() != printed.keys():
        raise ValueError("Incomplete frontier comparison for k=3 through 6")
    return [last[k] for k in printed], sum(last.values()) - sum(printed.values())


def generate(directory: Path, snapshot: PaperSnapshot) -> None:
    changed = snapshot.drift(ROOT)
    if changed:
        raise ValueError(f"Publication inputs differ from {snapshot.commit}: {', '.join(changed)}")
    version = (snapshot.root / "VERSION").read_text(encoding="utf-8").strip()
    date = str(yaml.safe_load((snapshot.root / "CITATION.cff").read_text(encoding="utf-8"))["date-released"])
    appendices = json.loads((snapshot.root / "scripts/white_paper_sources.json").read_bytes())
    chapters = [("atlas-part-i", "Part I — The atlas")] + [
        ("atlas-" + heading.partition(" — ")[0].lower().replace(" ", "-"), heading)
        for _, heading in appendices
    ]
    findings, bounds = read_registers(snapshot.root)
    frontier = (snapshot.root / "papers/suite/FRONTIER-ADDENDUM.md").read_text(encoding="utf-8")
    cutoffs, extra = cutoff_totals(frontier)
    limits = ", ".join(map(str, cutoffs))
    text = build_text(snapshot, version, date, appendices, chapters, findings)
    rendered = md_to_html(text)
    def write(ext, content):
        (directory / f"ERDOS_142_ATLAS.{ext}").write_text(content, encoding="utf-8", newline="\n")

    write("md", text)
    write("html", rendered)
    write("txt", to_txt(text))

    data = structure(text, version, date)
    data["meta"]["source_commit"] = snapshot.commit
    data.update(findings=findings, bounds=bounds)
    write("json", json.dumps(data, indent=2, ensure_ascii=False))
    write("yaml", yaml.safe_dump(data, allow_unicode=True, sort_keys=False, width=120))
    write_csv(directory / "ERDOS_142_ATLAS.csv", findings, list(findings[0]))
    write_xml(directory / "ERDOS_142_ATLAS.xml", data, findings, bounds)
    write("xsd", XSD)

    def rows(records):
        fields = list(records[0])
        return [fields] + [[r[f] for f in fields] for r in records]
    meta_rows = [["key", "value"], *data["meta"].items()]
    section_rows = [["heading", "chars"]] + [[s["heading"], len(s["body"])] for s in data["sections"]]
    # An Excel text cell is limited to 32,767 characters.
    bodies = [["heading", "part", "text"]]
    for section in data["sections"]:
        body = section["body"]
        for i in range(0, len(body), 16000):
            bodies.append([section["heading"], 1 + i // 16000, body[i:i+16000]])
    write_xlsx(directory / "ERDOS_142_ATLAS.xlsx",
               [("Meta", meta_rows), ("Findings", rows(findings)), ("Bounds", rows(bounds)),
                ("Sections", section_rows), ("Section text", bodies)])
    write_pdf(directory / "ERDOS_142_ATLAS.pdf", rendered, chapters, date)
    files = sorted(directory.glob("ERDOS_142_ATLAS.*"))
    idx = ["# Erdős #142 white-paper pack", "",
           f"Version {version} · {date} · {len(findings)} findings and {len(bounds)} bounds.", "",
           f"Research input revision `{snapshot.commit}`.", "",
           f"The prose combines the current atlas and {len(appendices)} source appendices. Historical records are retained verbatim in the data exports. The exact bounded-difference tables reach cutoffs **{limits}** for progression lengths 3, 4, 5 and 6, respectively. This gives **{extra} additional entries** beyond Raff and Zeilberger’s 2009 printed table. A [period-89 construction and a finite exclusion](https://github.com/0thernes/erdos-142-atlas/blob/main/lab/dflow17/README.md) give density 58/89 for six terms at cutoff 11. The exclusion uses a computer search. Lean verifies the witness and the reduction to that search. The unrestricted asymptotic question remains open.", "",
           "[Frontier addendum](https://github.com/0thernes/erdos-142-atlas/blob/main/papers/suite/FRONTIER-ADDENDUM.md) · [Four-Pillar Gold Standard Preprint](https://github.com/0thernes/erdos-142-atlas/blob/main/papers/four-pillar-frontier/four_pillar_frontier.pdf) · [Exact Q6 6/13 Lean](https://github.com/0thernes/erdos-142-atlas/blob/main/lean/SA2ExactSixThirteenths.lean) · [D=69..84 Lean](https://github.com/0thernes/erdos-142-atlas/blob/main/lean/Cutoff69Plateau.lean)", "",
           "Earlier packs on 30 November 2026 included the initial export (cffba7a), the 280-finding/78-bound update (5c125d3) and the atlas section renumbering (49d6116). The row counts above refer to this build. [Findings source](https://github.com/0thernes/erdos-142-atlas/blob/main/FINDINGS.tsv) · [Bounds source](https://github.com/0thernes/erdos-142-atlas/blob/main/BOUND_ZOO.csv)", "",
           "| File | Bytes | SHA-256 (first 16) |", "|---|---:|---|"]
    for p in files:
        idx.append(f"| [{p.name}]({p.name}) | {p.stat().st_size:,} | `{sha256(p)[:16]}` |")
    idx += ["", "Markdown, HTML, PDF and plain text contain the paper. HTML and PDF retain mathematical signs and clickable citations. Source links resolve to GitHub when the pack is opened from disk.", "",
            "JSON, YAML and XML contain the meta record, section text, and every column of both registers. The XSD validates the XML structure. CSV mirrors the findings register. The workbook contains both full registers, metadata, a section index and chunked section text.", "",
            "Install the hash-locked publication requirements and set `CHROME_BIN` to a Chromium, Chrome or Edge executable if needed. With the research inputs committed, run `python scripts/build_white_paper.py --source-ref HEAD`. The verifier reads those inputs at the recorded revision. Add `--strict-current` to the verification command to require the live inputs to match. Link-check dates appear in `LINK_STATUS.tsv`."]
    index = "\n".join(idx).replace("0thernes/erdos-142-atlas/blob/main/", f"0thernes/erdos-142-atlas/blob/{snapshot.commit}/")
    (directory / "INDEX.md").write_text(index + "\n", encoding="utf-8", newline="\n")
    print(f"Built {len(files)} formats from {len(findings)} findings and {len(bounds)} bounds.")


@contextmanager
def edition_workspace():
    # Serialise the builder and finalizer. The OS releases the lock even after a crash.
    work = ROOT / ".tmp"
    work.mkdir(exist_ok=True)
    with (work / "white-paper.lock").open("a+b") as lock:
        lock.seek(0)
        try:
            if os.name == "nt":
                import msvcrt
                msvcrt.locking(lock.fileno(), msvcrt.LK_NBLCK, 1)
            else:
                import fcntl
                fcntl.flock(lock.fileno(), fcntl.LOCK_EX | fcntl.LOCK_NB)
        except OSError as exc:
            raise RuntimeError("Could not acquire the white-paper build lock. Retry after the other build finishes.") from exc
        with tempfile.TemporaryDirectory(dir=work, prefix="paper-") as directory:
            yield Path(directory)


def publish_pack(*, rebuild: bool, refresh_links: bool, source_ref: str = "HEAD") -> None:
    from finalize_white_paper import finalize

    with edition_workspace() as stage, ExitStack() as resources:
        distribution_root = ROOT
        if rebuild:
            snapshot = resources.enter_context(paper_snapshot(ROOT, source_ref))
            distribution_root = snapshot.root
            generate(stage, snapshot)
        else:
            for ext in ("md", "html", "pdf", "txt", "csv", "json", "xml", "xsd", "yaml", "xlsx"):
                shutil.copyfile(OUT / f"ERDOS_142_ATLAS.{ext}", stage / f"ERDOS_142_ATLAS.{ext}")
            shutil.copyfile(OUT / "INDEX.md", stage / "INDEX.md")
            meta = json.loads((stage / "ERDOS_142_ATLAS.json").read_bytes())["meta"]
            if "source_commit" in meta:
                snapshot = resources.enter_context(paper_snapshot(ROOT, meta["source_commit"], recorded=True))
                distribution_root = snapshot.root
        finalize(stage, source_root=distribution_root, cached_links=None if refresh_links else OUT / "LINK_STATUS.tsv")
        subprocess.run([sys.executable, "-B", str(ROOT / "scripts" / "verify_academic_pack.py"),
                        str(ROOT), "--pack", str(stage), "--require-zip"], cwd=ROOT, check=True)
        OUT.mkdir(exist_ok=True)
        publish(stage)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source-ref", default="HEAD", help="Reachable Git commit matching the checked-out research inputs")
    parser.add_argument("--refresh-links", action="store_true", help="Fetch current HTTP status for the listed sources.")
    args = parser.parse_args()
    publish_pack(rebuild=True, refresh_links=args.refresh_links, source_ref=args.source_ref)


def replace_file(source: Path, target: Path) -> None:
    # A Windows indexer or reader can briefly deny replacement of an otherwise writable file.
    for attempt in range(10):
        try:
            os.replace(source, target)
            return
        except PermissionError as err:
            if getattr(err, "winerror", None) not in (5, 32, 33) or attempt == 9:
                raise
            time.sleep(0.2 * (attempt + 1))


def publish(stage: Path) -> None:
    items = sorted(stage.iterdir(), key=lambda p: (p.name == "MANIFEST.sha256", p.name))
    unexpected = {p.name for p in OUT.iterdir() if p.is_file()} - {item.name for item in items}
    if unexpected:
        raise ValueError(f"Unexpected files in {OUT} would be absent from the manifest: {sorted(unexpected)}")
    backup = stage / "previous"
    backup.mkdir()
    changed = []
    try:
        for item in items:
            target = OUT / item.name
            if item.name == "README.md":
                if not target.is_file() or sha256(target) != sha256(item):
                    raise ValueError("The working white-paper/README.md differs from the edition's source. "
                                     "Publish in a checkout containing the matching reader's guide.")
                continue
            if target.is_file():
                if sha256(target) == sha256(item):
                    continue
                shutil.copy2(target, backup / item.name)
            replace_file(item, target)
            changed.append(target)
    except Exception:
        for target in reversed(changed):
            previous = backup / target.name
            if previous.exists():
                replace_file(previous, target)
            else:
                target.unlink()
        raise
if __name__ == "__main__":
    main()

