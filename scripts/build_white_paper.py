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
from contextlib import contextmanager
from html.parser import HTMLParser
from pathlib import Path
from urllib.parse import quote, unquote, urlsplit
from xml.etree import ElementTree as ET

sys.stdout.reconfigure(encoding="utf-8", errors="replace")

import markdown
import yaml

ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / "white-paper"

TITLE = "Erdős #142 — The Joint Fixed Point"
SUBTITLE = "A white paper on the asymptotic formula for r_k(N): three renormalisation flows, the defect exponent, and the 2026 certificate frontier"
VERSION = (ROOT / "VERSION").read_text(encoding="utf-8").strip()
DATE = str(yaml.safe_load((ROOT / "CITATION.cff").read_text(encoding="utf-8"))["date-released"])
AUTHOR = "Alexander S. Donahue (0thernes)"

APPENDICES = json.loads((ROOT / "scripts" / "white_paper_sources.json").read_text(encoding="utf-8"))


def strip_first_heading(text: str) -> str:
    lines = text.splitlines()
    while lines and (lines[0].startswith("# ") or not lines[0].strip()):
        lines.pop(0)
    return "\n".join(lines).lstrip()


def load(path: str) -> str:
    return (ROOT / path).read_text(encoding="utf-8")


def source_links(text: str, parent: str = ".") -> str:
    """Resolve each chapter's relative links before moving it into the export."""
    parts = re.split(r"(^```[^\n]*\n[\s\S]*?^```[ \t]*$|`[^`\n]+`)", text, flags=re.M)
    def inline(match):
        link, target, bare = match.groups()
        if bare:
            return "<" + bare + ">"
        dest = target.strip("<>")
        if dest.startswith(("#", "/")) or urlsplit(dest).scheme:
            return match.group(0)
        parsed = urlsplit(dest)
        path = posixpath.normpath(posixpath.join(parent, unquote(parsed.path)))
        if not (ROOT / path).exists():
            raise ValueError(f"Broken local source link: {dest}")
        suffix = ("?" + parsed.query if parsed.query else "") + ("#" + parsed.fragment if parsed.fragment else "")
        kind = "tree" if (ROOT / path).is_dir() else "blob"
        return link + f"(https://github.com/0thernes/erdos-142-atlas/{kind}/main/" + quote(path, safe="/:@~") + suffix + ")"
    pattern = r"(\[[^\]\n]+\])\((<[^>\n]+>|[^()\s]+)\)|(?<![<(])\b(https?://[^\s<>|)]+(?<![.,;:]))"
    parts[::2] = [re.sub(pattern, inline, part) for part in parts[::2]]
    return "".join(parts)


ABSTRACT = """Erdős #142 asks for an explicit asymptotic formula for `r_k(N)`, the largest size of a subset of `[1,N]` containing no nonconstant `k`-term arithmetic progression. The problem remains open and carries a $10,000 prize. This paper records the published bounds and recent preprint claims alongside reproducible certificates for finite interval and bounded-difference problems.

The clean coordinate is the defect `G_k(N) = log(N/r_k(N))`, with `r_k(N) = N exp(-G_k(N))`. For `k = 3` the stated preprint and construction bounds give `1/6 <= liminf log G_3/loglog N <= limsup log G_3/loglog N <= 1/2`: Raghavan's preprint supplies the lower bound on the defect exponent and the construction supplies the upper bound, now improved by 555tery's kernel-checked coefficient `2 sqrt(ln(250/73)) = 2.219010...`. The 1/9 frontier of Bloom–Sisask 2023 is superseded. Kelley–Meka's bound already rules out the fixed-log-power shape (T2) for `k = 3`. The local Lean audit checks the general little-o exclusion. [Proof and inputs](seats/astra-formula-audit.md)

The paper organises three different parameters: `N` (density increment), `D` (bounded common differences, Raff–Zeilberger), and `k` (the digital staircase `1/ceil(log_2 k)`). The `D`-flow is computable. We report exact certificates `beta_3(D) = 6/19` for `D = 13..18`, and the Neon 4 Rust/C++ result `beta_3(D) = 8/27` exactly for `D = 19..26`, which settles the previously open `D = 19` value. We prove and verify the state-space identity `|states(beta_3(D))| = I_3(2D)` (the number of three-term-progression-free subsets of `[2D]`) for triples, `D = 1..19`, by three independent implementations; the state count describes computational cost. The density comparison follows separately from the block and padding inequalities. The strict-prefix method now gives exact `beta_3(D)` for `D = 27..38` (`2/7`, `8/29`, `10/37`, `10/39`) and exact density `3/13` for every cutoff from 39 through 51. At cutoff 52 the density lies between 14/65 and 11/48 inclusive, so the plateau ends at 51. [Cutoff-52 bounds](docs/research/SCIENTIFIC_REVIEW.md#what-can-be-said-at-cutoff-52) For five-term progressions a finite interval certificate and a period-25 construction give exact bounded-difference density 16/25 at cutoffs 7 through 24. At cutoff 25 a separate finite inequality gives density at most 5/8, strictly below 16/25. [Five-term plateau](lab/atlas_review_20261130/k5-cutoff7.md) · [Proof of the strict drop](lab/atlas_review_20261130/k5-cutoff25.md) In the unrestricted problem the iterated density limits in `N,k` are 0 and 1 in opposite orders. [Cutoff-27 certificate](lab/astra_cyclic27/README.md) · [Order of limits](seats/astra-diagonal-limits.md) The D-flow is a **local shadow**, not a rescaled copy: at `D = 12` the `56/177` extremizer contains a step-13 triple, while the best AP-free density at any period `p >= 13` is `6/19`; the margin `2/3363` is the Roth escape, so a D-flow numeric is not an independent witness for an N-flow conjecture even though the sandwich locks the values up to `k/(k-1)`.

For five-term progressions an integer certificate gives `25 f_{5,D}(n) <= 16n+96` for every interval length and every cutoff from 7 through 24. A 16-point period-25 construction attains limiting density `16/25`, and a 19-site interval attains the additive constant 96. The cyclic construction has prior art. Priority of the cutoff-seven upper bound is unverified. [Proof, computation and prior work](lab/atlas_review_20261130/k5-cutoff7.md)

For the interval problem with three-term progressions, the full first Sherali–Adams lift has optimum `4N/7` for every `N >= 11`. Requiring its augmented moment matrix to be positive semidefinite gives a relaxation with optimum `W(N)` and limiting density `lim W(N)/N = 1/2`. Dash gave the feasible value `N/2` in 2001. The present window argument proves `W(N) <= (N+L-1)(L+1)/(2L)` for all positive integers `N,L`. Taking `L` near the square root of `N` yields `W(N) <= N/2 + O(sqrt(N))`. A separate constant-moment construction gives `W(N) >= N/2 + N/(2q)` for `N >= 7` (`q` the least odd integer above `(N-1)/2`), hence `liminf (W(N)-N/2) >= 1`; the 15-site interval is `25/3 <= W(15) <= 433/51`. The exact finite optimum over nonuniform moments remains open in general. The linear round-two relaxation crosses below half density exactly at lengths 17 and above. Two direct 26-site certificates give objective upper bounds of 12353687/1000000 and 123372457/10000000. Subadditivity applied to the stronger bound gives a limiting density at most 9490189/20000000 = 0.47450945. [26-site dual](grok-dossier/tsotchke-lab/sa_r2/sa_round2_cert_grok_N26.json) · [Independent 26-site dual](lab/atlas_review_20261130/sa_N26.json) · [Block argument](lab/atlas_review_20261130/SA_BLOCKS.md) The Boolean order-two moment model has a 23-site rational upper bound below 0.403162 per site and crosses below one half exactly at interval lengths 17 and above. The exact two limiting optima are open. [Degree-four proof](lab/astra_lasserre2/README.md) · [Exact linear-lift certificates](lab/astra_sa_blocks/README.md) · [Dash, Chapter 6, equation (6.5)](https://repository.rice.edu/bitstreams/8b85d465-00ba-442e-859b-da064efdc7bb/download#page=87) · [Window proof and finite witness](seats/astra-psd-windows.md)

The two first lifts have equal optima at exactly the interval lengths 1 through 14. At 15 sites a rational certificate gives a semidefinite optimum at most 433/51, while the linear optimum is 60/7. Seven consecutive upper certificates propagate strict separation to every larger interval. [Finite separation certificates](lab/astra_psd_onset/README.md)

The finite-value audit reconstructed all 312 historical nontrivial upper-bound formulas using an independent encoder. Its proof identifies the meaning of every auxiliary-variable clause, and the resulting DIMACS files match the recorded SHA-256 hashes. All 312 historical proof traces were independently regenerated, hash-matched and verified, and the 326 lower witnesses passed direct checks. The four finite ranges end at 77, 67, 102 and 80 sites for progression lengths three through six. [Per-case trace register](lab/astra_audit/trace-replay.tsv) · [Encoding proof and checker](lab/astra_audit/encoding-proof.md)

The paper also records the local-maximum game, in which committing to a locally optimal half excluded the global optimum in 9 of 50 cases. Its entropy section examines `log_2 I_k(N) = Theta(r_k(N))` and the Pollard–Codex manuscript's claim of sharpness on a set of logarithmic density one. Other sections treat the saturation dual, the naive linear relaxation, the elementary-properties countermodel, and the vacuity of the unrestricted formal statement. The explicit patch in `lean/Erdos142Patched.lean` restricts the question to `3 <= k`; its answer is admitted. The accompanying Lean core checks named auxiliary theorems. The appendices and accompanying register files preserve bounds, findings, research lenses, portals and programs. The asymptotic formula remains open. Appendix J maps the 27 repositories owned by the two Tsotchke accounts. Appendix R identifies three additional repositories in the broader public membership inventory. Across lengths 20 through 40 the annealer baseline reached the exact maximum at 19 of 21 lengths. Two further deterministic seed schedules reached it in 59 of 63 and 80 of 84 trials, respectively. At length 30 each schedule had only one successful seed. The observed proportions describe those runs. The closest Lee–Yang zero fits `N^-0.627` over the exact rows. [Three-seed runs](lab/tsotchke_fit/seed_sweep_full.json) · [Four-seed runs and witnesses](lab/tsotchke_fit/range_seed_control.json)
"""


def build_text() -> str:
    atlas = strip_first_heading(load("ATLAS.md"))
    parts = [
        f"# {TITLE}",
        f"### {SUBTITLE}",
        "",
        f"**Author:** {AUTHOR}  ",
        f"**Version:** {VERSION} · **Date:** {DATE}  ",
        "**Distribution:** Original atlas material is available under Apache-2.0. Sequence data from The Online Encyclopedia of Integer Sequences and adaptations retain CC BY-SA 4.0. [OEIS](https://oeis.org/) · [Source and third-party terms](NOTICE)  ",
        "**Status:** working white paper, not peer reviewed; Erdős #142 remains open  ",
        "**AI disclosure:** an AI system (OpenCode Go — GLM 5.3 Abliterated Max) drafted this text, the tables and the computations under the owner's direction; the model seats Astra 6.2, Fable 5.2/Opus 5.5, Neon 4, MiniMax 3.1 Pro and Grok 4.7/Composer 3.0 contributed the reports cited in Appendix C. No human has checked every argument.",
        "",
        "## Abstract",
        "",
        ABSTRACT,
        "",
        "## Contents",
        "",
        "- Part I — The atlas (sections 0–16)",
        *[f"- {heading}" for _, heading in APPENDICES],
        "",
        "---",
        "",
        "## Part I — The atlas",
        "",
        atlas,
        "",
        "---",
        "",
    ]
    parts = [source_links("\n".join(parts))]
    for path, heading in APPENDICES:
        body = load(path)
        body = re.sub(r"^# .*\n", "", body, count=1)
        parts.append(f"# {heading}")
        parts.append("")
        parts.append(source_links(body.strip(), posixpath.dirname(path)))
        parts.append("")
        parts.append("---")
        parts.append("")
    return "\n".join(parts)


def md_to_html(text: str) -> str:
    body = markdown.markdown(text, extensions=["tables", "fenced_code", "toc", "sane_lists"])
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
        line = re.sub(r"^#{1,6}\s*", "", line)
        fragments = re.split(r"(`[^`\n]+`)", line)
        fragments[::2] = [re.sub(r"\*\*(.+?)\*\*", r"\1", x) for x in fragments[::2]]
        fragments[1::2] = [x[1:-1] for x in fragments[1::2]]
        line = "".join(fragments)
        # Table delimiters and the bars in e.g. |A| are both valid plain text.
        out.append(line)
    return "\n".join(out) + "\n"


def structure(text: str) -> dict:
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
        "meta": {"title": TITLE, "subtitle": SUBTITLE, "version": VERSION, "date": DATE, "author": AUTHOR,
                 "status": "working white paper, not peer reviewed", "language": "en"},
        "sections": [{"heading": s["heading"], "body": "\n".join(s["body"]).strip()} for s in sections],
    }


def read_registers():
    with (ROOT / "FINDINGS.tsv").open(encoding="utf-8", newline="") as f:
        findings = list(csv.DictReader(f, delimiter="\t"))
    with (ROOT / "BOUND_ZOO.csv").open(encoding="utf-8", newline="") as f:
        bounds = list(csv.DictReader(f))
    return findings, bounds


def write_csv(path: Path, rows: list[dict], fields: list[str]) -> None:
    with path.open("w", newline="", encoding="utf-8") as f:
        w = csv.DictWriter(f, fieldnames=fields, extrasaction="raise", lineterminator="\n")
        w.writeheader()
        w.writerows(rows)


def write_xml(path: Path, data: dict, findings: list[dict], bounds: list[dict]) -> None:
    root = ET.Element("erdos142atlas", attrib={"version": VERSION, "date": DATE})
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



class ContentAudit(HTMLParser):
    """Collect the hyperlinks and mathematical signs that must reach the printed pages."""
    def __init__(self):
        super().__init__()
        self.in_body = False
        self.links = set()
        self.signs = Counter()

    def handle_starttag(self, tag, attrs):
        if tag == "body":
            self.in_body = True
        if tag == "a":
            href = dict(attrs).get("href")
            if href and not href.startswith("#"):
                self.links.add(href)

    def handle_endtag(self, tag):
        if tag == "body":
            self.in_body = False

    def handle_data(self, text):
        if self.in_body:
            self.signs.update(c for c in text if ord(c) > 127 and unicodedata.category(c) == "Sm")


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


def write_pdf(path: Path, rendered_html: str) -> None:
    """Print the same HTML as the reader sees, retaining Unicode math and portable links."""
    from pypdf import PdfReader, PdfWriter
    from pypdf.generic import NameObject, TextStringObject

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
        signs = Counter(c for page in reader.pages for c in (page.extract_text() or "")
                        if c in expected.signs)
        if expected.signs - signs:
            raise ValueError(f"Mathematical signs lost in print: {expected.signs - signs}")
        writer = PdfWriter(clone_from=reader)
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
            metadata[field] = "D:" + DATE.replace("-", "") + "000000Z"
        writer.metadata = metadata
        with path.open("wb") as out:
            writer.write(out)

def sha256(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()



def generate(directory: Path) -> None:
    text = build_text()
    rendered = md_to_html(text)
    def write(ext, content):
        (directory / f"ERDOS_142_ATLAS.{ext}").write_text(content, encoding="utf-8", newline="\n")

    write("md", text)
    write("html", rendered)
    write("txt", to_txt(text))

    data = structure(text)
    findings, bounds = read_registers()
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
    write_pdf(directory / "ERDOS_142_ATLAS.pdf", rendered)
    files = sorted(directory.glob("ERDOS_142_ATLAS.*"))
    idx = ["# Erdős #142 white-paper pack", "",
           f"Version {VERSION} · {DATE} · {len(findings)} findings and {len(bounds)} bounds.", "",
           f"The prose combines the current atlas and {len(APPENDICES)} source appendices. Historical records are retained verbatim in the data exports. At cutoff 27, the earlier upper bounds 517/1746, 16/55 and 25/86 remain valid. The exact scalar-relaxation optimum is 25/86. A later exact proof gives 2/7 at 27 and 3/13 throughout 39–51. [Latest proof](https://github.com/0thernes/erdos-142-atlas/blob/main/lab/astra_prefix_crosscheck/cutoff39.md) [Scalar and conditioned certificates](https://github.com/0thernes/erdos-142-atlas/blob/main/lab/astra_multilag/README.md)", "",
           "Earlier packs on 30 November 2026 included the initial export (cffba7a), the 280-finding/78-bound update (5c125d3) and the atlas section renumbering (49d6116). The row counts above refer to this build. [Findings source](https://github.com/0thernes/erdos-142-atlas/blob/main/FINDINGS.tsv) · [Bounds source](https://github.com/0thernes/erdos-142-atlas/blob/main/BOUND_ZOO.csv)", "",
           "| File | Bytes | SHA-256 (first 16) |", "|---|---:|---|"]
    for p in files:
        idx.append(f"| [{p.name}]({p.name}) | {p.stat().st_size:,} | `{sha256(p)[:16]}` |")
    idx += ["", "Markdown, HTML, PDF and plain text contain the paper. HTML and PDF retain mathematical signs and clickable citations. Source links resolve to GitHub when the pack is opened from disk.", "",
            "JSON, YAML and XML contain the meta record, section text, and every column of both registers. The XSD validates the XML structure. CSV mirrors the findings register. The workbook contains both full registers, metadata, a section index and chunked section text.", "",
            "Install dependencies with `python -m pip install -r requirements.txt` and set `CHROME_BIN` to the Chromium, Chrome or Edge executable if necessary. Run `python scripts/build_white_paper.py` from the repository root to render all ten formats, assemble the ZIP and verify the edition before publication. Add `--refresh-links` to recheck external URLs. The link-status file records each observation date."]
    (directory / "INDEX.md").write_text("\n".join(idx) + "\n", encoding="utf-8", newline="\n")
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


def publish_pack(*, rebuild: bool, refresh_links: bool) -> None:
    from finalize_white_paper import finalize

    with edition_workspace() as stage:
        if rebuild:
            generate(stage)
        else:
            for ext in ("md", "html", "pdf", "txt", "csv", "json", "xml", "xsd", "yaml", "xlsx"):
                shutil.copyfile(OUT / f"ERDOS_142_ATLAS.{ext}", stage / f"ERDOS_142_ATLAS.{ext}")
            shutil.copyfile(OUT / "INDEX.md", stage / "INDEX.md")
        finalize(stage, cached_links=None if refresh_links else OUT / "LINK_STATUS.tsv")
        subprocess.run([sys.executable, "-B", str(ROOT / "scripts" / "verify_academic_pack.py"),
                        str(ROOT), "--pack", str(stage), "--require-zip"], cwd=ROOT, check=True)
        OUT.mkdir(exist_ok=True)
        publish(stage)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--refresh-links", action="store_true", help="Fetch current HTTP status for the listed sources.")
    args = parser.parse_args()
    publish_pack(rebuild=True, refresh_links=args.refresh_links)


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

