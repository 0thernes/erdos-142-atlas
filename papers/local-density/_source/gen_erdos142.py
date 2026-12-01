"""Build the Erdos #142 white-paper pack from the repository's editable local-density manuscript.

One source of truth: the Markdown white paper.  This parser turns it into a document
model, then emits the standard formats (md, html, json, yaml, xml, csv, xlsx, txt) plus a
LaTeX-rendered PDF via Tectonic, the TeX input and an XML schema. Run finalize_erdos142.py to create the ZIP and integrity manifests.

Usage:
    WP_OUT="/path/to/out" WP_SRC_MD="/path/to/paper.md" python gen_erdos142.py
"""
from __future__ import annotations

import csv
import hashlib
import html as htmlmod
import json
import os
import re
import shutil
import subprocess
import xml.etree.ElementTree as ET
from datetime import datetime, timezone
from pathlib import Path

import yaml
from openpyxl import Workbook
from openpyxl.styles import Alignment, Font, PatternFill

BT = chr(96)
CODE_RE = re.compile(BT + "([^" + BT + "]+)" + BT)
BOLD_RE = re.compile(r"\*\*([^*]+)\*\*")
ITAL_RE = re.compile(r"(?<!\*)\*([^*]+)\*(?!\*)")
LINK_RE = re.compile(r"\[([^\]]+)\]\(([^)]+)\)")

BASE = "ERDOS_142_WHITE_PAPER"
HERE = Path(__file__).resolve().parent
OUT = Path(os.environ.get("WP_OUT", str(HERE.parent))).resolve()
SRC_MD = Path(os.environ.get("WP_SRC_MD", str(HERE / "ERDOS_142_LOCAL_DENSITY.md")))


def parse_markdown(md: str) -> dict:
    lines = md.splitlines()
    doc = {"title": "", "blocks": []}
    i = 0
    para: list[str] = []
    section: dict | None = None
    table: list[list[str]] = []
    in_code = False
    code: list[str] = []
    code_lang = ""

    def flush_para():
        nonlocal para
        if para:
            text = " ".join(x.strip() for x in para).strip()
            if text:
                (section or doc)["blocks"].append({"type": "Paragraph", "text": text})
            para = []

    def flush_table():
        nonlocal table
        if table:
            rows = [r for r in table if not all(set(c) <= set("-: ") for c in r)]
            if rows:
                (section or doc)["blocks"].append(
                    {"type": "Table", "columns": rows[0], "rows": rows[1:]})
            table = []

    while i < len(lines):
        line = lines[i]
        if line.strip().startswith("~~~"):
            if in_code:
                (section or doc)["blocks"].append(
                    {"type": "Code", "lang": code_lang, "text": chr(10).join(code)})
                code = []
                in_code = False
            else:
                flush_para()
                flush_table()
                in_code = True
                code_lang = line.strip().lstrip("~").strip()
            i += 1
            continue
        if in_code:
            code.append(line)
            i += 1
            continue
        if line.startswith("#"):
            flush_para()
            flush_table()
            level = len(line) - len(line.lstrip("#"))
            heading = line[level:].strip()
            if level == 1:
                doc["title"] = heading
            else:
                section = {"type": "Section", "level": level, "heading": heading, "blocks": []}
                doc["blocks"].append(section)
            i += 1
            continue
        if line.strip().startswith("|"):
            flush_para()
            table.append([c.strip() for c in line.strip().strip("|").split("|")])
            i += 1
            continue
        if not line.strip():
            flush_para()
            flush_table()
            i += 1
            continue
        if line.startswith(">"):
            flush_para()
            flush_table()
            quote = [line.lstrip(">").strip()]
            i += 1
            while i < len(lines) and lines[i].startswith(">"):
                quote.append(lines[i].lstrip(">").strip())
                i += 1
            (section or doc)["blocks"].append({"type": "Quote", "text": " ".join(q for q in quote if q)})
            continue
        if re.match(r"^\s*[-*]\s+", line):
            flush_para()
            flush_table()
            items = []
            while i < len(lines) and re.match(r"^\s*[-*]\s+", lines[i]):
                items.append(re.sub(r"^\s*[-*]\s+", "", lines[i]).strip())
                i += 1
            (section or doc)["blocks"].append({"type": "List", "items": items})
            continue
        para.append(line)
        i += 1
    flush_para()
    flush_table()
    return doc


def html_inline(text: str) -> str:
    out = htmlmod.escape(text)
    out = CODE_RE.sub(r"<code>\1</code>", out)
    out = BOLD_RE.sub(r"<strong>\1</strong>", out)
    out = ITAL_RE.sub(r"<em>\1</em>", out)
    out = LINK_RE.sub(r'<a href="\2">\1</a>', out)
    return out


CSS = """
body{font:16px/1.6 -apple-system,Segoe UI,Roboto,Helvetica,Arial,sans-serif;max-width:60em;margin:2em auto;padding:0 1.2em;color:#1a1a1a}
h1{font-size:2em;border-bottom:3px solid #222;padding-bottom:.3em}
h2{font-size:1.5em;border-bottom:1px solid #bbb;padding-bottom:.2em;margin-top:2em}
h3{font-size:1.2em;margin-top:1.6em}
table{border-collapse:collapse;width:100%;margin:1em 0;font-size:.88em}
th,td{border:1px solid #bbb;padding:.4em .6em;text-align:left;vertical-align:top}
th{background:#eef1f5}
code{background:#f2f3f5;padding:.1em .3em;border-radius:3px;font-size:.9em}
pre{background:#f6f7f9;border:1px solid #ddd;padding:.8em;overflow-x:auto;font-size:.85em}
blockquote{border-left:4px solid #bbb;margin:1em 0;padding:.2em 1em;color:#444}
li{margin:.25em 0}
nav.toc{border:1px solid #ddd;background:#fafbfc;padding:.8em 1em;margin:1.2em 0}
nav.toc ul{list-style:none;padding-left:0;margin:.3em 0}
nav.toc li{margin:.15em 0}
.meta{color:#555;font-size:.9em;border:1px solid #ddd;padding:.8em;background:#fafbfc}
@media print{body{max-width:none}a{color:#000;text-decoration:none}}
"""


def render_html_block(b: dict) -> str:
    t = b["type"]
    if t == "Paragraph":
        return "<p>" + html_inline(b["text"]) + "</p>"
    if t == "Quote":
        return "<blockquote>" + html_inline(b["text"]) + "</blockquote>"
    if t == "List":
        return "<ul>" + "".join("<li>" + html_inline(x) + "</li>" for x in b["items"]) + "</ul>"
    if t == "Code":
        return "<pre><code>" + htmlmod.escape(b["text"]) + "</code></pre>"
    if t == "Table":
        h = "<tr>" + "".join("<th>" + html_inline(c) + "</th>" for c in b["columns"]) + "</tr>"
        body = "".join("<tr>" + "".join("<td>" + html_inline(c) + "</td>" for c in r) + "</tr>"
                       for r in b["rows"])
        return "<table>" + h + body + "</table>"
    return ""


def slug(text: str) -> str:
    s = re.sub(r"[^a-zA-Z0-9]+", "-", text).strip("-").lower()
    return "sec-" + s[:70]


def render_html(doc: dict, meta: dict) -> str:
    parts = ["<!DOCTYPE html>", '<html lang="en">', "<head>", '<meta charset="utf-8">',
             "<title>" + htmlmod.escape(doc["title"]) + "</title>", "<style>" + CSS + "</style>",
             "</head>", "<body>",
             "<h1>" + html_inline(doc["title"]) + "</h1>",
             '<div class="meta">' + "<br>".join(
                 "<b>" + htmlmod.escape(k) + ":</b> " + html_inline(str(v))
                 for k, v in meta.items()) + "</div>"]
    toc = [b for b in doc["blocks"] if b["type"] == "Section"]
    if toc:
        parts.append("<nav class=\"toc\"><b>Contents</b><ul>")
        for b in toc:
            parts.append('<li style="margin-left:%dpx"><a href="#%s">%s</a></li>'
                         % ((b["level"] - 2) * 16, slug(b["heading"]), html_inline(b["heading"])))
        parts.append("</ul></nav>")
    for block in doc["blocks"]:
        if block["type"] == "Section":
            parts.append("<h%d id=\"%s\">%s</h%d>" % (block["level"], slug(block["heading"]),
                                                        html_inline(block["heading"]), block["level"]))
            for b in block["blocks"]:
                parts.append(render_html_block(b))
        else:
            parts.append(render_html_block(block))
    parts.append("</body></html>")
    return chr(10).join(parts)


def render_txt(doc: dict) -> str:
    out = [doc["title"], "=" * len(doc["title"]), ""]
    for block in doc["blocks"]:
        if block["type"] != "Section":
            continue
        out.append("")
        out.append("#" * block["level"] + " " + block["heading"])
        out.append("")
        for b in block["blocks"]:
            if b["type"] == "Paragraph":
                out.append(b["text"])
                out.append("")
            elif b["type"] == "Quote":
                out.append("> " + b["text"])
                out.append("")
            elif b["type"] == "List":
                out.extend("- " + x for x in b["items"])
                out.append("")
            elif b["type"] == "Code":
                out.append(b["text"])
                out.append("")
            elif b["type"] == "Table":
                cols = b["columns"]
                out.append(" | ".join(cols))
                out.append("-" * 3 * len(cols))
                for r in b["rows"]:
                    out.append(" | ".join(r))
                out.append("")
    return chr(10).join(out)


def render_csv(doc: dict) -> None:
    with (OUT / (BASE + ".csv")).open("w", encoding="utf-8", newline="") as fh:
        w = csv.writer(fh, lineterminator="\n")
        w.writerow(["section", "kind", "columns", "row"])
        stack = [(doc["title"], doc["blocks"])]
        while stack:
            title, blocks = stack.pop(0)
            for b in blocks:
                if b["type"] == "Section":
                    stack.append((b["heading"], b["blocks"]))
                elif b["type"] == "Table":
                    for r in b["rows"]:
                        w.writerow([title, "table", " | ".join(b["columns"]), " | ".join(r)])
                elif b["type"] == "Paragraph":
                    w.writerow([title, "paragraph", "", b["text"]])


def render_xlsx(doc: dict, meta: dict) -> None:
    wb = Workbook()
    ws = wb.active
    ws.title = "Overview"
    ws["A1"] = doc["title"]
    ws["A1"].font = Font(bold=True, size=14)
    r = 3
    for k, v in meta.items():
        ws.cell(row=r, column=1, value=k).font = Font(bold=True)
        ws.cell(row=r, column=2, value=str(v))
        r += 1
    ws.column_dimensions["A"].width = 22
    ws.column_dimensions["B"].width = 110
    ti = 1
    for block in doc["blocks"]:
        if block["type"] != "Section":
            continue
        tables = [b for b in block["blocks"] if b["type"] == "Table"]
        if not tables:
            continue
        ti += 1
        sheet = wb.create_sheet(("T%02d " % ti) + block["heading"][:24])
        sheet["A1"] = block["heading"]
        sheet["A1"].font = Font(bold=True, size=12)
        row = 3
        for t in tables:
            for ci, c in enumerate(t["columns"], start=1):
                cell = sheet.cell(row=row, column=ci, value=c)
                cell.font = Font(bold=True)
                cell.fill = PatternFill("solid", fgColor="EEF1F5")
                cell.alignment = Alignment(wrap_text=True, vertical="top")
            row += 1
            for r_ in t["rows"]:
                for ci, c in enumerate(r_, start=1):
                    sheet.cell(row=row, column=ci, value=c).alignment = Alignment(wrap_text=True, vertical="top")
                row += 1
            row += 1
        for ci in range(1, 8):
            sheet.column_dimensions[chr(64 + ci)].width = 34
    wb.save(OUT / (BASE + ".xlsx"))


def render_xml(doc: dict, meta: dict) -> str:
    root = ET.Element("whitepaper", id="erdos142")
    ET.SubElement(root, "title").text = doc["title"]
    for k, v in meta.items():
        ET.SubElement(root, k).text = str(v)
    stack = [(doc, root)]
    while stack:
        node, parent = stack.pop(0)
        for b in node["blocks"]:
            if b["type"] == "Section":
                se = ET.SubElement(parent, "section", level=str(b["level"]))
                ET.SubElement(se, "heading").text = b["heading"]
                stack.append((b, se))
            elif b["type"] == "Table":
                te = ET.SubElement(parent, "table")
                for c in b["columns"]:
                    ET.SubElement(te, "column").text = c
                for r in b["rows"]:
                    re_ = ET.SubElement(te, "row")
                    for c in r:
                        ET.SubElement(re_, "cell").text = c
            elif b["type"] == "Paragraph":
                ET.SubElement(parent, "paragraph").text = b["text"]
            elif b["type"] == "Quote":
                ET.SubElement(parent, "quote").text = b["text"]
            elif b["type"] == "List":
                le = ET.SubElement(parent, "list")
                for it in b["items"]:
                    ET.SubElement(le, "item").text = it
            elif b["type"] == "Code":
                ce = ET.SubElement(parent, "code")
                ce.text = b["text"]
    ET.indent(root, space="  ")
    return ET.tostring(root, encoding="unicode")


def tex_escape(s: str) -> str:
    # Protect URLs from the text escaping pass, and display their short labels.
    pieces = []
    offset = 0
    replacements = {"&": r"\&", "%": r"\%", "$": r"\$", "#": r"\#",
                    "_": r"\_", "{": r"\{", "}": r"\}", "~": r"\textasciitilde{}",
                    "^": r"\textasciicircum{}", "\\": r"\textbackslash{}"}
    def inline(value):
        escaped = "".join(replacements.get(c, c) for c in value)
        return BOLD_RE.sub(r"\\textbf{\1}", escaped)
    for match in LINK_RE.finditer(s):
        pieces.append(inline(s[offset:match.start()]))
        pieces.append(r"\href{" + match[2] + "}{" + inline(match[1]) + "}")
        offset = match.end()
    pieces.append(inline(s[offset:]))
    return "".join(pieces)


def render_pdf(doc: dict, meta: dict, tex_path: Path) -> tuple[bool, str]:
    L = ["\\documentclass[10pt]{article}",
         "\\usepackage[margin=0.9in]{geometry}",
         "\\usepackage{fontspec}",
         "\\setmainfont{Cambria}",
         "\\usepackage{longtable,booktabs,array}",
         "\\usepackage[colorlinks=true,urlcolor=blue]{hyperref}",
         "\\setlength{\\emergencystretch}{2em}",
         "\\begin{document}",
         "\\title{" + tex_escape(doc["title"]) + "}",
         "\\author{Alexander Stephen Donahue (0thernes) }",
         "\\date{" + meta["date"] + "}",
         "\\maketitle",
         "\\noindent\\textbf{Metadata}\\par\\smallskip"]
    for k, v in meta.items():
        if k == "date":
            continue
        L.append("\\noindent\\textbf{" + tex_escape(str(k)) + "}: " + tex_escape(str(v)) + "\\par")
    L.append("\\bigskip")

    def emit(blocks):
        for b in blocks:
            if b["type"] == "Section":
                L.append("\\section*{" + tex_escape(b["heading"]) + "}")
                emit(b["blocks"])
            elif b["type"] == "Paragraph":
                L.append(tex_escape(b["text"]) + "\\par")
            elif b["type"] == "Quote":
                L.append("\\begin{quote}" + tex_escape(b["text"]) + "\\end{quote}")
            elif b["type"] == "List":
                L.append("\\begin{itemize}")
                for it in b["items"]:
                    L.append("\\item " + tex_escape(it))
                L.append("\\end{itemize}")
            elif b["type"] == "Code":
                L.append("\\begin{verbatim}")
                L.append(b["text"])
                L.append("\\end{verbatim}")
            elif b["type"] == "Table":
                ncol = len(b["columns"])
                width = round(0.89 / ncol, 3)
                column = r">{\raggedright\arraybackslash}p{" + str(width) + r"\textwidth}"
                L.append(r"\begin{longtable}{" + column * ncol + "}")
                L.append("\\toprule")
                L.append(" & ".join("\\textbf{" + tex_escape(c) + "}" for c in b["columns"]) + " \\\\")
                L.append(r"\midrule\endhead")
                for r in b["rows"]:
                    L.append(" & ".join(tex_escape(c) for c in r) + " \\\\")
                L.append("\\bottomrule")
                L.append("\\end{longtable}")

    emit(doc["blocks"])
    L.append("\\end{document}")
    tex_path.write_text(chr(10).join(L), encoding="utf-8", newline="\n")
    tectonic = os.environ.get("TECTONIC_BIN") or shutil.which("tectonic") or str(Path.home() / ".local" / "bin" / "tectonic.exe")
    if not Path(tectonic).exists():
        return False, "tectonic not found"
    res = subprocess.run([tectonic, "-X", "compile", tex_path.name, "--outdir", str(tex_path.parent)],
                         cwd=tex_path.parent, capture_output=True, text=True)
    pdf = tex_path.parent / (tex_path.stem + ".pdf")
    if res.returncode != 0 or not pdf.exists():
        return False, (res.stdout + res.stderr)[-900:]
    pdf.replace(OUT / (BASE + ".pdf"))
    tex_path.replace(OUT / (BASE + ".tex"))
    return True, "ok"


def sha256(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


XSD = """<?xml version="1.0" encoding="UTF-8"?>
<xs:schema xmlns:xs="http://www.w3.org/2001/XMLSchema">
  <xs:element name="whitepaper">
    <xs:complexType>
      <xs:sequence>
        <xs:element name="title" type="xs:string"/>
        <xs:element name="author" type="xs:string"/>
        <xs:element name="orcid" type="xs:string"/>
        <xs:element name="ai_assistance" type="xs:string"/>
        <xs:element name="problem" type="xs:string"/>
        <xs:element name="status" type="xs:string"/>
        <xs:element name="repository" type="xs:string"/>
        <xs:element name="date" type="xs:string"/>
        <xs:element name="licence" type="xs:string"/>
        <xs:choice minOccurs="0" maxOccurs="unbounded">
          <xs:element name="section">
            <xs:complexType>
              <xs:sequence>
                <xs:element name="heading" type="xs:string"/>
                <xs:choice minOccurs="0" maxOccurs="unbounded">
                  <xs:element name="paragraph" type="xs:string"/>
                  <xs:element name="quote" type="xs:string"/>
                  <xs:element name="code" type="xs:string"/>
                  <xs:element name="list">
                    <xs:complexType>
                      <xs:sequence>
                        <xs:element name="item" type="xs:string" minOccurs="0" maxOccurs="unbounded"/>
                      </xs:sequence>
                    </xs:complexType>
                  </xs:element>
                  <xs:element name="table">
                    <xs:complexType>
                      <xs:sequence>
                        <xs:element name="column" type="xs:string" minOccurs="0" maxOccurs="unbounded"/>
                        <xs:element name="row" minOccurs="0" maxOccurs="unbounded">
                          <xs:complexType>
                            <xs:sequence>
                              <xs:element name="cell" type="xs:string" minOccurs="0" maxOccurs="unbounded"/>
                            </xs:sequence>
                          </xs:complexType>
                        </xs:element>
                      </xs:sequence>
                    </xs:complexType>
                  </xs:element>
                </xs:choice>
              </xs:sequence>
              <xs:attribute name="level" type="xs:string" use="optional"/>
            </xs:complexType>
          </xs:element>
          <xs:element name="paragraph" type="xs:string"/>
          <xs:element name="quote" type="xs:string"/>
          <xs:element name="code" type="xs:string"/>
          <xs:element name="list">
            <xs:complexType>
              <xs:sequence>
                <xs:element name="item" type="xs:string" minOccurs="0" maxOccurs="unbounded"/>
              </xs:sequence>
            </xs:complexType>
          </xs:element>
          <xs:element name="table">
            <xs:complexType>
              <xs:sequence>
                <xs:element name="column" type="xs:string" minOccurs="0" maxOccurs="unbounded"/>
                <xs:element name="row" minOccurs="0" maxOccurs="unbounded">
                  <xs:complexType>
                    <xs:sequence>
                      <xs:element name="cell" type="xs:string" minOccurs="0" maxOccurs="unbounded"/>
                    </xs:sequence>
                  </xs:complexType>
                </xs:element>
              </xs:sequence>
            </xs:complexType>
          </xs:element>
        </xs:choice>
      </xs:sequence>
      <xs:attribute name="id" type="xs:string" use="optional"/>
    </xs:complexType>
  </xs:element>
</xs:schema>
"""


def main() -> None:
    OUT.mkdir(parents=True, exist_ok=True)
    md = SRC_MD.read_text(encoding="utf-8")
    doc = parse_markdown(md)
    meta = {
        "author": "Alexander Stephen Donahue (0thernes), Independent Researcher, Spokane, WA, USA",
        "orcid": "0009-0006-8168-9648",
        "ai_assistance": "Edition one: MiniMax Code (MCode). Edition two: credited atlas contributors and Astra review.",
        "problem": "Erdos Problem #142 - asymptotic formula for r_k(N) (OPEN, 10000 USD prize)",
        "status": "Open. Edition 2.1 documents local exact results, finite certificates and research boundaries.",
        "repository": "https://github.com/0thernes/erdos-142-atlas",
        "date": "2026-11-30",
        "licence": "Apache-2.0 (project-authored work). Quoted OEIS sequence data: CC BY-SA 4.0.",
    }
    (OUT / (BASE + ".md")).write_text(md, encoding="utf-8", newline="")
    (OUT / (BASE + ".html")).write_text(render_html(doc, meta), encoding="utf-8", newline="")
    payload = {"meta": meta, "title": doc["title"], "blocks": doc["blocks"]}
    (OUT / (BASE + ".json")).write_text(json.dumps(payload, indent=1, ensure_ascii=False), encoding="utf-8", newline="")
    (OUT / (BASE + ".yaml")).write_text(yaml.safe_dump(payload, allow_unicode=True, sort_keys=False, width=1000), encoding="utf-8", newline="")
    (OUT / (BASE + ".xml")).write_text(render_xml(doc, meta), encoding="utf-8", newline="")
    (OUT / (BASE + ".txt")).write_text(render_txt(doc), encoding="utf-8", newline="")
    render_csv(doc)
    render_xlsx(doc, meta)
    (OUT / (BASE + ".xsd")).write_text(XSD, encoding="utf-8", newline="")
    ok, msg = render_pdf(doc, meta, OUT / "_build.tex")
    if not ok:
        raise RuntimeError(msg)
    print("PDF: ok")
    for p in sorted(OUT.glob(BASE + ".*")):
        if p.suffix == ".zip":
            continue
        print("  %-46s %9d B  %s" % (p.name, p.stat().st_size, sha256(p)[:16]))


if __name__ == "__main__":
    main()
