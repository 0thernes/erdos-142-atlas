#!/usr/bin/env python3
"""Build the white-paper pack in the I:/White Papers multi-format standard.

Outputs (white-paper/):
  ERDOS_142_ATLAS.md  .html  .pdf  .txt
  ERDOS_142_ATLAS.csv .json .xml .xsd .yaml .xlsx
  INDEX.md  MANIFEST.sha256

The prose paper is ATLAS.md + the live appendices; the data formats export the
findings/bounds/sections registers so the pack is both readable and machine-checkable.
"""
from __future__ import annotations

import csv
import hashlib
import html
import json
import re
import sys
import zipfile
from pathlib import Path
from xml.etree import ElementTree as ET

sys.stdout.reconfigure(encoding="utf-8", errors="replace")

import markdown
import yaml

ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / "white-paper"
OUT.mkdir(exist_ok=True)

TITLE = "Erdős #142 — The Joint Fixed Point"
SUBTITLE = "A white paper on the asymptotic formula for r_k(N): three renormalisation flows, the defect exponent, and the 2026 certificate frontier"
VERSION = "0.2.0"
DATE = "2026-11-30"
AUTHOR = "Alexander S. Donahue (0thernes)"

APPENDICES = [
    ("HYPOTHESES.md", "Appendix A — Hypotheses (T1–T5, O-C1, D1/D2, E1, S1, N1/N2)"),
    ("PROGRAMS.md", "Appendix B — Programs and value of information"),
    ("CROSS_MODEL.md", "Appendix C — Cross-model register and the state-space identity"),
    ("FORMALIZATION.md", "Appendix D — Formalisation audit and the P10 Lean artifact"),
    ("MYTHS.md", "Appendix E — Myths and corrections"),
    ("DEDUPE.md", "Appendix F — Corecursive deduplication"),
    ("SELF_MODEL.md", "Appendix G — The self-model"),
    ("SOURCES.md", "Appendix H — Source spine"),
]


def strip_first_heading(text: str) -> str:
    lines = text.splitlines()
    while lines and (lines[0].startswith("# ") or not lines[0].strip()):
        lines.pop(0)
    return "\n".join(lines).lstrip()


def load(path: str) -> str:
    return (ROOT / path).read_text(encoding="utf-8")


ABSTRACT = f"""Erdős #142 asks for an explicit asymptotic formula for `r_k(N)`, the largest size of a subset of `[1,N]` containing no nonconstant `k`-term arithmetic progression; the prize is $10,000 and the problem is open. This paper records the 2026 state of the art, corrects it, and adds a working certificate frontier.

The clean coordinate is the defect `G_k(N) = log(N/r_k(N))`, with `r_k(N) = N exp(-G_k(N))`. For `k = 3` the published bounds give `1/6 <= liminf log G_3/loglog N <= limsup log G_3/loglog N <= 1/2`: Raghavan's preprint supplies the lower bound on the defect exponent and the construction supplies the upper bound, now improved by 555tery's kernel-checked coefficient `2 sqrt(ln(250/73)) = 2.219010...`. The 1/9 frontier of Bloom–Sisask 2023 is superseded. Astra's kernel-checked audit refutes the fixed-log-power shape (T2) as a ratio-one formula for `k = 3`.

The paper organises three different parameters: `N` (density increment), `D` (bounded common differences, Raff–Zeilberger), and `k` (the digital staircase `1/ceil(log_2 k)`). The `D`-flow is computable. We report exact certificates `beta_3(D) = 6/19` for `D = 13..18`, and the Neon 4 Rust/C++ result `beta_3(D) = 8/27` exactly for `D = 19..26`, which settles the previously open `D = 19` value. We prove and verify the state-space identity `|states(beta_k(D))| = I_k(2D)` (the number of `k`-AP-free subsets of `[2D]`) for `k = 3`, `D = 1..19`, by three independent implementations; the state count describes computational cost. The density comparison follows separately from the block and padding inequalities. At cutoff 27 a conditioned certificate gives `2/7 <= beta_3(27) <= 384/1321`. In the unrestricted problem the iterated density limits in `N,k` are 0 and 1 in opposite orders. The D-flow is a **local shadow**, not a rescaled copy: at `D = 12` the `56/177` extremizer contains a step-13 triple, while the best AP-free density at any period `p >= 13` is `6/19`; the margin `2/3363` is the Roth escape, so a D-flow numeric is not an independent witness for an N-flow conjecture even though the sandwich locks the values up to `k/(k-1)`.

The paper also records: the local-maximum game (committing to a locally optimal half can permanently exclude the global optimum; 9 of 50 cases), the entropy bridge (`log_2 I_k(N) = Theta(r_k(N))`; sharp on a log-density-one set), the saturation dual, the naive-LP no-go, the elementary-properties countermodel, the vacuous-formal-statement theorem, and a kernel-checked `3 <= k`-aware patch (`lean/Erdos142Patched.lean`) with an axiom audit. The appendices and companion register files preserve bounds, findings, research lenses, portals, and programs. Nothing here is a solution; the atlas is the map of the answer's absence.
"""


def build_text() -> str:
    atlas = strip_first_heading(load("ATLAS.md"))
    parts = [
        f"# {TITLE}",
        f"### {SUBTITLE}",
        "",
        f"**Author:** {AUTHOR}  ",
        f"**Version:** {VERSION} · **Date:** {DATE}  ",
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
        "- Appendix A — Hypotheses",
        "- Appendix B — Programs",
        "- Appendix C — Cross-model register and the state-space identity",
        "- Appendix D — Formalisation audit and the P10 Lean artifact",
        "- Appendix E — Myths and corrections",
        "- Appendix F — Corecursive deduplication",
        "- Appendix G — The self-model",
        "- Appendix H — Source spine",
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
    for path, heading in APPENDICES:
        body = load(path)
        body = re.sub(r"^# .*\n", "", body, count=1)
        parts.append(f"# {heading}")
        parts.append("")
        parts.append(body.strip())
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
        line = re.sub(r"\*\*(.+?)\*\*", r"\1", line)
        line = re.sub(r"\*(.+?)\*", r"\1", line)
        line = line.replace("`", "")
        if line.strip().startswith("|"):
            line = re.sub(r"\|", " ", line)
            line = re.sub(r"-{2,}", "--", line)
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
        w = csv.DictWriter(f, fieldnames=fields, extrasaction="ignore")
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
    bs = ET.SubElement(root, "bounds")
    for r in bounds:
        el = ET.SubElement(bs, "bound", attrib={k: str(r.get(k, "")) for k in ("id", "type", "label")})
        ET.SubElement(el, "object").text = r.get("object", "")
        ET.SubElement(el, "statement").text = r.get("bound", "")
    tree = ET.ElementTree(root)
    ET.indent(tree, space="  ")
    tree.write(path, encoding="utf-8", xml_declaration=True)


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

    with zipfile.ZipFile(path, "w", zipfile.ZIP_DEFLATED) as z:
        z.writestr("[Content_Types].xml", "".join(ct))
        z.writestr("_rels/.rels", rels)
        z.writestr("xl/workbook.xml", "".join(wb))
        z.writestr("xl/_rels/workbook.xml.rels", "".join(wb_rels))
        for i, (_, rows) in enumerate(sheets):
            z.writestr(f"xl/worksheets/sheet{i+1}.xml", sheet_xml(rows))


PDF_TRANS = str.maketrans({
    "⌈": "ceil(", "⌉": ")", "⌊": "floor(", "⌋": ")", "─": "-", "▶": ">",
    "≪": "<<", "⊆": "subset", "⇒": "=>", "⇐": "<=", "→": "->", "←": "<-",
    "↔": "<->", "≍": "~", "≈": "~", "≡": "==", "∈": "in", "∉": "notin",
    "∀": "forall", "∃": "exists", "∧": "and", "∨": "or", "¬": "not",
    "∞": "inf", "√": "sqrt", "∑": "sum", "∏": "prod", "∫": "int",
    "≤": "<=", "≥": ">=", "≠": "!=", "±": "+-", "×": "x", "÷": "/",
})


def write_pdf(path: Path, text: str) -> None:
    text = text.translate(PDF_TRANS)
    from fpdf import FPDF
    pdf = FPDF(format="A4")
    pdf.set_auto_page_break(auto=True, margin=16)
    font_dir = Path(r"C:\Windows\Fonts")
    regular = font_dir / "segoeui.ttf"
    bold = font_dir / "segoeuib.ttf"
    italic = font_dir / "segoeuii.ttf"
    if regular.exists():
        pdf.add_font("Segoe", "", str(regular))
        if bold.exists():
            pdf.add_font("Segoe", "B", str(bold))
        if italic.exists():
            pdf.add_font("Segoe", "I", str(italic))
        family = "Segoe"
    else:
        family = "Helvetica"
    pdf.add_page()
    pdf.set_font(family, "B", 19)
    pdf.multi_cell(0, 9, "Erdős #142 — The Joint Fixed Point", new_x="LMARGIN", new_y="NEXT")
    pdf.set_font(family, "", 9.5)
    pdf.set_text_color(80, 100, 110)
    pdf.multi_cell(0, 5, f"{SUBTITLE}\n{AUTHOR} · v{VERSION} · {DATE} · working paper, not peer reviewed", new_x="LMARGIN", new_y="NEXT")
    pdf.set_text_color(20, 30, 35)
    for line in text.splitlines():
        if not line.strip():
            pdf.ln(2)
            continue
        if line.startswith("# "):
            pdf.add_page()
            pdf.set_font(family, "B", 16)
            pdf.multi_cell(0, 8, line[2:].strip(), new_x="LMARGIN", new_y="NEXT")
            pdf.set_font(family, "", 10)
        elif line.startswith("## "):
            pdf.ln(2)
            pdf.set_font(family, "B", 13)
            pdf.multi_cell(0, 6.5, line[3:].strip(), new_x="LMARGIN", new_y="NEXT")
            pdf.set_font(family, "", 10)
        elif line.startswith("### "):
            pdf.set_font(family, "B", 11)
            pdf.multi_cell(0, 5.5, line[4:].strip(), new_x="LMARGIN", new_y="NEXT")
            pdf.set_font(family, "", 10)
        elif line.strip().startswith("|"):
            pdf.set_font(family, "", 7.0)
            pdf.multi_cell(0, 3.6, line.strip(), new_x="LMARGIN", new_y="NEXT")
            pdf.set_font(family, "", 10)
        elif line.startswith("```"):
            continue
        else:
            clean = re.sub(r"\*\*(.+?)\*\*", r"\1", line).replace("`", "")
            pdf.multi_cell(0, 4.8, clean, new_x="LMARGIN", new_y="NEXT")
    pdf.output(str(path))


def sha256(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def main() -> None:
    text = build_text()
    (OUT / "ERDOS_142_ATLAS.md").write_text(text, encoding="utf-8")
    (OUT / "ERDOS_142_ATLAS.html").write_text(md_to_html(text), encoding="utf-8")
    (OUT / "ERDOS_142_ATLAS.txt").write_text(to_txt(text), encoding="utf-8")

    data = structure(text)
    findings, bounds = read_registers()
    data["findings"] = findings
    data["bounds"] = bounds
    (OUT / "ERDOS_142_ATLAS.json").write_text(json.dumps(data, indent=2, ensure_ascii=False), encoding="utf-8")
    (OUT / "ERDOS_142_ATLAS.yaml").write_text(yaml.safe_dump(data, allow_unicode=True, sort_keys=False, width=120), encoding="utf-8")
    write_csv(OUT / "ERDOS_142_ATLAS.csv", findings, ["id", "class", "zone", "finding", "evidence", "next", "status", "label"])
    write_xml(OUT / "ERDOS_142_ATLAS.xml", data, findings, bounds)
    (OUT / "ERDOS_142_ATLAS.xsd").write_text(XSD, encoding="utf-8")

    meta_rows = [["key", "value"]] + [[k, v] for k, v in data["meta"].items()]
    finding_rows = [["id", "class", "zone", "finding", "evidence", "status", "label"]] + [
        [r.get("id", ""), r.get("class", ""), r.get("zone", ""), r.get("finding", ""), r.get("evidence", ""), r.get("status", ""), r.get("label", "")] for r in findings]
    bound_rows = [["id", "object", "bound", "author_year", "type", "label"]] + [
        [r.get("id", ""), r.get("object", ""), r.get("bound", ""), r.get("author_year", ""), r.get("type", ""), r.get("label", "")] for r in bounds]
    section_rows = [["heading", "chars"]] + [[s["heading"], len(s["body"])] for s in data["sections"]]
    write_xlsx(OUT / "ERDOS_142_ATLAS.xlsx", [("Meta", meta_rows), ("Findings", finding_rows), ("Bounds", bound_rows), ("Sections", section_rows)])

    try:
        write_pdf(OUT / "ERDOS_142_ATLAS.pdf", text)
        pdf_status = "ok"
    except Exception as exc:  # pragma: no cover
        pdf_status = f"failed: {type(exc).__name__}"
        print("PDF:", pdf_status)

    files = sorted(p for p in OUT.iterdir() if p.is_file() and p.name not in {"MANIFEST.sha256", "INDEX.md"})
    idx = ["# INDEX — Erdős #142 white-paper pack", "",
           f"Version {VERSION} · {DATE} · built from the live registers (`FINDINGS.tsv` {len(findings)} rows; `BOUND_ZOO.csv` {len(bounds)} rows).", "",
           "| File | Bytes | SHA-256 (first 16) |", "|---|---:|---|"]
    for p in files:
        idx.append(f"| `{p.name}` | {p.stat().st_size:,} | `{sha256(p)[:16]}` |")
    idx += ["", "PDF status: " + pdf_status, "",
            "The `.md` is the source of truth; `.html` is rendered; `.pdf` is typeset; `.txt` is plain text;",
            "`.json/.yaml/.xml/.xsd/.csv/.xlsx` are the machine-readable registers (sections, findings, and bounds)."]
    (OUT / "INDEX.md").write_text("\n".join(idx) + "\n", encoding="utf-8")

    manifest = []
    for p in sorted(OUT.iterdir()):
        if p.is_file() and p.name != "MANIFEST.sha256":
            manifest.append(f"{sha256(p)}  {p.name}")
    (OUT / "MANIFEST.sha256").write_text("\n".join(manifest) + "\n", encoding="utf-8")
    print(json.dumps({"pack": str(OUT), "files": len(manifest), "pdf": pdf_status,
                      "findings": len(findings), "bounds": len(bounds)}, indent=2))


if __name__ == "__main__":
    main()

