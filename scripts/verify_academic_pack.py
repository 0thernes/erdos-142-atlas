#!/usr/bin/env python3
"""Read-only audit of the Erdős #142 white-paper publication.

Run python scripts/verify_academic_pack.py PATH_TO_CHECKOUT [--pack PATH_TO_SSD_EDITION]
[--require-zip]. Requires Python 3.9+, PyYAML, pypdf, and lxml.
Every comparison is evaluated without relying on the paper generator.
An optional --receipt FILE writes JSON outside the inspected pack.
"""
import argparse
import csv
import hashlib
import json
from pathlib import Path
import posixpath
import re
import sys
import unicodedata
from zipfile import ZipFile

import yaml
from lxml import etree
from pypdf import PdfReader


STEM = "ERDOS_142_ATLAS"
FORMATS = {"md", "txt", "html", "pdf", "csv", "json", "xml", "xsd", "yaml", "xlsx"}
CHAPTERS = {
    "SCIENTIFIC_REVIEW.md": ("A density theorem for every interval", "A failure of log-concavity beyond the published triangle"),
    "ECOSYSTEM.md": ("exhaustively enumerating ordinary subsets", "An independent executable test that caught a false prediction"),
    "RESEARCH_PROVENANCE.md": ("Authorship metadata alone cannot establish independence", "The selection favored smaller cases"),
}


def require(test, message):
    if not test:
        raise ValueError(message)


def compare(actual, expected, label):
    if isinstance(actual, list) and isinstance(expected, list):
        require(len(actual) == len(expected), f"{label}: {len(actual)} versus {len(expected)} rows")
        for i, (a, e) in enumerate(zip(actual, expected), start=1):
            if a != e:
                raise ValueError(f"{label}, row {i} differs")
    else:
        require(actual == expected, f"{label} differs")


def digest(data):
    return hashlib.sha256(data).hexdigest()


def table(path, delimiter=","):
    with path.open(encoding="utf-8-sig", newline="") as src:
        reader = csv.DictReader(src, delimiter=delimiter)
        fields = reader.fieldnames
        rows = list(reader)
    require(fields and len(fields) == len(set(fields)), f"Missing or duplicate header in {path.name}")
    require(all(None not in r and None not in r.values() for r in rows), f"Ragged data in {path.name}")
    return fields, rows


def manifest(pack):
    files = {p.name for p in pack.iterdir() if p.is_file()}
    required = {f"{STEM}.{ext}" for ext in FORMATS} | {"INDEX.md", "MANIFEST.sha256"}
    require(required <= files, f"Missing pack files: {required - files}")
    entries = {}
    for line in (pack / "MANIFEST.sha256").read_text(encoding="utf-8-sig").splitlines():
        if not line.strip() or line.startswith("#"):
            continue
        m = re.fullmatch(r"([0-9a-fA-F]{64})[ \t]+\*?([^/\\]+)", line)
        require(m is not None, "Invalid inner manifest line")
        expected, name = m.groups()
        require(name not in entries, f"Duplicate inner manifest entry {name}")
        entries[name] = expected.lower()
    expected_names = files - {"MANIFEST.sha256"}
    compare(set(entries), expected_names, "Inner manifest membership")
    for name, expected in entries.items():
        compare(digest((pack / name).read_bytes()), expected, f"Inner SHA-256 for {name}")
    return len(entries)


def zip_check(pack, mandatory):
    archive = pack / f"{STEM}.zip"
    if not archive.is_file():
        require(not mandatory, "Final ZIP is required and missing")
        return None
    expected = {p.name for p in pack.iterdir() if p.is_file() and p.name not in {archive.name, "MANIFEST.sha256"}}
    with ZipFile(archive) as z:
        names = z.namelist()
        require(len(names) == len(set(names)), "Duplicate ZIP member")
        compare(set(names), expected, "ZIP membership")
        for name in sorted(expected):
            compare(z.read(name), (pack / name).read_bytes(), f"Uncompressed ZIP bytes for {name}")
    return len(expected)


def md_sections(text):
    output = []
    heading, body = "Preamble", []
    for line in text.splitlines():
        if line.startswith("# "):
            if heading != "Preamble" or "".join(body).strip():
                output.append({"heading": heading, "body": "\n".join(body).strip()})
            heading, body = line[2:].strip(), []
        elif line.strip() != "---":
            body.append(line)
    if heading != "Preamble" or "".join(body).strip():
        output.append({"heading": heading, "body": "\n".join(body).strip()})
    return output


def visible_source(text):
    # Chapter assembly relocates local link destinations and can bracket bare URLs.
    clean = re.sub(r"(\[[^\]\n]+\])\((?:<[^>\n]+>|[^()\s]+)\)", r"\1", text)
    clean = re.sub(r"<(https?://[^\s<>]+)>", r"\1", clean)
    return "\n".join(line for line in clean.strip().splitlines() if line.strip() != "---").strip()


def folded(text):
    # Different PDF fonts and line wraps split words or use ligature glyphs.
    return "".join(c for c in unicodedata.normalize("NFKD", text).casefold() if c.isalnum())


def xml_data(path, schema, canonical):
    parser = etree.XMLParser(resolve_entities=False, no_network=True)
    doc = etree.parse(str(path), parser)
    etree.XMLSchema(etree.parse(str(schema), parser)).assertValid(doc)
    root = doc.getroot()
    for field in ("version", "date"):
        compare(root.get(field), canonical["meta"][field], f"XML root {field}")
    compare({c.tag: c.text or "" for c in root.find("meta")}, canonical["meta"], "XML metadata")
    result = {}
    for group, aliases in (("sections", {}), ("findings", {"text": "finding"}), ("bounds", {"statement": "bound"})):
        rows = []
        for node in root.find(group):
            row = dict(node.attrib)
            for field in node:
                key = aliases.get(field.tag, field.tag)
                require(key not in row, f"Duplicate XML field {key}")
                row[key] = field.text or ""
            rows.append(row)
        result[group] = rows
        compare(rows, canonical[group], "XML " + group)


def xlsx_sheets(path):
    ns = {"s": "http://schemas.openxmlformats.org/spreadsheetml/2006/main"}
    rel_id = "{http://schemas.openxmlformats.org/officeDocument/2006/relationships}id"
    with ZipFile(path) as z:
        book = etree.fromstring(z.read("xl/workbook.xml"))
        rel = etree.fromstring(z.read("xl/_rels/workbook.xml.rels"))
        paths = {r.get("Id"): r.get("Target") for r in rel}
        out = {}
        for sheet in book.xpath("//s:sheet", namespaces=ns):
            name = sheet.get("name")
            require(name not in out, "Duplicate workbook sheet")
            target = paths[sheet.get(rel_id)]
            member = target.lstrip("/") if target.startswith("/") else posixpath.normpath(posixpath.join("xl", target))
            doc = etree.fromstring(z.read(member))
            rows = []
            for row in doc.xpath("//s:sheetData/s:row", namespaces=ns):
                require(int(row.get("r")) == len(rows) + 1, f"Nonconsecutive rows in {name}")
                values = []
                for cell in row:
                    ref = re.fullmatch(r"([A-Z]+)([0-9]+)", cell.get("r") or "")
                    require(ref is not None and int(ref[2]) == len(rows) + 1, "Invalid workbook cell reference")
                    col = 0
                    for letter in ref[1]:
                        col = col * 26 + ord(letter) - ord("A") + 1
                    require(col == len(values) + 1, "Missing or repeated workbook column")
                    if cell.get("t") == "inlineStr":
                        values.append("".join(cell.xpath(".//s:t/text()", namespaces=ns)))
                    else:
                        value = cell.find("s:v", namespaces=ns)
                        require(value is not None and cell.get("t") in (None, "n"), "Unexpected workbook cell type")
                        values.append(int(value.text))
                rows.append(values)
            out[name] = rows
    return out


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkout", type=Path, help="Source tree containing the registers and docs/research")
    parser.add_argument("--pack", type=Path, help="Pack directory, defaults to checkout/white-paper")
    parser.add_argument("--require-zip", action="store_true", help="Reject an edition without its final ZIP")
    parser.add_argument("--receipt", type=Path, help="Optional output JSON outside the inspected paper pack")
    args = parser.parse_args()
    repo = args.checkout.resolve()
    pack = (args.pack or repo / "white-paper").resolve()
    if args.receipt:
        require(not args.receipt.resolve().is_relative_to(pack), "Write the receipt outside the inspected pack")
    checks, details = {}, {}
    def record(label, fn):
        try:
            result = fn()
            checks[label] = "pass"
            return result
        except Exception as exc:
            checks[label] = f"FAIL: {type(exc).__name__}: {exc}"
            return None
    def file(ext):
        return pack / f"{STEM}.{ext}"

    details["inner_manifest_entries"] = record("inner_sha256", lambda: manifest(pack))
    details["zip_members"] = record("zip_payload", lambda: zip_check(pack, args.require_zip))
    try:
        fh, findings = table(repo / "FINDINGS.tsv", "\t")
        bh, bounds = table(repo / "BOUND_ZOO.csv")
        raw = file("md").read_text(encoding="utf-8")
        sections = md_sections(raw)
        canonical = json.loads(file("json").read_bytes())
        details.update(findings=len(findings), bounds=len(bounds), sections=len(sections), version=canonical["meta"]["version"])
        record("source_data_to_json_findings", lambda: compare(canonical["findings"], findings, "JSON findings"))
        record("source_data_to_json_bounds", lambda: compare(canonical["bounds"], bounds, "JSON bounds"))
        record("source_findings_to_csv", lambda: compare(table(file("csv")), (fh, findings), "CSV fields, rows and order"))
        record("markdown_to_json_sections", lambda: compare(canonical["sections"], sections, "All section headings and bodies"))
        record("all_json_to_yaml", lambda: compare(yaml.safe_load(file("yaml").read_text(encoding="utf-8")), canonical, "YAML document"))
        record("all_json_to_xml_and_schema", lambda: xml_data(file("xml"), file("xsd"), canonical))
        def check_xlsx():
            got = xlsx_sheets(file("xlsx"))
            compare(set(got), {"Meta", "Findings", "Bounds", "Sections", "Section text"}, "Workbook sheet names")
            compare(got["Meta"], [["key", "value"]] + [list(x) for x in canonical["meta"].items()], "Workbook metadata")
            for name, fields, records in (("Findings", fh, findings), ("Bounds", bh, bounds)):
                compare(got[name], [fields] + [[r[k] for k in fields] for r in records], "Workbook " + name)
            compare(got["Sections"], [["heading", "chars"]] + [[r["heading"], len(r["body"])] for r in sections], "Workbook section index")
            body_rows = iter(got["Section text"])
            compare(next(body_rows), ["heading", "part", "text"], "Workbook section-text header")
            for section in sections:
                left, number = section["body"], 1
                while left:
                    row = next(body_rows)
                    require(len(row) == 3 and row[:2] == [section["heading"], number] and isinstance(row[2], str),
                            "Wrong workbook text chunk location")
                    piece = row[2]
                    require(piece and left.startswith(piece), "Wrong workbook text chunk")
                    left, number = left[len(piece):], number + 1
            require(next(body_rows, None) is None, "Unexpected trailing workbook text")
        record("workbook_registers_and_full_text", check_xlsx)
        chapter_titles = {}
        def check_sources():
            for name, markers in CHAPTERS.items():
                source = (repo / "docs" / "research" / name).read_text(encoding="utf-8").splitlines()
                require(source and source[0].startswith("# "), f"Missing title for {name}")
                expected = visible_source("\n".join(source[1:]))
                matches = [r["heading"] for r in sections if visible_source(r["body"]) == expected]
                require(len(matches) == 1, f"Expected one full source body for {name}, found {len(matches)}")
                require(all(folded(m) in folded(expected) for m in markers), f"Missing sentinel in {name}")
                chapter_titles[name] = matches[0]
        record("three_complete_source_chapters_in_markdown", check_sources)
        def check_markers(text, label):
            corpus = folded(text)
            for name, markers in CHAPTERS.items():
                for marker in markers:
                    require(folded(marker) in corpus, f"{label} lacks {name} text: {marker}")
                if name in chapter_titles:
                    require(folded(chapter_titles[name]) in corpus, f"{label} lacks {name} title")
        def inspect_html():
            doc = etree.HTML(file("html").read_bytes(), parser=etree.HTMLParser(encoding="utf-8"))
            bodies = doc.xpath("//body")
            require(len(bodies) == 1, "Expected one HTML body")
            check_markers(" ".join(bodies[0].itertext()), "HTML")
        def inspect_pdf():
            pdf = PdfReader(str(file("pdf")))
            details["pdf_pages"] = len(pdf.pages)
            check_markers("\n".join(p.extract_text() or "" for p in pdf.pages), "PDF")
        record("chapter_text_in_html", inspect_html)
        record("chapter_text_in_txt", lambda: check_markers(file("txt").read_text(encoding="utf-8"), "TXT"))
        record("chapter_text_in_pdf", inspect_pdf)
    except Exception as exc:
        checks["inputs"] = f"FAIL: {type(exc).__name__}: {exc}"
    result = {"pass": all(value == "pass" for value in checks.values()), "pack": str(pack), "source": str(repo),
              "detail": details, "checks": checks,
              "coverage": "CSV carries findings. JSON, YAML, XML and XLSX carry both registers and the complete section texts. PDF/HTML/TXT are probed for substantive chapter text."}
    encoded = json.dumps(result, indent=2, ensure_ascii=True)
    print(encoded)
    if args.receipt:
        args.receipt.write_text(encoded + "\n", encoding="utf-8")
    return 0 if result["pass"] else 1


if __name__ == "__main__":
    sys.exit(main())
