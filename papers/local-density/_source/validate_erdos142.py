"""Verify the specialist edition, its source, and optionally the first-edition archives."""
import argparse
import csv
import hashlib
import json
from pathlib import Path
import re
import zipfile

from lxml import etree
from openpyxl import load_workbook
from pypdf import PdfReader
import yaml

from finalize_erdos142 import BASE, FORMAT_FILES, RELEASE_FILES
from gen_erdos142 import SRC_MD, parse_markdown

HISTORICAL = {
    "edition-1.0-complete.zip": "661decfa9c567ee66a92b9437e54532df86074f4d1bcc888e68551038783d6cc",
    "edition-1.0-COMB041-complete.zip": "57707f3f6612f9b3c451c31d03b1722156e0cf412f5d43cf717ce6eb8db68c60",
}
PDF_ANCHORS = [
    "11,503,082", "3/13", "0.403162", "1,568", "35,456", "Sturmian", "Landman",
    "7482daf", "1.11", "14/65", "212,992", "8,192", "832", "14,700", "0df444a3",
    "16,132,384", "11/48", "43/3120", "27/56", "33/70", "11/27", "7/16", "806",
    "114", "2010", "1,632", "123372457/260000000", "0.47450945", "CCBY-SA4.0", "1.999999897140", "0.285714182854",
]


def check(condition, message):
    if not condition:
        raise ValueError(message)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def verify_manifest(out, filename, expected):
    entries = {}
    for line in (out / filename).read_text(encoding="utf-8").splitlines():
        match = re.fullmatch(r"([0-9a-f]{64})  (.+)", line)
        check(match, f"Malformed line in {filename}")
        checksum, name = match.groups()
        check(name not in entries, f"Duplicate name in {filename}: {name}")
        entries[name] = checksum
    check(set(entries) == set(expected), f"Wrong membership in {filename}")
    for name, checksum in entries.items():
        check(digest(out / name) == checksum, f"Incorrect digest in {filename}: {name}")


def validate(out, history):
    def item(ext):
        return out / f"{BASE}.{ext}"

    verify_manifest(out, "RELEASE_MANIFEST.sha256", RELEASE_FILES)
    verify_manifest(out, "MANIFEST.sha256", FORMAT_FILES)
    with zipfile.ZipFile(item("zip")) as archive:
        members = FORMAT_FILES + ["MANIFEST.sha256"]
        check(sorted(archive.namelist()) == sorted(members), "Wrong ZIP membership")
        for name in members:
            check(archive.read(name) == (out / name).read_bytes(), f"Wrong ZIP payload: {name}")
    if history:
        for name, checksum in HISTORICAL.items():
            check(digest(history / name) == checksum, f"Historical digest: {name}")

    source = SRC_MD.read_text(encoding="utf-8")
    check(item("md").read_text(encoding="utf-8") == source, "Markdown differs from the editable source")
    doc = parse_markdown(source)
    data = json.loads(item("json").read_bytes())
    check(data["title"] == doc["title"] and data["blocks"] == doc["blocks"], "JSON differs from source")
    check(data == yaml.safe_load(item("yaml").read_text(encoding="utf-8")), "YAML differs from JSON")
    document = etree.parse(str(item("xml")))
    etree.XMLSchema(etree.parse(str(item("xsd")))).assertValid(document)
    check(document.findtext("title") == doc["title"], "XML title")
    for key, value in data["meta"].items():
        check(document.findtext(key) == value, f"XML metadata: {key}")
    sections = [s for s in doc["blocks"] if s["type"] == "Section"]
    check(document.xpath("//section/heading/text()") == [s["heading"] for s in sections], "XML headings")
    tables = [(s, b) for s in sections for b in s["blocks"] if b["type"] == "Table"]
    xml_tables = document.xpath("//table")
    check(len(xml_tables) == len(tables), "XML table count")
    for (_, table), xml_table in zip(tables, xml_tables):
        check(xml_table.xpath("./column/text()") == table["columns"], "XML columns")
        check([row.xpath("./cell/text()") for row in xml_table.findall("row")] == table["rows"], "XML rows")

    expected_rows = [(s["heading"], " | ".join(t["columns"]), " | ".join(row))
                     for s, t in tables for row in t["rows"]]
    with item("csv").open(encoding="utf-8", newline="") as fh:
        actual_rows = [(r["section"], r["columns"], r["row"]) for r in csv.DictReader(fh) if r["kind"] == "table"]
    check(actual_rows == expected_rows, "CSV table entries or order")

    wb = load_workbook(item("xlsx"), read_only=True, data_only=True)
    try:
        check(wb.active["A1"].value == doc["title"], "Workbook title")
        table_sections = [s for s in sections if any(block["type"] == "Table" for block in s["blocks"])]
        check(len(wb.worksheets) == 1 + len(table_sections), "Workbook sheet count")
        for ws, section in zip(wb.worksheets[1:], table_sections):
            expected = [[section["heading"]]]
            for block in section["blocks"]:
                if block["type"] == "Table":
                    expected.extend([block["columns"], *block["rows"]])
            actual = [list(row) for row in ws.values if any(value is not None for value in row)]
            for row in actual:
                while row and row[-1] is None:
                    row.pop()
            check(actual == expected, f"Workbook table entries: {ws.title}")
    finally:
        wb.close()

    pdf = PdfReader(item("pdf"))
    pages = [page.extract_text() for page in pdf.pages]
    check(pages and all(len(re.sub(r"\s", "", p)) > 80 for p in pages), "Blank PDF page")
    flat = re.sub(r"\s", "", "".join(pages)).replace("‑", "-")
    for anchor in PDF_ANCHORS:
        check(anchor in flat, f"Missing PDF anchor: {anchor}")
    urls = set(re.findall(r"\[[^]\n]+\]\((https?://[^)]+)\)", source))
    links = {obj.get_object().get("/A", {}).get("/URI") for page in pdf.pages for obj in page.get("/Annots", [])}
    check(urls <= links, f"Missing PDF URLs: {sorted(urls - links)}")
    html_links = set(etree.HTML(item("html").read_bytes()).xpath("//a/@href"))
    check(urls <= html_links, f"Missing HTML URLs: {sorted(urls - html_links)}")
    with (out / "LINK_STATUS.tsv").open(encoding="utf-8", newline="") as fh:
        recorded = {row["url"] for row in csv.DictReader(fh, delimiter="\t")}
    check(urls <= recorded, f"Missing link status entries: {sorted(urls - recorded)}")
    print(f"PASS {len(RELEASE_FILES)} release hashes, {len(FORMAT_FILES)} formats, {len(pages)} PDF pages, "
          f"{len(urls)} source links, {len(sections)} sections, {len(tables)} tables, {len(expected_rows)} table rows.")
    for name in [item("pdf").name, item("zip").name, "RELEASE_MANIFEST.sha256"]:
        print(f"{name} SHA-256 {digest(out / name)}")
    if history:
        print(f"PASS {len(HISTORICAL)} historical archives by full SHA-256")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder", nargs="?", type=Path, default=Path(__file__).resolve().parent.parent)
    parser.add_argument("--history", type=Path, help="Optional location of the archived first-edition ZIPs")
    args = parser.parse_args()
    validate(args.folder.resolve(), args.history)
