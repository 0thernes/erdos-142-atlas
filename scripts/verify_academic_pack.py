#!/usr/bin/env python3
"""Verify the atlas white-paper edition for problem 142 against its source checkout.

Run python scripts/verify_academic_pack.py PATH_TO_CHECKOUT [--pack PATH_TO_EDITION]
[--require-zip]. Install the repository's hash-locked publication requirements.
The HTML and text checks repeat the conversion from the validated Markdown.
An optional --receipt FILE writes JSON outside the inspected pack.
"""
import argparse
import csv
from contextlib import ExitStack
import hashlib
import json
from pathlib import Path
import posixpath
import re
import sys
import unicodedata
from urllib.parse import quote, unquote, urlsplit
from zipfile import ZipFile

import yaml
from lxml import etree
from pypdf import PdfReader
from paper_snapshot import paper_snapshot


STEM = "ERDOS_142_ATLAS"
FORMATS = {"md", "txt", "html", "pdf", "csv", "json", "xml", "xsd", "yaml", "xlsx"}
CHAPTERS = {
    "SCIENTIFIC_REVIEW.md": ("A density theorem for every interval", "A failure of log-concavity beyond the published triangle"),
    "ECOSYSTEM.md": ("exhaustively enumerating ordinary subsets", "An independent executable test that caught a false prediction",
                     "2.34375%", "6.14043%", "69.74691%"),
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
    required = {f"{STEM}.{ext}" for ext in FORMATS} | {
        "INDEX.md", "MANIFEST.sha256", "CHANGELOG.md", "HARDENING_LOG.md", "LINK_STATUS.tsv",
        "README.md", "LICENSE", "NOTICE",
    }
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
    extras = {"CHANGELOG.md", "HARDENING_LOG.md", "LINK_STATUS.tsv"}
    require(extras <= expected, f"Final edition lacks {sorted(extras - expected)}")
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
    text = re.sub(r'\A<a name="atlas-(?:part-i|appendix-[a-z]+)"></a>\n\n', '', text)
    clean = re.sub(r"(\[[^\]\n]+\])\((?:<[^>\n]+>|[^()\s]+)\)", r"\1", text)
    clean = re.sub(r"<(https?://[^\s<>]+)>", r"\1", clean)
    return "\n".join(line for line in clean.strip().splitlines() if line.strip() != "---").strip()


def folded(text):
    # Different PDF fonts and line wraps split words or use ligature glyphs.
    return "".join(c for c in unicodedata.normalize("NFKD", text).casefold() if c.isalnum())


def check_edition(repo, pack, meta, raw, finding_count, bound_count):
    version = (repo / "VERSION").read_text(encoding="utf-8").strip()
    citation = yaml.safe_load((repo / "CITATION.cff").read_text(encoding="utf-8"))
    compare(str(citation["version"]), version, "CITATION.cff and VERSION")
    date = str(citation["date-released"])
    compare((meta["version"], meta["date"]), (version, date), "Paper edition and checkout")
    front_matter = raw.split("## Abstract", 1)[0]
    compare([s.rstrip() for s in front_matter.splitlines() if s.startswith("**Version:**")],
            [f"**Version:** {version} · **Date:** {date}"], "Markdown edition")
    index_lines = (pack / "INDEX.md").read_text(encoding="utf-8").splitlines()
    pin = meta.get("source_commit")
    compare([s.rstrip() for s in front_matter.splitlines() if s.startswith("**Research input revision:")],
            [f"**Research input revision:** `{pin}`"] if pin else [], "Markdown research revision")
    compare([s for s in index_lines if s.startswith("Research input revision ")],
            [f"Research input revision `{pin}`."] if pin else [], "Index research revision")
    compare([s for s in index_lines if s.startswith("Version ")],
            [f"Version {version} · {date} · {finding_count} findings and {bound_count} bounds."],
            "Index edition and register counts")


def check_index_files(pack):
    index_lines = (pack / "INDEX.md").read_text(encoding="utf-8").splitlines()
    for ext in sorted(FORMATS):
        file = pack / f"{STEM}.{ext}"
        tag = f"| [{file.name}]"
        expected = f"{tag}({file.name}) | {file.stat().st_size:,} | `{digest(file.read_bytes())[:16]}` |"
        compare([line for line in index_lines if line.startswith(tag)], [expected], f"Index entry for {file.name}")


def check_distribution_files(repo, pack):
    for name, source in (("README.md", repo / "white-paper" / "README.md"),
                         ("LICENSE", repo / "LICENSE"), ("NOTICE", repo / "NOTICE")):
        compare((pack / name).read_bytes(), source.read_bytes(), f"Distributed copy of {name}")


def check_rendered_html(raw, doc):
    from build_white_paper import md_to_html

    # Compare prose, table cells, citations and the position of each MathML token.
    reference = etree.HTML(md_to_html(raw))
    for root in (doc, reference):
        require(len(root.xpath("//body/main")) == 1, "Expected one published article")
    compare(etree.tostring(doc.find("body"), with_tail=False),
            etree.tostring(reference.find("body"), with_tail=False), "Rendered article against source")
    return {"mathml_equations": len(doc.xpath("//main//math")),
            "tables": len(doc.xpath("//main//table")), "table_rows": len(doc.xpath("//main//tr"))}


def check_html_navigation(doc, titles):
    entries = doc.xpath('//h2[@id="contents"]/following-sibling::*[1][self::ul]/li/a')
    compare(["".join(entry.itertext()) for entry in entries], titles, "Contents titles")
    targets = []
    for entry, title in zip(entries, titles):
        href = entry.get("href", "")
        require(href.startswith("#"), f"Missing local chapter link: {title}")
        name = href[1:]
        heading = doc.xpath('//*[self::h1 or self::h2][a[@name=$name]]', name=name)
        require(len(heading) == 1 and "".join(heading[0].itertext()) == title,
                f"Contents destination differs for {title}")
        targets.append((name, title))
    for href in doc.xpath("//a/@href"):
        require(href.startswith("#") or urlsplit(href).scheme, f"Unresolved publication link: {href}")
    return targets


def check_pdf_navigation(pdf, entries, external_urls):
    outline = pdf.outline
    compare([mark.title for mark in outline], [title for _, title in entries], "PDF bookmark titles")
    named = {str(name).lstrip("/"): dest for name, dest in pdf.named_destinations.items()}
    linked, urls = set(), set()
    for page in pdf.pages:
        for ref in page.get("/Annots", []):
            annot = ref.get_object()
            target = annot.get("/Dest")
            action = annot.get("/A")
            if action:
                action = action.get_object()
                if action.get("/S") == "/GoTo":
                    target = action.get("/D")
                elif action.get("/S") == "/URI":
                    urls.add(str(action.get("/URI")))
            if isinstance(target, str):
                linked.add(target.lstrip("/"))
    for (name, title), mark in zip(entries, outline):
        require(name in linked and name in named, f"Missing PDF contents destination for {title}")
        dest = named[name]
        require(pdf.get_destination_page_number(mark) == pdf.get_destination_page_number(dest)
                and mark.dest_array[1:] == dest.dest_array[1:], f"PDF bookmark destination differs for {title}")
    require(urls == external_urls, f"PDF citation destinations differ from the HTML: {sorted(urls ^ external_urls)[:4]}")


CODE = re.compile(r"^```[^\n]*\n[\s\S]*?^```[ \t]*$|`[^`\n]+`", re.M)


def chapter_prose(text):
    # Preserve literal code and horizontal rules, but compare link destinations separately.
    pattern = CODE.pattern + r"|(\[[^\]\n]+\])\((?:<[^>\n]+>|[^()\s]+)\)|<(https?://[^\s<>]+)>"
    return re.sub(pattern, lambda m: m[1] or m[2] or m[0], text, flags=re.M)


def chapter_links(text, repo, source, snapshot=None):
    """Resolve Markdown link destinations relative to the chapter that supplied them."""
    # Preserve a nonempty label when a citation is named entirely with inline code.
    prose = CODE.sub("CODE", text)
    destinations = []
    for target in re.findall(r"\[[^\]\n]+\]\((<[^>\n]+>|[^()\s]+)\)", prose):
        dest = target.strip("<>")
        parsed = urlsplit(dest)
        if not parsed.scheme and not dest.startswith(("#", "/")):
            path = posixpath.normpath(posixpath.join(posixpath.dirname(source), unquote(parsed.path)))
            if snapshot is None:
                kind, ref = ("tree" if (repo / path).is_dir() else "blob"), "main"
            else:
                kind, ref = snapshot.paths.get(path), snapshot.commit
                require(kind in ("tree", "blob"), f"Missing source citation at {ref}: {path}")
            dest = f"https://github.com/0thernes/erdos-142-atlas/{kind}/{ref}/" + quote(path, safe="/:@~")
            if parsed.query:
                dest += "?" + parsed.query
            if parsed.fragment:
                dest += "#" + parsed.fragment
        destinations.append(dest)
    return destinations


def check_all_chapters(repo, raw, snapshot=None):
    if snapshot is not None:
        abstract_path = "docs/research/ATLAS_ABSTRACT.md"
        original = (repo / abstract_path).read_text(encoding="utf-8").strip()
        before, marker, rest = raw.partition("\n## Abstract\n")
        abstract, end, _ = rest.partition("\n## Contents\n")
        require(bool(before and marker and end), "Expected abstract before the contents")
        compare(chapter_prose(abstract.strip()), chapter_prose(original), "Abstract source text")
        compare(chapter_links(abstract, repo, "", snapshot), chapter_links(original, repo, abstract_path, snapshot),
                "Abstract source citations")
    sources = json.loads((repo / "scripts" / "white_paper_sources.json").read_text(encoding="utf-8"))
    require(sources and len({s for s, _ in sources}) == len(sources), "Missing or repeated appendix source")
    chapters = [("ATLAS.md", "## Part I — The atlas")] + [(s, "# " + title) for s, title in sources]
    offsets = []
    for source, heading in chapters:
        hits = list(re.finditer("^" + re.escape(heading) + "$", raw, flags=re.M))
        require(len(hits) == 1, f"Expected one heading for {source}, found {len(hits)}")
        offsets.append((hits[0].start(), hits[0].end()))
    require(offsets == sorted(offsets), "Source chapters are out of order")
    for i, (source, _) in enumerate(chapters):
        original = (repo / source).read_text(encoding="utf-8").strip()
        expected = re.sub(r"^# [^\n]*\n", "", original, count=1).strip()
        end = offsets[i + 1][0] if i + 1 < len(offsets) else len(raw)
        body = raw[offsets[i][1]:end].strip()
        body = re.sub(r'\A<a name="atlas-(?:part-i|appendix-[a-z]+)"></a>\n\n', '', body)
        # Each chapter ends in the single separator supplied by the publisher.
        body = re.sub(r"(?:^|\n)---$", "", body).strip()
        compare(chapter_prose(body), chapter_prose(expected), f"Full source text of {source}")
        compare(chapter_links(body, repo, "", snapshot), chapter_links(expected, repo, source, snapshot), f"Citations in {source}")
    return len(chapters)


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
    parser.add_argument("--strict-current", action="store_true", help="Fail if research inputs differ from the checked-out files")
    parser.add_argument("--receipt", type=Path, help="Optional output JSON outside the inspected paper pack")
    args = parser.parse_args()
    checkout = args.checkout.resolve()
    pack = (args.pack or checkout / "white-paper").resolve()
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
    resources = ExitStack()
    try:
        canonical = json.loads(file("json").read_bytes())
        snapshot = None
        repo = checkout
        if "source_commit" in canonical["meta"]:
            snapshot = resources.enter_context(paper_snapshot(checkout, canonical["meta"]["source_commit"], recorded=True))
            repo = snapshot.root
            drift = snapshot.drift(checkout)
            details.update(verification_source="Git commit", source_commit=snapshot.commit, checkout_drift_paths=drift)
            if args.strict_current:
                record("current_research_inputs", lambda: require(not drift, f"Changed research inputs: {', '.join(drift)}"))
        else:
            details.update(verification_source="checkout (legacy edition without a source commit)")
        record("distribution_guide_and_licence", lambda: check_distribution_files(repo, pack))
        fh, findings = table(repo / "FINDINGS.tsv", "\t")
        bh, bounds = table(repo / "BOUND_ZOO.csv")
        raw = file("md").read_text(encoding="utf-8")
        sections = md_sections(raw)
        details.update(findings=len(findings), bounds=len(bounds), sections=len(sections), version=canonical["meta"]["version"])
        record("checkout_edition_and_index", lambda: check_edition(repo, pack, canonical["meta"], raw, len(findings), len(bounds)))
        record("index_file_sizes_and_digests", lambda: check_index_files(pack))
        details["source_chapters"] = record("all_source_chapters_and_citations", lambda: check_all_chapters(repo, raw, snapshot))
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
            compact = "".join(text.split())
            for name, markers in CHAPTERS.items():
                for marker in markers:
                    found = marker in compact if marker.endswith("%") else folded(marker) in corpus
                    require(found, f"{label} lacks {name} text: {marker}")
                if name in chapter_titles:
                    require(folded(chapter_titles[name]) in corpus, f"{label} lacks {name} title")
        source_list = json.loads((repo / "scripts/white_paper_sources.json").read_bytes())
        titles = ["Part I — The atlas"] + [title for _, title in source_list]
        nav, external_urls = [], set()
        def inspect_html():
            doc = etree.HTML(file("html").read_bytes(), parser=etree.HTMLParser(encoding="utf-8"))
            details.update(check_rendered_html(raw, doc))
            nav.extend(check_html_navigation(doc, titles))
            external_urls.update(href for href in doc.xpath("//a/@href") if not href.startswith("#"))
            details["external_link_targets"] = len(external_urls)
        def inspect_text():
            from build_white_paper import to_txt
            compare(file("txt").read_text(encoding="utf-8"), to_txt(raw), "Plain-text edition against source")
        def inspect_pdf():
            pdf = PdfReader(str(file("pdf")))
            details["pdf_pages"] = len(pdf.pages)
            check_pdf_navigation(pdf, nav, external_urls)
            details["chapter_bookmarks"] = len(nav)
            check_markers("\n".join(p.extract_text() or "" for p in pdf.pages), "PDF")
        record("chapter_text_in_html", inspect_html)
        record("chapter_text_in_txt", inspect_text)
        record("chapter_text_in_pdf", inspect_pdf)
    except Exception as exc:
        checks["inputs"] = f"FAIL: {type(exc).__name__}: {exc}"
    finally:
        resources.close()
    result = {"pass": all(value == "pass" for value in checks.values()), "pack": str(pack), "source": str(checkout),
              "detail": details, "checks": checks,
              "coverage": "CSV carries findings. JSON, YAML, XML and XLSX carry both registers and full section texts. HTML article blocks and the full TXT are compared to a conversion of the source. The PDF is checked for chapter destinations and selected passages and figures."}
    encoded = json.dumps(result, indent=2, ensure_ascii=True)
    print(encoded)
    if args.receipt:
        args.receipt.write_text(encoded + "\n", encoding="utf-8")
    return 0 if result["pass"] else 1


if __name__ == "__main__":
    sys.exit(main())
