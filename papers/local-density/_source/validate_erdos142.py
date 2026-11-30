"""Verify release assets, archive members, schema, math anchors, PDF and tables."""
from pathlib import Path
import argparse
import csv
import hashlib
import json
import os
import re
import zipfile
from lxml import etree
from openpyxl import load_workbook
from pypdf import PdfReader
import yaml
from finalize_erdos142 import BASE, FORMATS

def read_manifest(path):
    pairs=[line.split("  ",1) for line in path.read_text(encoding="utf-8").splitlines()]
    assert len(pairs)==len(set(name for _,name in pairs)), path
    return {name:digest for digest,name in pairs}

def validate(out):
    def item(ext): return out/(BASE+"."+ext)
    def sha(data): return hashlib.sha256(data).hexdigest()
    actual={p.relative_to(out).as_posix() for p in out.rglob("*") if p.is_file() and "__pycache__" not in p.parts and "Atlas editions" not in p.parts}
    manifest=read_manifest(out/"RELEASE_MANIFEST.sha256")
    assert set(manifest)==actual-{"RELEASE_MANIFEST.sha256"}
    for name,digest in manifest.items(): assert sha((out/name).read_bytes())==digest, name
    content=read_manifest(out/"MANIFEST.sha256")
    assert set(content)=={item(ext).name for ext in FORMATS}
    with zipfile.ZipFile(item("zip")) as z:
        assert z.testzip() is None and set(z.namelist())==set(content)|{"MANIFEST.sha256"}
        for name in z.namelist(): assert z.read(name)==(out/name).read_bytes(), name
    with zipfile.ZipFile(out/"editions"/"edition-1.0-complete.zip") as z:
        assert z.testzip() is None and len(z.namelist())==25
        assert sha(z.read(BASE+".zip")).startswith("0bcb41e0a254b044")
    with zipfile.ZipFile(out/"editions"/"edition-1.0-COMB041-complete.zip") as z:
        assert z.testzip() is None and len(z.namelist())==25
        assert sha(z.read(BASE+".zip")).startswith("8983ab0662a5adfd")
    assert item("md").read_bytes()==(out/"_source"/"ERDOS_142_LOCAL_DENSITY.md").read_bytes()
    data=json.loads(item("json").read_bytes())
    assert data==yaml.safe_load(item("yaml").read_text(encoding="utf-8"))
    document=etree.parse(str(item("xml")))
    etree.XMLSchema(etree.parse(str(item("xsd")))).assertValid(document)
    assert document.findtext("title")==data["title"]
    sections=[s for s in data["blocks"] if s["type"]=="Section"]
    headings=[s["heading"] for s in sections]
    assert document.xpath("//section/heading/text()")==headings
    tables=[table for s in sections for table in s["blocks"] if table["type"]=="Table"]
    rows=sum(len(t["rows"]) for t in tables)
    assert len(document.xpath("//table/row"))==rows
    with item("csv").open(encoding="utf-8",newline="") as f:
        assert sum(row["kind"]=="table" for row in csv.DictReader(f))==rows
    wb=load_workbook(item("xlsx"),read_only=True,data_only=True)
    xlsx_tables=[s for s in sections if any(t["type"]=="Table" for t in s["blocks"])]
    assert len(wb.worksheets)==1+len(xlsx_tables)
    for ws,section in zip(wb.worksheets[1:],xlsx_tables):
        assert ws["A1"].value==section["heading"]
        cells=list(ws.values)
        for t in (t for t in section["blocks"] if t["type"]=="Table"):
            for row in t["rows"]: assert any(list(x[:len(row)])==row for x in cells)
    wb.close()
    pdf=PdfReader(item("pdf"))
    pages=[p.extract_text() for p in pdf.pages]
    assert all(len(re.sub(r"\s","",p))>80 for p in pages)
    pdf_flat=re.sub(r"\s","", "".join(pages))
    for anchor in ["11,503,082","3/13","0.403162","1,568","35,456","Sturmian","Landman","7482daf","1.11","14/65","212,992","8,192","832","14,700","0df444a3","16,132,384","11/48","43/3120","27/56","33/70","11/27","7/16","806","114","2010","1,632"]:
        assert anchor in pdf_flat,anchor
    links={a.get_object().get("/A",{}).get("/URI") for p in pdf.pages for a in p.get("/Annots",[])}
    urls=set(re.findall(r"\[[^]\n]+\]\((https?://[^)]+)\)",item("md").read_text(encoding="utf-8")))
    assert urls <= links, sorted(urls-links)
    html=etree.HTML(item("html").read_bytes())
    assert urls<=set(html.xpath("//a/@href"))
    print(f"PASS {len(manifest)} release hashes, {len(content)} document formats, {len(pages)} nonempty PDF pages, {len(urls)} distinct source links, {len(sections)} sections, {len(tables)} tables, {rows} data rows; current and two historical ZIPs, XML schema, JSON/YAML and editable Markdown verified.")
    print(f"PDF SHA-256 {sha(item('pdf').read_bytes())}")
    print(f"ZIP SHA-256 {sha(item('zip').read_bytes())}")
    print(f"Release manifest SHA-256 {sha((out/'RELEASE_MANIFEST.sha256').read_bytes())}")

if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("folder",nargs="?",type=Path,default=Path(__file__).resolve().parent.parent)
    validate(parser.parse_args().folder.resolve())
