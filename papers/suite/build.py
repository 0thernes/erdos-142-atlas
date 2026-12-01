#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Build the E142 paper series (P1-P5): Markdown and PDF for each paper.

Usage: python papers/suite/build.py [p1 p2 ...]
Steps: tools/suite_data.py (facts, generated tables, figures), tools/appendix.py
(per-paper artifact digests), then pandoc + citeproc + XeLaTeX for each paper.
Generated tables are included with the marker  <!-- include: generated/NAME.md -->.
"""
import re, shutil, subprocess, sys
from pathlib import Path

SUITE = Path(__file__).resolve().parent
ROOT = SUITE.parents[1]
PAPERS = {
    "p1": ("E142-P1-Main-White-Paper", "P1 Main White Paper"),
    "p2": ("E142-P2-Methods-Verification-Audit", "P2 Methods, Verification and Audit Dossier"),
    "p3": ("E142-P3-Navigator", "P3 Navigator and Companion"),
    "p4": ("E142-P4-Atlas", "P4 Atlas: Maps, Taxonomy and Entity Model"),
    "p5": ("E142-P5-Open-Problems-Risk-Register", "P5 Open Problems, Errata and Risk Register"),
}
HEADER = r"""\usepackage{etoolbox}
\AtBeginEnvironment{longtable}{\footnotesize}
\usepackage{xurl}
\usepackage{graphicx}
\setlength{\emergencystretch}{3em}
\usepackage{fancyhdr}
\pagestyle{fancy}\fancyhf{}\rhead{\small Erdős \#142 Atlas paper series, v%s — %s}\lhead{\small Apache-2.0}\cfoot{\thepage}
\renewcommand{\headrulewidth}{0.3pt}
"""

def run(cmd, **kw):
    subprocess.run(cmd, check=True, **kw)

def expand(text):
    import json
    facts = json.loads((SUITE / "generated/facts.json").read_text(encoding="utf-8"))["facts"]
    pj = SUITE / "generated/pages.json"
    facts["pages"] = json.loads(pj.read_text(encoding="utf-8")) if pj.exists() else {}
    def inc(m):
        return (SUITE / m.group(1)).read_text(encoding="utf-8")
    def val(m):
        v = facts
        for part in m.group(1).split("."):
            if m.group(1).startswith("pages.") and part not in v:
                return "?"  # filled in on the rebuild (see __main__)
            v = v[part]
        return f"{v:,}" if isinstance(v, int) else str(v)
    text = re.sub(r"<!-- include: (generated/[\w.]+) -->", inc, text)
    return re.sub(r"\{\{([\w. ]+?)\}\}", val, text)

def number_md(front, body):
    y = front.split("---")[1]
    field = lambda n: (re.search(r"^" + n + r': "(.*)"$', y, re.M) or [None, ""])[1]
    authors = re.findall(r'^  - "(.*)"$', y, re.M)
    ab = y.split("abstract: |", 1)[1]
    ab = "\n".join(l[2:] if l.startswith("  ") else l for l in ab.split("\n")).strip()
    head = "# " + field("title") + "\n\n*" + field("subtitle") + "*\n\n" + "  \n".join(authors) + "\n\n" + field("date") + "\n\n## Abstract\n\n" + ab + "\n\n"
    a = b = 0; fence = False; out = []
    for l in body.split("\n"):
        if l.startswith("```"): fence = not fence
        if not fence and l.startswith("# ") and "{.unnumbered}" not in l and not l[2:].startswith("Appendix") and l[2:].strip() not in ("References",):
            a += 1; b = 0; l = "# " + str(a) + " " + l[2:]
        elif not fence and l.startswith("## ") and a > 0 and "{.unnumbered}" not in l:
            b += 1; l = "## " + str(a) + "." + str(b) + " " + l[3:]
        out.append(l.replace(" {.unnumbered}", ""))
    return head + "\n".join(out)

def build(key):
    stem, short = PAPERS[key]
    src = sorted((SUITE / key / "src").glob("*.md"))
    tmp = SUITE / key / "_build"; tmp.mkdir(exist_ok=True)
    files = []
    for p in src:
        q = tmp / p.name; q.write_text(expand(p.read_text(encoding="utf-8")), encoding="utf-8"); files.append(str(q))
    version = (ROOT / "VERSION").read_text().strip()
    (tmp / "header.tex").write_text(HEADER % (version, short), encoding="utf-8")
    common = ["--citeproc", "--bibliography", str(SUITE / "common/refs.bib"), "--resource-path", str(SUITE)]
    run(["pandoc", *files, *common, "--number-sections", "-t", "gfm", "-o", str(tmp / "body.md")])
    front = Path(files[0]).read_text(encoding="utf-8")
    md = number_md(front, (tmp / "body.md").read_text(encoding="utf-8"))
    md = re.sub(r"\]\(figures/(\w+)\.pdf\)", r"](figures/\1.png)", md)
    (SUITE / f"{stem}.md").write_text(md, encoding="utf-8", newline="\n")
    engine = shutil.which("xelatex") or shutil.which("tectonic")
    if engine is None:
        print(stem, "PDF skipped (no xelatex/tectonic)")
        n = 0
    else:
        run(["pandoc", *files, "-s", *common, "--number-sections", "--lua-filter", str(SUITE / "common/widths.lua"), "--toc", "--toc-depth=2",
             f"--pdf-engine={engine}", "-V", "documentclass=article", "-V", "geometry:margin=2.2cm", "-V", "fontsize=10pt",
             "-V", "mainfont=TeX Gyre Pagella", "-V", "mathfont=TeX Gyre Pagella Math", "-V", "monofont=DejaVu Sans Mono",
             "-V", "linkcolor=blue", "-V", "urlcolor=blue", "-H", str(tmp / "header.tex"), "-o", str(SUITE / f"{stem}.pdf")])
        n = 0
        if shutil.which("pdfinfo"):
            pages = subprocess.run(["pdfinfo", str(SUITE / f"{stem}.pdf")], capture_output=True, text=True).stdout
            m = re.search(r"Pages:\s+(\d+)", pages)
            if m:
                n = int(m.group(1))
    for f in tmp.iterdir(): f.unlink()
    tmp.rmdir()
    print(stem, n, "pages" if n else "(page count unavailable)")
    return n

def record_pages(key, n):
    import json
    pj = SUITE / "generated/pages.json"
    d = json.loads(pj.read_text(encoding="utf-8")) if pj.exists() else {}
    changed = d.get(key) != n
    d[key] = n
    pj.write_text(json.dumps(d, indent=1, sort_keys=True) + "\n", encoding="utf-8")
    return changed

if __name__ == "__main__":
    keys = sys.argv[1:] or list(PAPERS)
    run([sys.executable, str(SUITE / "tools/suite_data.py")])
    run([sys.executable, str(SUITE / "tools/appendix.py")])
    run([sys.executable, str(SUITE / "tools/navigator.py")])
    # P3 quotes the page counts of all five papers, so it is built last and
    # rebuilt until its own count is stable.
    for k in [k for k in keys if k != "p3"]:
        record_pages(k, build(k))
    if "p3" in keys:
        for _ in range(3):
            if not record_pages("p3", build("p3")):
                break
        else:
            raise RuntimeError("Navigator page count did not stabilize after three builds")
    if set(keys) == set(PAPERS):
        run([sys.executable, str(SUITE / "tools/verify_appendices.py")])
