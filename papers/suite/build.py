#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Build the E142 paper series (P1-P5): Markdown and PDF for each paper.

Usage: python papers/suite/build.py [p1 p2 ...]
Steps: tools/suite_data.py (facts, generated tables, figures), tools/appendix.py
(per-paper artifact digests), then pandoc + citeproc + XeLaTeX for each paper.
Generated tables are included with the marker  <!-- include: generated/NAME.md -->.
"""
import re, shutil, subprocess, sys, tempfile
from functools import cache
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
\usepackage{graphicx}\graphicspath{{../}}
\usepackage{newunicodechar}\newunicodechar{₀}{\ensuremath{_{0}}}\newunicodechar{₁}{\ensuremath{_{1}}}\newunicodechar{₂}{\ensuremath{_{2}}}\newunicodechar{₃}{\ensuremath{_{3}}}\newunicodechar{₄}{\ensuremath{_{4}}}\newunicodechar{₅}{\ensuremath{_{5}}}\newunicodechar{₆}{\ensuremath{_{6}}}\newunicodechar{₇}{\ensuremath{_{7}}}\newunicodechar{₈}{\ensuremath{_{8}}}\newunicodechar{₉}{\ensuremath{_{9}}}\newunicodechar{ₖ}{\ensuremath{_{k}}}\newunicodechar{ₘ}{\ensuremath{_{m}}}\newunicodechar{ₙ}{\ensuremath{_{n}}}
\usepackage{amsthm}
\theoremstyle{plain}\newtheorem*{eplain}{\gname}
\theoremstyle{definition}\newtheorem*{edefn}{\gname}
\theoremstyle{remark}\newtheorem*{eremark}{\gname}
\newcommand{\gname}{}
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

@cache
def full_commit(short_ref):
    return subprocess.check_output(["git", "rev-parse", "--verify", short_ref + "^{commit}"],
                                   cwd=ROOT, text=True).strip()

def expand(text):
    import json
    facts = json.loads((SUITE / "generated/facts.json").read_text(encoding="utf-8"))["facts"]
    facts["commit"] = full_commit(facts["commit"])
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
    text = re.sub(r"<!-- include: ((?:generated|common)/[\w.]+) -->", inc, text)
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
    scratch = ROOT / ".tmp"
    scratch.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="e142-paper-", dir=scratch) as staging:
        return render(stem, short, src, Path(staging))


def render(stem, short, src, tmp):
    engine = shutil.which("xelatex") or shutil.which("tectonic")
    if engine is None:
        raise RuntimeError("A matching PDF and Markdown edition requires XeLaTeX or Tectonic")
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
    if shutil.which("xelatex") and shutil.which("bibtex"):
        # amsart + amsthm + natbib/BibTeX; the generated .tex is kept in papers/suite/tex/
        (SUITE / f"{stem}.md").write_text(md, encoding="utf-8", newline="\n")
        texdir = SUITE / "tex"; texdir.mkdir(exist_ok=True)
        tex = texdir / f"{stem}.tex"
        latexcommon = ["--natbib", "--bibliography", str(SUITE / "common/refs.bib"), "--resource-path", str(SUITE)]
        run(["pandoc", *files, "-s", *latexcommon, "--number-sections", "--lua-filter", str(SUITE / "common/amsthm.lua"),
             "--lua-filter", str(SUITE / "common/widths.lua"), "--toc", "--toc-depth=2",
             "-V", "documentclass=amsart", "-V", "classoption=10pt", "-V", "geometry:margin=2.2cm",
             "-V", "mainfont=TeX Gyre Pagella", "-V", "mathfont=TeX Gyre Pagella Math", "-V", "monofont=DejaVu Sans Mono",
             "-V", "linkcolor=blue", "-V", "urlcolor=blue", "-V", "biblio-style=plainnat", "-V", "natbiboptions=numbers,sort&compress",
             "-H", str(tmp / "header.tex"), "-o", str(tex)])
        crossref(tex)
        (texdir / "refs.bib").write_bytes((SUITE / "common/refs.bib").read_bytes())
        for step in (["xelatex"], ["bibtex"], ["xelatex"], ["xelatex"]):
            arg = stem if step == ["bibtex"] else f"{stem}.tex"
            r = subprocess.run([*step, *(["-interaction=nonstopmode", "-halt-on-error"] if step != ["bibtex"] else []), arg],
                               cwd=texdir, capture_output=True, text=True)
            if r.returncode != 0 and step != ["bibtex"]:
                print(r.stdout[-3000:]); raise RuntimeError(f"{step[0]} failed on {stem}")
        (texdir / f"{stem}.pdf").replace(SUITE / f"{stem}.pdf")
        for ext in ("aux", "log", "out", "toc", "bbl", "blg"):
            q = texdir / f"{stem}.{ext}"
            if ext == "bbl" and q.exists(): continue
            q.unlink(missing_ok=True)
        pages = subprocess.run(["pdfinfo", str(SUITE / f"{stem}.pdf")], capture_output=True, text=True).stdout
        n = int(re.search(r"Pages:\s+(\d+)", pages).group(1))
    else:
        # fallback without bibtex (for example Tectonic on Windows): article class, citeproc
        tectonic = Path(engine).stem.lower() == "tectonic"
        family = ["-V", "mainfont=TeX Gyre Pagella", "-V", "mathfont=TeX Gyre Pagella Math", "-V", "monofont=DejaVu Sans Mono"]
        if tectonic:
            # Tectonic's bundle resolves Latin Modern offline; the TeX Gyre OTF set
            # triggers a large first-run download on this box.
            family = []
        pdf = tmp / f"{stem}.pdf"
        command = ["pandoc", *files, "-s", *common, "--number-sections", "--lua-filter", str(SUITE / "common/widths.lua"),
                   "--toc", "--toc-depth=2", "-V", "documentclass=article", "-V", "geometry:margin=2.2cm", "-V", "fontsize=10pt",
                   *family, "-V", "linkcolor=blue", "-V", "urlcolor=blue", "-H", str(tmp / "header.tex")]
        if tectonic:
            # Keep figure paths relative, including when the checkout path contains
            # spaces, brackets and ampersands. Pandoc's PDF wrapper percent-escapes
            # this path on Windows, which XeTeX then interprets as a comment.
            shutil.copytree(SUITE / "figures", tmp / "figures")
            run([*command, "-t", "latex", "-o", str(tmp / f"{stem}.tex")])
            run([engine, f"{stem}.tex"], cwd=tmp)
        else:
            run([*command, "--pdf-engine=xelatex", "-o", str(pdf)])
        if shutil.which("pdfinfo"):
            pages = subprocess.check_output(["pdfinfo", str(pdf)], text=True)
            n = int(re.search(r"Pages:\s+(\d+)", pages)[1])
        else:
            from pypdf import PdfReader
            n = len(PdfReader(pdf).pages)
        if n < 1:
            raise ValueError(f"Empty PDF for {stem}")
        markdown = tmp / f"{stem}.md"
        markdown.write_text(md, encoding="utf-8", newline="\n")
        pdf.replace(SUITE / pdf.name)
        markdown.replace(SUITE / markdown.name)
    print(stem, n, "pages")
    return n

XREF = re.compile(r"(?<![\\{\w])(Theorem|Thm\.?|Lemma|Proposition|Prop\.?|Corollary|Cor\.?|Remark|Definition)(~| )(\d+\.\d+)(?![\d])")

def crossref(tex):
    """Link 'Theorem 5.3', 'Thm. 5.3', 'Prop. 5.16' ... to the statement's label, when it exists."""
    t = tex.read_text(encoding="utf-8")
    labels = set(re.findall(r"\\label\{st:(\d+\.\d+)\}", t))
    out = []
    for line in t.split("\n"):
        if line.startswith("\\def\\gname"):
            out.append(line); continue
        out.append(XREF.sub(lambda m: (f"\\hyperref[st:{m.group(3)}]{{{m.group(1)}~{m.group(3)}}}"
                                       if m.group(3) in labels else m.group(0)), line))
    t = "\n".join(out)
    # BibTeX: style next to the bibliography, relative path (the .tex is committed)
    t = t.replace("\\bibliographystyle{plainnat}\n", "")
    t = re.sub(r"\\bibliography\{[^}]*refs\.bib\}", lambda m: "\\bibliographystyle{plainnat}\n\\bibliography{refs}", t)
    # print the bibliography inside the "References" section written in the Markdown (natbib: no 2nd heading)
    bib = "\\bibliographystyle{plainnat}\n\\bibliography{refs}"
    i = t.find("\\label{references}")
    if i >= 0 and bib in t:
        t = t.replace(bib, "")
        j = t.find("\\section", i)
        j = j if j >= 0 else t.find("\\end{document}")
        t = t[:j] + "{\\renewcommand{\\bibsection}{}\n" + bib + "}\n\n" + t[j:]
    # amsart front matter: one author, the remaining author lines as a first-page note
    m = re.search(r"\\author\{(.*?)\}\n\\date", t, re.S)
    if m:
        parts = [x.strip().replace("\n", " ") for x in m.group(1).split("\\and")]
        name = parts[0].split(" (")[0]
        note = "; ".join(p.rstrip(".") for p in [parts[0]] + parts[1:]) + "."
        t = t[:m.start()] + "\\author{" + name + "}\n\\thanks{" + note + "}\n\\date" + t[m.end():]
    tex.write_text(t, encoding="utf-8")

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
