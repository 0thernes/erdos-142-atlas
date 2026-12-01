#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Build the E142 paper series (P1-P5): Markdown and PDF for each paper.

Usage: python papers/suite/build.py [p1 p2 ...]
Steps: tools/suite_data.py (facts, generated tables, figures), tools/appendix.py
(per-paper artifact digests), then pandoc + citeproc + XeLaTeX for each paper.
Generated tables are included with the marker  <!-- include: generated/NAME.md -->.
"""
import argparse, hashlib, json, os, re, shutil, subprocess, sys, tempfile
from contextlib import contextmanager
from functools import cache
from pathlib import Path

SOURCE_SUITE = Path(__file__).resolve().parent
ROOT = SOURCE_SUITE.parents[1]
SUITE = Path(os.environ.get("E142_STAGED_SUITE", SOURCE_SUITE))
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
    engine = (shutil.which("xelatex") if shutil.which("bibtex") else None) or shutil.which("tectonic")
    if engine is None:
        raise RuntimeError("Install Tectonic or both XeLaTeX and BibTeX to typeset this edition")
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
    texdir = SUITE / "tex"
    texdir.mkdir(exist_ok=True)
    tex = texdir / f"{stem}.tex"
    bib = texdir / "refs.bib"
    bib.write_bytes((SUITE / "common/refs.bib").read_bytes())
    tectonic = Path(engine).stem.lower() == "tectonic"
    if tectonic:
        # Fontspec family discovery depends on the host font database. File
        # names resolve in Tectonic's TeX bundle on a clean Windows machine.
        fonts = ["-V", "mainfont=texgyrepagella-regular.otf",
                 "-V", ("mainfontoptions=BoldFont=texgyrepagella-bold.otf,"
                        "ItalicFont=texgyrepagella-italic.otf,BoldItalicFont=texgyrepagella-bolditalic.otf"),
                 "-V", "mathfont=texgyrepagella-math.otf", "-V", "monofont=DejaVuSansMono.ttf"]
    else:
        fonts = ["-V", "mainfont=TeX Gyre Pagella", "-V", "mathfont=TeX Gyre Pagella Math",
                 "-V", "monofont=DejaVu Sans Mono"]
    run(["pandoc", *files, "-s", "--natbib", "--bibliography", "refs.bib",
         "--resource-path", str(SUITE), "--number-sections",
         "--lua-filter", str(SUITE / "common/widths.lua"),
         "--lua-filter", str(SUITE / "common/amsthm.lua"), "--toc", "--toc-depth=2",
         "-V", "documentclass=amsart", "-V", "classoption=10pt", "-V", "geometry:margin=2.2cm",
         *fonts, "-V", "linkcolor=blue", "-V", "urlcolor=blue",
         "-V", "biblio-style=plainnat", "-V", "natbiboptions=numbers,sort&compress",
         "-H", str(tmp / "header.tex"), "-t", "latex", "-o", str(tex)], cwd=texdir)
    crossref(tex)
    # Discard the previous edition's bibliography so it cannot stand in for a
    # successful BibTeX pass. Figures resolve through the relative graphicspath.
    bbl = tex.with_suffix(".bbl")
    bbl.unlink(missing_ok=True)
    if tectonic:
        run([engine, "--keep-intermediates", tex.name], cwd=texdir)
    else:
        latex = [engine, "-interaction=nonstopmode", "-halt-on-error", tex.name]
        for step in (latex, ["bibtex", stem], latex, latex):
            run(step, cwd=texdir)
    if not bbl.is_file() or "\\bibitem" not in bbl.read_text(encoding="utf-8"):
        raise ValueError(f"Missing BibTeX entries in {bbl.name}")
    pdf = tex.with_suffix(".pdf")
    if shutil.which("pdfinfo"):
        pages = subprocess.check_output(["pdfinfo", str(pdf)], text=True)
        n = int(re.search(r"Pages:\s+(\d+)", pages)[1])
    else:
        from pypdf import PdfReader
        n = len(PdfReader(pdf).pages)
    if n < 1:
        raise ValueError(f"Empty PDF for {stem}")
    pdf.replace(SUITE / pdf.name)
    (SUITE / f"{stem}.md").write_text(md, encoding="utf-8", newline="\n")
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

def render_volumes(keys):
    run([sys.executable, str(ROOT / "grok-dossier/lean-coverage/lean_coverage.py"),
         "--paper-only", str(SUITE / "generated/lean_coverage.md")])
    for tool in ("suite_data.py", "appendix.py", "navigator.py"):
        run([sys.executable, str(SOURCE_SUITE / "tools" / tool)])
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
        run([sys.executable, str(SOURCE_SUITE / "tools/verify_appendices.py"), "--pdf"])
        run([sys.executable, str(SOURCE_SUITE / "tools/verify_glyphs.py"), "--suite", str(SUITE)])


def products(directory):
    paths = [directory / f"{stem}.{ext}" for stem, _ in PAPERS.values() for ext in ("md", "pdf")]
    paths += [directory / key / "src/90_appendix.md" for key in PAPERS if key != "p3"]
    paths.extend(directory / "tex" / f"{stem}.{ext}" for stem, _ in PAPERS.values() for ext in ("tex", "bbl"))
    paths.append(directory / "tex/refs.bib")
    for subdirectory in ("generated", "figures"):
        paths.extend(p for p in (directory / subdirectory).iterdir() if p.is_file())
    return sorted(p.relative_to(directory) for p in paths)


def fingerprint(path):
    return hashlib.sha256(path.read_bytes()).digest() if path.exists() else None


@contextmanager
def publication_lock(scratch):
    # Kernel-managed lock automatically releases after an interrupted process.
    with (scratch / "five-volume-publish.lock").open("a+b") as lock:
        if os.name == "nt":
            import msvcrt
            lock.seek(0)
            msvcrt.locking(lock.fileno(), msvcrt.LK_NBLCK, 1)
        else:
            import fcntl
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        yield


def install(staged, target, original, backup):
    changed = []
    for relative in products(staged):
        incoming = fingerprint(staged / relative)
        if incoming is None:
            raise FileNotFoundError(staged / relative)
        current = fingerprint(target / relative)
        if current != incoming:
            if current != original.get(relative):
                raise RuntimeError(f"Publication changed during rendering: {relative}")
            changed.append(relative)
    installed = []
    try:
        for relative in changed:
            destination = target / relative
            if destination.exists():
                saved = backup / relative
                saved.parent.mkdir(parents=True, exist_ok=True)
                shutil.copy2(destination, saved)
            (staged / relative).replace(destination)
            installed.append(relative)
    except BaseException:
        for relative in reversed(installed):
            saved = backup / relative
            if saved.exists():
                saved.replace(target / relative)
            else:
                (target / relative).unlink()
        raise


def main():
    parser = argparse.ArgumentParser(description="Publish one verified five-volume edition or preview selected volumes.")
    parser.add_argument("volume", nargs="*", metavar="p1…p5", help="Render selected volumes in a private preview folder.")
    args = parser.parse_args()
    if set(args.volume) - PAPERS.keys():
        parser.error("Each volume must be one of " + ", ".join(PAPERS))
    keys = list(dict.fromkeys(args.volume)) or list(PAPERS)
    if os.environ.get("E142_STAGED_SUITE"):
        render_volumes(keys)
        return
    scratch = ROOT / ".tmp"
    scratch.mkdir(exist_ok=True)
    original = {p: fingerprint(SOURCE_SUITE / p) for p in products(SOURCE_SUITE)}
    with tempfile.TemporaryDirectory(prefix="edition-", dir=scratch) as temp:
        stage = Path(temp) / "suite"
        shutil.copytree(SOURCE_SUITE, stage, ignore=shutil.ignore_patterns("__pycache__", "_build"))
        env = {**os.environ, "E142_STAGED_SUITE": str(stage)}
        run([sys.executable, str(Path(__file__).resolve()), *keys], env=env)
        if set(keys) != PAPERS.keys():
            preview = Path(tempfile.mkdtemp(prefix="paper-preview-", dir=scratch))
            stage.replace(preview / "suite")
            print(f"Preview: {preview / 'suite'}")
            return
        commit = json.loads((stage / "generated/facts.json").read_bytes())["facts"]["commit"]
        with publication_lock(scratch):
            if full_commit(commit) != full_commit("HEAD"):
                raise RuntimeError("Source revision changed during rendering; rebuild at the desired checkout")
            install(stage, SOURCE_SUITE, original, Path(temp) / "backup")


if __name__ == "__main__":
    main()
