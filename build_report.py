"""Typeset the local research packet with Pandoc and the Python typst package."""
import re
import shutil
import subprocess
from pathlib import Path

import typst


ROOT = Path(__file__).resolve().parent
CHAPTERS = ["ERDOS_142.md", "FRONTIER.md", "SCALE_COMPARISON.md", "RESEARCH_ROUTES.md"]
STYLE = """
#let sect = $∩$
#set document(title: "Erdős #142 — Progression-free sets and the cost of changing scale")
#set page(paper: "us-letter", margin: (x: 0.82in, top: 0.78in, bottom: 0.78in),
  header: context if counter(page).get().first() > 1 {
    text(size: 8pt, fill: rgb("#47616a"))[ERDŐS \\#142 #h(1fr) PROGRESSION-FREE SETS]
  },
  footer: context align(right, text(size: 8pt, fill: rgb("#47616a"), counter(page).display("1"))))
#set text(font: ("Cambria", "Libertinus Serif"), size: 10.2pt, lang: "en")
#set par(justify: false, leading: 0.62em, spacing: 0.8em)
#set table(inset: 4pt, stroke: none)
#show table: set text(size: 8.4pt)
#show link: set text(fill: rgb("#125b69"))
#show heading: set text(font: ("Calibri", "Libertinus Sans"), fill: rgb("#193948"))
#show heading.where(level: 1): set text(size: 17pt)
#show heading.where(level: 2): set text(size: 12.5pt)
#show figure.caption: set text(size: 9pt, fill: rgb("#47616a"))
#text(size: 9pt, fill: rgb("#125b69"), weight: "bold")[RESEARCH NOTE #h(1fr) NOVEMBER 29, 2026]
#v(5pt)
#text(font: ("Cambria","Libertinus Serif"), size: 33pt, weight: "bold")[Erdős \\#142]
#v(2pt)
#text(size: 14pt, fill: rgb("#315561"))[Progression-free sets, local obstructions, and the cost of changing scale]
#v(8pt)
#line(length: 100%, stroke: 0.8pt + rgb("#72a19e"))
"""


def pdf_link(match):
    label, target = match.group(1, 2)
    if target in CHAPTERS:
        return f"[{label}](#chapter-{CHAPTERS.index(target)})"
    if not re.match(r"[a-z]+:|#", target):
        return f"{label} ({chr(96)}{target}{chr(96)})"
    return match.group(0)


def main():
    exe = shutil.which("pandoc")
    if not exe:
        import pypandoc
        exe = pypandoc.get_pandoc_path()
    sections = []
    for i, file in enumerate(CHAPTERS):
        source = (ROOT / file).read_text(encoding="utf-8")
        source = re.sub(r"\A---\n.*?\n---\n", "", source, count=1, flags=re.S)
        source = re.sub(r"^(## [^\n]+)$", rf"\1 {{#chapter-{i}}}", source, count=1, flags=re.M)
        source = re.sub(r"(?<!!)\[([^]\n]+)\]\(([^()\s]+)\)", pdf_link, source)
        result = subprocess.run([exe, "-f", "markdown", "-t", "typst", "--shift-heading-level-by=-1"],
                                input=source, text=True, encoding="utf-8", cwd=ROOT,
                                stdout=subprocess.PIPE, check=True)
        output = result.stdout
        if i == 0:
            output = output.replace("columns: (" + ", ".join(["16.67%"] * 6) + "),",
                                    "columns: (6%, 7%, 12%, 15%, 48%, 12%),")
        if i in (1, 3):
            widths = "(12%, 42%, 46%)" if i == 1 else "(25%, 37%, 38%)"
            output = output.replace("columns: (33.33%, 33.33%, 33.33%)", "columns: " + widths)
        sections.append(output)
    document = STYLE + "\n#v(9pt, weak: true)\n".join(sections)
    typst.compile(document.encode("utf-8"), output=str(ROOT / "Erdos-142-research.pdf"), root=str(ROOT))


if __name__ == "__main__":
    main()
