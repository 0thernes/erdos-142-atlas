#!/usr/bin/env python3
"""Render NEON4_ERDOS142_WHITE_PAPER.md to self-contained publication HTML + PDF.

Zero external CDN dependencies: converts LaTeX math notation cleanly to Unicode/HTML
subscripts/superscripts and links all 6 visually audited PNG figures as relative files
(no base64).
"""

from __future__ import annotations

import html
import re
import subprocess
import sys
from pathlib import Path

import markdown

PAPER_DIR = Path(__file__).resolve().parent
MD_PATH = PAPER_DIR / "NEON4_ERDOS142_WHITE_PAPER.md"
HTML_PATH = PAPER_DIR / "NEON4_ERDOS142_WHITE_PAPER.html"
PDF_PATH = PAPER_DIR / "NEON4_ERDOS142_WHITE_PAPER.pdf"

CHROME_CANDIDATES = [
    Path(r"C:\Program Files\Google\Chrome\Application\chrome.exe"),
    Path(r"C:\Program Files (x86)\Google\Chrome\Application\chrome.exe"),
    Path("/usr/bin/google-chrome"),
    Path("/usr/bin/chromium"),
    Path("/usr/bin/chromium-browser"),
]


def _tex_to_html(expr: str) -> str:
    """Convert inline/display LaTeX math into clean Unicode + HTML sup/sub."""
    s = expr.strip()
    # Handle matrix block in SoS section cleanly
    s = re.sub(
        r"\\begin\{pmatrix\}(.*?)\\end\{pmatrix\}",
        lambda m: "[" + m.group(1).replace("\\\\", "; ").replace("&", ", ") + "]",
        s,
        flags=re.S,
    )
    # Escape the formula text before inserting the renderer's own HTML tags.
    s = html.escape(s, quote=False)
    # Remove sizing / spacing commands
    for tok in [
        r"\left", r"\right", r"\bigl", r"\bigr", r"\Bigl", r"\Bigr",
        r"\!", r"\,", r"\;", r"\:", r"\quad", r"\qquad", r"\ ",
    ]:
        s = s.replace(tok, " " if tok in (r"\;", r"\quad", r"\qquad", r"\ ") else "")

    # Text / operator wrappers (insert boundary space after a preceding control word like \cdot\text{scale})
    s = s.replace(r"\text{--}", "–")
    s = re.sub(r"(\\[A-Za-z]+)(?=\\(?:mathrm|text|operatorname)\{)", r"\1 ", s)
    s = re.sub(r"\\pmod\{([^{}]*)\}", r" (mod \1)", s)
    s = re.sub(r"\\pmod\s+([A-Za-z0-9]+)", r" (mod \1)", s)
    s = re.sub(r"\\(?:mathrm|text|operatorname)\{([^{}]*)\}", r"\1", s)
    s = re.sub(r"\\mathbf\{([^{}]*)\}", r"<b>\1</b>", s)
    s = re.sub(r"\\tilde\{\\mathbb\{E\}\}", "Ẽ", s)
    s = re.sub(r"\\mathbb\{N\}", "ℕ", s)
    s = re.sub(r"\\mathbb\{Z\}", "ℤ", s)
    s = re.sub(r"\\mathbb\{Q\}", "ℚ", s)
    s = re.sub(r"\\mathbb\{R\}", "ℝ", s)
    s = re.sub(r"\\mathbb\{F\}", "𝔽", s)
    s = re.sub(r"\\mathbb\{E\}", "𝔼", s)
    s = re.sub(r"\\mathcal\{E\}", "ℰ", s)
    s = re.sub(r"\\mathcal\{F\}", "ℱ", s)
    s = re.sub(r"\\mathcal\{G\}", "𝒢", s)
    s = re.sub(r"\\mathcal\{H\}", "ℋ", s)
    s = re.sub(r"\\mathcal\{L\}", "ℒ", s)

    # Clean grouping braces for thousands separators like 14{,}273 BEFORE \frac parsing
    s = s.replace("{,}", ",")

    # \frac and \tfrac (three passes for nested)
    for _ in range(3):
        s = re.sub(r"\\t?frac\{([^{}]+)\}\{([^{}]+)\}", r"(\1)/(\2)", s)
        s = re.sub(r"\\binom\{([^{}]+)\}\{([^{}]+)\}", r"C(\1, \2)", s)
        s = re.sub(r"\\sqrt\{([^{}]+)\}", r"√(\1)", s)

    # Named symbols & operators (longest first)
    repls = [
        (r"^\top", "<sup>T</sup>"),
        (r"\varepsilon", "ε"), (r"\epsilon", "ε"),
        (r"\limsup", "lim sup"), (r"\liminf", "lim inf"),
        (r"\setminus", "∖"), (r"\subseteq", "⊆"), (r"\implies", "⇒"),
        (r"\coloneqq", "≔"), (r"\colon", ":"),
        (r"\approx", "≈"), (r"\succeq", "⪰"), (r"\mapsto", "↦"),
        (r"\lfloor", "⌊"), (r"\rfloor", "⌋"), (r"\lceil", "⌈"), (r"\rceil", "⌉"),
        (r"\lvert", "|"), (r"\rvert", "|"), (r"\lVert", "‖"), (r"\rVert", "‖"),
        (r"\varnothing", "∅"), (r"\emptyset", "∅"),
        (r"\langle", "⟨"), (r"\rangle", "⟩"),
        (r"\forall", "∀"), (r"\exists", "∃"), (r"\notin", "∉"),
        (r"\leftrightarrow", "↔"), (r"\partial", "∂"), (r"\oplus", "⊕"),
        (r"\varphi", "φ"), (r"\Omega", "Ω"), (r"\delta", "δ"), (r"\tau", "τ"),
        (r"\land", "∧"), (r"\lor", "∨"), (r"\cup", "∪"), (r"\cap", "∩"),
        (r"\equiv", "≡"), (r"\times", "×"), (r"\Theta", "Θ"),
        (r"\Delta", "Δ"), (r"\alpha", "α"), (r"\beta", "β"),
        (r"\ldots", "…"), (r"\dots", "…"), (r"\cdots", "⋯"),
        (r"\star", "⋆"), (r"\rho", "ρ"), (r"\mid", "|"),
        (r"\cdot", "·"), (r"\text", ""), (r"\max", "max"), (r"\min", "min"),
        (r"\log", "log"), (r"\exp", "exp"),
        (r"\lim", "lim"), (r"\ln", "ln"), (r"\eta", "η"), (r"\top", "ᵀ"),
        (r"\sum", "∑"), (r"\leq", "≤"), (r"\geq", "≥"), (r"\neq", "≠"),
        (r"\neg", "¬"), (r"\sim", "~"), (r"\le", "≤"), (r"\ge", "≥"),
        (r"\infty", "∞"), (r"\in", "∈"), (r"\to", "→"), (r"\gg", "≫"), (r"\ll", "≪"),
        (r"\pm", "±"), (r"\pi", "π"), (r"\%", "%"), (r"\{", "{"), (r"\}", "}"),
    ]
    for old, new in repls:
        if old.startswith("\\") and len(old) > 2 and old[1:].isalpha():
            s = re.sub(re.escape(old) + r"(?![A-Za-z])", new, s)
        else:
            s = s.replace(old, new)

    # Braced superscripts / subscripts (two passes)
    for _ in range(3):
        s = re.sub(r"\^\{([^{}]+)\}", r"<sup>\1</sup>", s)
        s = re.sub(r"_\{([^{}]+)\}", r"<sub>\1</sub>", s)
    # Single-char superscripts / subscripts (including Greek & operators)
    s = re.sub(r"\^([A-Za-z0-9\*⋆'αβεηΔ⊕∂τΩφδ∞±+-])", r"<sup>\1</sup>", s)
    s = re.sub(r"_([A-Za-z0-9αβεητΩφδ∞])", r"<sub>\1</sub>", s)
    # Clean grouping braces for thousands separators like 14{,}273
    s = s.replace("{,}", ",")
    s = re.sub(r"\s+", " ", s).strip()
    return f'<span class="math">{s}</span>'


def preprocess_markdown(md_text: str) -> str:
    """Protect code fences/spans, replace math spans, and embed local PNGs."""
    # Unescape currency \$ -> placeholder
    md_text = md_text.replace(r"\$", "&#36;")

    # Split out fenced code blocks and inline code spans so we never touch them
    parts = re.split(r"(^```[^\n]*\n[\s\S]*?^```[ \t]*$|`[^`\n]+`)", md_text, flags=re.M)

    for i in range(0, len(parts), 2):
        seg = parts[i]
        # Display math $$...$$
        seg = re.sub(
            r"\$\$([\s\S]+?)\$\$",
            lambda m: f'\n<div class="math-display">{_tex_to_html(m.group(1))}</div>\n',
            seg,
        )
        # Inline math $...$
        seg = re.sub(
            r"(?<!\$)\$([^\$\n]+?)\$(?!\$)",
            lambda m: _tex_to_html(m.group(1)),
            seg,
        )
        parts[i] = seg

    out = "".join(parts)

    # Link relative PNG images (no base64; keeps the secret scanner honest)
    def _embed_img(m: re.Match[str]) -> str:
        alt, rel = m.group(1), m.group(2)
        img_path = (PAPER_DIR / rel).resolve()
        if not img_path.exists():
            raise FileNotFoundError(f"Figure not found: {img_path}")
        return (
            f'<figure class="paper-fig">'
            f'<img src="{html.escape(rel)}" alt="{html.escape(alt)}"/>'
            f"</figure>"
        )

    out = re.sub(r"!\[([^\]]*)\]\(([^)]+\.png)\)", _embed_img, out)
    return out


CSS = """
@page {
  size: letter;
  margin: 0.56in 0.65in 0.60in 0.65in;
}
* { box-sizing: border-box; }
body {
  font-family: Georgia, "Times New Roman", serif;
  font-size: 9.75pt;
  line-height: 1.42;
  color: #1a1f29;
  max-width: 8.2in;
  margin: 0 auto;
  padding: 0 0.08in;
  background: #ffffff;
}
h1 {
  font-size: 17.5pt;
  line-height: 1.24;
  color: #0d1b2a;
  margin: 0 0 10px 0;
  padding-bottom: 8px;
  border-bottom: 2.2px solid #1b4965;
}
h2 {
  font-size: 12.6pt;
  color: #1b4965;
  margin: 18px 0 7px 0;
  padding-bottom: 3px;
  border-bottom: 1px solid #cbd5e1;
  page-break-after: avoid;
  break-after: avoid;
}
h3 {
  font-size: 10.8pt;
  color: #243b53;
  margin: 12px 0 5px 0;
  page-break-after: avoid;
  break-after: avoid;
}
p { margin: 0 0 8px 0; text-align: justify; }
ul, ol { margin: 4px 0 9px 0; padding-left: 20px; }
li { margin-bottom: 4px; }
blockquote {
  margin: 9px 0;
  padding: 8px 12px;
  background: #f4f7fb;
  border-left: 3.5px solid #1b4965;
  border-radius: 2px;
  break-inside: avoid;
}
blockquote p { text-align: left; }
blockquote p:last-child { margin-bottom: 0; }
code {
  font-family: Consolas, "Courier New", monospace;
  font-size: 8.6pt;
  background: #f1f5f9;
  padding: 1px 4px;
  border-radius: 3px;
  color: #0f172a;
}
pre {
  font-family: Consolas, "Courier New", monospace;
  font-size: 7.7pt;
  line-height: 1.32;
  background: #f8fafc;
  border: 1px solid #cbd5e1;
  border-radius: 4px;
  padding: 9px 11px;
  overflow-x: auto;
  white-space: pre-wrap;
  word-break: break-word;
  break-inside: avoid;
}
pre code { background: none; padding: 0; font-size: inherit; }
table {
  width: 100%;
  max-width: 100%;
  border-collapse: collapse;
  margin: 9px 0 12px 0;
  font-size: 8.3pt;
  line-height: 1.32;
  break-inside: avoid;
}
th {
  background: #1b4965;
  color: #ffffff;
  font-weight: 600;
  text-align: left;
  padding: 5px 6px;
  border: 1px solid #1b4965;
  overflow-wrap: break-word;
}
td {
  padding: 4.5px 6px;
  border: 1px solid #cbd5e1;
  vertical-align: top;
  overflow-wrap: break-word;
}
tr:nth-child(even) td { background: #f8fafc; }
.math {
  font-family: "Cambria Math", Georgia, serif;
  white-space: nowrap;
}
td .math, th .math {
  white-space: normal;
}
.math-display {
  text-align: center;
  margin: 9px 0 11px 0;
  font-size: 10.6pt;
  break-inside: avoid;
}
.math-display .math { white-space: normal; }
figure.paper-fig {
  margin: 9px 0 4px 0;
  text-align: center;
  break-inside: avoid;
  page-break-after: avoid;
  break-after: avoid;
}
figure.paper-fig img {
  max-width: 100%;
  max-height: 3.92in;
  width: auto;
  height: auto;
  border: 1px solid #cbd5e1;
  border-radius: 3px;
}
figure.paper-fig + p {
  font-size: 8.8pt;
  color: #334155;
  text-align: left;
  margin-bottom: 12px;
}
hr {
  border: none;
  border-top: 1px solid #cbd5e1;
  margin: 12px 0;
}
a { color: #1b4965; text-decoration: none; }
a:hover { text-decoration: underline; }
"""


def main() -> int:
    raw_md = MD_PATH.read_text(encoding="utf-8")
    prepped = preprocess_markdown(raw_md)
    body_html = markdown.markdown(
        prepped,
        extensions=["tables", "fenced_code", "sane_lists"],
    )

    # Sanity check: ensure no raw LaTeX commands leaked into non-code HTML
    no_code = re.sub(r"<(pre|code)\b[^>]*>[\s\S]*?</\1>", "", body_html)
    leaks = re.findall(r"\\(?:frac|tfrac|sqrt|beta|Theta|mathrm|mathbb|mathcal|left|right|le\b|ge\b|log|exp)", no_code)
    if leaks:
        print(f"WARNING: raw LaTeX tokens detected in HTML: {set(leaks)}", file=sys.stderr)

    full_html = f"""<!DOCTYPE html>
<html lang="en">
<head>
  <meta charset="utf-8"/>
  <meta name="viewport" content="width=device-width, initial-scale=1"/>
  <title>Structural Boundaries Around Erdős Problem #142 — Alexander Stephen Donahue (0thernes)</title>
  <style>{CSS}</style>
</head>
<body>
{body_html}
</body>
</html>
"""
    HTML_PATH.write_text(full_html, encoding="utf-8", newline="\n")
    print(f"Wrote {HTML_PATH} ({HTML_PATH.stat().st_size:,} bytes, raw LaTeX leaks={len(leaks)})")

    chrome = next((p for p in CHROME_CANDIDATES if p.exists()), None)
    if chrome is None:
        print("Chrome not found; skipping PDF print.", file=sys.stderr)
        return 1

    file_uri = HTML_PATH.resolve().as_uri()
    cmd = [
        str(chrome),
        "--headless=new",
        "--disable-gpu",
        "--no-sandbox",
        "--no-pdf-header-footer",
        f"--print-to-pdf={PDF_PATH.resolve()}",
        file_uri,
    ]
    res = subprocess.run(cmd, capture_output=True, text=True)
    if res.returncode != 0 or not PDF_PATH.exists():
        print(f"Chrome PDF failed ({res.returncode}): {res.stderr}", file=sys.stderr)
        return 1
    raw_size = PDF_PATH.stat().st_size

    # Strip Chromium StructTreeRoot bloat and compress content streams so PDF stays well below A24 (5 MiB)
    try:
        from pypdf import PdfReader, PdfWriter

        reader = PdfReader(str(PDF_PATH))
        writer = PdfWriter()
        for page in reader.pages:
            writer.add_page(page)
        for page in writer.pages:
            page.compress_content_streams()
        if reader.metadata:
            writer.add_metadata(
                {k: str(v) for k, v in reader.metadata.items() if isinstance(k, str) and v is not None}
            )
        tmp_pdf = PDF_PATH.with_suffix(".clean.pdf")
        with tmp_pdf.open("wb") as fh:
            writer.write(fh)
        tmp_pdf.replace(PDF_PATH)
        clean_size = PDF_PATH.stat().st_size
        print(
            f"Wrote {PDF_PATH} ({clean_size:,} bytes; stripped {raw_size - clean_size:,} bytes of Chromium StructTreeRoot bloat; pages={len(writer.pages)})"
        )
    except Exception as exc:
        print(f"Wrote {PDF_PATH} ({raw_size:,} bytes; pypdf cleanup skipped: {exc})")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
