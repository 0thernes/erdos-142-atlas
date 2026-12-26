#!/usr/bin/env python3
"""Build the GitHub Pages front page from the research dossier.

Historical source: reports/Erdős 142 Opus research dossier.md
Output:  site/index.html                               (one self-contained HTML page)

Usage:
    python site/build_site.py                 write site/index.html
    python site/build_site.py --check         exit 1 if site/index.html is out of date
    python site/build_site.py --fragment OUT  also write the front-page fragment
    python site/build_site.py --dossier-fragment OUT  export the current two-part dossier

The 30 November 2026 narrative is rendered faithfully from the report. A
current-status preamble and companion pages (papers, Lean, certificates, atlas)
are generated from the live registers so the published site cannot go stale.
`python site/build_site.py --check` confirms that the committed HTML matches a
fresh build. Install the generators from site/requirements.txt.
"""
from __future__ import annotations

import argparse
import hashlib
import html
import re
import sys
import urllib.parse
from pathlib import Path

from latex2mathml.converter import convert as mathml
from markdown_it import MarkdownIt

from dossier import EXTRA_STYLE, current_sections, ladder as dossier_ladder
from live_status import facts as live_facts
from notation import notate
from pages_extra import diagrams_inner, principles_inner
from synthesis import period35_figure, synthesis_html

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / "reports" / "Erd\u0151s 142 Opus research dossier.md"
OUT = ROOT / "site" / "index.html"

REPO_URL = "https://github.com/0thernes/erdos-142-atlas"
SITE_URL = "https://0thernes.github.io/erdos-142-atlas/"


def atlas_version() -> str:
    return (ROOT / "VERSION").read_text(encoding="utf-8").strip()


def release_notes_path() -> str:
    """A working version may precede its dedicated release notes."""
    notes = f"docs/RELEASE_v{atlas_version()}.md"
    return notes if (ROOT / notes).is_file() else "CHANGELOG.md"


def release_url() -> str:
    return REPO_URL + "/blob/main/VERSION"

PUBLIC_TITLE = "Erd\u0151s #142 Research Dossier"
DESCRIPTION = ("A research dossier on Erd\u0151s Problem #142, the asymptotic formula for r_k(N): "
               "the bounds for every k, the 2026 AI claims and their grades, and registers of every "
               "conflict and gap. AI-assisted, not peer-reviewed.")
CREDIT = "A multi-AI research collaboration directed by Alexander Stephen Donahue (0thernes)."
EDITION = "12 December 2026 (Pacific Time)"
DOSSIER_DESCRIPTION = ("The current Erd\u0151s #142 research dossier: bounds for every k, the bounded-difference "
                       "ladder, exact values, formal status, AI-era claims and their checks, register counts and "
                       "the work of every contributing system. AI-assisted, not peer-reviewed; the problem is open.")
SHORT = {
    1: "Bottom line", 2: "The problem, exactly", 3: "Frontier tables", 4: "The 2026 AI wave",
    5: "Does a formula exist?", 6: "The ratio question", 7: "Constructions and walls",
    8: "Exact values and certificates", 9: "Formalization", 10: "Analogues and portals",
    11: "Reasoning modes", 12: "The nineteen zones", 13: "Errors and contradictions",
    14: "Cross-model deduplication", 15: "Gaps, holes and blindspots",
    16: "Sub-problems and attack plans", 17: "Self-awareness and validity",
    18: "Handoffs and user decisions", 19: "Conclusion", 20: "Methods and provenance",
    21: "References",
}
MONTHS = ["January", "February", "March", "April", "May", "June", "July", "August", "September",
          "October", "November", "December"]


def esc(s: str) -> str:
    return html.escape(s, quote=True)


def file_url(path: str) -> str:
    """GitHub URL for a project-relative path."""
    kind = "tree" if path.endswith("/") or "." not in path.rsplit("/", 1)[-1] else "blob"
    return "%s/%s/main/%s" % (REPO_URL, kind, urllib.parse.quote(path.rstrip("/")))


# ---------- text typesetting: plain-text sub- and superscripts, outside <code> and tags ----------
TAG = re.compile(r"(<[^>]+>)")
SUB_BRACE = re.compile(r"_\{([^{}]{1,24})\}")
SUB_MULTI = re.compile(
    r"(?<![A-Za-z0-9_.])(SA|cap|log)_([0-9krt]+)(?![A-Za-z0-9_])"
    r"|(?<![A-Za-z0-9_.])(U)_(full)(?![A-Za-z0-9_])"
    r"|(?<![A-Za-z0-9_.])(M)_(MF|BF)(?![A-Za-z0-9_])"
    r"|(?<![A-Za-z0-9_.])(A)_(AF|EF)(?![A-Za-z0-9_])"
    r"|(?<![A-Za-z0-9_.\u2124])([ZQHD\u2124])_(\d{1,3})(?![A-Za-z0-9_])"
)
SUB_SIMPLE = re.compile(
    r"(?<![A-Za-z0-9_\u0370-\u03FF\u2124])([A-Za-z\u0391-\u03A9\u03B1-\u03C9\u2124])_([A-Za-z0-9\u221E])(?![A-Za-z0-9_])")
LOG_SUB = re.compile(r"\blog_(\d+)")
SUP_BRACE = re.compile(r"\^\{([^{}]{1,80})\}")
SUP_SIMPLE = re.compile(r"\^([\u2212-]?(?:\d+(?:\.\d+)?|[A-Za-z])|\+)")


def _sub_multi(m: re.Match) -> str:
    pairs = [(1, 2), (3, 4), (5, 6), (7, 8), (9, 10)]
    for a, b in pairs:
        if m.group(a) is not None:
            return "%s<sub>%s</sub>" % (m.group(a), m.group(b))
    return m.group(0)


def typeset(fragment: str) -> str:
    out, in_code = [], 0
    for part in TAG.split(fragment):
        if part.startswith("<") and part.endswith(">"):
            if re.match(r"<code[\s>]", part):
                in_code += 1
            elif part == "</code>":
                in_code -= 1
            out.append(part)
            continue
        if in_code or not part:
            out.append(part)
            continue
        part = SUB_BRACE.sub(lambda m: "<sub>%s</sub>" % m.group(1), part)
        part = SUB_MULTI.sub(_sub_multi, part)
        part = SUB_SIMPLE.sub(lambda m: "%s<sub>%s</sub>" % (m.group(1), m.group(2)), part)
        part = LOG_SUB.sub(lambda m: "log<sub>%s</sub>" % m.group(1), part)
        prev = None
        while prev != part:
            prev = part
            part = SUP_BRACE.sub(lambda m: "<sup>%s</sup>" % m.group(1), part)
        part = SUP_SIMPLE.sub(lambda m: "<sup>%s</sup>" % m.group(1), part)
        out.append(part)
    return "".join(out)


FIGURE = """
<figure class="window" aria-labelledby="win-title">
  <p class="window-title" id="win-title">The exponent window for k = 3</p>
  <div class="win-row">
    <span class="win-label">Refereed results: 1/12 \u2264 \u03b8\u2083 \u2264 1/2</span>
    <div class="track"><span class="bar solid" style="left:16.6667%"></span></div>
  </div>
  <div class="win-row">
    <span class="win-label">If Raghavan's 2026 preprint holds: 1/6 \u2264 \u03b8\u2083 \u2264 1/2</span>
    <div class="track"><span class="bar hatched" style="left:33.3333%"></span></div>
  </div>
  <div class="axis" aria-hidden="true">
    <span class="tick first" style="left:0">0</span>
    <span class="tick" style="left:16.6667%">1/12</span>
    <span class="tick low" style="left:22.2222%">1/9</span>
    <span class="tick" style="left:33.3333%">1/6</span>
    <span class="tick last" style="left:100%">1/2</span>
  </div>
  <figcaption>Here \u03b8\u2083 is any limiting value of log log(N/r\u2083(N)) / log log N, the exponent of the shortfall, drawn to scale from 0 to 1/2. Upper bounds on r\u2083 move the left end: 1/12 is Kelley and Meka's refereed bound, 1/9 is an arXiv-only preprint, and 1/6 is Raghavan's unrefereed preprint. Behrend-type constructions give an upper bound of 1/2 on every such limiting value. Whether a single \u03b8\u2083 exists is open, and an asymptotic formula needs far more than this exponent.</figcaption>
</figure>
"""

STYLE = r"""
/* Layout: a reference manual. A contents rail on the left, one reading column,
   and tables that break out of the measure and scroll inside their own boxes. */
:root {
  --bg: #F5F8F6; --surface: #FFFFFF; --surface-2: #EBF0EC; --fg: #14201B; --fg-muted: #52625B;
  --line: #D3DCD6; --accent: #0E6B4E; --accent-soft: #D8EEE4; --warn: #7A5200; --warn-soft: #F5E9CC;
  --font-display: "Space Grotesk", "Inter", system-ui, -apple-system, "Segoe UI", Roboto, sans-serif;
  --font-text: "STIX Two Text", Cambria, Georgia, "Times New Roman", serif;
  --font-ui: "Inter", system-ui, -apple-system, "Segoe UI", Roboto, "Helvetica Neue", Arial, sans-serif;
  --font-mono: "JetBrains Mono", ui-monospace, "Cascadia Mono", Consolas, Menlo, monospace;
  --measure: 70ch;
}
@media (prefers-color-scheme: dark) {
  :root:not([data-theme="light"]) {
    --bg: #0F1714; --surface: #151F1B; --surface-2: #1D2924; --fg: #E4EBE7; --fg-muted: #9DB0A7;
    --line: #2C3B35; --accent: #6FD3A8; --accent-soft: #17352A; --warn: #E6BA5C; --warn-soft: #3A2E12;
    color-scheme: dark;
  }
}
:root[data-theme="dark"] {
  --bg: #0F1714; --surface: #151F1B; --surface-2: #1D2924; --fg: #E4EBE7; --fg-muted: #9DB0A7;
  --line: #2C3B35; --accent: #6FD3A8; --accent-soft: #17352A; --warn: #E6BA5C; --warn-soft: #3A2E12;
  color-scheme: dark;
}
*, *::before, *::after { box-sizing: border-box; }
body { margin: 0; background: var(--bg); color: var(--fg); font-family: var(--font-text); font-size: 1.0625rem; line-height: 1.65; }
body::before { content: ""; position: fixed; inset: 0 0 auto; height: env(safe-area-inset-top, 0px); z-index: 10; background: var(--bg); }
img { max-width: 100%; }
.page { padding-left: max(16px, env(safe-area-inset-left, 0px)); padding-right: max(16px, env(safe-area-inset-right, 0px)); padding-block: 1.25rem 4rem; }
.inner { max-width: 84rem; margin-inline: auto; }
a:focus-visible, summary:focus-visible, .table-wrap:focus-visible { outline: 2px solid var(--accent); outline-offset: 2px; }
.skip-nav { position: fixed; z-index: 20; inset-inline-start: 1rem; top: -8rem; padding: .5rem .8rem; background: var(--bg); color: var(--accent); }
.skip-nav:focus { top: 1rem; }

.sitebar { display: flex; flex-wrap: wrap; align-items: baseline; gap: .4rem 1.4rem; margin-bottom: 1.6rem; padding-bottom: .9rem; border-bottom: 1px solid var(--line); font: 500 .86rem/1.4 var(--font-ui); }
.sitebar .brand { color: var(--fg); font: 700 .95rem/1.4 var(--font-display); letter-spacing: -.01em; text-decoration: none; }
.sitebar nav { display: flex; flex-wrap: wrap; gap: .3rem 1.2rem; }
.sitebar nav a { color: var(--accent); text-underline-offset: 3px; }

.masthead { display: grid; gap: 1rem; padding-bottom: 1.6rem; margin-bottom: 1.9rem; border-bottom: 1px solid var(--line); }
.notice { justify-self: start; margin: 0; padding: .4rem .7rem; border-radius: 4px; background: var(--warn-soft); color: var(--warn); font: 600 .76rem/1.3 var(--font-ui); letter-spacing: .05em; text-transform: uppercase; }
h1 { margin: 0; max-width: 24em; font: 700 clamp(1.75rem, 1.15rem + 2.4vw, 2.75rem)/1.1 var(--font-display); letter-spacing: -.02em; text-wrap: balance; }
.status dl { margin: .5rem 0 1rem; }
.status dt { margin-top: .85rem; font-weight: 650; }
.status dd { margin: .15rem 0; }
.status { margin: 0; max-width: var(--measure); padding: .85rem 1rem; border: 1px solid var(--line); border-radius: 6px; background: var(--surface); font-size: 1rem; line-height: 1.55; }
.current { max-width: none; border-color: var(--accent); background: var(--accent-soft); }
.current h2 { margin: 0 0 .55rem; font: 600 .76rem/1.3 var(--font-ui); letter-spacing: .05em; text-transform: uppercase; }
.facts { width: 100%; border-collapse: collapse; font-size: .95rem; line-height: 1.45; }
.facts th, .facts td { text-align: left; vertical-align: top; padding: .4rem .75rem .4rem 0; border-bottom: 1px solid var(--line); }
.facts th { color: var(--fg-muted); font: 600 .78rem/1.35 var(--font-ui); white-space: nowrap; width: 13rem; }
.facts tr:last-child th, .facts tr:last-child td { border-bottom: 0; }
.sitebar nav a[aria-current="page"] { color: var(--fg); font-weight: 600; text-decoration: none; }
img.fig { display: block; max-width: min(100%, 52rem); height: auto; margin: .6rem 0 1.2rem; border: 1px solid var(--line); border-radius: 6px; background: var(--surface); }
.companion { max-width: var(--measure); }
.companion h1 { margin-bottom: .4rem; }

.diagram { width: 100%; height: auto; margin: 1.1rem 0 .3rem; display: block; }
.diagram .axis { stroke: var(--line); stroke-width: 1; }
.diagram .series { fill: none; stroke: var(--accent); stroke-width: 2.2; stroke-linejoin: round; stroke-linecap: round; }
.diagram .dot { fill: var(--accent); }
.diagram .tick { fill: var(--fg-muted); font: 400 .68rem var(--font-ui); }
.diagram .axlabel { fill: var(--fg-muted); font: 400 .74rem var(--font-ui); text-anchor: middle; }
.tally { list-style: none; margin: .6rem 0 1.5rem; padding: 0; columns: 2; column-gap: 2rem; }
.tally li { display: flex; gap: .55rem; align-items: baseline; break-inside: avoid; font: 400 .9rem/1.7 var(--font-ui); }
.tally .n { font-variant-numeric: tabular-nums; color: var(--accent); min-width: 2.8rem; text-align: right; }
.principles { padding-left: 1.35rem; margin: .8rem 0 1.4rem; }
.principles li { margin-bottom: .95rem; }
.principles .head { font-weight: 600; color: var(--fg); margin: 0 0 .15rem; }
table.ladder { width: 100%; border-collapse: collapse; font: 400 .86rem/1.5 var(--font-ui); margin: .7rem 0 1.3rem; }
table.ladder th, table.ladder td { text-align: left; padding: .4rem .6rem; border-bottom: 1px solid var(--line); vertical-align: top; }
table.ladder th { color: var(--fg-muted); font-weight: 600; font-size: .76rem; text-transform: uppercase; letter-spacing: .05em; }
table.ladder caption { caption-side: bottom; color: var(--fg-muted); font: 400 .78rem/1.5 var(--font-ui); padding-top: .55rem; text-align: left; }

.meta { margin: 0; max-width: 92ch; color: var(--fg-muted); font: 400 .82rem/1.55 var(--font-ui); }

.layout { display: grid; grid-template-columns: 16.5rem minmax(0, 1fr); gap: 2.75rem; align-items: start; }
.rail { position: sticky; top: calc(env(safe-area-inset-top, 0px) + 1rem); max-height: calc(100vh - 2rem); overflow: auto; padding-right: .25rem; font: 400 .82rem/1.35 var(--font-ui); }
.rail-title { margin: 0 0 .5rem .4rem; color: var(--fg-muted); font: 600 .72rem/1.3 var(--font-ui); letter-spacing: .06em; text-transform: uppercase; }
.doc { min-width: 0; }
.toc-mobile { display: none; margin-bottom: 1.5rem; border: 1px solid var(--line); border-radius: 6px; background: var(--surface); font: 400 .9rem/1.35 var(--font-ui); }
.toc-mobile summary { padding: .7rem .9rem; font-weight: 600; cursor: pointer; }
.toc-mobile .toc { padding: 0 .5rem .6rem; }
.toc, .toc-sub { display: grid; gap: .1rem; margin: 0; padding: 0; list-style: none; }
.toc a { display: grid; grid-template-columns: 1.7rem minmax(0, 1fr); gap: .3rem; padding: .3rem .4rem; border-radius: 4px; color: var(--fg); font-weight: 500; text-decoration: none; }
.toc a:hover { background: var(--surface-2); }
.toc a[aria-current="true"] { background: var(--accent-soft); color: var(--accent); }
.tocnum { color: var(--fg-muted); font-variant-numeric: tabular-nums; }
.toc a[aria-current="true"] .tocnum { color: inherit; }
.toc-sub { display: none; margin: .1rem 0 .4rem 1.3rem; }
.toc li.open > .toc-sub { display: grid; }
.toc-sub a { grid-template-columns: 2.1rem minmax(0, 1fr); padding: .2rem .4rem; color: var(--fg-muted); font-size: .78rem; font-weight: 400; }

.prose { overflow-wrap: anywhere; }
.prose > p, .prose > ul, .prose > ol, .prose > blockquote { max-width: var(--measure); }
.prose p, .prose li { overflow-wrap: anywhere; }
.prose p { margin: 0 0 1.05em; }
.prose h2 { max-width: 46rem; margin: 3.2rem 0 1rem; padding-top: 1.4rem; border-top: 1px solid var(--line); font: 700 clamp(1.3rem, 1.08rem + .9vw, 1.7rem)/1.2 var(--font-display); letter-spacing: -.012em; text-wrap: balance; scroll-margin-top: calc(env(safe-area-inset-top, 0px) + 1rem); }
.prose h3 { max-width: 46rem; margin: 2.1rem 0 .7rem; font: 600 1.12rem/1.3 var(--font-ui); text-wrap: balance; scroll-margin-top: calc(env(safe-area-inset-top, 0px) + 1rem); }
.secnum { margin-right: .55em; color: var(--accent); font-variant-numeric: tabular-nums; }
sub, sup { font-size: .72em; line-height: 0; }
.prose a { color: var(--accent); text-decoration-thickness: 1px; text-underline-offset: 2px; overflow-wrap: anywhere; }
.prose a.fileref { color: inherit; text-decoration: underline dotted var(--fg-muted); text-underline-offset: 3px; }
.prose a.fileref:hover { color: var(--accent); }
.prose code { padding: .08em .3em; border-radius: 3px; background: var(--surface-2); font: 400 .84em var(--font-mono); overflow-wrap: anywhere; }
.prose ul, .prose ol { margin: 0 0 1.05em; padding-left: 1.35em; }
.prose li { margin: .3em 0; }
.period-example { margin: 1rem 0 1.4rem; }
.prose .period-example ol { display: grid; grid-template-columns: repeat(9, minmax(0, 1fr)); padding: 0; gap: .22rem; list-style: none; }
.prose .period-example li { margin: 0; text-align: center; border: 1px solid var(--line); font: .8rem/1.9 var(--font-mono); }
.period-example .occupied { background: var(--fg); color: var(--bg); font-weight: bold; }
.period-example figcaption { color: var(--fg-muted); font: .86rem/1.55 var(--font-ui); }
.prose blockquote { margin: 0 0 1.05em; padding-left: 1rem; border-left: 2px solid var(--line); color: var(--fg-muted); }
.prose hr { margin: 2.5rem 0; border: 0; border-top: 1px solid var(--line); }

.table-wrap { max-width: 100%; margin: 1.2rem 0 1.7rem; overflow-x: auto; border: 1px solid var(--line); border-radius: 6px; background: var(--surface); }
table { width: max-content; min-width: 100%; border-collapse: collapse; font: 400 .83rem/1.45 var(--font-ui); font-variant-numeric: tabular-nums; }
th, td { min-width: 7ch; max-width: 44ch; padding: .5rem .7rem; border-bottom: 1px solid var(--line); text-align: left; vertical-align: top; overflow-wrap: anywhere; }
th { background: var(--surface-2); font-weight: 600; }
tbody tr:last-child td { border-bottom: 0; }
table code { font-size: .92em; }

.window { display: grid; gap: .85rem; max-width: 46rem; margin: 0 0 2rem; padding: 1.1rem 1.2rem 1rem; border: 1px solid var(--line); border-radius: 6px; background: var(--surface); font-family: var(--font-ui); }
.window-title { margin: 0; color: var(--fg-muted); font: 600 .74rem/1.3 var(--font-ui); letter-spacing: .06em; text-transform: uppercase; }
.win-row { display: grid; gap: .3rem; }
.win-label { font-size: .84rem; font-variant-numeric: tabular-nums; }
.track { position: relative; height: .9rem; border-radius: 2px; background: var(--surface-2); }
.bar { position: absolute; top: 0; right: 0; bottom: 0; border-radius: 2px; }
.bar.solid { background: var(--accent); }
.bar.hatched { background: repeating-linear-gradient(135deg, var(--accent) 0 5px, transparent 5px 9px); outline: 1px solid var(--accent); outline-offset: -1px; }
.axis { position: relative; height: 2.7rem; border-top: 1px solid var(--fg-muted); }
.tick { position: absolute; top: 0; display: grid; justify-items: center; gap: .1rem; transform: translateX(-50%); color: var(--fg-muted); font-size: .78rem; font-variant-numeric: tabular-nums; line-height: 1.2; }
.tick::before { content: ""; width: 1px; height: .35rem; background: var(--fg-muted); }
.tick.low::before { height: 1.45rem; }
.tick.first { justify-items: start; transform: none; }
.tick.last { justify-items: end; transform: translateX(-100%); }
.window figcaption { color: var(--fg-muted); font: 400 .84rem/1.5 var(--font-ui); }

.colophon { max-width: 92ch; margin-top: 3.5rem; padding-top: 1.2rem; border-top: 1px solid var(--line); color: var(--fg-muted); font: 400 .82rem/1.55 var(--font-ui); }
.colophon p { margin: 0 0 .6em; }
.colophon a { color: var(--accent); }
.colophon code { font: 400 .92em var(--font-mono); overflow-wrap: anywhere; }

@media (max-width: 60rem) {
  .layout { grid-template-columns: minmax(0, 1fr); }
  .rail { display: none; }
  .toc-mobile { display: block; }
  body { font-size: 1rem; }
}
@media (prefers-reduced-motion: no-preference) { html { scroll-behavior: smooth; } }
"""

SCRIPT = r"""
(function () {
  var rail = document.querySelector('.rail');
  var links = {};
  if (rail) {
    rail.querySelectorAll('a[href^="#"]').forEach(function (a) { links[a.getAttribute('href').slice(1)] = a; });
  }
  var heads = Array.prototype.slice.call(document.querySelectorAll('.prose h2[id], .prose h3[id]'));
  var current = null;
  function mark(id) {
    if (id === current) { return; }
    if (current && links[current]) { links[current].removeAttribute('aria-current'); }
    current = id;
    var a = links[id];
    if (!a) { return; }
    a.setAttribute('aria-current', 'true');
    rail.querySelectorAll('li.open').forEach(function (li) { li.classList.remove('open'); });
    var li = a.closest('.toc > li');
    if (li) { li.classList.add('open'); }
    var r = a.getBoundingClientRect(), rr = rail.getBoundingClientRect();
    if (r.top < rr.top + 8 || r.bottom > rr.bottom - 8) { rail.scrollTop += r.top - rr.top - rr.height / 3; }
  }
  var queued = false;
  function update() {
    queued = false;
    var best = null;
    for (var i = 0; i < heads.length; i++) {
      if (heads[i].getBoundingClientRect().top <= 140) { best = heads[i].id; } else { break; }
    }
    if (best) { mark(best); }
  }
  if (rail && heads.length) {
    window.addEventListener('scroll', function () { if (!queued) { queued = true; requestAnimationFrame(update); } }, { passive: true });
    update();
  }
  var mobile = document.querySelector('.toc-mobile');
  if (mobile) {
    mobile.addEventListener('click', function (e) { if (e.target.closest('a')) { mobile.removeAttribute('open'); } });
  }
})();
"""

FONTS = ("https://fonts.googleapis.com/css2?family=Inter:wght@400;500;600"
         "&family=JetBrains+Mono:wght@400;500"
         "&family=STIX+Two+Text:ital,wght@0,400;0,600;0,700;1,400;1,600"
         "&family=Space+Grotesk:wght@600;700&display=swap")


def site_nav(active: str, notes_url: str) -> str:
    items = [
        ("index.html", "Home"),
        ("dossier.html", "Dossier"),
        ("papers.html", "Papers"),
        ("lean.html", "Lean"),
        ("certificates.html", "Certificates"),
        ("atlas.html", "Atlas"),
        ("diagrams.html", "Diagrams"),
        ("principles.html", "Principles"),
    ]
    parts = []
    for href, label in items:
        cur = ' aria-current="page"' if href == active else ""
        parts.append('<a href="%s"%s>%s</a>' % (esc(href), cur, esc(label)))
    parts.append('<a href="https://0thernes.github.io/erdos-142-atlas/atlas-suite/">Four-atlas suite</a>')
    parts.append('<a href="%s">Repository</a>' % esc(REPO_URL))
    parts.append('<a href="%s">v%s source</a>' % (esc(release_url()), esc(atlas_version())))
    parts.append('<a href="%s/releases/latest">Latest release</a>' % esc(REPO_URL))
    parts.append('<a href="%s">Registers and notes</a>' % esc(notes_url))
    parts.append('<a href="white-paper/ERDOS_142_ATLAS.html">White paper</a>')
    return "\n    ".join(parts)


def sitebar_html(active: str, notes_url: str | None = None) -> str:
    if notes_url is None:
        notes_url = file_url("research_notes/Erd\u0151s 142 Opus research dossier/")
    return (
        '<a class="skip-nav" href="#page-heading">Skip site navigation</a>\n'
        '<div class="sitebar">\n'
        '  <a class="brand" href="index.html">Erd\u0151s #142 Atlas</a>\n'
        '  <nav aria-label="Site">\n'
        '    %s\n'
        "  </nav>\n"
        "</div>"
    ) % site_nav(active, notes_url)


def _fmt_counts(counter: dict, order: list, always: list | None = None) -> str:
    bits = []
    seen = set()
    always = set(always or [])
    for key in order:
        if key in counter or key in always:
            bits.append("%s %d" % (key, counter.get(key, 0)))
            seen.add(key)
    for key in sorted(k for k in counter if k not in seen):
        bits.append("%s %d" % (key, counter[key]))
    return ", ".join(bits)


def finite_frontier_summary(facts: dict) -> str:
    inventory = {r["id"]: r for r in facts["inventory"]}
    claim = inventory["R3_212"]["claim"].replace(" in ", " ∈ ")
    model = facts["r3_212_model"]
    evidence = "The archive contains no passing receipt for the 43-site assignment at N = 212."
    if model is not None and "R3_43_MODEL" in inventory:
        evidence = f"A complete 43-site assignment satisfies all {model['clauses']:,} clauses at N = 212."
    return (f"The register reports {claim}. {evidence} "
            "A 44-set would require 6 to 19 sites per residue class modulo three. "
            "The 44-site threshold remains undecided.")


def current_status_html() -> str:
    f = live_facts()
    b22 = f["beta4_22"]
    b2326 = f["beta4_23_26"]
    b2734 = f["beta4_27_34"]
    b351 = f["beta3_39_51"]
    b352 = f["beta3_52"]
    cov = f["coverage_counts"]
    cov_order = ["proved", "decide", "partial", "statement", "open",
                 "not formalizable now", "not formalizable"]
    cov_txt = _fmt_counts(cov, cov_order, always=["proved", "decide", "partial", "statement", "open"])
    fs = f["findings_status"]
    find_txt = "%d rows (%s)" % (
        f["findings_total"],
        _fmt_counts(fs, ["open", "fixed", "accepted", "refuted", "unknown"]),
    )
    cake = "%d/%d" % (f["cake_verified"], f["cake_claimed"])
    lower = f["behrend_lower"]
    rows = [
        ("Erd\u0151s #142",
         "Open for each fixed k ≥ 3. The target is an explicit function asymptotic to r_k(N). The β entries below restrict the allowed common differences."),
        ("\u03b2_4(22)",
         "%s, %s (%s; register %s). A weaker 23/55 upper certificate remains valid but is not tight."
         % (b22["bound"], b22["type"], b22["label"], b22["id"])),
        ("\u03b2_4(D) for 23\u201326",
         "%s, %s (%s; register %s)."
         % (b2326["bound"], b2326["type"], b2326["label"], b2326["id"])),
        ("Four-term cutoffs 27–34", "Exact 2/5 across cutoffs 27–34 (computer-assisted + 5-kernel Lean; register NW11B2, closing prior bracket %s and AST427PER). Sharp finite bound 5 f_{4,D}(n) ≤ 2n + 32."
         % b2734["id"]),
        ("\u03b2_3 ladder",
         "Exact through D = 84: \u03b2_3(52\u201364) = 14/65 (NW11B1), \u03b2_3(65\u201368) = 14/69 (NW14B1), and \u03b2_3(69\u201384) = 1/5 (NW14B2; tri-verified ASM/Rust/Zig + Lean Cutoff52/65/69Plateau, extending %s and closing %s). Next open cutoff D = 85."
         % (b351["id"], b352["id"])),
        ("Five- & six-term ladders",
         "Exact β_5(7–24) = 16/25. At cutoffs 25–26, 5/9 ≤ β_5 ≤ 11/19 (AG21B8). For six terms the exact densities at D = 6–11 are 5/7, 28/41, 277/412, 75/112, 17/26 and 58/89. At D = 11 the period-89 word meets the all-length bound 89 f(n) ≤ 58n + 464 (DF17B1). At D = 12 the upper bound is 154/237 (DF17B2). The cyclic ceiling sup_{P ≥ 8} cap_6(ℤ_P)/P ≤ 2/3 remains valid (NW13B3)."),
        ("Finite groups & H_5",
         "Computer-assisted \u03b1_4(H_5) = m_3(AG(3,5)) = 42 (NW11B4). Lean checks the witness and the reduction to two finite searches; complete 11/11 order-64 abelian optima in Lean + 345/345 pure-RUP LRAT proofs + independent Order64_Z8xZ8_LRAT (Order64AbelianComplete, NW18B3), 5-group Order-64 Commutator Staircase (36,36,36,34,32; O64B1), infinite (\u2124/4\u2124)^n sharp dichotomy if and only if n \u2208 {1,2,3} (NW12B2), infinite D_{2n}/Q_{4n} 4-AP laws, and complete 51-group order-32 non-abelian atlas (Q_{32} = 8 < 9; NW18B6)."),
        ("Relaxations, Q6 & Spectral SoS",
         "Exact zero-gap Q6 closure lim U_full(N)/N = 6/13 via two independent Lean proofs (SA2ExactLimit + 5-kernel SA2ExactSixThirteenths, NW15B1), Rook-Placement SA (exact SA_2(H_4) \u2192 21/34, SA_2(H_5) \u2192 52/73, strict 8/21 \u2264 SA_3(H_3)/N \u2264 8/19 < 6/13; NW18B1), strict L_3^+ < L_2^+ on \u2124_{13} (Lasserre3CyclicSOS, NW18B4), and all-N L_2(H_3(N)) \u2265 N^{2/3}/2 + cyclic p=41 gap + standard-axiom AE parity paradox (lab/neon_spectral_sos/, NW18B5)."),
        ("Saturation, Q14 & Q9",
         "Q10 super-\u221aN energy gap for all k \u2265 4 (SaturationEnergyGap), exact s_4(1\u201346) + LeanLRAT s_4(1\u201322) (SaturationK4Exact, FPB4), & prime-base sub-N^{4/5} s_5(43^t) \u2264 20^t (PrimeBaseSaturation, NW18B2); Q14 Maker\u2013Breaker k = 3 (5/10), k = 4 (13/17 + Erd\u0151s\u2013Selfridge 1973), k = 5 thresholds M_MF(5) = 28 and M_BF(5) = 32 (computer-assisted, CP20F2) + strict Avoider\u2013Enforcer k = 3, 4 parity oscillations (AvoiderEnforcerOscillation, FPB2); Q9 N = 87\u2013100 (OI24 closed) + N = 104 failure (\u03c1 = 0.937430, NW13B2)."),
        ("k = 3 literature",
         "The refereed Kelley–Meka bound gives a lower endpoint of 1/12 for the defect exponent. "
         "Raghavan's preprint (Theorem 1.4) gives the upper bound with exponent 1/6 on "
         "log N / log log N. The resulting defect-exponent window is [1/6, 1/2]. "
         "EHPS obtained the Behrend-type coefficient 2√ln(24/7). "
         "555tery's locally replayed Lean result gives %s (%s, %s). "
         "Elsholtz and Roth's preprint arXiv:2611.40206v1 (30 November 2026; reported, proof not checked here) "
         "states a smaller constant, below 2.17035 in natural logarithms."
         % (lower["bound"].replace(">=", "≥").replace("-C sqrt(log N)", "−C√(ln N)").replace("sqrt(ln", "√(ln"), lower["id"], lower["label"])),
        ("SAT certificates",
         "Archived checker receipts: %s finite r_k(N) upper-bound cases. This site build does not replay the proofs." % cake),
        ("Lean coverage",
         "%d rows in the Grok paper-coverage table: %s. Open statements are recorded in GrokChallenges.lean as definitions and "
         "propositions, with no sorry."
         % (f["coverage_total"], cov_txt)),
        ("Findings register", find_txt + " in FINDINGS.tsv."),
        ("r_3(212)", finite_frontier_summary(f)),
    ]
    trs = "\n  ".join("<tr><th>%s</th><td>%s</td></tr>" % (esc(th), esc(td)) for th, td in rows)
    html = (
        '<section class="status current" aria-labelledby="live-status">\n'
        '  <h2 id="live-status">Status as of this revision (generated from the live registers)</h2>\n'
        "  <p>The 30 November 2026 narrative below is kept as written. Where a later result "
        "supersedes a figure in that text, a dated update is noted in place; numbers in this box "
        "come from BOUND_ZOO.csv, the Lean coverage table, FINDINGS.tsv and the certificates "
        "inventory at build time.</p>\n"
        '  <div class="table-wrap" tabindex="0" role="region" '
        'aria-label="Current status, generated from the live registers">\n'
        '  <table class="facts">\n  %s\n  </table>\n  </div>\n'
        "  <p><strong>The current, consolidated research dossier is <a href=\"dossier.html\">dossier.html</a>:</strong> "
        "bounds for every k, the bounded-difference ladder, formal status, AI-era claims with their checks, "
        "register counts and every contributing system.</p>\n"
        "  <p>Companion pages: <a href=\"papers.html\">papers (PDFs)</a>, "
        "<a href=\"lean.html\">Lean coverage</a>, "
        "<a href=\"certificates.html\">certificates inventory</a>, "
        "<a href=\"atlas.html\">claims atlas</a>, <a href=\"diagrams.html\">diagrams</a> and <a href=\"principles.html\">principles</a>. "
        "Working source version: <a href=\"" + esc(release_url()) + "\">v" + esc(atlas_version()) + "</a>.</p>\n"
        "</section>"
    ) % trs
    return typeset(html)


def wrap_page(title: str, body: str, description: str | None = None, url: str | None = None) -> str:
    desc = description or DESCRIPTION
    page_url = url or SITE_URL
    head = """<title>%(title)s</title>
<link rel="stylesheet" href="%(fonts)s">
<style>%(style)s</style>
""" % {"title": esc(title), "fonts": esc(FONTS), "style": STYLE}
    document = """<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1, viewport-fit=cover">
<meta name="description" content="%(desc)s">
<meta property="og:title" content="%(title)s">
<meta property="og:description" content="%(desc)s">
<meta property="og:type" content="article">
<meta property="og:url" content="%(url)s">
<link rel="canonical" href="%(url)s">
<link rel="preconnect" href="https://fonts.googleapis.com">
<link rel="preconnect" href="https://fonts.gstatic.com" crossorigin>
%(head)s</head>
<body>
%(body)s</body>
</html>
""" % {"desc": esc(desc), "title": esc(title), "url": esc(page_url), "head": head, "body": body}
    for bad in ("Z:\\", "C:\\Users", "E:\\Temp"):
        if bad in document:
            raise SystemExit("absolute local path in output: " + bad)
    if document.count("<sub>") != document.count("</sub>") or document.count("<sup>") != document.count("</sup>"):
        raise SystemExit("unbalanced sub/sup tags in " + title)
    return document


def companion_body(title: str, active: str, inner: str) -> str:
    return """<div class="page" id="top" lang="en">
<div class="inner">
%s
<header class="masthead">
  <p class="notice">AI-assisted working document, not peer-reviewed.</p>
  <h1 id="page-heading" tabindex="-1">%s</h1>
  <p class="meta">%s <a href="index.html#research-contributors">Contributors and evidence</a>.</p>
</header>
<main class="doc">
<article class="prose companion">
%s
</article>
<footer class="colophon">
  <p>AI-assisted working document, not peer-reviewed. Generated by <a href="%s"><code>site/build_site.py</code></a> from the live registers at this revision.</p>
  <p><a href="index.html">Front page</a> \u00b7 <a href="dossier.html">Current dossier</a> \u00b7 <a href="%s">v%s source</a> \u00b7 <a href="#top">Back to top</a></p>
</footer>
</main>
</div>
</div>
""" % (sitebar_html(active), typeset(title), esc(CREDIT), inner,
       esc(file_url("site/build_site.py")), esc(release_url()), esc(atlas_version()))


def _table(headers, rows, label: str) -> str:
    thead = "<tr>" + "".join("<th>%s</th>" % esc(h) for h in headers) + "</tr>"
    body = []
    for row in rows:
        body.append("<tr>" + "".join("<td>%s</td>" % cell for cell in row) + "</tr>")
    return (
        '<div class="table-wrap" tabindex="0" role="region" aria-label="%s">'
        "<table>\n<thead>%s</thead>\n<tbody>\n%s\n</tbody>\n</table></div>"
        % (esc(label), thead, "\n".join(body))
    )


def page_papers() -> str:
    papers = [
        ("E142-P1-Main-White-Paper.pdf", "P1 Main White Paper",
         "The main paper: the problem, the bounds, and the formal statements."),
        ("E142-P2-Methods-Verification-Audit.pdf", "P2 Methods, Verification and Audit",
         "How the certificates, Lean developments and registers are checked."),
        ("E142-P3-Navigator.pdf", "P3 Navigator",
         "Start here for contents, the index and the glossary."),
        ("E142-P4-Atlas.pdf", "P4 Atlas maps",
         "Maps of the claims, registers and evidence, including the claims-to-evidence figure."),
        ("E142-P5-Open-Problems-Risk-Register.pdf", "P5 Open Problems, Errata and Risks",
         "Open problems, errata and the risk register."),
    ]
    items = ["<ul>"]
    for name, title, blurb in papers:
        items.append(
            '<li><a href="papers/%s">%s</a> \u2014 %s (<a href="%s">source in the repository</a>)</li>'
            % (esc(name), esc(title), esc(blurb), esc(file_url("papers/suite/" + name)))
        )
    items.append("</ul>")
    addendum = file_url("papers/suite/FRONTIER-ADDENDUM.md")
    inner = typeset(
        "<p>These five papers (Edition 12.0) are built from one repository state. They are unrefereed working papers; "
        "Erd\u0151s #142 remains open. The Atlas source version is <a href=\"%s\">v%s</a>. "
        "The Edition 12.0 results — including the unconditional all-n Degree-6 SoS cap-set barrier breaking N^{2/3} to \u03a9(N^{3/4}) (L_3^+(H_3(\u2124_3^n)) \u2265 (1/13)N^{3/4} &gt; N^{2/3} for all n \u2265 28; 6-kernel zero-import palomar_capset_l3), "
        "exact zero-gap SA_2(H_{11}) = 910/1021 (closing k = 3\u201312) and SA_2(H_{14}) = 2041/2224 plus universal all-k non-symmetric SA_2(K_{k+2}^{(k)}) and infinite prime-cyclic H_k(\u2124/(k+2)\u2124) family, "
        "complete closed half-plane Lasserre linear blindness (k \u2265 max(3, r+1)), "
        "complete 16-orbit order-64 exponent-4 classification (102,942 cocycles, 35-gap impossibility, 4/4 rank-3 bounce), "
        "unconditional all-N 4-AP Avoider\u2013Enforcer (8 shards), triple-crown open cutoff breaks (\u03b2_3(85), \u03b2_4(35), \u03b2_5(25)), "
        "prime-k saturation s_p(p^t) \u2264 (p\u22121)^t, and all 11/11 order-64 abelian optima — "
        "are recorded in the <a href=\"%s\">frontier addendum</a> and in the generated status box "
        "on the <a href=\"index.html\">dossier</a>.</p>\n"
        "%s\n"
        "<p>Standalone AMS-LaTeX specialist monographs: "
        "<a href=\"%s\">Spectral/SoS L_2 \u2265 N^{2/3}/2 &amp; p = 41 Prime Gap Preprint</a>, "
        "<a href=\"%s\">Q14 / Q9 / k = 6 Cyclic Ceiling Monograph</a>, "
        "<a href=\"%s\">Chained Frontier Technical Monograph</a>, "
        "<a href=\"%s\">Four-Pillar Frontier Gold Standard</a>, "
        "<a href=\"%s\">Order-64 Commutator Rigidity Staircase</a>, "
        "<a href=\"%s\">Affine F\u00f8lner Chain (Rook-SA &amp; D_{2n}/Q_{4n})</a>, and "
        "<a href=\"%s\">Exact Barriers, Order-64 &amp; Saturation (v1.1)</a>. "
        "A separate 10-format academic edition of the atlas is also published at "
        "<a href=\"white-paper/ERDOS_142_ATLAS.html\">/white-paper/</a>.</p>"
        % (esc(release_url()), esc(atlas_version()), esc(addendum), "\n".join(items),
           esc(file_url("lab/neon_spectral_sos/paper/Donahue_2026_erdos142_spectral_sos_frontier.pdf")),
           esc(file_url("papers/frontier_chain/erdos142_q14_q9_k6_frontier.pdf")),
           esc(file_url("papers/chained_frontier/erdos142_chained_breakthroughs.pdf")),
           esc(file_url("papers/four-pillar-frontier/four_pillar_frontier.pdf")),
           esc(file_url("papers/nonabelian_staircase/erdos142_commutator_staircase.pdf")),
           esc(file_url("papers/affine-folner-chain/dist/Donahue_2026_erdos142_affine_folner_chain.pdf")),
           esc(file_url("papers/exact-barriers-order64-saturation/erdos142_barriers_sat_order64.pdf")))
    )
    inner += (
        '<p>On December 1, 2026, a fresh SAT proof replay regenerated and checked all 312 finite interval cases and all 26 cyclic cases. '
        '<a href="%s">Finite interval receipts</a> · <a href="%s">Cyclic receipts</a>.</p>'
        % (esc(file_url("grok-dossier/lab/verified_sat/replay-2026-12-01/README.md")),
           esc(file_url("grok-dossier/certs/cyclic_k4_d22/independent-replay/README.md")))
    )
    body = companion_body("Papers", "papers.html", inner)
    return wrap_page("Papers \u00b7 Erd\u0151s #142 Atlas", body,
                     "PDFs of the Erd\u0151s #142 Atlas paper series.",
                     SITE_URL + "papers.html")


def _prose_with_code(chunk: str) -> str:
    parts = re.split(r"(`[^`]+`)", chunk)
    out = []
    for part in parts:
        if part.startswith("`") and part.endswith("`") and len(part) >= 2:
            out.append("<code>%s</code>" % esc(part[1:-1]))
        else:
            out.append(esc(part))
    return "".join(out)


def coverage_prose(text: str) -> str:
    """Render the coverage ledger's inline TeX. A literal dollar is written as \\$."""
    parts = re.split(r"(?<!\\)\$", text)
    if len(parts) % 2 == 0:
        raise ValueError(f"Unclosed math delimiter in coverage ledger: {text}")
    return "".join(
        mathml(part, display="inline") if index % 2
        else typeset(_prose_with_code(part.replace(r"\$", "$")))
        for index, part in enumerate(parts)
    )


def page_lean() -> str:
    f = live_facts()
    order = ["proved", "decide", "partial", "statement", "open",
             "not formalizable now", "not formalizable"]
    summary = _fmt_counts(f["coverage_counts"], order, always=["proved", "decide", "partial", "statement", "open"])
    rows = []
    for rec in f["coverage_rows"]:
        statement = coverage_prose(rec["statement"])
        if rec.get("note"):
            statement += "<details><summary>Proof scope</summary><p>%s</p></details>" % coverage_prose(rec["note"])
        rows.append((
            esc(rec.get("id") or ""),
            esc(rec.get("source") or ""),
            statement,
            esc(rec.get("status") or ""),
            "<code>%s</code>" % esc(rec.get("lean") or ""),
        ))
    table = _table(
        ["Id", "Source", "Statement", "Status", "Lean file"],
        rows,
        "Lean coverage of formalizable claims",
    )
    cov_url = file_url("grok-dossier/lean-coverage/coverage.tsv")
    inner = (
        "<p>The <a href=\"%s\">paper coverage register</a> follows %d selected claims. "
        "Their current statuses are %s. Expand a proof scope to see the assumptions and outstanding work.</p>"
        "<p><a href=\"%s\">Project formalization guide</a> · <a href=\"%s\">Research and proof obligations</a> · "
        "<a href=\"%s\">Open Lean challenges</a> · "
        "<a href=\"%s\">Lean source index</a></p>"
        "<h2 id=\"g2-counter\">What does a finite SAT result prove?</h2>"
        "<p>Consider the sites 1, 2, 3 and 4. Choosing 1, 2 and 4 avoids a three-term arithmetic progression. "
        "Choosing all four includes 1, 2 and 3. The maximum here is three.</p>"
        "<p>For the general problem, the progression clauses forbid a full progression and the counter clauses "
        "require at least a chosen number of sites. Lean proves the equivalence in both directions for progression "
        "lengths of at least two and positive thresholds up to the interval length. The archive replay checks "
        "the concrete variable numbers, clause order and serialized formulas for 312 cases. "
        "<a href=\"%s\">Lean theorem</a> · <a href=\"%s\">Proof and example</a> · <a href=\"%s\">Encoding replay</a> · "
        "<a href=\"%s\">SAT certificates</a></p>\n%s"
        % (esc(cov_url), f["coverage_total"], summary, esc(file_url("FORMALIZATION.md")),
           esc(file_url("LEAN_WILLS.md")), esc(file_url("grok-dossier/lean-ci/proofs/GrokChallenges.lean")),
           esc(file_url("docs/LEAN_INDEX.md")),
           esc(file_url("lean/G2SequentialCounter.lean")), esc(file_url("lab/astra_audit/encoding-proof.md")),
           esc(file_url("lab/astra_audit/check_lean_clauses.py")),
           esc(file_url("grok-dossier/lab/verified_sat/README.md")), table)
    )
    body = companion_body("Lean coverage", "lean.html", inner)
    return wrap_page("Lean coverage \u00b7 Erd\u0151s #142 Atlas", body,
                     "Lean coverage of the Erd\u0151s #142 Atlas claims.",
                     SITE_URL + "lean.html")


def page_certificates() -> str:
    f = live_facts()
    cake = "%d/%d" % (f["cake_verified"], f["cake_claimed"])
    rows = []
    for rec in f["inventory"]:
        rows.append((
            esc(rec.get("id") or ""),
            notate(rec.get("claim") or ""),
            esc(rec.get("kind") or ""),
            esc(rec.get("label") or ""),
            notate(rec.get("evidence") or ""),
            notate("The recorded solver runs returned UNKNOWN on the 44-site target. "
                   "The lower-bound assignment is recorded separately under R3_43_MODEL."
                   if rec.get("id") == "R3_212" else rec.get("note") or ""),
        ))
    table = _table(
        ["Id", "Claim", "Kind", "Label", "Evidence", "Note"],
        rows,
        "Certificates inventory",
    )
    inv_url = file_url("grok-dossier/certs/inventory.tsv")
    coverage_rows = []
    for rec in f["sat_coverage"]:
        coverage_rows.append((
            notate(rec["family"]),
            "%d" % rec["cases"],
            "%d" % rec["verified"],
            esc(rec["range"]),
            esc(rec["status"]),
        ))
    coverage = _table(
        ["Family", "Cases", "Verified", "Range", "Status"],
        coverage_rows,
        "SAT and CNF trace coverage",
    )
    inner = typeset(
        "<p>Inventory of the principal computational claims and their certificates, generated from "
        "<a href=\"%s\"><code>inventory.tsv</code></a> at build time. "
        "Finite r_k(N) upper bounds: %s cases have archived checker receipts. %s</p>\n%s"
        "<p>SAT and CNF trace coverage, counted from the archived receipts at build time. Every "
        "verified row was accepted by cake_lpr, the CakeML checker whose correctness is proved in "
        "HOL4. The trusted base is the CNF encoding itself, which is checked by a separate "
        "audit, not by the checker.</p>\n%s"
        % (esc(inv_url), cake, esc(finite_frontier_summary(f)), table, coverage)
    )
    body = companion_body("Certificates", "certificates.html", inner)
    return wrap_page("Certificates \u00b7 Erd\u0151s #142 Atlas", body,
                     "Certificates inventory for the Erd\u0151s #142 Atlas.",
                     SITE_URL + "certificates.html")


def page_atlas() -> str:
    figs = [
        ("fig_claim_evidence.png",
         "Claims and the evidence that checks them (P4 Figure 6), generated from the Lean coverage table."),
        ("fig_theorem_deps.png", "Theorem dependency graph from the paper suite."),
        ("fig_coverage.png", "Lean coverage overview."),
        ("fig_register.png", "Findings and claims registers."),
        ("fig_beta3.png", "The three-term bounded-difference ladder."),
        ("fig_er.png", "Entity-relationship sketch of the atlas."),
        ("fig_taxonomy.png", "Taxonomy of claim classes."),
        ("fig_owner_status.png", "Register rows by owner and status."),
        ("fig_class_label.png", "Findings by class and label."),
        ("fig_xref.png", "Cross-references among papers and registers."),
        ("fig_lc.png", "Log-concavity and related finite checks."),
    ]
    blocks = []
    for name, caption in figs:
        blocks.append(
            "<figure>\n"
            '<img class="fig" src="figures/%s" alt="%s">\n'
            "<figcaption>%s</figcaption>\n"
            "</figure>"
            % (esc(name), esc(caption), typeset(caption))
        )
    design = file_url("docs/SYSTEM_DESIGN.md")
    p4 = "papers/E142-P4-Atlas.pdf"
    inner = (
        typeset(
            "<p>Maps of the claims, the evidence that checks them, and the registers. "
            "Figures are copied from <code>papers/suite/figures/</code> at deploy time. "
            "The system design diagrams live in <a href=\"%s\"><code>docs/SYSTEM_DESIGN.md</code></a>; "
            "the full atlas paper is <a href=\"%s\">P4 (PDF)</a>.</p>"
            % (esc(design), esc(p4))
        )
        + "\n"
        + "\n".join(blocks)
    )
    body = companion_body("Claims atlas", "atlas.html", inner)
    return wrap_page("Claims atlas \u00b7 Erd\u0151s #142 Atlas", body,
                     "Claims-atlas diagrams for the Erd\u0151s #142 Atlas.",
                     SITE_URL + "atlas.html")


def page_diagrams() -> str:
    body = companion_body("Diagrams", "diagrams.html", period35_figure(ROOT, file_url) + typeset(diagrams_inner(file_url)))
    return wrap_page("Diagrams \u00b7 Erd\u0151s #142 Atlas", body,
                     "Live diagrams of the Erd\u0151s #142 Atlas registers.",
                     SITE_URL + "diagrams.html")


def page_principles() -> str:
    body = companion_body("Principles", "principles.html", typeset(principles_inner()))
    return wrap_page("Principles \u00b7 Erd\u0151s #142 Atlas", body,
                     "The operating principles of the Erd\u0151s #142 Atlas.",
                     SITE_URL + "principles.html")


def companion_pages() -> dict:
    return {
        "dossier.html": build("dossier")[0],
        "papers.html": page_papers(),
        "lean.html": page_lean(),
        "certificates.html": page_certificates(),
        "atlas.html": page_atlas(),
        "diagrams.html": page_diagrams(),
        "principles.html": page_principles(),
    }


def _current_reach_headings(body_md: str) -> str:
    """Rewrite a dated reach in a section heading to the live register's value.

    The 30 November report is evidence and its prose is kept as written, but a
    heading that advertises a superseded cutoff is the first thing a reader
    sees, and the table of contents repeats it.  The reach is read from the live
    ladder rather than written out, so the heading cannot drift from the
    register the way a hand-typed number does.
    """
    reach = 0
    for segment in dossier_ladder()[3]:
        if segment["exact"]:
            reach = max(reach, int(segment["hi"]))
    if not reach:
        return body_md
    return re.sub(
        r"(?m)^(### [\d.]+ The bounded-difference D-flow: exact through D = )\d+",
        lambda m: m.group(1) + str(reach),
        body_md,
    )


def build(variant: str = "index"):
    """Return (full_document, body_fragment, stats)."""
    raw_bytes = SRC.read_bytes()
    sha = hashlib.sha256(raw_bytes).hexdigest()
    lines = raw_bytes.decode("utf-8").replace("\r\n", "\n").split("\n")
    if not lines[0].startswith("AI-assisted working document, not peer-reviewed."):
        raise SystemExit("report line 1 must be the banner")
    banner = lines[0].strip()
    author = lines[1].strip()
    i = 2
    while not lines[i].strip():
        i += 1
    status_lines = []
    while lines[i].strip():
        status_lines.append(lines[i].strip())
        i += 1
    status_md = " ".join(status_lines)
    while not lines[i].strip():
        i += 1
    if not lines[i].startswith("# "):
        raise SystemExit("expected the H1 after the status paragraph")
    h1_md = lines[i][2:].strip()
    body_md = "\n".join(lines[i + 1:])
    body_md = _current_reach_headings(body_md)
    body_md = re.sub(r"(?m)^<!-- (?:BEGIN|END) GEN:[^>]*-->[ \t]*\n", "", body_md)

    src_counts = {
        "tables": len(re.findall(r"(?m)^\|[ :|-]*-[ :|-]*\|?[ \t]*$", body_md)),
        "h2": len(re.findall(r"(?m)^## ", body_md)),
        "h3": len(re.findall(r"(?m)^### ", body_md)),
        "ext_links": len(re.findall(r"\]\(https?://", body_md)),
        "file_links": len(re.findall(r"\]\(<", body_md)),
    }

    md = MarkdownIt("commonmark", {"html": False}).enable(["table", "strikethrough"])

    def link_open(self, tokens, idx, options, env):
        href = tokens[idx].attrGet("href") or ""
        if re.match(r"^https?://", href):
            env["ext_links"] = env.get("ext_links", 0) + 1
            return '<a href="%s" target="_blank" rel="noopener noreferrer">' % esc(href)
        if href.startswith("#"):
            return '<a href="%s">' % esc(href)
        path = re.sub(r"^(\.\./)+", "", urllib.parse.unquote(href))
        env["file_links"] = env.get("file_links", 0) + 1
        return ('<a class="fileref" href="%s" target="_blank" rel="noopener noreferrer" title="%s">'
                % (esc(file_url(path)), esc("Repository file: " + path)))

    def table_open(self, tokens, idx, options, env):
        env["tables"] = env.get("tables", 0) + 1
        return ('<div class="table-wrap" tabindex="0" role="region" '
                'aria-label="Table %d, scrolls sideways when wide"><table>\n' % env["tables"])

    def table_close(self, tokens, idx, options, env):
        return "</table></div>\n"

    md.add_render_rule("link_open", link_open)
    md.add_render_rule("table_open", table_open)
    md.add_render_rule("table_close", table_close)

    env = {}
    tokens = md.parse(body_md, env)
    sections, seen = [], set()
    for k, tok in enumerate(tokens):
        if tok.type != "heading_open":
            continue
        level = int(tok.tag[1])
        inline = tokens[k + 1]
        text = "".join(c.content for c in (inline.children or []) if c.type in ("text", "code_inline"))
        m2 = re.match(r"^(\d+)\.\s+(.*)$", text) if level == 2 else None
        m3 = re.match(r"^(\d+)\.(\d+)\s+(.*)$", text) if level == 3 else None
        if m2:
            hid, num, title = "s" + m2.group(1), m2.group(1), m2.group(2)
        elif m3:
            hid, num, title = "s%s-%s" % (m3.group(1), m3.group(2)), "%s.%s" % (m3.group(1), m3.group(2)), m3.group(3)
        else:
            hid = "h-" + (re.sub(r"[^a-z0-9]+", "-", text.lower()).strip("-")[:40] or "x")
            num, title = "", text
        base, n = hid, 2
        while hid in seen:
            hid = "%s-%d" % (base, n)
            n += 1
        seen.add(hid)
        tok.attrSet("id", hid)
        if level == 2:
            sections.append({"id": hid, "num": num, "title": title, "subs": []})
        elif level == 3 and sections:
            sections[-1]["subs"].append({"id": hid, "num": num, "title": title})

    body_html = md.renderer.render(tokens, md.options, env)
    body_html = re.sub(r'<h2 id="(s\d+)">(\d+)\.\s+', r'<h2 id="\1"><span class="secnum">\2</span>', body_html)
    body_html = re.sub(r'<h3 id="(s\d+-\d+)">(\d+\.\d+)\s+', r'<h3 id="\1"><span class="secnum">\2</span>', body_html)
    got = {
        "tables": env.get("tables", 0),
        "h2": len(re.findall(r"<h2 ", body_html)),
        "h3": len(re.findall(r"<h3 ", body_html)),
        "ext_links": env.get("ext_links", 0),
        "file_links": env.get("file_links", 0),
    }
    if got != src_counts:
        raise SystemExit("rendered counts differ from the source: %r vs %r" % (got, src_counts))
    dossier = variant == "dossier"
    body_html = typeset(("" if dossier else FIGURE) + "\n" + body_html)
    current = current_sections(file_url, "", typeset(FIGURE)) if dossier else []

    def toc(with_subs: bool) -> str:
        out = ['<ol class="toc">']
        for i, (cid, title, _) in enumerate(current, 1):
            out.append('<li><a href="#%s" title="%s"><span class="tocnum">C%d</span><span>%s</span></a></li>'
                       % (cid, esc("Current status: " + title), i, esc(title)))
        for s in sections:
            label = SHORT.get(int(s["num"]), s["title"]) if s["num"] else s["title"]
            out.append('<li><a href="#%s" title="%s"><span class="tocnum">%s</span><span>%s</span></a>'
                       % (s["id"], esc(s["title"]), esc(s["num"]), esc(label)))
            if with_subs and s["subs"]:
                out.append('<ol class="toc-sub">')
                for sub in s["subs"]:
                    out.append('<li><a href="#%s"><span class="tocnum">%s</span><span>%s</span></a></li>'
                               % (sub["id"], esc(sub["num"]), esc(sub["title"])))
                out.append("</ol>")
            out.append("</li>")
        out.append("</ol>")
        return typeset("\n".join(out))

    dates = re.findall(r"(\d{4})-(\d{2})-(\d{2}) PT", author)
    asof = ""
    if dates:
        y, m, d = dates[-1]
        asof = "Historical narrative as of %d %s %s (Pacific Time). " % (int(d), MONTHS[int(m) - 1], y)

    status_html = typeset(re.sub(r"^<strong>(.*)</strong>$", r"\1", md.renderInline(status_md)))
    h1_html = typeset(md.renderInline(h1_md))
    notes_url = file_url("research_notes/Erd\u0151s 142 Opus research dossier/")

    if dossier:
        part_one = "".join(
            '<h2 id="%s"><span class="secnum">C%d</span>%s</h2>\n%s\n' % (cid, i, esc(title), inner)
            for i, (cid, title, inner) in enumerate(current, 1))
        article = (
            '<p class="part" id="part-i">Part I \u00b7 Current status, generated from the registers at this revision</p>\n'
            + typeset(part_one)
            + '<p class="part" id="part-ii">Part II \u00b7 The 30 November 2026 narrative, kept as written with dated updates</p>\n'
            + '<h2 id="h-narrative-title">' + h1_html + '</h2>\n<p class="status">' + status_html + "</p>\n"
            + typeset(synthesis_html(ROOT, file_url)) + "\n" + body_html)
        masthead = """<header class="masthead">
  <p class="notice">%(banner)s</p>
  <h1 id="page-heading" tabindex="-1">%(title)s</h1>
  <p class="open-banner">Erd\u0151s Problem #142 is open. Nothing here proves an asymptotic formula, an order of magnitude or an exponent for r<sub>k</sub>(N) at any k \u2265 3.</p>
  <p class="status">%(lede)s</p>
  <p class="meta">%(credit)s Atlas v%(version)s. <a href="#c-contributors">Contributors and provenance</a></p>
  <p class="meta">Part I is regenerated from the registers whenever the site is built; Part II is the %(asof_lc)s, with dated updates in place.</p>
</header>""" % {
            "banner": esc(banner), "title": esc(PUBLIC_TITLE), "credit": esc(CREDIT),
            "version": esc(atlas_version()), "asof_lc": esc("30 November 2026 historical narrative"),
            "lede": ("The %s survey covers bounds for every k, the bounded-difference ladder, "
                     "exact values and certificates, formal status, AI-era claims and their checks, register "
                     "counts, and the work of every contributing system. The 11 December update addresses "
                     "<a href=\"#sp42\">random sampling and SP-42</a> and "
                     "<a href=\"#p11\">five-term digit lifts and P11</a>." % esc(EDITION)),
        }
    else:
        article = typeset(synthesis_html(ROOT, file_url)) + "\n" + body_html
        masthead = """<header class="masthead">
  <p class="notice">%(banner)s</p>
  <h1 id="page-heading" tabindex="-1">%(h1)s</h1>
  <p class="status"><strong>Cyclic Lasserre gaps at 23 and 29 · 26 December 2026.</strong> <a href="https://github.com/0thernes/erdos-142-atlas/tree/main/lab/angle16_kernel">Two Lean proofs and the printed witnesses</a> establish a strict gap between positive levels three and two. The second level exceeds the integer maxima 6 and 8. Rounding down recovers both maxima.</p>
  <p class="status"><strong>Affine three-space at order 19.</strong> A <a href="https://github.com/0thernes/erdos-142-atlas/tree/main/lab/ag3q_farkas_records">Lean proof</a> gives an upper bound of 6,125 for line-free sets. <a href="https://github.com/0thernes/erdos-142-atlas/tree/main/lab/ag3q_plane_profiles">Local plane counts</a> eliminate an earlier fractional solution, but another survives. <a href="https://github.com/0thernes/erdos-142-atlas/issues/29">Can 734 points meet every line?</a></p>
  <p class="status"><strong>Two independent bounds · Erdős #142 remains open.</strong> Read the <a href="https://github.com/0thernes/erdos-142-atlas/tree/main/lab/two_state_audit">two-state growth enclosure</a> and the <a href="https://github.com/0thernes/erdos-142-atlas/tree/main/lab/affine_ceiling">distinct affine ceiling</a>. The integer transfer remains under review.</p>
  <p class="status"><strong><a href="%(release)s">Atlas source v%(version)s</a> · 12 December 2026.</strong> Every inclusion-maximal k-AP-free set in an interval of length N has at least N<sup>7/12</sup> points for k ≥ 20. Lean checks the saturation bounds and a finite inverse theorem. The sharp counting application remains conditional. <a href="%(proofs)s">Papers and replay instructions</a> · <a href="%(notes)s">Release notes</a></p>
  <p class="status"><strong>Finite witnesses and tower comparisons.</strong> <a href="dossier.html#finite12">One dense prefix forces a periodic witness</a>. <a href="dossier.html#tower6">Compare the five reported Behrend bounds</a>.</p>
  <p class="status"><strong>v0.26.0 · Prime-length progressions.</strong> A <a href="https://github.com/0thernes/erdos-142-atlas/blob/main/lab/prime_thresholds/Grid.pdf">computer-assisted proof of a mixed threshold</a> for primes greater than three, with <a href="https://github.com/0thernes/erdos-142-atlas/tree/main/lab/prime_thresholds">Lean components and exact checks</a> and a <a href="https://github.com/0thernes/erdos-142-atlas/tree/main/lab/local_curvature">coefficient study</a>. The full asymptotic problem stays open.</p>
  <p class="status"><strong>Relative asymptotics.</strong> The <a href="https://github.com/0thernes/erdos-142-atlas/tree/main/lab/order_criterion">two-power study</a> reduces a family of proposed formulas for triples to two signed limits. Both limits remain open.</p>
  <p class="status"><strong>Earlier results · Edition 12.0.</strong> Live-CI sharded Behrend reducible towers (<code>TiltedReducibleTower</code> 11 shards &amp; <code>MultiSpeciesReducibleTower</code> 23 shards, <code>C&#8242; &lt; 2.15549</code> (conditional on the transfer, unrefereed), <code>&lt; 2 GiB</code>/shard verified live in 16 GiB CI); Degree-6 relaxation values: lower point muCap3 (&#8805;3<sup>n</sup>/6) for <code>FeasibleL3PlusF3</code>; upper 47/200+99/(200&#183;3<sup>n-2</sup>) for <code>ShearFourierFeasible</code> (L<sub>3</sub><sup>SF</sup>, n&#8805;4); predicates linked only at n=4; nestedness for n&#8805;5 not formalized (<code>Lasserre3CapSetLinearBarrier</code> <code>3<sup>n</sup>/6</code>, choice-free <code>Lasserre3CapSetUpper</code>, exact <code>&#8497;<sub>3</sub><sup>3</sup></code> floor separation <code>9 &le; L<sub>3</sub><sup>SF</sup> &le; 91/10 &lt; 10 &lt; 52/5 &le; L<sub>2</sub><sup>+</sup></code>, Paper 21) alongside <code>&#937;(N<sup>3/4</sup>)</code> and <code>PG(n,3)</code> barriers; universal infinite-window coprime-step <code>SA<sub>2</sub></code> no-go &amp; 15-rung unbroken exact ladder <code>k = 3&ndash;17</code> (<code>SA<sub>2</sub>(H<sub>17</sub>) = 3,856/4,129</code>), exact 5-tier cap-set <code>SA</code> tower (<code>CapSetSATowerExact</code>), and odd-abelian monoidal <code>L<sub>2</sub><sup>loc+</sup></code> closure (<code>Lasserre2AbelianMonoidal</code>); exact Q8 threshold <code>N<sub>0</sub> = 50</code>, exact Q14 <code>M<sub>BF</sub>(5) = 32</code>, complete 48/48 <code>k = 7</code> (<code>&#946;<sub>7</sub>(8) = 31/42</code>) &amp; <code>&#946;<sub>9</sub>(9) = 50/63</code> cutoffs, and triple-crown cutoff breaks (<a href="diagrams.html#period-35">35-site witness</a>) verified across 274 default Lean 4.35.0 targets (634 proved-tier files, 430 libraries in the archived count, 13,988 proved theorems, 1,383 audited axioms across 28 Verify*Axioms files, 0 sorry; 23 single-topic journal papers; 16 Palomar packages; 73/73 = 100%% Build Standard).</p>
  <p class="status">%(status)s</p>
  <p class="status"><strong>SP-34 · Interval growth.</strong> For k ≥ 3 and every positive N, <a href="https://github.com/0thernes/erdos-142-atlas/tree/10ab9754f09d38981e82756ce76d05598c426a76/lab/interval_growth">137 rₖ(2N) ≥ 160 rₖ(N)</a>. For k ≥ 4, the <a href="https://github.com/0thernes/erdos-142-frontier-dossier/tree/5017493/lab/five_blocks">sharp uniform factor is 3/2</a>. A <a href="https://github.com/0thernes/erdos-142-frontier-dossier/tree/55a40426621ab074af6dae09cbc7a6443ef9de82/lab/sp34_bridge">Lean proof</a> puts nine comparisons on one definition. The <a href="https://github.com/0thernes/erdos-142-atlas/issues/7">5/4 question for triples</a> remains open.</p>
  <p class="status"><strong>When k grows.</strong> Partition an interval into at most H arithmetic progressions. The worst total variation between cell shares of an extremizer and the interval is asymptotic to 1/k for 2 ≤ H = o(k). Compare the <a href="https://github.com/0thernes/erdos-142-atlas/tree/10ab9754f09d38981e82756ce76d05598c426a76/lab/uniform_variation">multi-prime proof for H = o(k/log k)</a> with the <a href="https://github.com/0thernes/erdos-142-atlas/tree/9fade77df6adfffe2a8367cc77b3719a7d756329/lab/prime_windows">one-prime proof for all sublinear H</a>. Lean checks finite bounds. The papers derive these limits using the prime number theorem.</p>
  <p class="status"><strong>Attack 25 · Exceptional cutoffs.</strong> For triples, doubling the difference cutoff preserves at least two thirds of the optimal density. Equality holds at D = 2. The <a href="https://github.com/0thernes/erdos-142-atlas/blob/b9ee765ebf4f2b98dbef4ace06d7e22f98b69550/lab/exceptional_cutoffs/cutoffs.pdf">working paper</a> and <a href="https://github.com/0thernes/erdos-142-atlas/tree/b9ee765ebf4f2b98dbef4ace06d7e22f98b69550/lab/exceptional_cutoffs">Lean checks and ratio table</a> leave pointwise slow variation open.</p>
  <p class="status"><strong>Exact positivity order.</strong> A single normalized signed functional passes all monomial bounds and the square test precisely below order t + ⌈k/2⌉. <a href="https://github.com/0thernes/erdos-142-atlas/tree/main/lab/edge_moments">Paper, seven Lean modules and replay</a> · <a href="https://github.com/0thernes/erdos-142-atlas/releases/latest">Latest published release</a>.</p>
  <p class="status"><strong>Behrend 4c, 11 December 2026.</strong> Two integer checks give a growth rate of at least 0.5603029834 for the <a href="https://github.com/0thernes/erdos-142-atlas/tree/43d018d21d7704491c9089362ff3cfeacf595e7e/lab/behrend_4c">six-stage schedule</a> and at most 0.560302961 for <a href="https://doi.org/10.5281/zenodo.25081227">Kawane&rsquo;s specific depth-four cuts</a>. The parallel <a href="https://github.com/0thernes/erdos-142-atlas/tree/main/lab/behrend_depth5">five-stage certificate</a> gives a lower rate of 0.5603029833. Lean verifies the general Green&ndash;Wolf transfer. The proposed coefficient C &lt; 2.585685086003 awaits outside review and a formal proof of the full construction. The asymptotic formula remains open.</p>
  <p class="status"><strong>12 December 2026.</strong> <a href="dossier.html#cube74">Strict growth for reducible sets</a> answers Remark 7.4 for odd primes. <a href="dossier.html#window12">Window deficits</a> restrict when an interval maximum can match a cutoff density. Both papers include Lean proofs. <a href="dossier.html#fibres74">A projection argument increases the gain.</a></p>
  <p class="status"><strong>11 December 2026 · Cap sets (4a).</strong> A <a href="dossier.html#cap32">32-step construction</a> gives a candidate &Lambda; &gt; 2.22965686417 conditional on Lu’s grouped filling. The finite checks passed. Independent review is pending.</p>
  <p class="status"><strong>Where others lead (checked 7 December 2026, US Pacific).</strong> The atlas does not lead any track of Erd&#337;s #142 outright, and #142 is open. Behrend constant: LaVerdi C &le; 2.5857265253 (C&#8242; &asymp; 2.152759; unverified, conditional on Elsholtz&ndash;Roth) is ahead of our C&#8242; &lt; 2.15549 (conditional on the unformalized transfer, unrefereed). Cap sets: Linge &Lambda; &gt; 2.2296496059 (unverified) and LaVerdi 2.2296357841 (unverified) led on that date; Lu 2.22920646813 is a preprint (arXiv 2611.30110). Upper bounds: Raghavan, Bloom&ndash;Sisask, Kelley&ndash;Meka (K&#305;ral&#8217;s Zenodo note is retracted). Counting: Tianchi Yang Thm 5.2 and Pollard. Exact r<sub>k</sub>(N): OEIS r<sub>3</sub> to 211, r<sub>4</sub> to 142, r<sub>5</sub> to 115, r<sub>6</sub> to 147, against our default-CI Lean tables 49/211, 30/142, 28/115, 29/147. Palomar Registry entries: 0. Refereed papers: 0. Full table: <a href="https://github.com/0thernes/erdos-142-atlas#where-others-lead-honest-frontier-checked-7-dec-2026-pt">README, Where others lead</a>.</p>
  <p class="meta">%(credit)s <a href="#research-synthesis">Contributions and evidence</a></p>
  %(current)s
  <p class="meta">%(asof)sThe status box above is generated from the live registers at this revision. Later work is also on the companion pages and in the commit history.</p>
</header>""" % {"banner": esc(banner), "h1": h1_html, "status": status_html, "credit": esc(CREDIT),
                "current": current_status_html(), "asof": esc(asof),
                "release": esc(release_url()), "version": esc(atlas_version()),
                "proofs": esc(file_url("lab/scale_windows/README.md")),
                "notes": esc(file_url(release_notes_path()))}

    body = """<div class="page" id="top" lang="en">
<div class="inner">
%(sitebar)s
%(masthead)s
<div class="layout">
<nav class="rail" aria-label="Contents">
  <p class="rail-title">Contents</p>
%(toc_full)s
</nav>
<main class="doc">
<details class="toc-mobile">
  <summary>Contents</summary>
  <nav aria-label="Contents, compact">
%(toc_flat)s
  </nav>
</details>
<article class="prose">
%(article)s
</article>
<footer class="colophon">
  <p>%(banner)s</p>
  <p>This page is generated by <a href="%(builder)s"><code>site/build_site.py</code></a>%(dossier_src)s from the <a href="%(report)s">30 November historical narrative</a> (SHA-256 <code>%(sha)s</code>), the contributor record and the live registers. Links with a dotted underline open files in the repository. Current dossier: <a href="dossier.html">dossier.html</a>. Companion pages: <a href="papers.html">papers</a>, <a href="lean.html">Lean</a>, <a href="certificates.html">certificates</a>, <a href="atlas.html">atlas</a>, <a href="diagrams.html">diagrams</a>, <a href="principles.html">principles</a>. Source version: <a href="%(release)s">v%(version)s</a>.</p>
  <p><a href="#top">Back to top</a></p>
</footer>
</main>
</div>
</div>
</div>
<script>%(script)s</script>
""" % {
        "sitebar": sitebar_html("dossier.html" if dossier else "index.html", notes_url),
        "masthead": masthead, "banner": esc(banner), "article": article,
        "toc_full": toc(True), "toc_flat": toc(False),
        "builder": esc(file_url("site/build_site.py")),
        "dossier_src": (' and <a href="%s"><code>site/dossier.py</code></a>' % esc(file_url("site/dossier.py"))
                        if dossier else ""),
        "report": esc(file_url("reports/Erd\u0151s 142 Opus research dossier.md")), "sha": sha,
        "release": esc(release_url()), "version": esc(atlas_version()),
        "script": SCRIPT,
    }
    style = STYLE + (EXTRA_STYLE if dossier else "")
    page_url = SITE_URL + ("dossier.html" if dossier else "")
    desc = DOSSIER_DESCRIPTION if dossier else DESCRIPTION
    head = """<title>%(title)s</title>
<link rel="stylesheet" href="%(fonts)s">
<style>%(style)s</style>
""" % {"title": esc(PUBLIC_TITLE), "fonts": esc(FONTS), "style": style}
    if dossier:
        # The dossier is also published on its own (as a standalone page), so links to the other
        # site pages point at the published site rather than at sibling files.
        body = re.sub(r'href="((?:index|dossier|papers|lean|certificates|atlas|diagrams|principles)\.html)(#[^"]*)?"',
                          lambda m: 'href="%s%s%s"' % (SITE_URL, "" if m.group(1) == "index.html" else m.group(1),
                                                       m.group(2) or ""), body)
        body = body.replace('href="white-paper/', 'href="%swhite-paper/' % esc(SITE_URL))
    document = """<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1, viewport-fit=cover">
<meta name="description" content="%(desc)s">
<meta property="og:title" content="%(title)s">
<meta property="og:description" content="%(desc)s">
<meta property="og:type" content="article">
<meta property="og:url" content="%(url)s">
<link rel="canonical" href="%(url)s">
<link rel="preconnect" href="https://fonts.googleapis.com">
<link rel="preconnect" href="https://fonts.gstatic.com" crossorigin>
%(head)s</head>
<body>
%(body)s</body>
</html>
""" % {"desc": esc(desc), "title": esc(PUBLIC_TITLE), "url": esc(page_url), "head": head, "body": body}
    fragment = ('<title>%s</title>\n<meta name="claude:viewport-fit-sides" content="cover">\n'
                '<link rel="stylesheet" href="%s">\n<style>%s</style>\n%s'
                % (esc(PUBLIC_TITLE), esc(FONTS), style, body))
    # An embedded fragment has no /white-paper/ folder beside it: point at the published site.
    fragment = fragment.replace('href="white-paper/', 'href="%swhite-paper/' % esc(SITE_URL))
    for bad in ("Z:\\", "C:\\Users", "E:\\Temp"):
        if bad in document:
            raise SystemExit("absolute local path in output: " + bad)
    if document.count("<sub>") != document.count("</sub>") or document.count("<sup>") != document.count("</sup>"):
        raise SystemExit("unbalanced sub/sup tags")
    from collections import Counter
    dupes = sorted(i for i, n in Counter(re.findall(r'\sid="([^"]+)"', document)).items() if n > 1)
    if dupes:
        raise SystemExit("duplicate element ids: " + ", ".join(dupes[:10]))
    stats = dict(got, sections=len(sections), source_sha256=sha, bytes=len(document.encode("utf-8")))
    return document, fragment, stats


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--check", action="store_true",
                    help="exit 1 if committed site HTML is out of date")
    ap.add_argument("--assemble", metavar="DIR", type=Path, help="build and link-check a fresh Pages artifact")
    ap.add_argument("--fragment", metavar="OUT", help="also write a body-only fragment to OUT")
    ap.add_argument("--dossier-fragment", metavar="OUT", type=Path,
                    help="export just the current two-part dossier for embedding")
    args = ap.parse_args()
    sys.stdout.reconfigure(encoding="utf-8")
    if args.dossier_fragment is not None:
        if args.check or args.assemble is not None or args.fragment:
            ap.error("--dossier-fragment is a standalone export")
        _, fragment, _ = build("dossier")
        args.dossier_fragment.write_bytes(fragment.encode("utf-8"))
        return 0
    document, fragment, stats = build()
    pages = {"index.html": document, **companion_pages()}
    if args.assemble is not None:
        from assemble_pages import assemble
        assemble(ROOT, args.assemble, pages)
        print("assembled and link-checked", len(pages), "generated pages in", args.assemble)
        return 0
    outdir = OUT.parent
    if args.check:
        stale = []
        for name, html in pages.items():
            path = outdir / name
            current = path.read_text(encoding="utf-8").replace("\r\n", "\n") if path.exists() else ""
            if current != html:
                stale.append(name)
        if stale:
            print("out of date: " + ", ".join(stale) + "; run: python site/build_site.py")
            return 1
        print("site HTML is up to date.", stats, "pages", list(pages))
        return 0
    for name, html in pages.items():
        (outdir / name).write_bytes(html.encode("utf-8"))
    if args.fragment:
        Path(args.fragment).write_bytes(fragment.encode("utf-8"))
    print("wrote", ", ".join(sorted(pages)), stats)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
