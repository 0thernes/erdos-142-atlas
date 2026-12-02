#!/usr/bin/env python3
"""Generate the GitHub Pages site for the Erdős #142 atlas from repository data.

Stdlib only. Run from the repository root:

    python3 -B grok-dossier/pages/build.py --out _site

The live site is https://0thernes.github.io/erdos-142-atlas/
"""
from __future__ import annotations

import argparse
import csv
import datetime as dt
import html
import json
import os
import shutil
import subprocess
import sys
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PAGES = ("index", "dossier", "papers", "lean", "certificates", "atlas", "changelog", "contributors")
NAV = [
    ("index", "Home", "index.html"),
    ("dossier", "Dossier", "dossier.html"),
    ("papers", "Papers", "papers.html"),
    ("lean", "Lean", "lean.html"),
    ("certificates", "Certificates", "certificates.html"),
    ("atlas", "Atlas", "atlas.html"),
    ("changelog", "Changelog", "changelog.html"),
    ("contributors", "Contributors", "contributors.html"),
]

KATEX = """\
<link rel="stylesheet" href="https://cdn.jsdelivr.net/npm/katex@0.16.21/dist/katex.min.css" crossorigin="anonymous">
<script defer src="https://cdn.jsdelivr.net/npm/katex@0.16.21/dist/katex.min.js" crossorigin="anonymous"></script>
<script defer src="https://cdn.jsdelivr.net/npm/katex@0.16.21/dist/contrib/auto-render.min.js" crossorigin="anonymous"
  onload="renderMathInElement(document.body,{delimiters:[{left:'$$',right:'$$',display:true},{left:'\\\\(',right:'\\\\)',display:false},{left:'$',right:'$',display:false}],throwOnError:false,ignoredTags:['script','noscript','style','textarea','pre','code']});"></script>
"""
MERMAID = """\
<script type="module">
  import mermaid from 'https://cdn.jsdelivr.net/npm/mermaid@11/dist/mermaid.esm.min.mjs';
  mermaid.initialize({startOnLoad:true, theme:'neutral', securityLevel:'strict'});
</script>
"""


def e(s: object) -> str:
    return html.escape("" if s is None else str(s), quote=True)


BLOB = "https://github.com/0thernes/erdos-142-atlas/blob/main/"


def repo_href(href: str) -> str:
    """Point relative repository paths at GitHub so they work on Pages."""
    if not href or href.startswith(("http://", "https://", "mailto:", "#", "data:")):
        return href
    if href in {"style.css"} or href.endswith(".html"):
        return href
    path, frag = (href.split("#", 1) + [""])[:2]
    # only the PDFs and figures copied into the site are local
    if path.startswith("figures/") and path.count("/") == 1:
        return href
    if path.startswith("papers/") and path.count("/") == 1 and path.endswith(".pdf"):
        return href
    if path.startswith("../"):
        path = path.replace("../", "")
    return BLOB + path + (("#" + frag) if frag else "")


def rewrite_hrefs(html_text: str) -> str:
    import re
    return re.sub(
        r'href="([^"]+)"',
        lambda m: f'href="{e(repo_href(m.group(1)))}"',
        html_text,
    )


def demote_headings(html_text: str) -> str:
    """Shift h1–h5 down one level so a historical report does not repeat the page h1."""
    import re
    def repl(m):
        n = int(m.group(2))
        n = min(n + 1, 6)
        return f"{m.group(1)}h{n}{m.group(3)}"
    return re.sub(r"(</?)h([1-5])(\b[^>]*>)", repl, html_text)


def pacific_now() -> str:
    tz = dt.timezone(dt.timedelta(hours=-8), name="PST")
    return dt.datetime.now(tz).strftime("%Y-%m-%d %H:%M PST")


def git_sha() -> str:
    env = os.environ.get("GITHUB_SHA") or os.environ.get("GIT_SHA")
    if env:
        return env[:12]
    try:
        return subprocess.check_output(
            ["git", "rev-parse", "--short=12", "HEAD"], cwd=ROOT, text=True
        ).strip()
    except (OSError, subprocess.CalledProcessError):
        return "unknown"


def load_tsv(path: Path) -> list[dict[str, str]]:
    with path.open(encoding="utf-8", newline="") as f:
        return list(csv.DictReader(f, delimiter="\t"))


def load_csv(path: Path) -> list[dict[str, str]]:
    with path.open(encoding="utf-8", newline="") as f:
        return list(csv.DictReader(f))


def read_text(path: Path) -> str:
    return path.read_text(encoding="utf-8")


def label_span(lab: str) -> str:
    key = (lab or "").strip().lower().replace(" ", "-")
    return f'<span class="label {e(key)}">{e(lab)}</span>'


def md_math(s: str) -> str:
    """Leave $...$ for KaTeX; escape the rest lightly by not touching math."""
    return s or ""


def table(caption: str, headers: list[str], rows: list[list[str]], raw_last: bool = False) -> str:
    thead = "".join(f"<th>{h}</th>" for h in headers)
    body = []
    for row in rows:
        tds = []
        for i, cell in enumerate(row):
            tds.append(f"<td>{cell}</td>")
        body.append("<tr>" + "".join(tds) + "</tr>")
    cap = f"<caption>{caption}</caption>" if caption else ""
    return f"<table>{cap}<thead><tr>{thead}</tr></thead><tbody>{''.join(body)}</tbody></table>"


def shell(page: str, title: str, body: str, extra_head: str = "") -> str:
    nav = []
    for key, label, href in NAV:
        cur = ' aria-current="page"' if key == page else ""
        nav.append(f'<li><a href="{href}"{cur}>{e(label)}</a></li>')
    sha = git_sha()
    when = pacific_now()
    return f"""<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<meta name="color-scheme" content="light dark">
<title>{e(title)} — Erdős #142 atlas</title>
<meta name="description" content="Research atlas for the open Erdős Problem #142. Multi-AI collaboration directed by Alexander S. Donahue (0thernes). Not a claimed solution.">
<link rel="stylesheet" href="style.css">
{KATEX}
{extra_head}
</head>
<body>
<a class="skip" href="#main">Skip to content</a>
<header class="site">
  <div class="inner">
    <div class="brand">
      <a href="index.html">Erdős #142 atlas</a>
      <span class="open">#142 remains open</span>
    </div>
    <nav aria-label="Primary"><ul>{''.join(nav)}</ul></nav>
  </div>
</header>
<main id="main">
{body}
</main>
<footer>
  <div class="inner">
    <p>A multi-AI collaboration directed by Alexander S. Donahue (0thernes). It is not the work of any single model. See <a href="contributors.html">contributors</a> for the evidenced list.</p>
    <p>Erdős Problem #142 remains open. Nothing on this site is a claimed asymptotic formula for $r_k(N)$. Status labels are honest: <em>certified</em> means machine-checked; <em>computer-assisted</em> is not a formal proof; <em>reported</em> and <em>unverified</em> are weaker.</p>
    <p class="meta">Generated {e(when)} from git <a href="https://github.com/0thernes/erdos-142-atlas/tree/{e(sha)}">{e(sha)}</a> · source <a href="https://github.com/0thernes/erdos-142-atlas">0thernes/erdos-142-atlas</a> · Apache-2.0 (see NOTICE for third-party terms)</p>
  </div>
</footer>
</body>
</html>
"""


def coverage_counts(rows: list[dict[str, str]]) -> Counter:
    return Counter((r.get("status") or "").strip() for r in rows)


def page_index(ctx: dict) -> str:
    cov = ctx["coverage_counts"]
    findings = ctx["findings"]
    fstat = Counter((r.get("status") or "").strip() for r in findings)
    body = f"""
<h1>Erdős #142 atlas</h1>
<p class="lede">A working research atlas of Erdős Problem #142: the asymptotic size of $r_k(N)$, the largest subset of $\\{{1,\\ldots,N\\}}$ with no non-constant $k$-term arithmetic progression. This site is not a claimed solution. The problem remains open.</p>
<div class="banner warn">
  <strong>Current four-term cutoff 22.</strong>
  The density is exact: $\\beta_4(22)=16/39$ (computer-assisted: a period-78 lower witness and an independent all-length upper certificate with sharp intercept 236).
  The earlier two-sided window $11/27\\le\\beta_4(22)\\le 23/55$ is superseded as a description of the density; $23/55$ remains a valid, weaker upper certificate.
  For $23\\le D\\le 26$, $\\beta_4(D)=11/27$ exactly.
</div>
<div class="cards">
  <article class="card"><h2>The problem</h2><p class="value">Open</p><p>No proven asymptotic formula, or even a proven exponent, for $r_k(N)$ at any fixed $k\\ge 3$.</p></article>
  <article class="card"><h2>Four-term cutoff 22</h2><p class="value">$16/39$</p><p>{label_span("computer-assisted")} exact density, sharp intercept 236.</p></article>
  <article class="card"><h2>SAT upper bounds</h2><p class="value">312/312</p><p>LRAT proofs checked by the formally verified <code>cake_lpr</code>.</p></article>
  <article class="card"><h2>Lean coverage</h2><p class="value">{e(cov.get("proved", 0))} proved</p><p>{e(sum(cov.values()))} rows: proved {e(cov.get("proved",0))}, decide {e(cov.get("decide",0))}, partial {e(cov.get("partial",0))}, statement {e(cov.get("statement",0))}, open {e(cov.get("open",0))}.</p></article>
  <article class="card"><h2>Findings register</h2><p class="value">{e(len(findings))}</p><p>Open {e(fstat.get("open",0))}, closed (fixed or accepted or refuted) {e(fstat.get("fixed",0)+fstat.get("accepted",0)+fstat.get("refuted",0))}, unknown {e(fstat.get("unknown",0))}.</p></article>
  <article class="card"><h2>Three-term cutoffs</h2><p class="value">exact to 51</p><p>$\\beta_3(D)=3/13$ on $39\\le D\\le 51$. At 52 the value drops into $[14/65,\\,11/48]$.</p></article>
</div>
<h2>Start here</h2>
<ul>
  <li><a href="dossier.html">Research dossier</a> — current bounds, the $k=3$ window with refereed and preprint labels, Lean, SAT, findings, and the historical 30 November report with corrected multi-AI attribution.</li>
  <li><a href="papers.html">Papers</a> — the five-paper suite and the academic atlas edition, as PDFs.</li>
  <li><a href="lean.html">Lean coverage</a> — every tracked statement and its status.</li>
  <li><a href="certificates.html">Certificates</a> — witnesses, LRAT/DRAT receipts, and explicit unchecked labels.</li>
  <li><a href="atlas.html">Claims atlas</a> — diagrams of the layout, pipeline, claims and evidence.</li>
  <li><a href="contributors.html">Contributors</a> — evidenced lanes only; named lanes with no repo evidence are listed as such.</li>
</ul>
<h2>Current bounds (honest labels)</h2>
{table("Headline results on the current main branch, generated from the README, FRONTIER-ADDENDUM and BOUND_ZOO.",
      ["Object", "Bound", "Label", "Evidence"],
      [
        ["Erdős #142", "open: no asymptotic for $r_k(N)$", label_span("open"), "The formal-conjectures statement is a tautology unless a function class is fixed."],
        ["$r_3(N)$ lower (preprint)", r"$N\exp(-(C'+o(1))\sqrt{\ln N})$ with $C'<2.17035$ (Elsholtz–Roth, arXiv:2611.40206v1)", label_span("reported") + " preprint; not refereed, proof not re-derived here", "BOUND_ZOO ERB01–ERB02"],
        ["$r_3(N)$ lower (previous)", r"$N\exp(-(C+o(1))\sqrt{\ln N})$ with $C=2\sqrt{\ln(24/7)}$ (EHPS 2024); 555tery every $C>2.219010$", label_span("reported") + " EHPS: preprint; Duke Math. J. “to appear” is not a published DOI here", "BOUND_ZOO B008–B009, B050"],
        ["$r_3(N)$ lower (refereed)", "Behrend 1946, constant $2\\sqrt{2\\ln 2}\\approx 2.35482$ in the same shape", label_span("verified") + " refereed", "BOUND_ZOO B010"],
        ["$r_3(N)$ upper (refereed)", r"$N\exp(-c(\log N)^{1/12})$, Kelley–Meka, FOCS 2023", label_span("verified") + " refereed", "BOUND_ZOO B004; doi:10.1109/FOCS57990.2023.00059"],
        ["$r_3(N)$ upper (refereed, weaker exponent than Kelley–Meka is not the claim)", r"Bloom–Sisask 2023, $N\exp(-c(\log N)^{1/9})$", label_span("verified") + " refereed", "BOUND_ZOO B003"],
        ["$r_3(N)$ upper (preprint)", r"Raghavan 2026, $N\exp(-c(\log N/\\log\\log N)^{1/6})$", label_span("reported") + " preprint", "BOUND_ZOO B001; arXiv:2603.27045v3"],
        ["$r_3(N)$ upper (unverified claim)", r"Kıral 2026, claimed removal of the log-log loss", label_span("unverified"), "BOUND_ZOO B002"],
        ["$\\beta_3(D)$", "exact through $D=51$; $3/13$ on $39\\le D\\le 51$; at 52, $[14/65,11/48]$", label_span("computer-assisted"), "README; lab/astra_prefix_crosscheck; lab cutoff-52 notes"],
        ["$\\beta_4(22)$", "$16/39$ exactly, sharp additive constant 236", label_span("computer-assisted"), "lab/cutoff22-future; lab/cutoff22-lower; FRONTIER-ADDENDUM"],
        ["$\\beta_4(22)$ earlier upper", "$\\le 23/55$, valid but no longer tight ($16/39<23/55$)", label_span("computer-assisted"), "lab/cutoff22-23-55; three agreeing programs"],
        ["$\\beta_4(D)$ for $23\\le D\\le 26$", "$11/27$ exactly, sharp intercept 166", label_span("computer-assisted"), "lab/cutoff23-26; Lean Cutoff23Plateau"],
        ["finite $r_k(N)$ uppers", "312 SAT proofs", label_span("verified") + " cake_lpr", "pinned receipts at commit aad99fa; 326 lower witnesses checked separately"],
      ])}
<p class="muted">One-command local check of the Grok gates: <code>just ci-local</code>. Source repository: <a href="https://github.com/0thernes/erdos-142-atlas">github.com/0thernes/erdos-142-atlas</a>.</p>
"""
    return shell("index", "Home", body)


def beta3_ladder() -> str:
    rows = [
        ["$1$–$12$", "see Raff–Zeilberger and the lab tables", "printed / verified"],
        ["$13$–$18$", "$6/19$", "computer-assisted exact plateau"],
        ["$19$–$26$", "$8/27$", "computer-assisted exact plateau (Neon, independently replayed)"],
        ["$27$", "$2/7$", "computer-assisted exact; two maximizing periodic orbits up to rotation"],
        ["$28$", "$8/29$", "computer-assisted exact"],
        ["$29$–$36$", "$10/37$", "computer-assisted exact"],
        ["$37$–$38$", "$10/39$", "computer-assisted exact"],
        ["$39$–$51$", "$3/13$", "computer-assisted exact; period-52 construction and uniform upper"],
        ["$52$–$64$", "$14/65\\le\\beta_3(D)\\le 11/48<3/13$", "computer-assisted two-sided; not exact"],
    ]
    return table("Three-term bounded-difference ladder $\\beta_3(D)$ (current main).",
                 ["Cutoff $D$", "Value", "Label"],
                 [[a, b, c] for a, b, c in rows])


def beta4_ladder() -> str:
    rows = [
        ["$7$–$8$", "$6/11$", "computer-assisted exact"],
        ["$9$–$10$", "$6/11$", "computer-assisted exact"],
        ["$11$", "$27/56$", "computer-assisted exact"],
        ["$12$–$13$", "$33/70$", "computer-assisted exact"],
        ["$14$–$16$", "$8/17$", "computer-assisted exact"],
        ["$17$–$21$", "$5/11$", "computer-assisted exact"],
        ["$22$", "$16/39$", "computer-assisted exact (supersedes the $23/55$ window as the density)"],
        ["$23$–$26$", "$11/27$", "computer-assisted exact plateau"],
        ["$27$", "$\\le 11/27$", "monotonicity; the period-27 maximizer of 23–26 has a step-$27$ progression"],
    ]
    return table("Four-term bounded-difference ladder $\\beta_4(D)$ (current main).",
                 ["Cutoff $D$", "Value", "Label"],
                 [[a, b, c] for a, b, c in rows])


def page_dossier(ctx: dict) -> str:
    cov = ctx["coverage_counts"]
    findings = ctx["findings"]
    fstat = Counter((r.get("status") or "").strip() for r in findings)
    fclass = Counter((r.get("class") or "").strip() for r in findings)
    class_rows = [[e(k) or "(empty)", str(v)] for k, v in fclass.most_common()]
    hist = ctx.get("historical_html") or (
        "<p>The 30 November 2026 Markdown dossier is in the repository at "
        "<a href=\"https://github.com/0thernes/erdos-142-atlas/blob/main/reports/Erd%C5%91s%20142%20Opus%20research%20dossier.md\">"
        "reports/Erdős 142 Opus research dossier.md</a>. A built-in HTML conversion was not emitted in this build.</p>"
    )
    body = f"""
<h1>Erdős #142 research dossier</h1>
<p class="lede">Current truth from the live registers and every evidenced lane, generated {e(pacific_now())} at <code>{e(git_sha())}</code>. A multi-AI collaboration directed by Alexander S. Donahue (0thernes). The historical narrative records the state on 30 November. Current contributions and supporting documents appear in the <a href="contributors.html">workstream index</a>.</p>
<div class="banner warn"><strong>Erdős #142 remains open.</strong> Nothing here is a proof of an asymptotic formula, or of an order of magnitude, for $r_k(N)$ at any $k\\ge 3$.</div>
<nav class="toc" aria-label="On this page">
  <ol>
    <li><a href="#problem">The problem</a></li>
    <li><a href="#k3">The $k=3$ window</a></li>
    <li><a href="#beta3">The $\\beta_3$ ladder</a></li>
    <li><a href="#beta4">The $\\beta_4$ ladder, including $16/39$</a></li>
    <li><a href="#sat">SAT certificates, 312/312</a></li>
    <li><a href="#lean">Lean coverage</a></li>
    <li><a href="#findings">Findings and open issues</a></li>
    <li><a href="#lanes">What each lane contributed</a></li>
    <li><a href="#historical">Historical report of 30 November 2026</a></li>
  </ol>
</nav>
<h2 id="problem">The problem</h2>
<p>For fixed $k\\ge 3$, $r_k(N)$ is the maximum size of a subset of $\\{{1,\\ldots,N\\}}$ containing no non-constant $k$-term arithmetic progression. Erdős asked for an explicit function asymptotic to $r_k(N)$ as $N\\to\\infty$. The question is open. A related, more tractable object is $\\beta_k(D)$, the limiting density when the positive common difference is at most $D$. The formal-conjectures encoding of #142 can be closed by returning $r_k$ itself, so that statement measures nothing until a function class is fixed.</p>
<h2 id="k3">The $k=3$ window, with refereed and preprint labels</h2>
<p>For $k=3$ the defect $\\log(N/r_3(N))$ has exponent only in a wide window. The refereed upper bound of Kelley and Meka (FOCS 2023) is $N\\exp(-c(\\log N)^{{1/12}})$. The refereed Behrend construction gives a lower bound of the shape $N\\exp(-(2\\sqrt{{2\\ln 2}}+o(1))\\sqrt{{\\ln N}})$. The Elsholtz–Hunter–Proske–Sauermann construction improves the lower constant and is labelled <em>reported</em> here: the sources describe it as a preprint, with “Duke Math. J., to appear” on author pages and no DOI in this repository. A later preprint of Elsholtz and Roth (arXiv:2611.40206v1, 30 November 2026; labelled <em>reported</em>, not refereed and not re-derived here) states a still smaller natural-log constant below $2.17035$ (BOUND_ZOO ERB01–ERB02). Raghavan’s 2026 preprint, labelled <em>reported</em>, tightens the upper exponent’s shape to involve $(\\log N/\\log\\log N)^{{1/6}}$. A Kıral 2026 claim that removes the log-log loss is labelled <em>unverified</em>. For $k\\ge 4$, no human argument in the bound zoo beats a power of $\\log\\log N$; stronger AI-generated manuscripts are labelled at their actual evidence strength, not as refereed facts.</p>
<h2 id="beta3">The $\\beta_3$ ladder</h2>
<p>Three-term bounded-difference densities are exact through cutoff 51. The values from cutoff 19 onward are the ones on current main:</p>
{beta3_ladder()}
<h2 id="beta4">The $\\beta_4$ ladder, and the exact value $16/39$</h2>
<p>Four-term densities are exact through cutoff 26. At cutoff 22 a period-78 word of weight 32 meets an independent all-length upper certificate $39 f_{{4,22}}(n)\\le 16n+236$, with the intercept forced by a 20-site witness in an interval of length 34. Lean checks the lower witness, the necessity of the constant, and the exact-density consequence under the all-word upper inequality. Worldwide priority is unverified.</p>
<p>Earlier computer-assisted uppers $13/31$, $18/43$ and $23/55$ remain valid inequalities. They are no longer the density. In particular $\\beta_4(22)\\in[11/27,23/55]$ was the best two-sided window in Grok’s round 5; it is superseded by $16/39$.</p>
{beta4_ladder()}
<h2 id="sat">SAT certificates: 312/312 <code>cake_lpr</code></h2>
<p>Archived lower witnesses realize 326 known finite $r_k(N)$ values (for $k=3,4,5,6$ the ranges end at $N=77,67,102,80$). Of the complementary upper bounds, 312 have SAT proofs. Astra reconstructed the inputs and regenerated traces; <code>drat-trim</code> accepted all 312. At commit <code>aad99fa</code>, Grok completed a separate LRAT replay: every case matched the archived CNF and DRUP hashes and received <code>s VERIFIED UNSAT</code> from <code>cake_lpr</code> (counts 75, 64, 98, 75 by $k$). The checker certifies the encoded clause sets. The translation from progressions to clauses has a separate encoding audit. See the <a href="certificates.html">certificates index</a>.</p>
<p>The value of $r_3(212)$ is reported in the literature as lying in $\\{{43,44\\}}$. No checkable DRAT/LRAT proof from this repository’s solvers is on file. It is not claimed here. A 2 December 2026 cube-and-conquer attempt solved 0 of 128 cubes before its deadline (<a href="https://github.com/0thernes/erdos-142-atlas/tree/main/grok-dossier/lab/r3_212/cnc-20261202">receipts</a>).</p>
<h2 id="lean">Lean coverage</h2>
<p>Tracked rows: {e(sum(cov.values()))}. Now: proved {e(cov.get("proved",0))}, decide {e(cov.get("decide",0))}, partial {e(cov.get("partial",0))}, statement {e(cov.get("statement",0))}, open {e(cov.get("open",0))}, not formalizable now {e(cov.get("not formalizable now",0))}, not formalizable {e(cov.get("not formalizable",0))}. Before v0.5.0 the same table had 3 rows proved. The full table is on the <a href="lean.html">Lean page</a>.</p>
<h2 id="findings">Findings and open issues</h2>
<p>The generated findings register has <strong>{e(len(findings))}</strong> rows. Status: open {e(fstat.get("open",0))}, fixed {e(fstat.get("fixed",0))}, accepted {e(fstat.get("accepted",0))}, refuted {e(fstat.get("refuted",0))}, unknown {e(fstat.get("unknown",0))}. The Grok open-issues register also tracks sweep items, errata, conflicts and Alex-only actions (DOI, Zenodo, SWHID, ORCID and signing keys are owner-only).</p>
{table("Findings register by class (current FINDINGS.tsv).", ["Class", "Count"], class_rows)}
<h2 id="lanes">What each lane contributed</h2>
<p>See the evidenced table on the <a href="contributors.html">contributors</a> page. In short: MiniMax (MCode) re-implemented solvers and confirmed early plateaus; Grok Bot proved several P1 theorems in Lean, replayed the 312 LRAT proofs and wrote the paper suite and this site; Codex produced early finite-range certificates; Astra (GPT) owns the academic edition and the exact $16/39$ and 23–26 certificates; OpenCode Go / GLM 5.3 Abliterated Max coordinated the early register; Fable and Opus (the latter via Antigravity) produced literature and the long dossier; Neon (Gemini) produced the $\\beta_3$ 8/27 plateau, the four-term words and several Lean audits. DeepSeek has no evidenced research contribution in this repository. Antigravity is recorded as a platform, not as a separate results lane.</p>
<h2 id="historical">Historical report of 30 November 2026</h2>
<div class="banner">The following report was frozen on 30 November 2026. Some mid-document figures (including an earlier $\\beta_4(22)$ window and older findings counts) are out of date. The tables above, generated from the live registers, are authoritative. Attribution in the original opening line named a single Claude Opus workflow; the correct credit is the multi-AI line at the top of this page.</div>
{hist}
"""
    return shell("dossier", "Research dossier", body)


def page_papers() -> str:
    items = []
    for pdf in sorted((ROOT / "papers" / "suite").glob("E142-P*.pdf")):
        size = pdf.stat().st_size
        rel = f"papers/{pdf.name}"
        items.append(
            f'<li><a href="{e(rel)}">{e(pdf.name)}</a> <span class="muted num">({size/1024:.0f} KiB)</span></li>'
        )
    atlas = ROOT / "white-paper" / "ERDOS_142_ATLAS.pdf"
    atlas_li = ""
    if atlas.exists():
        shutil_note = f'papers/{atlas.name}'
        atlas_li = f'<li><a href="{e(shutil_note)}">{e(atlas.name)}</a> — academic atlas edition (other lane). <span class="muted num">({atlas.stat().st_size/1024:.0f} KiB)</span></li>'
    body = f"""
<h1>Papers</h1>
<p class="lede">PDFs copied from the current tree at build time. They may be newer than the <a href="https://github.com/0thernes/erdos-142-atlas/releases/tag/v0.5.0">v0.5.0 release</a>, whose PDFs still record the earlier $\\beta_4(22)\\le 18/43$ window in places. Prefer the files below for current main.</p>
<h2>Five-paper suite</h2>
<p>P1 main white paper, P2 methods, verification and audit, P3 navigator, P4 atlas maps, P5 open problems, errata and risks. Built from <code>papers/suite/</code>.</p>
<ul class="tight">{''.join(items) if items else "<li>No suite PDFs were present in this tree at build time.</li>"}</ul>
<h2>Academic atlas edition</h2>
<ul class="tight">{atlas_li or "<li>Academic edition PDF not present at build time.</li>"}</ul>
<p class="muted">Markdown sources: <a href="https://github.com/0thernes/erdos-142-atlas/tree/main/papers/suite">papers/suite</a> and <a href="https://github.com/0thernes/erdos-142-atlas/tree/main/white-paper">white-paper</a>. Five papers overlap; no single canonical edition is declared (open issue OI09).</p>
"""
    return shell("papers", "Papers", body)


def page_lean(ctx: dict) -> str:
    rows = ctx["coverage"]
    cov = ctx["coverage_counts"]
    body_rows = []
    for r in rows:
        body_rows.append([
            e(r.get("id")),
            e(r.get("source")),
            md_math(r.get("statement") or ""),
            label_span(r.get("status") or ""),
            e(r.get("lean")),
            md_math(r.get("note") or ""),
        ])
    body = f"""
<h1>Lean coverage</h1>
<p class="lede">Every tracked theorem, lemma, erratum and finite claim in the coverage table, generated from <code>grok-dossier/lean-coverage/coverage.tsv</code>.</p>
<p>Rows: {e(len(rows))} (one row groups the 29 non-mathematical errata). Status now: proved {e(cov.get("proved",0))}, decide {e(cov.get("decide",0))}, partial {e(cov.get("partial",0))}, statement {e(cov.get("statement",0))}, open {e(cov.get("open",0))}, not formalizable now {e(cov.get("not formalizable now",0))}, not formalizable {e(cov.get("not formalizable",0))}. Before v0.5.0: proved 3. After v0.5.0 and Grok round 5: proved 7, before the other lane’s later plateau and coverage work on main.</p>
{table("Lean coverage table.",
      ["Id", "Source", "Statement", "Status", "Lean", "Note"],
      body_rows)}
<p class="muted">Sorry-free Grok files are gated by <code>grok-dossier/tools/no_sorry_gate.py</code>. A “proved” row means a kernel-checked proof in the cited file, not a proof of Erdős #142.</p>
"""
    return shell("lean", "Lean coverage", body)


def page_certificates(ctx: dict) -> str:
    body = f"""
<h1>Certificates</h1>
<p class="lede">Every computational headline on this page carries a checkable certificate or an explicit <em>unchecked</em> label. Certified means machine-checked.</p>
<h2>Finite $r_k(N)$ upper bounds</h2>
<p><strong>312/312</strong> LRAT proofs accepted by <code>cake_lpr</code> at commit <code>aad99fa</code>, after Astra’s independent reconstruction and a <code>drat-trim</code> replay of the same traces. Coverage by $k=3,4,5,6$ is 75, 64, 98 and 75. Sixteen cases follow by unit propagation (empty trace); 296 traces total 66,721,254 proof lines. The encoding from progressions to clauses is audited separately and is not what <code>cake_lpr</code> certifies.</p>
<p>Lower witnesses: 326 known finite values were checked directly (ranges end at $N=77,67,102,80$ for $k=3,4,5,6$). Fourteen upper thresholds lie beyond those $N$ and are not in the 312.</p>
<h2>Bounded-difference densities</h2>
<p>Exact $\\beta$ values on the <a href="dossier.html">dossier</a> are computer-assisted: a periodic lower witness plus an all-length upper certificate, often with an independent verifier and, where noted, a Lean deduction of the density from those inequalities. They are not kernel proofs of the search that produced the certificate.</p>
<ul>
  <li>$\\beta_4(22)=16/39$: period-78 word and all-length upper with intercept 236. <a href="https://github.com/0thernes/erdos-142-atlas/tree/main/lab/cutoff22-lower">lower</a>, <a href="https://github.com/0thernes/erdos-142-atlas/tree/main/lab/cutoff22-future">upper</a>.</li>
  <li>$\\beta_4(D)=11/27$ for $23\\le D\\le 26$. <a href="https://github.com/0thernes/erdos-142-atlas/tree/main/lab/cutoff23-26">plateau</a>.</li>
  <li>Earlier $\\beta_4(22)\\le 23/55$: three agreeing programs, 94,724,059 histories, surplus 318. Valid, not tight. <a href="https://github.com/0thernes/erdos-142-atlas/tree/main/lab/cutoff22-23-55">certificate</a>.</li>
</ul>
<h2>Unchecked or only reported</h2>
<ul>
  <li>$r_3(212)\\in\\{{43,44\\}}$: labelled <em>reported</em> in BOUND_ZOO (Ergezer 2026). A 4-hour kissat/CaDiCaL run (30 Nov–1 Dec) and a 2-hour kissat run on an endpoint-unit strengthening (2 Dec) both returned UNKNOWN. A 128-cube cube-and-conquer farm (2 Dec, 09:00–11:55 PST) left 7 cubes UNKNOWN at about 2 h 39 min each and skipped 121 at its deadline: 0 of 128 solved, no witness, no proof. The cube cover is LRAT-checked; the cubes are not. {label_span("unchecked")} as a closed value in this repository.</li>
</ul>
<p>A later pass will attach a per-claim inventory TSV (witness, LRAT, or unchecked) and a CI job for the cheap replays. Until that lands, treat any computational claim not listed above as needing a check of its lab README before use.</p>
"""
    return shell("certificates", "Certificates", body)


def extract_mermaid(path: Path) -> list[tuple[str, str]]:
    text = read_text(path)
    blocks: list[tuple[str, str]] = []
    heading = "Diagram"
    buf = None
    last_h = heading
    for line in text.splitlines():
        if line.startswith("## "):
            last_h = line[3:].strip()
        if line.strip().startswith("```mermaid"):
            buf = []
            continue
        if buf is not None and line.strip() == "```":
            blocks.append((last_h, "\n".join(buf)))
            buf = None
            continue
        if buf is not None:
            buf.append(line)
    return blocks


def page_atlas(ctx: dict) -> str:
    blocks = ctx["mermaid"]
    parts = []
    for i, (title, src) in enumerate(blocks, 1):
        parts.append(f"<h3>{e(title)}</h3><pre class=\"mermaid\">{e(src)}</pre>")
    figs = []
    for pat in ("papers/suite/figures/*.png", "papers/suite/generated/*.png"):
        # glob from ROOT
        pass
    fig_dir = ROOT / "papers" / "suite"
    for png in sorted(fig_dir.glob("figures/*.png")) + sorted(fig_dir.glob("generated/*.png")):
        dest_name = png.name
        figs.append(f'<figure><img src="figures/{e(dest_name)}" alt="{e(png.stem.replace("_"," "))}" style="max-width:100%;height:auto;border:1px solid var(--rule)"><figcaption class="muted">{e(png.stem.replace("_"," "))}</figcaption></figure>')
    body = f"""
<h1>Claims atlas</h1>
<p class="lede">System diagrams from <code>docs/SYSTEM_DESIGN.md</code> and figures generated with the papers (including the claim–evidence graph). They describe this repository, not a proof of #142.</p>
<h2>System design</h2>
{''.join(parts) if parts else "<p>No mermaid diagrams were found in docs/SYSTEM_DESIGN.md at build time.</p>"}
<h2>Paper figures</h2>
{''.join(figs) if figs else "<p>No PNG figures were present at build time.</p>"}
"""
    return shell("atlas", "Claims atlas", body, extra_head=MERMAID)


def page_changelog() -> str:
    text = read_text(ROOT / "CHANGELOG.md")
    # Render a conservative HTML: headings and paragraphs, keep markdown links lightly.
    out = []
    for line in text.splitlines():
        if line.startswith("# "):
            continue
        if line.startswith("## "):
            t = line[3:].strip()
            aid = "".join(ch if ch.isalnum() else "-" for ch in t.lower()).strip("-")
            out.append(f'<h2 id="{e(aid)}">{e(t)}</h2>')
        elif line.startswith("- "):
            item = line[2:]
            # markdown links [text](url)
            import re
            def repl(m):
                return f'<a href="{e(repo_href(m.group(2)))}">{e(m.group(1))}</a>'
            item = re.sub(r"\[([^\]]+)\]\(([^)]+)\)", repl, item)
            out.append(f"<li>{item}</li>")
        elif line.strip() == "":
            out.append("")
        else:
            out.append(f"<p>{e(line)}</p>")
    # wrap consecutive li
    html_out = []
    in_ul = False
    for part in out:
        if part.startswith("<li>"):
            if not in_ul:
                html_out.append("<ul>")
                in_ul = True
            html_out.append(part)
        else:
            if in_ul:
                html_out.append("</ul>")
                in_ul = False
            html_out.append(part)
    if in_ul:
        html_out.append("</ul>")
    body = f"""
<h1>Changelog</h1>
<p class="lede">From <code>CHANGELOG.md</code> on the build revision. The “Unreleased” heading is shared by every lane and may mix their work.</p>
{''.join(html_out)}
"""
    return shell("changelog", "Changelog", body)


def page_contributors(ctx: dict) -> str:
    data = ctx["contributors"]
    lanes = []
    for lane in data["lanes"]:
        also = ", ".join(lane.get("also_named") or [])
        lanes.append(f"""
<article class="card">
  <h3><a href="{e(repo_href(lane["source"]))}">{e(lane["name"])}</a></h3>
  <p class="muted">Also named: {e(also)}</p>
  <p>{e(lane["contributed"])}</p>
  <p class="meta"><strong>Evidence.</strong> {e(lane["evidence"])}</p>
</article>
""")
    plat = "".join(
        f"<li><strong>{e(p['name'])}.</strong> {e(p['note'])}</li>"
        for p in data.get("platforms_not_separate_lanes") or []
    )
    none = "".join(
        f"<li><strong>{e(p['name'])}.</strong> {e(p['note'])}</li>"
        for p in data.get("no_evidence") or []
    )
    other = "".join(
        f"<li><strong>{e(p['name'])}.</strong> {e(p['note'])}</li>"
        for p in data.get("other_sources") or []
    )
    sources = "".join(f"<li><code>{e(s)}</code></li>" for s in data.get("generated_from") or [])
    body = f"""
<h1>Contributors</h1>
<p class="lede">{e(data["credit_line"])}</p>
<p>The list below includes only lanes with evidence in this repository (commit record, seat reports, lane folders, or register/bound-zoo authorship). Lanes Alex named that have no such evidence are listed separately, not credited as authors.</p>
<h2>Director</h2>
<p>{e(data["director"])} directed the collaboration.</p>
<h2>Evidenced contributing lanes</h2>
<div class="cards">{''.join(lanes)}</div>
<h2>Named platforms that are not separate result lanes</h2>
<ul>{plat}</ul>
<h2>Named by Alex, no evidence found in the repository</h2>
<ul>{none}</ul>
<h2>Other sources, not model seats</h2>
<ul>{other}</ul>
<h2>Sources used for this list</h2>
<ul>{sources}</ul>
"""
    return shell("contributors", "Contributors", body)


def convert_historical(md_path: Path) -> str:
    """Convert the 30 Nov dossier to HTML if pandoc is available; else a short fallback."""
    pandoc = shutil.which("pandoc")
    if not pandoc or not md_path.exists():
        return ""
    try:
        raw = subprocess.check_output(
            [pandoc, "-f", "markdown", "-t", "html5", "--wrap=preserve", str(md_path)],
            text=True,
            stderr=subprocess.DEVNULL,
        )
    except subprocess.CalledProcessError:
        return ""
    # Strip the single-workflow credit if present; the page banner already corrects it.
    raw = raw.replace(
        "Prepared for the user by claude-opus-5-5",
        "Historical opening credit (corrected above): originally named claude-opus-5-5",
    )
    raw = demote_headings(rewrite_hrefs(raw))
    return f'<section class="historical" aria-label="Historical 30 November 2026 report">{raw}</section>'


def copy_assets(out: Path) -> None:
    shutil.copy2(HERE / "static" / "style.css", out / "style.css")
    papers_out = out / "papers"
    papers_out.mkdir(exist_ok=True)
    for pdf in (ROOT / "papers" / "suite").glob("E142-P*.pdf"):
        shutil.copy2(pdf, papers_out / pdf.name)
    atlas = ROOT / "white-paper" / "ERDOS_142_ATLAS.pdf"
    if atlas.exists():
        shutil.copy2(atlas, papers_out / atlas.name)
    fig_out = out / "figures"
    fig_out.mkdir(exist_ok=True)
    for folder in (ROOT / "papers" / "suite" / "figures", ROOT / "papers" / "suite" / "generated"):
        if folder.is_dir():
            for png in folder.glob("*.png"):
                shutil.copy2(png, fig_out / png.name)


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--out", type=Path, default=Path("_site"))
    args = ap.parse_args(argv)
    out = args.out if args.out.is_absolute() else (Path.cwd() / args.out)
    if out.exists():
        shutil.rmtree(out)
    out.mkdir(parents=True)

    coverage = load_tsv(ROOT / "grok-dossier" / "lean-coverage" / "coverage.tsv")
    findings = load_tsv(ROOT / "FINDINGS.tsv")
    contributors = json.loads((HERE / "contributors.json").read_text(encoding="utf-8"))
    mermaid = extract_mermaid(ROOT / "docs" / "SYSTEM_DESIGN.md")
    historical = convert_historical(ROOT / "reports" / "Erdős 142 Opus research dossier.md")
    ctx = {
        "coverage": coverage,
        "coverage_counts": coverage_counts(coverage),
        "findings": findings,
        "contributors": contributors,
        "mermaid": mermaid,
        "historical_html": historical,
    }

    pages = {
        "index.html": page_index(ctx),
        "dossier.html": page_dossier(ctx),
        "papers.html": page_papers(),
        "lean.html": page_lean(ctx),
        "certificates.html": page_certificates(ctx),
        "atlas.html": page_atlas(ctx),
        "changelog.html": page_changelog(),
        "contributors.html": page_contributors(ctx),
    }
    for name, content in pages.items():
        (out / name).write_text(content, encoding="utf-8")
    (out / ".nojekyll").write_text("", encoding="utf-8")
    copy_assets(out)
    print(f"pages: wrote {len(pages)} HTML files to {out} at {git_sha()} ({pacific_now()})")
    return 0


if __name__ == "__main__":
    sys.exit(main())
