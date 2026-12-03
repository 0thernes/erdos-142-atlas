#!/usr/bin/env python3
"""Two extra companion pages for the GitHub Pages site: DIAGRAMS and PRINCIPLES.

The diagrams use cutoff certificates, group proofs and the findings register.
"""
from __future__ import annotations

import csv
import html
import json
import re
from fractions import Fraction
from itertools import groupby
import pathlib
from collections import Counter

ROOT = pathlib.Path(__file__).resolve().parents[1]


def _tsv(path: pathlib.Path) -> list[dict[str, str]]:
    if not path.is_file():
        return []
    with path.open(encoding="utf-8", newline="") as fh:
        return list(csv.DictReader(fh, delimiter="\t"))


def _csv(path: pathlib.Path) -> list[dict[str, str]]:
    if not path.is_file():
        return []
    with path.open(encoding="utf-8", newline="") as fh:
        return list(csv.DictReader(fh))


def _esc(text: str) -> str:
    return html.escape(text, quote=True)


def _ladder_points() -> list[tuple[int, Fraction]]:
    """Join the per-cutoff search results to the certified terminal plateaus through D = 84."""
    register = _csv(ROOT / "BOUND_ZOO.csv")
    plateau, = (row for row in register if row["id"] == "ASB14")
    match = re.fullmatch(r"beta_3\((\d+)\.\.(\d+)\)", plateau["object"])
    if match is None or plateau["type"] != "exact":
        raise ValueError("Expected an exact cutoff range for bound ASB14")
    lo, hi = map(int, match.groups())
    receipt, = _tsv(ROOT / "lab/astra_prefix_crosscheck/cutoff39.tsv")
    density = Fraction(receipt["upper_trial"])
    if (receipt["status"] != "UPPER" or int(receipt["D"]) != lo or hi < lo
            or Fraction(receipt["period_witness_density"]) != density):
        raise ValueError("The plateau witness and upper certificate must agree at the first cutoff")
    ladder = json.loads((ROOT / "grok-dossier/beta_ladder/ladder.json").read_bytes())
    points = [(row["D"], Fraction(row["beta"])) for row in ladder["rows"]]
    if ladder["k"] != 3 or [d for d, _ in points] != list(range(1, lo)):
        raise ValueError("Expected one certified three-term value at each preceding cutoff")
    points.extend((d, density) for d in range(lo, hi + 1))
    # Append exact plateaus D = 52..64 (14/65, NW11B1), 65..68 (14/69, NW14B1), 69..84 (1/5, NW14B2).
    cursor = hi
    for zid, frac_str, frac_val in (
        ("NW11B1", "14/65", Fraction(14, 65)),
        ("NW14B1", "14/69", Fraction(14, 69)),
        ("NW14B2", "1/5", Fraction(1, 5)),
    ):
        row = next((r for r in register if r["id"] == zid), None)
        if row is not None and row["type"] == "exact" and frac_str in row["bound"]:
            m = re.search(r"(\d+)\s*(?:\.\.|≤\s*D\s*≤|–|-)\s*(\d+)", row["object"])
            if m:
                lo_r, hi_r = map(int, m.groups())
                if lo_r == cursor + 1:
                    points.extend((d, frac_val) for d in range(lo_r, hi_r + 1))
                    cursor = hi_r
    return points


def _ladder_svg(pts: list[tuple[int, Fraction]]) -> str:
    w, h = 900, 320
    pad_l, pad_r, pad_t, pad_b = 64, 24, 28, 52
    xs = [p[0] for p in pts]
    ys = [p[1] for p in pts]
    x0, x1 = min(xs), max(xs)
    y0, y1 = 0.0, max(ys) * 1.08

    def X(d: int) -> float:
        return pad_l + (d - x0) / max(1, x1 - x0) * (w - pad_l - pad_r)

    def Y(v: float) -> float:
        return h - pad_b - (v - y0) / max(1e-9, y1 - y0) * (h - pad_t - pad_b)

    parts = ['<svg viewBox="0 0 %d %d" role="img" class="diagram" '
             'aria-label="The certified bounded-difference ladder for k equals 3">' % (w, h)]
    parts.append('<rect x="0" y="0" width="%d" height="%d" fill="none"/>' % (w, h))
    for i in range(5):
        v = y0 + (y1 - y0) * i / 4
        y = Y(v)
        parts.append('<line x1="%d" y1="%.1f" x2="%d" y2="%.1f" class="axis"/>' % (pad_l, y, w - pad_r, y))
        parts.append('<text x="%d" y="%.1f" class="tick" text-anchor="end">%.2f</text>' % (pad_l - 8, y + 4, v))
    for d in range(x0, x1 + 1):
        if d in (x0, x1) or (d % 5 == 0 and x1 - d > 1):
            x = X(d)
            parts.append('<line x1="%.1f" y1="%d" x2="%.1f" y2="%d" class="axis"/>' % (x, h - pad_b, x, h - pad_b + 5))
            parts.append('<text x="%.1f" y="%d" class="tick" text-anchor="middle">%d</text>' % (x, h - pad_b + 20, d))
    path_d = "M%.1f %.1f" % (X(pts[0][0]), Y(pts[0][1]))
    path_d += "".join(" H%.1f V%.1f" % (X(d), Y(v)) for d, v in pts[1:])
    parts.append('<path d="%s" class="series"/>' % path_d)
    for d, v in pts:
        parts.append('<circle cx="%.1f" cy="%.1f" r="3" class="dot"><title>D = %d, density %s</title></circle>'
                     % (X(d), Y(v), d, v))
    parts.append('<text x="%d" y="18" class="axlabel">cutoff D (maximum common difference)</text>' % (w // 2))
    parts.append('<text x="14" y="%d" class="axlabel" transform="rotate(-90 14 %d)">density</text>' % (h // 2, h // 2))
    parts.append("</svg>")
    return "".join(parts)


def diagrams_inner(file_url) -> str:
    findings = _tsv(ROOT / "FINDINGS.tsv")
    classes = Counter(r["class"] for r in findings)
    labels = Counter(r["label"] for r in findings)
    points = _ladder_points()
    parts = ["<h2>Diagrams</h2>", "<h3>Three-term bounded-difference densities</h3>",
             "<p>For each integer cutoff <i>D</i>, the height gives the exact limiting density "
             "of a set avoiding three-term arithmetic progressions of steps 1 through <i>D</i>.</p>",
             _ladder_svg(points), "<details><summary>Exact values by cutoff</summary>",
             '<table class="ladder"><thead><tr><th scope="col">Cutoff</th>'
             '<th scope="col">Density</th></tr></thead><tbody>']
    for density, group in groupby(points, key=lambda point: point[1]):
        cutoffs = [d for d, _ in group]
        label = str(cutoffs[0]) if len(cutoffs) == 1 else f"{cutoffs[0]}–{cutoffs[-1]}"
        parts.append(f'<tr><th scope="row">{label}</th><td>{density}</td></tr>')
    parts.append("</tbody></table></details>")

    def link(path, title):
        return f'<a href="{_esc(file_url(path))}">{_esc(title)}</a>'

    parts.append("<p>" + link("grok-dossier/beta_ladder/ladder.json", "Cutoffs 1–38") + " · "
                 + link("lab/astra_prefix_crosscheck/cutoff39.md", "Cutoffs 39–51") + " · "
                 + link("lab/cutoff52-64/README.md", "Cutoffs 52–64 (14/65)") + " · "
                 + link("lean/Cutoff65Plateau.lean", "Cutoffs 65–68 (14/69)") + " · "
                 + link("lean/Cutoff69Plateau.lean", "Cutoffs 69–84 (1/5)") + "</p>")
    parts.append("<h3>Order-64 commutator rigidity staircase and progression-free sets</h3>")
    parts.append("<p>Start at a group element and repeatedly multiply on the right by a fixed step. "
                 "Count a progression only if all its sites are distinct. Controlling for the element-order "
                 "spectrum and hyperedge count isolates a strict three-tier commutator drop across "
                 "groups of order 64, verified in zero-Mathlib Lean 4.35.0 via 23 Binary-Totalizer LRAT "
                 "proofs (112,319 steps) and paired with the central-square decoupling control Q<sub>8</sub> × Q<sub>8</sub>.</p>")
    parts.append('<table class="ladder"><caption>Order-64 Commutator Rigidity Staircase and decoupling control (maximum occupied sites out of 64)</caption>'
                 '<thead><tr><th scope="col">Group</th><th scope="col">Four terms</th>'
                 '<th scope="col">Five terms</th></tr></thead><tbody>'
                 '<tr><th scope="row">(ℤ/4ℤ)³</th><td>36/64 (proof-checked, Exponent4GroupBound)</td>'
                 '<td>64/64 (proof-checked)</td></tr>'
                 '<tr><th scope="row">H₄⁽²⁾ (448 hyperedges)</th><td>36/64 (proof-checked, Order64H4HalfLRAT)</td>'
                 '<td>64/64 (exponent 4)</td></tr>'
                 '<tr><th scope="row">ℤ₂ × Q₈ × ℤ₄ (448 hyperedges)</th><td>36/64 (proof-checked, Staircase64Q8Z4Z2)</td>'
                 '<td>64/64 (exponent 4)</td></tr>'
                 '<tr><th scope="row">Twist2 (448 hyperedges)</th><td>34/64 (proof-checked, Order64Twist2LRAT)</td>'
                 '<td>64/64 (exponent 4)</td></tr>'
                 '<tr><th scope="row">Heisenberg H₄ (832 hyperedges)</th><td>32/64 (proof-checked, Order64H4LRAT)</td>'
                 '<td>48/64 (proof-checked)</td></tr>'
                 '<tr><th scope="row">Q₈ × Q₈ (control, 448 hyperedges)</th><td>28/64 (computer-assisted, 412,676 LRAT steps)</td>'
                 '<td>64/64 (exponent 4)</td></tr></tbody></table>')
    parts.append("<p>In the abelian group (ℤ/4ℤ)³ every step returns to its start within four moves; the "
                 "zero-search theorem 2|S| ≤ |G| + |G[2]| closes (ℤ/4ℤ)³ = 36 and extends to the "
                 "infinite-dimensional sharp phase transition on (ℤ/4ℤ)ⁿ (equality if and only if n ≤ 3), while "
                 "Order64AbelianComplete closes all 11/11 order-64 abelian groups in zero-Mathlib Lean "
                 "cross-checked by 345/345 pure-RUP LRAT proofs and independent Order64_Z8xZ8_LRAT. "
                 "Order64CommutatorStaircase separates the exponent-8 confounder in H₄ by matching "
                 "spectrum (1,7,56,0) and 448 hyperedges across the first four staircase groups "
                 "(36 = 36 = 36 &gt; 34 &gt; 32), while Q₈ × Q₈ = 28 decouples commutator drop from "
                 "cyclic-order expansion. In the Heisenberg group H₄ a step of order eight partitions "
                 "the group into eight cycles of length eight, yielding α₅(H₄) = 48; at modulus five, "
                 "α₄(H₅) = m₃(AG(3,5)) = 42 is closed self-contained, while infinite dihedral/quaternion "
                 "laws (D₂ₙ, Q₄ₙ) and the complete 14-group order-16 and 51-group order-32 non-abelian "
                 "atlases (Q₃₂ = 8 &lt; 9 ≤ α₃(A)) separate abelian from non-abelian optima. "
                 + link("lean/Order64CommutatorStaircase.lean", "Order-64 Commutator Staircase Lean") + " · "
                 + link("papers/nonabelian_staircase/erdos142_commutator_staircase.pdf", "Staircase Monograph PDF") + " · "
                 + link("lean/Order64AbelianComplete.lean", "Complete 11/11 order-64 abelian Lean") + " · "
                 + link("lab/order64_lrat/README.md", "345/345 pure-RUP LRAT proofs") + " · "
                 + link("lean/Z4RankObstruction.lean", "Infinite (ℤ/4ℤ)ⁿ dichotomy") + " · "
                 + link("lab/nonabelian_atlas/README.md", "Order-32 non-abelian atlas") + " · "
                 + link("lab/heisenberg_h5/README.md", "Self-contained H₅ = 42 closure") + ".</p>")
    parts.append("<h3>Findings by class</h3>")
    parts.append("<ul class=\"tally\">")
    for name, count in classes.most_common():
        parts.append("<li><span class=\"n\">%d</span> %s</li>" % (count, _esc(name)))
    parts.append("</ul>")
    parts.append("<h3>Evidence labels</h3>")
    parts.append("<p>The tier of every row, as the register records it.</p>")
    parts.append("<ul class=\"tally\">")
    for name, count in labels.most_common():
        parts.append("<li><span class=\"n\">%d</span> %s</li>" % (count, _esc(name)))
    parts.append("</ul>")
    return "\n".join(parts)


PRINCIPLES = [
    ("The register is the source of truth.",
     "Every claim about the frontier lives in a generated register row with an id, a class, an "
     "evidence pointer, a status and a label. Prose may summarize a register row; it may not "
     "contradict one, and it may not introduce a figure that the register does not contain."),
    ("Nothing is a proof until something replays it.",
     "A number is a result when a second implementation recomputes it from the same statement, "
     "not when one implementation prints it. Two independent routes are the unit of evidence; "
     "a third that agrees is a bonus, a disagreement is a finding."),
    ("Every claim carries a tier and a class.",
     "The ten classes (bug, error, issue, problem, concern, dilemma, conflict, gap, hole, "
     "blindspot) say what kind of thing a row is. The labels (verified, proof-checked, "
     "computer-assisted, derived, reported, paper-only, conjecture, speculation, unverified) "
     "say how much weight it carries. 'Verified' on a value means three separate things \u2014 the "
     "density is right, the certificate is sound, the witness is tight \u2014 and the third is "
     "checked separately."),
    ("Every row carries a lean will.",
     "The next column is the smallest concrete move that would close, sharpen or retire the "
     "row. A question with no owner is a question nobody owns, so the ledger is generated and "
     "the test suite refuses a register in which any row lacks a disposition."),
    ("The build never blocks a commit.",
     "CI reports; it does not gate. A failed audit is information, not a veto, because a gated "
     "pipeline gets switched off and then nothing is checked at all."),
    ("The generators own the generated files.",
     "Tables, manifests, the paper, the site and the ledger are built from the sources by "
     "script. Editing a generated file by hand is a defect, and the fixed-point checks exist "
     "to catch it."),
    ("Fixpoint discipline: commit the inputs, then build.",
     "A publication artifact records the state it was built from. The build refuses to run "
     "against inputs that differ from a committed revision, so a pack can never claim a "
     "provenance it does not have."),
    ("Prior art is credited before novelty is claimed.",
     "The novelty gate runs before a word like 'new', 'first' or 'unique' may be written, "
     "because the boundary between a rediscovery and a discovery is exactly where these "
     "projects go wrong."),
    ("Negative results are kept, and shown.",
     "A refuted claim stays in the register with its refutation attached, and the dead ends "
     "are listed next to the wins. A method that only reports what worked cannot be audited."),
    ("Merge by meaning, not by name.",
     "Two rows are the same finding when they say the same thing about the same object; the "
     "merge pass compares content, and every seat's row keeps a traceable id so the merge is "
     "reversible."),
    ("The narrative is frozen; the status is live.",
     "The dossier records the reasoning as it stood on a date. The status shown on the site is "
     "regenerated from the registers, so the two can never disagree silently."),
    ("Nothing here improves a bound on r_k(N).",
     "The problem is open. The frontier this atlas maintains is a set of exact values, exact "
     "certificates and exact gaps — a map of the answer's absence, with the errors kept."),
]


def principles_inner() -> str:
    parts = []
    parts.append("<h2>Principles</h2>")
    parts.append("<p>The operating rules of this repository. They are not aspirations: each "
                 "one is enforced by a script, a test or a build rule.</p>")
    parts.append("<ol class=\"principles\">")
    for head, body in PRINCIPLES:
        parts.append("<li><p class=\"head\">%s</p><p>%s</p></li>" % (_esc(head), _esc(body)))
    parts.append("</ol>")
    base = "https://github.com/0thernes/erdos-142-atlas/blob/main/"
    docs = [("docs/PRINCIPLES.md", "the principles with the file that enforces each"),
            ("docs/ERGONOMICS.md", "how to read, run, verify and extend the repository"),
            ("docs/REPO_MAP.md", "the map of every top-level path and its role"),
            ("docs/LEAN_INDEX.md", "every Lean file, its toolchain and its admitted holes"),
            ("lab/sat/README.md", "the SAT starter kit and its trusted base")]
    parts.append("<p>The written version of these rules, with the command that checks each: "
                 + " · ".join('<a href="%s%s">%s</a>' % (base, path, title)
                              for path, title in docs)
                 + ".</p>")
    return "\n".join(parts)
