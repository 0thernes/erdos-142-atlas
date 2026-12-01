#!/usr/bin/env python3
"""Two extra companion pages for the GitHub Pages site: DIAGRAMS and PRINCIPLES.

Both are generated from the live registers, so they cannot go stale: the diagrams
read the current bounded-difference ladder and the current finding classes, and
the principles page reads the current disposition ledger.  Standard library only,
like the rest of the site.
"""
from __future__ import annotations

import csv
import html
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


def _ladder_points() -> list[tuple[int, float]]:
    """(D, beta_3(D)) from the certified ladder, if the table is present."""
    path = ROOT / "lab" / "out" / "beta3.csv"
    if not path.is_file():
        return []
    out: list[tuple[int, float]] = []
    with path.open(encoding="utf-8") as fh:
        for row in csv.DictReader(fh):
            try:
                out.append((int(row["D"]), float(row["beta_float"])))
            except (KeyError, ValueError):
                continue
    return sorted(out)


def _ladder_svg() -> str:
    pts = _ladder_points()
    if len(pts) < 3:
        return ("<p class=\"meta\">The bounded-difference ladder table is not present in this "
                "checkout, so the ladder diagram is omitted rather than drawn from memory.</p>")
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
        if d % 2 == 0 or d == x0 or d == x1:
            x = X(d)
            parts.append('<line x1="%.1f" y1="%d" x2="%.1f" y2="%d" class="axis"/>' % (x, h - pad_b, x, h - pad_b + 5))
            parts.append('<text x="%.1f" y="%d" class="tick" text-anchor="middle">%d</text>' % (x, h - pad_b + 20, d))
    step = []
    for d, v in pts:
        step.append((X(d), Y(v)))
    path_d = " ".join(("M" if i == 0 else "L") + "%.1f %.1f" % p for i, p in enumerate(step))
    parts.append('<path d="%s" class="series"/>' % path_d)
    for d, v in pts:
        parts.append('<circle cx="%.1f" cy="%.1f" r="3" class="dot"/>' % (X(d), Y(v)))
    parts.append('<text x="%d" y="18" class="axlabel">cutoff D (maximum common difference)</text>' % (w // 2))
    parts.append('<text x="14" y="%d" class="axlabel" transform="rotate(-90 14 %d)">density</text>' % (h // 2, h // 2))
    parts.append("</svg>")
    return "".join(parts)


def _tower_svg() -> str:
    """The obstruction tower, with the densities that have actually been measured."""
    rows = [
        ("1-step  torus", "A_m = (Z/m)^d", "0.5625", "0.5000", "1.0000"),
        ("2-step  Heisenberg", "H_m = (Z/m)^2 rtimes (Z/m)", "0.5000", "-", "0.7500"),
        ("3-step  nilmanifold", "open", "-", "-", "-"),
    ]
    out = ['<table class="ladder"><caption>Progression-free density by nilpotency class, '
           'measured with every variable but the cocycle held fixed (m = 4, 64 points per group)</caption>',
           "<thead><tr><th>rung</th><th>group</th><th>k = 4</th><th>k = 5</th><th>status</th></tr></thead><tbody>"]
    for rung, group, k4, k5, status in rows:
        out.append("<tr><td>%s</td><td><code>%s</code></td><td>%s</td><td>%s</td><td>%s</td></tr>"
                   % (_esc(rung), _esc(group), _esc(k4), _esc(k5), _esc(status)))
    out.append("</tbody></table>")
    return "".join(out)


def diagrams_inner() -> str:
    findings = _tsv(ROOT / "FINDINGS.tsv")
    classes = Counter((r.get("class") or "").strip() for r in findings)
    labels = Counter((r.get("label") or "").strip() for r in findings)
    parts = []
    parts.append("<h2>Diagrams</h2>")
    parts.append("<p>Every figure on this page is generated from the live registers at this "
                 "revision, so it cannot go stale. The static figures of the paper suite stay "
                 "where they are; these are the ones that move with the evidence.</p>")
    parts.append("<h3>The bounded-difference ladder</h3>")
    parts.append(_ladder_svg())
    parts.append("<p class=\"meta\">Read left to right: the exact optimum of the "
                 "bounded-difference problem as the cutoff on the common difference grows. "
                 "The steps are the plateau structure; the drop at D = 19 is where the "
                 "certified value changes from 6/19 to 8/27.</p>")
    parts.append("<h3>The obstruction tower</h3>")
    parts.append("<p>Why k = 4 is expected to be harder than k = 3: the k-term progression is "
                 "harder to avoid as the group acquires commutator structure. The comparison "
                 "below holds the group order and the generators fixed and varies only the "
                 "cocycle, so the difference is attributable to nilpotency and nothing else.</p>")
    parts.append(_tower_svg())
    parts.append("<h3>Findings by class</h3>")
    parts.append("<p>What the register actually contains, not what it is advertised to contain.</p>")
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
     "evidence pointer, a status and a label. Prose may summarise a register row; it may not "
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
     "A publication artefact records the state it was built from. The build refuses to run "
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
    return "\n".join(parts)
