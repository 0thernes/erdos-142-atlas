#!/usr/bin/env python3
"""Generate the current, multi-system Erdős #142 Research Dossier (site/dossier.html).

The 30 November historical narrative on the front page stays as written.  This page is
the dated, current dossier: one self-contained HTML document (inline CSS and SVG, a few
lines of inline script, no external fetches) assembled from the live registers.

Every count on the page is computed here from the register files at build time, and every
bounded-difference value is read from the register that holds it.  If a register row is
missing, or a value no longer matches the register, the build stops instead of printing a
stale number.  `python -B site/dossier.py --counts` prints the generated numbers as JSON.

AI-assisted working document, not peer-reviewed.  Erdős Problem #142 is open.
"""
from __future__ import annotations

import csv
import html
import json
import re
from collections import Counter
from fractions import Fraction
from pathlib import Path

from notation import notate

ROOT = Path(__file__).resolve().parents[1]
NOTES = "research_notes/Erd\u0151s 142 Opus research dossier"
REPORT = "reports/Erd\u0151s 142 Opus research dossier.md"
TITLE = "Erd\u0151s #142 Research Dossier"
EDITION = "17 December 2026 (Pacific Time)"

# The systems the director credits, in his words.  Each must resolve to a lane, a platform
# or an explicit "no evidence" entry in grok-dossier/pages/contributors.json.
OWNER_NAMED = ["MiniMax", "GrokBot", "Codex", "Antigravity", "OpenCode Go", "GLM", "Abliterate",
               "DeepSeek", "GPT", "Fable", "Opus", "Neon", "Grok"]


def esc(text) -> str:
    return html.escape(str(text), quote=True)


# --------------------------------------------------------------------------- registers

def _read_tsv(path: Path) -> list[dict]:
    if not path.is_file():
        raise SystemExit("missing register: %s" % path.relative_to(ROOT))
    lines = [ln for ln in path.read_text(encoding="utf-8").replace("\r\n", "\n").split("\n")
             if ln.strip() and not ln.startswith("#")]
    header = lines[0].split("\t")
    rows = []
    for ln in lines[1:]:
        parts = ln.split("\t")
        parts += [""] * (len(header) - len(parts))
        rows.append(dict(zip(header, parts[: len(header)])))
    return rows


def _read_ledger(path: Path) -> dict:
    """The disposition ledger, read as its section headers.

    LEAN_WILLS.md records one section per register that records an open item,
    and every row in a section carries a disposition. The headings give the
    row count per register, so the page can show what the ledger reaches
    without parsing the table rows.
    """
    if not path.is_file():
        raise SystemExit("missing register: %s" % path.relative_to(ROOT))
    kinds = {}
    total = 0
    for line in path.read_text(encoding="utf-8").replace("\r\n", "\n").split("\n"):
        match = re.match(r"^## ([a-z0-9-]+) - (\d+) rows", line)
        if match:
            kinds[match.group(1)] = int(match.group(2))
            total += int(match.group(2))
    return {"rows": total, "kinds": kinds}


def _read_csv(path: Path) -> list[dict]:
    if not path.is_file():
        raise SystemExit("missing register: %s" % path.relative_to(ROOT))
    with path.open(encoding="utf-8", newline="") as fh:
        return list(csv.DictReader(fh))


def zoo(root: Path = ROOT) -> dict[str, dict]:
    return {row["id"]: row for row in _read_csv(root / "BOUND_ZOO.csv")}


def register_counts(root: Path = ROOT) -> dict:
    """Every count shown on the page, computed from the register files."""
    findings = _read_tsv(root / "FINDINGS.tsv")
    conflicts_seats = _read_tsv(root / "seats" / "CONFLICTS.tsv")
    coverage = _read_tsv(root / "grok-dossier" / "lean-coverage" / "coverage.tsv")
    inventory = _read_tsv(root / "grok-dossier" / "certs" / "inventory.tsv")
    gaps = _read_csv(root / NOTES / "94_gaps_registry.csv")
    conflicts = _read_csv(root / NOTES / "95_conflicts_register.csv")
    claims = _read_csv(root / NOTES / "93_claims_ledger.csv")
    merge = _read_csv(root / NOTES / "92_merge_log.csv")
    bounds = _read_csv(root / "BOUND_ZOO.csv")
    seat_gaps = _read_tsv(root / "seats" / "opus" / "GAPS.tsv")
    seat_conflicts = _read_tsv(root / "seats" / "opus" / "CONFLICTS.tsv")
    backlog = _read_tsv(root / "seats" / "opus" / "LEAN_BACKLOG.tsv")
    fence = _read_tsv(root / "docs" / "LEAN_FENCE.tsv")
    ledger = _read_ledger(root / "LEAN_WILLS.md")

    def count(rows, key):
        return dict(Counter((r.get(key) or "").strip() for r in rows))

    gap_open = sum(1 for r in gaps if r["status"] in ("open", "unknown"))
    sorry_files = [r for r in fence if (r.get("sorry") or "0").strip() not in ("", "0")]
    return {
        "ledger": ledger,
        "lean_fence": {"files": len(fence),
                       "declarations": sum(int(r.get("declarations") or 0) for r in fence),
                       "sorry": sum(int(r.get("sorry") or 0) for r in fence),
                       "sorry_files": len(sorry_files),
                       "mathlib_files": sum(1 for r in fence if (r.get("mathlib") or "").strip() == "yes"),
                       "projects": len({(r.get("project") or "").strip() for r in fence
                                        if (r.get("project") or "").strip() not in ("", "-", "(none)")})},
        "seat_gaps": {"rows": len(seat_gaps), "status": count(seat_gaps, "status"),
                      "class": count(seat_gaps, "class"),
                      "severity": count(seat_gaps, "severity"),
                      "open_or_unknown": sum(1 for r in seat_gaps if r["status"] in ("open", "unknown"))},
        "opus_seat_conflicts": {"rows": len(seat_conflicts), "status": count(seat_conflicts, "status")},
        "backlog": {"rows": len(backlog), "level": count(backlog, "level")},
        "findings": {"rows": len(findings), "status": count(findings, "status"),
                     "class": count(findings, "class"), "label": count(findings, "label"),
                     "open_by_class": count([r for r in findings if r["status"] == "open"], "class")},
        "seat_conflicts": {"rows": len(conflicts_seats), "status": count(conflicts_seats, "status")},
        "coverage": {"rows": len(coverage), "status": count(coverage, "status")},
        "inventory": {"rows": len(inventory), "label": count(inventory, "label")},
        "gaps": {"rows": len(gaps), "status": count(gaps, "status"), "class": count(gaps, "class"),
                 "severity": count(gaps, "severity"), "open_or_unknown": gap_open,
                 "high_open": sum(1 for r in gaps if r["severity"] == "high"
                                  and r["status"] in ("open", "unknown"))},
        "conflicts": {"rows": len(conflicts), "status": count(conflicts, "status")},
        "claims": {"rows": len(claims), "verify_status": count(claims, "verify_status"),
                   "label": count(claims, "glm_label")},
        "merge": {"rows": len(merge), "verdict": count(merge, "verdict"),
                  "decision": count(merge, "decision")},
        "bounds": {"rows": len(bounds), "label": count(bounds, "label")},
    }


# --------------------------------------------------------------------------- the ladder

def _frac(text: str) -> Fraction:
    return Fraction(text.strip())


def _neon_k4_small(root: Path) -> dict[int, str]:
    """beta_4(D) for D = 1..10 as printed in Neon's claim C38 (D <= 8 is Raff–Zeilberger's table)."""
    text = (root / "neon4-dossier" / "CLAIMS.md").read_text(encoding="utf-8")
    m = re.search(r"`D=1\.\.10` replays `([0-9/, ]+)`", text)
    if not m:
        raise SystemExit("neon4-dossier/CLAIMS.md: the D=1..10 four-term list was not found")
    values = [v.strip() for v in m.group(1).split(",")]
    if len(values) != 10:
        raise SystemExit("neon4-dossier/CLAIMS.md: expected ten four-term values")
    return {d: v for d, v in enumerate(values, 1)}


def _zoo_has(row: dict, *needles: str) -> None:
    text = row["bound"].replace(" ", "")
    for needle in needles:
        if needle.replace(" ", "") not in text:
            raise SystemExit("BOUND_ZOO %s no longer states %s: %s" % (row["id"], needle, row["bound"]))


def ladder(root: Path = ROOT) -> dict[int, list[dict]]:
    """Segments of the bounded-difference ladder, each read from its register.

    A segment is {lo, hi, low, high, exact, source, ref, label, credit}.  `low` and `high`
    are Fractions; `exact` means low == high.  The checks raise if a register disagrees.
    """
    z = zoo(root)
    out: dict[int, list[dict]] = {3: [], 4: [], 5: [], 6: []}

    def seg(k, lo, hi, low, high, source, ref, label, credit):
        out[k].append({"lo": lo, "hi": hi, "low": _frac(low), "high": _frac(high),
                       "exact": _frac(low) == _frac(high), "source": source, "ref": ref,
                       "label": label, "credit": credit})

    # k = 3, D = 1..18: the canonical lab table (Raff–Zeilberger printed through 17).
    beta3 = {int(r["D"]): r["beta"] for r in _read_csv(root / "lab" / "out" / "beta3.csv")}
    if sorted(beta3) != list(range(1, 19)):
        raise SystemExit("lab/out/beta3.csv must hold D = 1..18")
    run_lo = 1
    for d in range(1, 19):
        if d in (13, 18) or beta3[d + 1] != beta3[d]:
            label = "verified" if d <= 13 else "computer-assisted"
            seg(3, run_lo, d, beta3[d], beta3[d], "lab/out/beta3.csv", "lab/out/beta3.csv", label,
                "Raff–Zeilberger table (2009); Codex certificates; independent audit replay"
                if d <= 13 else "Atlas lab (B043); MCode third implementation (MCB04)")
            run_lo = d + 1
    spec3 = [
        (19, 26, "8/27", "8/27", "B052"),
        (27, 27, "2/7", "2/7", "ASB10"),
        (28, 28, "8/29", "8/29", "ASB11"),
        (29, 36, "10/37", "10/37", "ASB12"),
        (37, 38, "10/39", "10/39", "ASB13"),
        (39, 51, "3/13", "3/13", "ASB14"),
        (52, 64, "14/65", "14/65", "NW11B1"),
        (65, 68, "14/69", "14/69", "NW14B1"),
        (69, 84, "1/5", "1/5", "NW14B2"),
        (85, 90, "17/91", "5/26", "AG21B8"),
    ]
    for lo, hi, low, high, zid in spec3:
        row = z.get(zid)
        if row is None:
            raise SystemExit("BOUND_ZOO.csv is missing " + zid)
        _zoo_has(row, low, high)
        seg(3, lo, hi, low, high, "BOUND_ZOO.csv", zid, row["label"], row["author_year"])

    # k = 4: D = 1..3 from Neon's claim C38; 4..21 from the Grok independent replay table.
    small = _neon_k4_small(root)
    kl = json.loads((root / "grok-dossier" / "beta_ladder" / "k_ladder.json").read_text(encoding="utf-8"))
    k4 = {r["D"]: r["beta"] for r in kl["rows"] if r["k"] == 4}
    k5 = {r["D"]: r["beta"] for r in kl["rows"] if r["k"] == 5}
    for d in range(4, 11):
        if small[d] != k4[d]:
            raise SystemExit("Neon and Grok disagree on beta_4(%d): %s vs %s" % (d, small[d], k4[d]))
    values4 = {d: small[d] for d in (1, 2, 3)}
    values4.update({d: k4[d] for d in range(4, 22)})
    run_lo = 1
    for d in range(1, 22):
        if d == 21 or values4[d + 1] != values4[d]:
            src = "neon4-dossier/CLAIMS.md" if d <= 3 else "grok-dossier/beta_ladder/k_ladder.json"
            seg(4, run_lo, d, values4[d], values4[d], src, src, "computer-assisted",
                "Neon (C38) with Raff–Zeilberger through 8" if d <= 3 else
                "Neon (C38), replayed independently by Grok (round 7)")
            run_lo = d + 1
    for lo, hi, value, zid in ((22, 22, "16/39", "AST422"), (23, 26, "11/27", "AST423B")):
        row = z[zid]
        _zoo_has(row, value)
        seg(4, lo, hi, value, value, "BOUND_ZOO.csv", zid, row["label"], row["author_year"])
    # D = 27..34: exact 2/5 plateau certified by Rust/Go checkpoints and 5-kernel Lean Cutoff27Plateau.
    row = z.get("NW11B2")
    if row is None:
        raise SystemExit("BOUND_ZOO.csv is missing NW11B2")
    _zoo_has(row, "2/5", "2/5")
    seg(4, 27, 34, "2/5", "2/5", "BOUND_ZOO.csv", "NW11B2", row["label"], row["author_year"])
    row = z["AG21B8"]
    _zoo_has(row, "21/55", "5/13")
    seg(4, 35, 54, "21/55", "5/13", "BOUND_ZOO.csv", "AG21B8", row["label"], row["author_year"])

    # k = 5.
    for d in (5, 6):
        seg(5, d, d, k5[d], k5[d], "grok-dossier/beta_ladder/k_ladder.json",
            "grok-dossier/beta_ladder/k_ladder.json", "computer-assisted",
            "Raff–Zeilberger (D = 5); MCode (MCB03); Grok replay" if d == 6 else
            "Raff–Zeilberger table; Grok replay")
    for lo, hi, low, high, zid in ((7, 24, "16/25", "16/25", "K5B7"), (25, 26, "5/9", "11/19", "AG21B8")):
        row = z[zid]
        _zoo_has(row, low, high)
        seg(5, lo, hi, low, high, "BOUND_ZOO.csv", zid, row["label"], row["author_year"])

    # k = 6. DF17B1 replaces the old NW12B3 enclosure at D = 11.
    seg(6, 1, 1, "5/6", "5/6", "grok-dossier/beta_ladder/k_ladder.json",
        "grok-dossier/beta_ladder/k_ladder.json", "verified",
        "Raff–Zeilberger table (2009); Neon replay")
    seg(6, 2, 4, "4/5", "4/5", "grok-dossier/beta_ladder/k_ladder.json",
        "grok-dossier/beta_ladder/k_ladder.json", "verified",
        "Raff–Zeilberger table (2009); Neon & Grok replay")
    for lo, hi, low, high, zid in (
        (5, 5, "11/15", "11/15", "NW10B1"),
        (6, 6, "5/7", "5/7", "NW10B1"),
        (7, 7, "28/41", "28/41", "NW12B3"),
        (8, 8, "277/412", "277/412", "NW12B3"),
        (9, 9, "75/112", "75/112", "NW12B3"),
        (10, 10, "17/26", "17/26", "NW12B3"),
        (11, 11, "58/89", "58/89", "DF17B1"),
    ):
        row = z[zid]
        _zoo_has(row, low, high)
        seg(6, lo, hi, low, high, "BOUND_ZOO.csv", zid, row["label"], row["author_year"])
    row = z["DF17B2"]
    _zoo_has(row, "154/237")
    seg(6, 12, 12, "0", "154/237", "BOUND_ZOO.csv", "DF17B2", row["label"], row["author_year"])
    _zoo_has(z["DF17B3"], "17/91", "105", "21/55", "73", "5/9", "55")
    return out


def last_consecutive_exact(segments: list[dict]) -> int:
    last = 0
    for s in sorted(segments, key=lambda s: s["lo"]):
        if not s["exact"]:
            break
        last = s["hi"]
    return last


def addendum_last_exact(root: Path = ROOT) -> dict[int, int]:
    """The 'last consecutive exact cutoff' column of the frontier addendum."""
    text = (root / "papers" / "suite" / "FRONTIER-ADDENDUM.md").read_text(encoding="utf-8")
    out = {}
    for m in re.finditer(r"(?m)^\| (\d) \| (\d+) \| (\d+) \| (\d+) \|", text):
        out[int(m.group(1))] = int(m.group(3))
    return out


def fr(x: Fraction) -> str:
    return "%d/%d" % (x.numerator, x.denominator) if x.denominator != 1 else str(x.numerator)


# --------------------------------------------------------------------------- diagrams

def svg_flows(last3: int, last4: int) -> str:
    """The three flows that approach r_k(N): N, D and k."""
    return ("""<figure class="cd-fig">
<svg class="cd-dgm" viewBox="0 0 640 380" role="img" aria-labelledby="flows-t flows-d">
<title id="flows-t">Three flows toward the open asymptotic</title>
<desc id="flows-d">Three boxes, labeled N-flow, D-flow and k-flow, each with an arrow pointing to a central box labeled r sub k of N, asymptotic formula, open.</desc>
<defs><marker id="arr" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" markerHeight="7" orient="auto-start-reverse"><path d="M0,0 L10,5 L0,10 z" class="cd-arrhead"/></marker></defs>
<rect x="215" y="150" width="210" height="80" rx="10" class="cd-box cd-core"/>
<text x="320" y="182" class="cd-ts" text-anchor="middle">r<tspan dy="4" font-size="11">k</tspan><tspan dy="-4">(N) ~ f</tspan><tspan dy="4" font-size="11">k</tspan><tspan dy="-4">(N)?</tspan></text>
<text x="320" y="206" class="cd-tm" text-anchor="middle">Erd\u0151s #142: open for every k \u2265 3</text>
<rect x="20" y="20" width="250" height="96" rx="10" class="cd-box"/>
<text x="36" y="46" class="cd-ts">N-flow: density increment</text>
<text x="36" y="68" class="cd-tm">upper bounds as N \u2192 \u221e</text>
<text x="36" y="88" class="cd-tm">k = 3: exponent window [1/12, 1/2]</text>
<text x="36" y="106" class="cd-tm">refereed; [1/6, 1/2] with Raghavan</text>
<rect x="370" y="20" width="250" height="96" rx="10" class="cd-box"/>
<text x="386" y="46" class="cd-ts">D-flow: bounded differences</text>
<text x="386" y="68" class="cd-tm">\u03b2<tspan dy="4" font-size="10">k</tspan><tspan dy="-4">(D) exact for finite cutoffs</tspan></text>
<text x="386" y="88" class="cd-tm">k = 3 through D = %d, k = 4 through %d</text>
<text x="386" y="106" class="cd-tm">a signpost, not a proof</text>
<rect x="195" y="272" width="250" height="96" rx="10" class="cd-box"/>
<text x="211" y="298" class="cd-ts">k-flow: digital staircase</text>
<text x="211" y="320" class="cd-tm">lower bounds as k grows</text>
<text x="211" y="340" class="cd-tm">exponent 1/\u2308log<tspan dy="4" font-size="10">2</tspan><tspan dy="-4"> k\u2309 (Rankin, O\u2019Bryant)</tspan></text>
<text x="211" y="358" class="cd-tm">k \u2265 4 uppers: iterated logs</text>
<path d="M200,118 L262,148" class="cd-edge" marker-end="url(#arr)"/>
<path d="M440,118 L378,148" class="cd-edge" marker-end="url(#arr)"/>
<path d="M320,270 L320,234" class="cd-edge" marker-end="url(#arr)"/>
</svg>
<figcaption>Three ways the atlas approaches the problem. Only the N-flow bears directly on the asymptotic; the bounded-difference densities \u03b2<sub>k</sub>(D) and the k-staircase constrain it without settling it. The limits in N and in k do not commute: the ordinary density limits taken in opposite orders give 0 and 1 (<a class="cd-src" href="#c-src-flows">source</a>).</figcaption>
</figure>""" % (last3, last4))


def svg_pipeline() -> str:
    """How a claim moves from a source to the published page."""
    steps = [
        ("1  Source or seat output", "a paper, a preprint, a lane\u2019s computation"),
        ("2  Label and class", "one of nine labels; one of ten finding classes"),
        ("3  Independent route", "a second implementation or a second reading"),
        ("4  Different-family check", "the checker is not the producer\u2019s model family"),
        ("5  Machine checker", "Lean kernel, cake_lpr, drat-trim, exact integer replay"),
        ("6  Registers", "BOUND_ZOO, FINDINGS, coverage, inventory, receipts"),
        ("7  Generated pages", "this dossier; the build fails on a mismatch"),
    ]
    h = 62
    parts = ['<figure class="cd-fig cd-narrow"><svg class="cd-dgm" viewBox="0 0 360 %d" role="img" '
             'aria-labelledby="pipe-t pipe-d"><title id="pipe-t">Verification pipeline</title>'
             '<desc id="pipe-d">Seven stacked boxes joined by downward arrows, from a source to the '
             'generated pages.</desc>' % (len(steps) * h + 8)]
    for i, (head, sub) in enumerate(steps):
        y = 4 + i * h
        cls = "cd-box cd-core" if i in (4, 6) else "cd-box"
        parts.append('<rect x="8" y="%d" width="344" height="44" rx="8" class="%s"/>' % (y, cls))
        parts.append('<text x="22" y="%d" class="cd-ts">%s</text>' % (y + 19, esc(head)))
        parts.append('<text x="22" y="%d" class="cd-tm">%s</text>' % (y + 36, esc(sub)))
        if i < len(steps) - 1:
            parts.append('<path d="M180,%d L180,%d" class="cd-edge" marker-end="url(#arr2)"/>' % (y + 45, y + h - 2))
    parts.append('<defs><marker id="arr2" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" '
                 'markerHeight="7" orient="auto-start-reverse"><path d="M0,0 L10,5 L0,10 z" '
                 'class="cd-arrhead"/></marker></defs></svg>')
    parts.append("<figcaption>A row reaches this page only through the registers. Steps 3 and 4 are "
                 "where most of the atlas\u2019s evidence is thin: many checks were run by the same "
                 "model family that produced the claim, and the tables above say so where it matters."
                 "</figcaption></figure>")
    return "".join(parts)


def svg_ladder(lad: dict[int, list[dict]]) -> str:
    """Step chart of beta_3(D) and beta_4(D); enclosures are drawn as bands."""
    w, h = 720, 330
    l, r, t, b = 52, 16, 18, 46
    dmax = max(84, max(s["hi"] for s in lad[3]))
    ymax = 0.8

    def X(d: float) -> float:
        return l + (d - 0.5) / dmax * (w - l - r)

    def Y(v: float) -> float:
        return h - b - v / ymax * (h - t - b)

    out = ['<figure class="cd-fig"><svg class="cd-dgm" viewBox="0 0 %d %d" role="img" aria-labelledby="lad-t lad-d">'
           '<title id="lad-t">Bounded-difference ladder for k = 3 and k = 4</title>'
           '<desc id="lad-d">Step plot of the limiting density against the cutoff D. The three-term '
           'curve falls from 2/3 at D = 1 to 1/5 across D = 69 to 84. '
           'The four-term curve falls from 3/4 at D = 1 to 2/5 across D = 27 to 34. Shaded intervals show open bounds through 90 and 54 respectively.</desc>' % (w, h)]
    for v in (0.0, 0.2, 0.4, 0.6, 0.8):
        out.append('<line x1="%d" x2="%d" y1="%.1f" y2="%.1f" class="cd-grid"/>' % (l, w - r, Y(v), Y(v)))
        out.append('<text x="%d" y="%.1f" class="cd-tick" text-anchor="end">%.1f</text>' % (l - 6, Y(v) + 4, v))
    for d in (1, 12, 24, 36, 48, 60, 72, 84, 90):
        out.append('<text x="%.1f" y="%d" class="cd-tick" text-anchor="middle">%d</text>' % (X(d), h - b + 18, d))
    out.append('<text x="%.1f" y="%d" class="cd-tick" text-anchor="middle">cutoff D (largest forbidden common difference)</text>'
               % ((l + w - r) / 2, h - 8))
    for k, cls in ((3, "cd-s3"), (4, "cd-s4")):
        pts = []
        for s in sorted(lad[k], key=lambda s: s["lo"]):
            x0, x1 = X(s["lo"] - 0.5), X(s["hi"] + 0.5)
            if s["exact"]:
                y = Y(float(s["low"]))
                pts.append((x0, y))
                pts.append((x1, y))
            else:
                lo_v = float(s["low"]) if s["low"] > 0 else 0.0
                out.append('<rect x="%.1f" y="%.1f" width="%.1f" height="%.1f" class="cd-band %s"/>'
                           % (x0, Y(float(s["high"])), x1 - x0, Y(lo_v) - Y(float(s["high"])), cls))
        d = " ".join(("M" if i == 0 else "L") + "%.1f,%.1f" % p for i, p in enumerate(pts))
        out.append('<path d="%s" class="cd-line %s"/>' % (d, cls))
    out.append('<g class="cd-legend"><rect x="%d" y="%d" width="12" height="3" class="cd-key cd-s3"/>'
               '<text x="%d" y="%d" class="cd-tick">k = 3 (exact through %d; band = enclosure)</text>'
               '<rect x="%d" y="%d" width="12" height="3" class="cd-key cd-s4"/>'
               '<text x="%d" y="%d" class="cd-tick">k = 4 (exact through %d; band = enclosure)</text></g>'
               % (w - 300, t + 4, w - 282, t + 9, last_consecutive_exact(lad[3]), w - 300, t + 22, w - 282, t + 27,
                  last_consecutive_exact(lad[4])))
    out.append('</svg><figcaption>Generated from the registers named in the table below. Each step is a '
               'computer-assisted or published exact value; the shaded bands are enclosures, where only a lower and '
               'an upper bound are known. The values decrease to 0 '
               'as D grows, by Szemer\u00e9di\u2019s theorem, but no rate is known that would settle #142.'
               '</figcaption></figure>')
    return "".join(out)


# --------------------------------------------------------------------------- page content

EXTRA_STYLE = r"""
/* Components of the current-status part. They reuse the site tokens (--accent, --line,
   --surface, --fg-muted ...) and add four of their own, redefined for dark mode. */
:root { --cd-bad: #9B2C2C; --cd-bad-soft: #F8E1E1; --cd-c4: #8A4FB8; --cd-c3-soft: rgba(14,107,78,.16); --cd-c4-soft: rgba(138,79,184,.16); }
@media (prefers-color-scheme: dark) {
  :root:not([data-theme="light"]) { --cd-bad: #F2A0A0; --cd-bad-soft: #3B1C1C; --cd-c4: #C9A2EE; --cd-c3-soft: rgba(111,211,168,.2); --cd-c4-soft: rgba(201,162,238,.2); }
}
:root[data-theme="dark"] { --cd-bad: #F2A0A0; --cd-bad-soft: #3B1C1C; --cd-c4: #C9A2EE; --cd-c3-soft: rgba(111,211,168,.2); --cd-c4-soft: rgba(201,162,238,.2); }
.open-banner { margin: 0; max-width: var(--measure); padding: .8rem 1rem; border-left: 4px solid var(--cd-bad); border-radius: 0 6px 6px 0; background: var(--cd-bad-soft); font: 500 .98rem/1.5 var(--font-ui); }
.part { margin: 3rem 0 0; padding: .55rem .8rem; border-radius: 6px; background: var(--surface-2); color: var(--fg-muted); font: 650 .78rem/1.35 var(--font-ui); letter-spacing: .06em; text-transform: uppercase; }
.part:first-child { margin-top: 0; }
.cd-tiles { display: grid; grid-template-columns: repeat(auto-fit, minmax(10.5rem, 1fr)); gap: .7rem; margin: 1rem 0 1.2rem; }
.cd-tile { background: var(--surface); border: 1px solid var(--line); border-radius: 6px; padding: .7rem .85rem; }
.cd-v { display: block; font: 700 1.5rem/1.1 var(--font-display); font-variant-numeric: tabular-nums; }
.cd-k { display: block; margin-top: .25rem; color: var(--fg-muted); font: 500 .8rem/1.35 var(--font-ui); }
.cd-lab { display: inline-block; padding: .03rem .4rem; border-radius: 4px; font: 600 .74rem/1.45 var(--font-ui); white-space: nowrap; background: var(--surface-2); }
.cd-lab.verified, .cd-lab.proof-checked, .cd-lab.computer-assisted { background: var(--accent-soft); color: var(--accent); }
.cd-lab.reported, .cd-lab.paper-only, .cd-lab.derived { background: var(--warn-soft); color: var(--warn); }
.cd-lab.unverified, .cd-lab.speculation, .cd-lab.conjecture { background: var(--cd-bad-soft); color: var(--cd-bad); }
.cd-new { margin-right: .35rem; color: var(--cd-bad); font: 700 .7rem var(--font-ui); letter-spacing: .05em; text-transform: uppercase; }
.cd-math { white-space: nowrap; }
.cd-callout { max-width: var(--measure); margin: 1rem 0 1.4rem; padding: .8rem 1rem; border: 1px solid var(--line); border-radius: 6px; background: var(--surface); }
.cd-callout p { margin: .3rem 0; }
.prose ul.cd-plain { padding-left: 1.2rem; }
td.num, th.num { text-align: right; }
.cd-fig { margin: 1.2rem 0 1.6rem; max-width: 46rem; }
.cd-fig.cd-narrow { max-width: 26rem; }
.cd-fig figcaption { color: var(--fg-muted); font: 400 .84rem/1.5 var(--font-ui); }
svg.cd-dgm { display: block; width: 100%; height: auto; }
svg .cd-box { fill: var(--surface); stroke: var(--line); stroke-width: 1.2; }
svg .cd-box.cd-core { fill: var(--accent-soft); stroke: var(--accent); }
svg .cd-ts { fill: var(--fg); font: 600 14px var(--font-ui); }
svg .cd-tm { fill: var(--fg-muted); font: 400 12.5px var(--font-ui); }
svg .cd-edge { fill: none; stroke: var(--fg-muted); stroke-width: 1.6; }
svg .cd-arrhead { fill: var(--fg-muted); }
svg .cd-grid { stroke: var(--line); stroke-width: 1; }
svg .cd-tick { fill: var(--fg-muted); font: 400 11.5px var(--font-ui); }
svg .cd-line { fill: none; stroke-width: 2.4; stroke-linejoin: round; }
svg .cd-line.cd-s3 { stroke: var(--accent); }
svg .cd-line.cd-s4 { stroke: var(--cd-c4); }
svg .cd-key.cd-s3 { fill: var(--accent); }
svg .cd-key.cd-s4 { fill: var(--cd-c4); }
svg .cd-band.cd-s3 { fill: var(--cd-c3-soft); stroke: var(--accent); stroke-dasharray: 3 3; }
svg .cd-band.cd-s4 { fill: var(--cd-c4-soft); stroke: var(--cd-c4); stroke-dasharray: 3 3; }
"""


def lab(label: str) -> str:
    return '<span class="cd-lab %s">%s</span>' % (esc(label), esc(label))


def table(head: list[str], rows: list[list[str]], caption: str, num_cols: tuple = ()) -> str:
    th = "".join('<th scope="col"%s>%s</th>' % (' class="num"' if i in num_cols else "", esc(h))
                 for i, h in enumerate(head))
    body = []
    for row in rows:
        body.append("<tr>" + "".join('<td%s>%s</td>' % (' class="num"' if i in num_cols else "", c)
                                     for i, c in enumerate(row)) + "</tr>")
    return ('<div class="table-wrap" tabindex="0" role="region" aria-label="%s"><table><caption class="meta">%s</caption>'
            "<thead><tr>%s</tr></thead><tbody>%s</tbody></table></div>"
            % (esc(caption), esc(caption), th, "".join(body)))


def counts_table(title: str, counter: dict, order: list[str] | None = None) -> list[str]:
    keys = list(order or []) + sorted(k for k in counter if k not in (order or []))
    return ['%s %s' % (esc(k or "(blank)"), "%d" % counter.get(k, 0)) for k in keys if k in counter]


def current_sections(file_url, site_url: str, window_figure: str = "", root: Path = ROOT) -> list[tuple[str, str, str]]:
    """Part I of the dossier: (id, title, inner HTML) for each current-status section."""
    z = zoo(root)
    c = register_counts(root)
    lad = ladder(root)
    contributors = json.loads((root / "grok-dossier" / "pages" / "contributors.json").read_text(encoding="utf-8"))

    def src(path: str, label: str, *, math: bool = False) -> str:
        if not (root / path.rstrip("/")).exists():
            raise SystemExit("dossier cites a missing repository file: " + path)
        return '<a href="%s">%s</a>' % (esc(file_url(path)), notate(label) if math else esc(label))

    def ext(url: str, label: str) -> str:
        return '<a href="%s" rel="noopener">%s</a>' % (esc(url), esc(label))

    def zrow(zid: str) -> dict:
        if zid not in z:
            raise SystemExit("BOUND_ZOO.csv is missing " + zid)
        return z[zid]

    def zlab(zid: str) -> str:
        return lab(zrow(zid)["label"])

    import live_status  # same folder as this module
    sat_ok, sat_total = live_status.cake_lpr_count()
    r212 = live_status.frontier_witness(root)

    fs = c["findings"]["status"]
    cov = c["coverage"]["status"]
    exact_last = {k: last_consecutive_exact(lad[k]) for k in (3, 4, 5, 6)}
    addendum = addendum_last_exact(root)
    for k in (3, 4, 5, 6):
        if addendum.get(k) != exact_last[k]:
            raise SystemExit("ladder ends at %d for k=%d but the frontier addendum says %s"
                             % (exact_last[k], k, addendum.get(k)))
    proved = cov.get("proved", 0) + cov.get("decide", 0)

    sections = []

    # ---------------------------------------------------------------- 1 at a glance
    tiles = [
        ("Open", "Erd\u0151s #142 for every k \u2265 3"),
        ("%d" % exact_last[3], "last consecutive exact cutoff, k = 3"),
        ("%d" % exact_last[4], "last consecutive exact cutoff, k = 4"),
        ("%d/%d" % (sat_ok, sat_total), "SAT upper-bound cases with checker receipts"),
        ("%d/%d" % (proved, c["coverage"]["rows"]), "Lean coverage rows proved or decided"),
        ("%d" % fs.get("open", 0), "open rows of %d in FINDINGS.tsv" % c["findings"]["rows"]),
        ("%d" % c["conflicts"]["status"].get("open", 0), "open conflicts of %d (dossier register)" % c["conflicts"]["rows"]),
        ("%d" % c["gaps"]["open_or_unknown"], "gaps open or unknown of %d" % c["gaps"]["rows"]),
    ]
    tile_html = "".join('<div class="cd-tile"><span class="cd-v">%s</span><span class="cd-k">%s</span></div>'
                        % (esc(v), esc(k)) for v, k in tiles)
    sections.append(("c-glance", "At a glance", """
<p><b>Three open questions · 17 December 2026.</b> A 44-point example on 212 sites would need 6 to 19 points in each residue class modulo three. A 65-point example on 365 sites would need 3 to 31. The <a href="https://github.com/0thernes/erdos-142-atlas/tree/df6501dac03b4df8d780497d0ea32a730c4245c9/lab/three_questions">four studies</a> separate the searches from their Lean reductions and give tests for slow variation and sharp counting. <a href="https://github.com/0thernes/erdos-142-atlas/releases/tag/three-questions-v1.0.0">Download the papers, code and search records</a>.</p>
<p>Erd\u0151s Problem #142 asks for an asymptotic formula for <span class="cd-math">r<sub>k</sub>(N)</span>, the size of the largest subset of {1,\u2026,N} with no k-term arithmetic progression. No such formula is known for any fixed k \u2265 3, nor even the order of magnitude. This dossier records what is known, what each contributing system added, how each claim was checked, and what remains open. Every count below is generated from the registers when the site is built.</p>
<p><a href="https://github.com/0thernes/erdos-142-frontier-dossier">Frontier Dossier on GitHub</a> · <a href="https://github.com/0thernes/erdos-142-frontier-dossier/blob/main/docs/RESEARCH_GUIDE.md">Research guide</a> · <a href="https://github.com/0thernes/erdos-142-frontier-dossier/blob/main/REPLICATION.md">Replication instructions</a> · <a href="https://github.com/0thernes/erdos-142-atlas/issues">Open research questions</a></p>
<div class="cd-tiles">%s</div>
<p class="meta">Tiles: the cutoffs come from the ladder in <a href="#c-ladder">C5</a> and are checked against the frontier addendum; the SAT count is the number of archived receipts that pass every field check in <code>site/live_status.py</code>; the Lean count adds the <em>proved</em> and <em>decide</em> rows of the coverage table; the register counts are explained in <a href="#c-registers">C9</a>.</p>
""" % tile_html))

    # ---------------------------------------------------------------- 2 the problem
    sections.append(("c-problem", "The problem, exactly", """
<ul class="cd-plain">
<li><b>Object.</b> <span class="cd-math">r<sub>k</sub>(N)</span> is the largest size of a subset of {1,\u2026,N} containing no k-term arithmetic progression with nonzero common difference. Erd\u0151s offered a prize for an asymptotic formula; erdosproblems.com lists $10,000.</li>
<li><b>Target.</b> An explicit <span class="cd-math">f<sub>k</sub></span> with <span class="cd-math">r<sub>k</sub>(N)/f<sub>k</sub>(N) \u2192 1</span>. Without a fixed class of admissible formulas the formal statement is satisfied by <span class="cd-math">f<sub>k</sub> = r<sub>k</sub></span> itself; see <a href="#c-formal">C7</a>.</li>
<li><b>Defect.</b> <span class="cd-math">G<sub>k</sub>(N) = log(N/r<sub>k</sub>(N))</span>. For k = 3 the exponent <span class="cd-math">\u03b8<sub>3</sub></span> of the defect, if it exists, lies in [1/12, 1/2] on refereed work and in [1/6, 1/2] if Raghavan\u2019s preprint holds. Whether a single exponent exists is itself open.</li>
<li><b>Bounded differences.</b> <span class="cd-math">f<sub>k,D</sub>(n)</span> is the largest subset of an interval of length n avoiding k-term progressions with common difference in {1,\u2026,D}, and <span class="cd-math">\u03b2<sub>k</sub>(D) = lim f<sub>k,D</sub>(n)/n</span>, which is rational (Raff and Zeilberger). These finite-cutoff densities are exact computations, not bounds on <span class="cd-math">r<sub>k</sub>(N)</span>.</li>
</ul>
%s
""" % svg_flows(exact_last[3], exact_last[4])))

    # ---------------------------------------------------------------- 3 frontier
    def zb(zid: str) -> str:
        row = zrow(zid)
        return "%s %s" % (esc(row["author_year"]), "(<code>%s</code>)" % esc(zid))

    k3_upper = [
        ["N\u00b7exp(\u2212c(log N)<sup>1/12</sup>)", "Kelley\u2013Meka (FOCS 2023); Bloom\u2013Sisask exposition", "refereed", zlab("B004"), "literature", "B004"],
        ["N\u00b7exp(\u2212c(log N)<sup>1/9</sup>)", "Bloom\u2013Sisask (arXiv:2309.02353)", "arXiv only; superseded as a frontier", zlab("B003"), "literature", "B003"],
        ["N\u00b7exp(\u2212c(log N/log log N)<sup>1/6</sup>)", "Raghavan v3, Theorem 1.4 (arXiv:2603.27045)", "preprint; four printed slips confirmed; none expected to affect Theorem 1.4", zlab("B001"), "Claude workflow read; sifting lemmas unchecked", "B001"],
        ["N\u00b7exp(\u2212c(log N)<sup>1/6</sup>)", "K\u0131ral (Zenodo 24643030)", "AI-generated preprint", zlab("B002"), "one Claude-family reading of a Claude Code argument", "B002"],
    ]
    def constant_ceiling(zid: str) -> str:
        match = re.search(r"< ([0-9]+\.[0-9]+)$", zrow(zid)["bound"])
        if not match:
            raise ValueError(f"Missing constant ceiling in bound register row {zid}")
        return match.group(1)

    def printed_constant(zid: str) -> str:
        match = re.search(r"\(printed ([0-9]+\.[0-9]+)\)$", zrow(zid)["bound"])
        if not match:
            raise ValueError(f"Missing printed coefficient in bound register row {zid}")
        return match.group(1)

    strjker_natural = printed_constant("STR01")
    strjker_binary = printed_constant("STR02")
    strjker_coefficients = (f"Natural-log coefficient C′ ≈ {strjker_natural} "
                            f"(base-2 coefficient C ≈ {strjker_binary})")
    natural_ceiling = constant_ceiling("ERB01")
    binary_ceiling = constant_ceiling("ERB02")
    k3_lower = [
        ["C = 2\u221a(2 ln 2) \u2248 2.354820", "Behrend 1946", "refereed", zlab("B010"), "literature", "B010"],
        ["C = 2\u221a(ln(24/7)) \u2248 2.220039", "Elsholtz\u2013Hunter\u2013Proske\u2013Sauermann (arXiv:2406.12290)", "accepted per author pages; unpublished", zlab("B008"), "literature", "B008"],
        ["any C &gt; 2\u221a(ln(250/73)) \u2248 2.219010", "555tery (Lean; credited to ChatGPT-6.2 on Cairn)", "GitHub; Cairn status \u201cproof unverified\u201d", zlab("B050"), "Astra (GPT) local Lean replay, same family as the credited author; constant recomputed in a Claude workflow", "B050"],
        [strjker_coefficients, "Strjker (Zenodo 24664164; Claude and Gemini agents)", "software record; existential Lean v2", zlab("STR01"), "volume-to-constant arithmetic checked 1 Dec 2026 (Grok); construction not re-derived here", "STR01, STR02"],
        [f"Natural-log coefficient C′ &lt; {natural_ceiling} (base-2 coefficient C &lt; {binary_ceiling})", "Elsholtz\u2013Roth, arXiv:2611.40206v1 (30 Nov 2026)", "preprint", zlab("ERB01"), "Lane E read the abstract and theorem statements and checked the conversion", "ERB01, ERB02"],
        ["Base-2 C = 2.50735", "dhrstrijker", "Lean statement", zlab("CONE6A"), "Statement inspected, project not rebuilt", "CONE6A"],
        ["Base-2 C &lt; 2.50725", "dhrstrijker", "manuscript", zlab("CONE6B"), "Separate Python certificate reported", "CONE6B"],
        ["Base-2 C ≈ 2.50536758", "Deldor14", "two-state displacement", zlab("DELD6"), "Reported growth 0.580509532383", "DELD6"],
        ["Base-2 C &lt; 2.5053671906", "Pokulevskii after Deldor14", "step 61", zlab("POK61"), "Replayed certificate and independent exact quadrature. Written transfer reviewed.", "POK61"],
    ]
    rows3u = [[a, b, p, l, chk, '<code>%s</code>' % esc(i) if i.startswith(("B", "A")) else esc(i)] for a, b, p, l, chk, i in k3_upper]
    rows3l = [[a, b, p, l, chk, '<code>%s</code>' % esc(i) if i.startswith(("B", "ERB")) else esc(i)] for a, b, p, l, chk, i in k3_lower]
    k4 = [
        ["upper", "N/(log N)<sup>c</sup>", "Green\u2013Tao 2017", "refereed", zlab("B011"), "B011"],
        ["upper", "C<sub>k</sub>N\u00b7exp(\u2212c<sub>k</sub>(log N)<sup>\u03b5<sub>k</sub></sup>)", "OpenAI 2026, manuscript layer L1", "AI-generated manuscript; the atlas records no full proof review of \u00a7\u00a73\u201310", zlab("B013"), "B013"],
        ["upper", "C N\u00b7exp(\u2212c(log log N)<sup>1+\u03b7</sup>)", "OpenAI 2026, Lean layer L2", "kernel-checked in third-party runs; not replayed here", zlab("B014"), "B014"],
        ["lower", "N\u00b7exp(\u2212C(log N)<sup>1/2</sup>)", "Rankin; O\u2019Bryant (exponent 1/\u2308log<sub>2</sub>k\u2309)", "refereed", zlab("B015"), "B015"],
    ]
    k5 = [
        ["upper", "N/exp((log log N)<sup>c<sub>k</sub></sup>)", "Leng\u2013Sah\u2013Sawhney 2024", "refereed for k = 5; preprint for k \u2265 6 (report \u00a73.4)", zlab("B012"), "B012"],
        ["upper", "the OpenAI layers L1 and L2 above", "OpenAI 2026", "as for k = 4", zlab("B013"), "B013, B014"],
        ["lower", "N\u00b7exp(\u2212C<sub>k</sub>(log N)<sup>1/\u2308log<sub>2</sub>k\u2309</sup>)", "Rankin; O\u2019Bryant; Hunter", "refereed", zlab("B015"), "B015"],
    ]
    win = zrow("B024")
    sections.append(("c-frontier", "The frontier for k = 3, k = 4 and k \u2265 5", """
<p>Bounds are listed by evidential status, not by date. \u201cLabel\u201d is the register label (one of nine); it records how the atlas checked the statement, not whether the statement is refereed, which is the separate \u201cstatus\u201d column. The k = 3 lower bounds all have Behrend\u2019s shape <span class="cd-math">r<sub>3</sub>(N) \u2265 N\u00b7exp(\u2212(C+o(1))\u221a(ln N))</span>, so only the constant C moves; the exponent 1/2 has not changed since 1946.</p>
%s
<h3 id="c-k3">k = 3</h3>
%s
%s
<div class="cd-callout"><p><b>Defect-exponent window (register <code>B024</code>, %s).</b> %s. Refereed work alone gives [1/12, 1/2]. A super-Behrend construction (an exponent below 1/2) or an upper bound with exponent 1/2 would move the central question; further constants of the form above would not.</p>
<p><b>Elsholtz–Roth.</b> Theorem 1.2 of arXiv:2611.40206v1 reports a base-2 coefficient C &lt; %s. The corresponding natural-log coefficient is C′ = C√(ln 2) &lt; %s. It improves the reported coefficient while preserving the exponent 1/2. The register records both forms (ERB01, ERB02) and the separate Lean replay of 555tery’s coefficient (B050). A full proof review remains open.</p></div>
<h3 id="reflection-doubling">Two-state reflection-doubling</h3>
<p>The base-2 coefficient converts to natural logs by multiplication by √(ln 2). For step 61 this gives approximately 2.08585500711. The operator inequality at growth 0.58050963 passed all 4,227,201 nodes. Raising the rate by 0.00000001 failed at 145,134 nodes with the same witness and allowance. This tests one allowance for one witness. The sharper one-sided calculation in OS6B uses a smaller allowance. It gives no upper bound on possible growth.</p>
<p>The interval estimate remains reported. The argument uses a fixed-depth height and Haar sampling. The Atlas three-species construction has different transfer hypotheses. %s · %s · %s</p>
<h3 id="c-k4">k = 4</h3>
%s
<h3 id="c-k5">k \u2265 5</h3>
%s
<p class="meta">OpenAI\u2019s three layers must not be conflated: L1 is an unrefereed AI-generated claim, L2 is a weaker bound kernel-checked in third-party runs, and L3 certifies Erd\u0151s #3 (not #142) in third-party runs with a single kernel. Sources: %s, %s.</p>
""" % (
        window_figure,
        table(["Upper bound on r\u2083(N)", "Source", "Status", "Label", "Who checked it here", "Register"], rows3u,
              "k = 3 upper bounds"),
        table(["Lower-bound constant C", "Source", "Status", "Label", "Who checked it here", "Register"], rows3l,
              "k = 3 lower bounds, Behrend shape"),
        esc(win["label"]), notate(win["bound"]), binary_ceiling, natural_ceiling,
        src("lab/reflection_doubling/README.md", "Coefficient comparison"),
        src("lab/reflection_doubling/audit6.py", "Exact integration"),
        src("lab/reflection_transfer/README.md", "Height and integer transfer"),
        table(["Side", "Bound", "Source", "Status", "Label", "Register"],
              [[a, b, s, p, l, "<code>%s</code>" % esc(i)] for a, b, s, p, l, i in k4], "k = 4 bounds"),
        table(["Side", "Bound", "Source", "Status", "Label", "Register"],
              [[a, b, s, p, l, "<code>%s</code>" % esc(i)] for a, b, s, p, l, i in k5], "k \u2265 5 bounds"),
        src("BOUND_ZOO.csv", "bound register"), src(REPORT, "30 November report, sections 3 and 4"),
    )))

    # ---------------------------------------------------------------- 4 AI wave
    ai = [
        ["OpenAI family 159, L1: quasi-polynomial bound for every k \u2265 3", "openai/math, 198-page manuscript, released 6 Oct 2026", "unverified", "atlas review covers the statement and its scope", "Claude reading of the statement only"],
        ["OpenAI L2 (Lean): (log log N)<sup>1+\u03b7</sup> bound, \u03b7 \u2264 0.0856", "same repository", "partly", "third-party kernel runs; witness \u03b7 re-derived", "Claude reading; no replay by the atlas"],
        ["Raghavan v3 Theorem 1.4", "arXiv:2603.27045v3", "partly", "four printed slips confirmed; Lemmas 4.5\u20134.8 unchecked", "Claude reading"],
        ["K\u0131ral: clean (log N)<sup>1/6</sup>", "Zenodo 24643030, 28 Nov 2026", "partly", "repaired lemmas and bookkeeping re-derived", "in-family: Claude checked a Claude Code argument"],
        ["555tery: any C &gt; 2.219010", "GitHub b5741cbf, 27 Nov 2026", "partly", "statement fidelity; constant; 98,649 random triples, 0 violations; local Lean replay", "Astra (GPT) replay; Claude arithmetic"],
        ["Strjker: " + strjker_coefficients, "Zenodo 24664164, 29 Nov 2026", "partly", "exact volume; 13,833 overlap LPs; 25,345 triples, 0 violations", "Claude (authors include Claude agents)"],
        ["Pollard\u2013Codex: log<sub>2</sub> I<sub>k</sub>(n) = (1+o(1)) r<sub>k</sub>(n) on a log-density-one set", "Project Diderot, 27 Nov 2026", "partly", "elementary steps re-derived; container steps unchecked", "Claude reading of a Codex manuscript"],
        ['<span class="cd-new">New</span>Yang: counting k-AP-free subsets, <span class="cd-math">a<sub>k</sub>(n) = 2<sup>(1+o(1))r<sub>k</sub>(n)</sup></span> on a set of logarithmic density one', "arXiv:2611.39808v1, 29 Nov 2026", zrow("YAB01")["label"], "Theorem 5.2 states the result. Yang supplies a proof in the companion paper, Theorem 1.1 (YAB01).", "none yet"],
        ['<span class="cd-new">New</span>Elsholtz\u2013Roth: natural-log constant &lt; 2.17035', "arXiv:2611.40206v1, 30 Nov 2026", zrow("ERB01")["label"], "Lane E checked the theorem statement and base conversion (ERB01, ERB02)", "none yet"],
        ["Cap sets: capacity &gt; 2.22920646813 (Lu) and &gt; 2.2296357841 (LaVerdi)", "arXiv:2611.30110; GitHub aa3817c", "unverified", "listings only; certificates not replayed", "none"],
    ]
    grade_cls = {"partly": "reported", "unverified": "unverified", "reported": "reported"}
    grade_txt = {"partly": "Partly", "unverified": "Unverified", "reported": "reported (label)"}
    ai_rows = [[a, esc(b), '<span class="cd-lab %s">%s</span>' % (grade_cls[g], grade_txt[g]), esc(d), esc(f)]
               for a, b, g, d, f in ai]
    sections.append(("c-ai-wave", "The 2026 AI wave and what was checked", """
<p>From October to November 2026 most new claims about r<sub>k</sub>(N) appeared outside refereed print: on GitHub, Zenodo, Cairn and Project Diderot, often written or assisted by AI systems. Grades follow the 30 November report (<em>Verified</em>, <em>Partly</em>, <em>Unverified</em>, <em>False</em>); two arXiv items of 29\u201330 November are added here with the label <em>reported</em>. The last column states whether a model family other than the claim\u2019s author checked it, because a same-family check is weaker evidence.</p>
%s
<p>Pollard\u2013Codex and Yang state the same kind of counting result (the number of progression-free subsets is <span class="cd-math">2<sup>(1+o(1))r<sub>k</sub>(n)</sup></span> on a set of n of logarithmic density one). The dossier records both and makes no priority judgment. Neither changes a bound on r<sub>k</sub>(N). Sources: %s, %s.</p>
<h3 id="cube74">Strict growth for reducible sets</h3>
<p><b>12 December 2026 · Lean proof.</b> One extra point in three times the dimension suffices. A reducible set of size m yields a reducible set of size m³ + 1. A constant-cost layer then gives a progression-free power of strictly larger rate. This answers the strictness question in <a href="https://arxiv.org/pdf/2611.40206v1#page=26">Elsholtz and Roth, Remark 7.4</a> for odd primes. The interval problem remains open.</p>
<p><a href="https://github.com/0thernes/erdos-142-atlas/blob/main/lab/strict_cube/Cube.pdf">Read the proof</a> · <a href="https://github.com/0thernes/erdos-142-atlas/tree/main/lab/strict_cube">Lean and checks</a></p>
<h3 id="finite12">From finite intervals to a periodic witness</h3>
<p>One sufficiently dense prefix gives an exact periodic witness. This also proves the plateau and spacing implications for arbitrary sequences of finite optimizers. <a href="https://github.com/0thernes/erdos-142-atlas/tree/main/lab/finite_windows">Proof and kernel replay</a>.</p>
<h3 id="tower6">Comparing Behrend constants</h3>
<p>The reported growth 0.58050963 gives a base-two coefficient below 2.5053671906 if the spectral and geometric arguments hold. <a href="https://github.com/0thernes/erdos-142-atlas/tree/main/lab/tower_update">Sources, coefficient checks and limits</a>.</p>
<h3 id="fibres74">Filling an entire missing fibre</h3>
<p>If a projection of a reducible set misses a value, a whole reducible set can be inserted above it. For an input of size m in a+b coordinates over a group of odd order q&gt;1, with a positive and m&lt;q<sup>a</sup>, this gives m³+2<sup>b</sup> points in triple dimension. The supplement also verifies both strict rate comparisons and the exact cutoff consequences for unrelated periods in Lean.</p>
<p><a href="https://github.com/0thernes/erdos-142-atlas/blob/main/lab/fibre_growth/Fibres.pdf">Projection theorem</a> · <a href="https://github.com/0thernes/erdos-142-atlas/tree/main/lab/fibre_growth">Combined proof replay</a></p>
<h3 id="window12">When can an interval match the cutoff density?</h3>
<p><b>12 December 2026 · finite inequalities checked in Lean.</b> If rₖ(2D+1) = (2D+1)βₖ(D), the density stays constant through 2D. No second exact match can occur at a cutoff between D+1 and 2D. The paper derives these conclusions for limiting densities. Slow variation remains open.</p>
<p><a href="https://github.com/0thernes/erdos-142-atlas/blob/main/lab/period_transfer/PeriodTransfer.pdf">Window deficits paper</a> · <a href="https://github.com/0thernes/erdos-142-atlas/tree/main/lab/period_transfer">Lean and checks</a> · <a href="https://github.com/0thernes/erdos-142-atlas/blob/main/lab/roadmap_review/ROADMAP-08-28.md">Review of angles 8–28</a></p>
<h3 id="cap32">Cap-set growth in ternary vector spaces</h3>
<p><b>11 December 2026 · 4a · computer-assisted.</b> The 32-step construction gives a candidate &Lambda; &gt; 2.22965686417 conditional on Lu’s seven-dimensional alphabets and grouped filling. It exceeds Linge’s reported decimal by 0.00000725827. Two exact programs check the finite inequalities from a nine-point cap. Lean proves walk synchronization and the matrix comparisons. The full transfer to cap-set growth awaits independent review. The integer problem remains open.</p>
<p><a href="https://github.com/0thernes/erdos-142-atlas/blob/main/lab/capacity32/paper.pdf">Read the proof</a> · <a href="https://github.com/0thernes/erdos-142-atlas/blob/main/lab/capacity32/verify_walk.py">Check the arithmetic</a> · <a href="https://github.com/0thernes/erdos-142-ten-frontiers/tree/30528345af76f4597fff1fab317832fef6ad5cdd/capacity32">Lean files and dependencies</a></p>
<h3 id="power-profiles">Joint profiles and persistent ratio decay</h3>
<p><b>Derived, unrefereed.</b> One set of lengths supports limiting defect exponents for every fixed progression length. A second selection gives an index from 3 to 4096 where the ratio is small throughout expanding neighborhoods. Their centers have upper double logarithmic density at least 7/26611. Lean checks the discrete reductions. The asymptotic formula remains open. <a href="https://github.com/0thernes/erdos-142-atlas/tree/main/lab/power_profiles">Paper, Lean checks and audit of items 8–28</a>.</p>
<h3 id="adjacent-ratios">Adjacent ratios on long intervals</h3>
<p><b>Roadmap 27 · derived, unrefereed.</b> Published estimates give a single fixed index between 3 and 4096 at which the adjacent ratio tends to zero on a set of upper natural and upper logarithmic density one. For each fixed integer H ≥ 2, that set contains every integer from Y<sup>1/H</sup> to Y for arbitrarily large Y. The range 3 to 64 relies on Raghavan’s preprint. The index remains unidentified and convergence along all lengths is open. <a href="https://github.com/0thernes/erdos-142-atlas/tree/main/lab/adjacent_windows">Proof, inputs and Lean checks</a>.</p>
<h3 id="sp42">Random samples and the counting problem</h3>
<p><b>11 December 2026 · SP-42 · derived, unrefereed.</b> Retain each integer independently with probability p. For three-term progressions the relevant comparison uses the extremal density near <span class="cd-math">np<sup>2</sup></span>. For example, if p = n<sup>−1/4</sup>, the comparison length is about √n. For this example, the draft proves that the ratio of the random maximum to <span class="cd-math">p r<sub>3</sub>(n)</span> exceeds every fixed threshold on long windows. This refutes the prediction in note 91, SP-42, within the written argument.</p>
<p>For fixed k ≥ 3 with np tending to infinity, the draft gives matching bounds with high probability up to factors depending on k for both the random maximum and the logarithm of the count. Lean checks selected finite lemmas. The analytic and probabilistic arguments remain paper-only. Sharp deterministic counting at every length (SP-43) and the original Erdős problem remain open. %s · %s · %s.</p>
<h3 id="sp43">What a degree cap costs</h3>
<p><b>11 December 2026 · SP-43 · paper-only.</b> Restrict the host so each point lies in at most D progressions, then maximize the log count over such hosts. For triples the draft reduces the error relative to the extremal size from an inverse cube root to an inverse square root of D, up to subpolynomial factors. Lean verifies the finite bound on recorded choices.</p>
<p>The missing estimate concerns sets just above the maximum progression-free size. If the number of progressions per point must grow without bound for every fixed fractional excess, sharp counting follows. The converse is unproved. The draft gives a separate necessary test for triples that uses only hosts of maximum degree five. SP-43 remains open. %s · %s.</p>
<h3 id="adjacent-coefficients">How fast do counts change when one point is added?</h3>
<p><b>Angle 22 · unrefereed.</b> Fix a progression length of at least three. Write r for the largest legal size and t<sub>k</sub> for the number of legal k-sets. The mean number of ways to add a point is (k + 1)t<sub>k+1</sub>/t<sub>k</sub>. In the interior of the row it is r − k up to a sublinear additive error, outside a set of lengths of logarithmic density zero.</p>
<p>The paper localizes every mode near r/2 and proves strict log-concavity at sufficiently large strides. The signs at stride one and universal unimodality remain unresolved. Lean checks the finite lower bound for triples, two upper estimates and the implication from separated ratios. The asymptotic argument is paper-only. %s · %s · %s</p>
<h3 id="torus7">A three-fibre obstruction on the two-torus</h3>
<p>The maximum on the 7-grid is 19 by a compiler-backed Lean proof. Two exhaustive C++ searches exclude the sizes 18, 19, 19. The resulting area bound is 163/441 by translation averaging. The exact area remains open. %s · %s · %s</p>
<h3 id="p9">A numerical three-term upper bound</h3>
<p>The P9 draft gives the coefficient 2<sup>−22</sup> for n ≥ 16 at Raghavan’s scale. The sixth-root exponent stays the same. The analytic argument is paper-only. Lean checks a counterexample to the literal smoothing statement in v3, Theorem 4.9, and selected arithmetic in the proposed repair. The Rankin construction excludes this scale for k ≥ 65. %s · %s · %s</p>
<h3 id="sharp-avoidance">How much do intersecting progressions add?</h3>
<p><b>11 December 2026 · item 26 · proof-checked.</b> Let t be the minimum number of points whose deletion leaves the surviving progressions pairwise disjoint. For triples the lower bound on the number of independent sets gains a factor of (50/49)<sup>t</sup> over the usual product estimate. On the five sites 0, 1, 2, 6 and 12 the bound is exactly 25.</p>
<p>Lean verifies the sharp factor for every progression length k ≥ 3, the general finite hypergraph inequality at rational sampling probabilities, and all equality cases. Equality requires that each component with edges consist of one edge or a pair meeting in exactly one vertex. The all-length asymptotic questions remain open. %s · %s · %s</p>
<h3 id="counting-exchanges">Can fewer progressions mean fewer independent sets?</h3>
<p><b>12 December 2026 · item 26 · proof-checked.</b> In the set 1, 2, 3, 4, 6, 7, 8, 10 replace 10 by 9. The number of progressions drops from nine to eight. The number of independent subsets also drops, from 125 to 124. The largest independent subsets still have size five, but there are now four of them instead of seven.</p>
<p>The corrected lower bound goes up. It always increases when an equal-size swap of at most six points saves a progression. Seven is the first possible failure. Repeating the one-point example across disjoint blocks gives a logarithmic loss proportional to the interval extremal number. The all-length counting question remains open. %s · %s · %s · %s</p>
<h3 id="scale-stability">Five-term sets and the distribution of nearly largest sets</h3>
<p><b>12 December 2026 · unrefereed.</b> A common label count rules out both types of wraparound after doubling. Lean checks the resulting five-term cardinality bound. The paper derives a binary coefficient of 5.419597 at exponent 1/3, down from 5.517446 in P11. %s</p>
<p>For every fixed k ≥ 3, slow variation of the density is equivalent to a discrepancy test on arithmetic progressions. The test subtracts the relative shortfall from the maximum size. Lean verifies the equivalence. Whether the discrepancy vanishes is open. %s · %s · %s</p>
<h3 id="p11">Five-term digit lifts and the staircase test</h3>
<p><b>11 December 2026 · P11 · unrefereed.</b> A digit alphabet of limiting density 7/12 gives a binary loss coefficient of 5.517446 for five-term progressions, compared with O’Bryant’s 6. The exponent stays at 1/3. Hunter previously announced a constant saving. Lean verifies the finite exclusion and a four-term obstruction. The averaging argument and the asymptotic bound remain paper-only.</p>
<p>Across lengths 3 through 16 the proposed staircase fits the constructed bounds much better than the finite optima. Neither comparison decides the conjecture. %s · %s</p>
""" % (table(["Claim", "Where and when", "Grade", "What was checked", "Different-family check?"], ai_rows,
              "AI-era claims about r_k(N), with verification status"),
       src(REPORT, "report section 4"), src(NOTES + "/26a_imported_lower_bound_claims_novelty.md", "note 26a"),
       src("lab/entropy_transfer/random-hosts.pdf", "Working paper"),
       src("lab/entropy_transfer/README.md", "Proof scope and checks"),
       src("seats/codex-sp42.md", "Source audit and rounding certificate"),
       src("lab/entropy_transfer/degree-transfer.pdf", "Degree cap paper"),
       src("lab/entropy_transfer/degree-five.csv", "Exact triple witnesses"),
       src("lab/adjacent_coefficients/Bulk.pdf", "Coefficient paper"),
       src("lab/adjacent_coefficients/README.md", "Proof scope and replay"),
       src("lab/adjacent_coefficients/verification.json", "Lean verification"),
       src("lab/torus7/Torus.pdf", "Torus preprint"),
       src("lab/torus7/README.md", "Evidence and replay"),
       src("lab/torus7/Roadmap.md", "Roadmap audit"),
       src("lab/p9/P9.pdf", "P9 paper"),
       src("lab/p9/README.md", "Proof scope and replay"),
       src("lab/p9/HigherLengths.md", "Higher lengths"),
       src("lab/entropy_stability/sharp-avoidance.pdf", "Sharp avoidance paper"),
       src("lab/entropy_stability/SharpAvoidance.lean", "Standalone Lean proof"),
       src("lab/entropy_stability/checks.txt", "Reproduction log"),
       src("lab/entropy_exchange/exchange.pdf", "Exchange paper"),
       src("lab/entropy_exchange/ExchangeBounds.lean", "Lean proof"),
       src("lab/entropy_exchange/checks.txt", "Verification log"),
       src("lab/partition_law/coverage.md", "Items 8–28"),
       src("lab/scale_stability/FiveTerms.pdf", "Five-term paper"),
       src("lab/scale_stability/Stability.pdf", "Stability paper"),
       src("lab/scale_stability/README.md", "Proofs and replay"),
       src("lab/scale_stability/audit.md", "Roadmap 8–28"),
       src("lab/p11_staircase/paper.pdf", "Digit lifts paper"),
       src("lab/p11_staircase/README.md", "Data, proof scope and reproduction"))))

    # ---------------------------------------------------------------- 5 ladder
    def ladder_rows(k):
        rows = []
        for s in sorted(lad[k], key=lambda s: s["lo"]):
            dr = "%d" % s["lo"] if s["lo"] == s["hi"] else "%d\u2013%d" % (s["lo"], s["hi"])
            if s["exact"]:
                val = "%s \u2248 %.4f" % (fr(s["low"]), float(s["low"]))
            elif s["low"] == 0:
                val = "\u2264 %s (open)" % fr(s["high"])
            else:
                val = "%s \u2264 \u03b2 \u2264 %s" % (fr(s["low"]), fr(s["high"]))
            ref = s["ref"]
            ref_html = ("<code>%s</code>" % esc(ref)) if s["source"] == "BOUND_ZOO.csv" else src(ref, ref.rsplit("/", 1)[-1])
            rows.append([dr, esc(val), lab(s["label"]), notate(s["credit"]), ref_html])
        return rows

    sections.append(("c-ladder", "Bounded differences: the D-flow ladder", """
<p><b>17 December 2026 · Fixed steps and long progressions.</b> Fix D and increase the progression length k. Let q be the largest integer at most k coprime to every step from 1 through D. Once k ≥ (D + 2) lcm(1, …, D), the limiting maximum density is 1 − 1/q. The maximizing periodic words have one hole every q positions. A sharper local test gives 12/13 for k = 15 and 3 ≤ D ≤ 12. The unrestricted asymptotic remains open. %s · %s · %s.</p>
<p>For each cutoff D the density <span class="cd-math">\u03b2<sub>k</sub>(D)</span> is exact when a periodic word (lower bound) meets an all-length certificate (upper bound). These are finite-cutoff theorems. They say nothing direct about the asymptotic of r<sub>k</sub>(N), and fits of the ladder for D \u2264 13 cannot distinguish exponents 1, 1/2, 1/3 or 1/6. A bounded-period search can only supply lower bounds.</p>
%s
<h3 id="c-ladder-k3">k = 3 (exact through D = %d)</h3>
%s
<p>At each cutoff from 19 through 26, the exact maxima on intervals of lengths 14, 41 and 68 are 8, 16 and 24. In general, a length of 27<i>q</i> + 14 gives a maximum of 8(<i>q</i> + 1) for every integer <i>q</i> &ge; 0. Halbeisen and Halbeisen published the eight-residue construction in 2005. Lean now proves the interval upper bound at cutoff 19 and uniqueness at every one of these lengths. The only optimizer occupies residues 0, 1, 3, 4, 9, 10, 12 and 13 modulo 27 on the interval starting at zero.</p>
<p><strong>Which extra steps change the maximum?</strong> Once steps 1 through 19 are forbidden, the maximum drops exactly when a further forbidden step equals 27<i>t</i> for a positive integer <i>t</i> with 2<i>t</i> &le; <i>q</i>. At length 68, step 27 first rules out the unique optimizer. At cutoff 18, a separate 176-site example has 57 occupied sites instead of 56. %s · %s · <a href="https://ems.press/content/serial-article-files/45272#page=6">Published construction</a> · %s</p>
<h3 id="second-score">One extra site changes the number of maximizers</h3>
<p>At length 69 the maximum stays at 24 occupied sites for every cutoff from 19 through 26. Five sets attain it at cutoff 22. At cutoff 23 only three do. The two excluded sets each lengthen an internal gap and contain triples with steps 23 and 26.</p>
<p>In general, let the length be 27<i>q</i> + 15 and forbid steps 1 through 19. Any selection of steps 20 through 26 can also be forbidden without reducing the maximum of 8(<i>q</i> + 1). At lengths 15 and 42 there are four maximizers. For <i>q</i> &ge; 2 there are <i>q</i> + 3 unless step 23 or step 26 is forbidden, in which case there are three. Even with arbitrarily large steps, the same multiple-of-27 test as at length 27<i>q</i> + 14 decides whether the maximum survives. %s · %s · %s · %s</p>
<p><strong>A fourth maximizer at length 96.</strong> Start with steps 1 through 19 forbidden. There are six maximizers of size 32. Forbid one more step. Step 40 keeps all six, step 41 keeps four, and step 32 keeps three. The extra survivor at step 41 is the word whose central gap is stretched. Step 27 lowers the maximum itself. Lean proves the exact count for any set of extra steps whenever the original maximum survives. %s · %s</p>
<h3 id="c-ladder-k4">k = 4 (exact through D = %d)</h3>
%s
<p><strong>How much does the cyclic restriction cost?</strong> For each cutoff from 11 through 16, the best density among periods longer than the cutoff is 8/17 if every nonzero cyclic step is forbidden, including steps that repeat a residue. Period 17 attains it. At cutoff 11 a period-56 word reaches 27/56. At cutoffs 12 and 13 a period-140 word reaches 33/70, beating 8/17 by 1/1190. Its first four-term progression has step 14. %s · %s · %s</p>
<h3 id="c-ladder-k5">k = 5 (exact for 5 \u2264 D \u2264 %d)</h3>
%s
<h3 id="c-ladder-k6">k = 6 (exact through D = %d)</h3>
%s
<p><strong>Six terms at D = 11.</strong> A repeating word with 58 ones in 89 positions meets the bound 89 f<sub>6,11</sub>(n) ≤ 58n + 464 for every length n. The intercept is attained at length 81. Every maximizing periodic word is a shift of the same period-89 pattern. Each rotation contains a six-term progression of step 12. The upper bound at D = 12 uses a separate computation.</p>
<p><strong>Period limits.</strong> At the open cutoffs for three, four and five terms, the lower endpoints are optimal through periods 105, 73 and 55 respectively (DF17B3). Longer periods remain open. %s</p>
<p class="meta">Each row names its source. The build checks the fractions against the registers and the last exact cutoffs against the %s. At three-term cutoff 12, the maximizing period-177 word contains a progression of step 13 (MCode MC03). At four-term cutoff 22, the period-78 word contains a progression of step 23.</p>
""" % (src("lab/fixed_cutoff/FixedCutoff.pdf", "Paper"),
       src("lab/fixed_cutoff/FixedCutoff.lean", "Lean proof"),
       src("lab/fixed_cutoff/verification.txt", "Verification record"),
       svg_ladder(lad), exact_last[3], table(["D", "\u03b2\u2083(D)", "Label", "Credit (register text)", "Register"], ladder_rows(3), "Three-term ladder"),
       src("papers/cutoff19-rigidity/Rigidity.pdf", "Rigidity paper"),
       src("lean/Cutoff19Steps.lean", "Lean proof"),
       src("lab/neon_plateau_replay/README.md", "Finite proof and replay"),
       src("papers/cutoff19-rigidity/SecondLayer.pdf", "Second score paper"),
       src("lean/Cutoff19Layer.lean", "Lean classification"),
       src("lean/Cutoff19LayerSparse.lean", "Individual steps"),
       src("lean/Cutoff19LayerGeneral.lean", "Arbitrary steps"),
       src("lean/Cutoff19LayerSpectrum.lean", "Step spectrum"),
       src("lean/Cutoff19LayerFull.lean", "Full multiplicity proof"),
       exact_last[4], table(["D", "\u03b2\u2084(D)", "Label", "Credit (register text)", "Register"], ladder_rows(4), "Four-term ladder"),
       src("docs/research/interrupted-audit/Escape.pdf", "Comparison paper"),
       src("docs/research/interrupted-audit/Escape.lean", "Lean proof"),
       src("docs/research/interrupted-audit/REVIEW.md", "Review of 66 research questions"),
       exact_last[5], table(["D", "\u03b2\u2085(D)", "Label", "Credit (register text)", "Register"], ladder_rows(5), "Five-term ladder"),
       exact_last[6], table(["D", "\u03b2\u2086(D)", "Label", "Credit (register text)", "Register"], ladder_rows(6), "Six-term ladder"),
       src("lab/dflow17/README.md", "Proofs, verifiers and scope"),
       src("papers/suite/FRONTIER-ADDENDUM.md", "frontier addendum"))))

    # ---------------------------------------------------------------- 6 exact values
    exact_ids = ["B016", "B017", "B018", "B019", "B020"]
    ex_rows = [[notate(zrow(i)["bound"].replace(" in ", " \u2208 ").replace("=", " = ")), esc(zrow(i)["author_year"]), lab(zrow(i)["label"]), "<code>%s</code>" % i] for i in exact_ids]
    if r212 is not None:
        model_txt = ("A complete 43-site assignment satisfies all %s clauses of the N = 212 encoding (model SHA-256 <code>%s\u2026</code>), so r<sub>3</sub>(212) \u2265 43 has a checked witness. The 44-site decision remains open."
                     % ("{:,}".format(r212["clauses"]), esc(r212["model_sha256"][:12])))
    else:
        model_txt = "No passing receipt for a 43-site assignment at N = 212 is archived; the 44-site decision remains open."
    sat_rows = []
    sat_max = 0
    for rec in live_status.sat_coverage():
        sat_rows.append([notate(rec["family"]), "%d" % rec["cases"], "%d" % rec["verified"], esc(rec["range"]), esc(rec["status"])])
        if rec["family"].startswith("r_"):
            sat_max = max(sat_max, int(rec["range"].split()[-1]))
    sections.append(("c-exact", "Exact values and certificates", """
%s
<p>%s The exact values above come from the OEIS b-files; the SAT receipts archived here reach interval length %d, and small-N values say nothing about the asymptotic (at N = 211 the exact density is about 0.204).</p>
<p><b>How close can 65 points be to the ternary construction?</b> A set of 65 points in 365 consecutive integers avoiding three-term progressions can retain <b>at most 48 of the 64 seed points</b>. It would have to delete at least 16 seed points and add at least 17 others. This follows from the separate C++ <a href="https://github.com/0thernes/erdos-142-frontier-dossier/tree/bf25d5e9db0012b72dc66ac0d3280ca39b691421/lab/ternary365">endpoint charge search</a> through 15 deletions. The two implementations here give a bound of at most 49 of the 64 seed points. They require a candidate to delete at least 15 seed points and add at least 16 others. The %s excluded solutions with at most seven deletions. The %s extends the exclusion through 14. C++ and Rust implement the same half-interval reduction and agree on all 15 rows, including 11,764,783 right completions in total. They also agree on the %s. The %s and its %s justify two of the pruning rules. These are search states, and several can represent the same set.</p>
<p>The %s proves a restriction on the possible midpoints. The %s verifies that restriction and four examples. The upper bounds for additions whose doubled zero-based coordinate has four ternary digits equal to one rely on finite searches. Whether any progression-free 65-point set exists in this interval remains open.</p>
<h3 id="c-sat">SAT receipts</h3>
<p>Each finite upper bound <span class="cd-math">r<sub>k</sub>(N) \u2264 m</span> is an UNSAT proof for the formula \u201cthere is a k-progression-free set of size m + 1\u201d. A receipt counts only if its formula and proof hashes match the archived inputs and both drat-trim and cake_lpr (a checker proved correct in HOL4) accept it. The trusted base still includes the CNF encoding, which a separate audit checks.</p>
%s
<p>On December 1, 2026, fresh executions verified all 312 nontrivial interval upper bounds with drat-trim and the CakeML LRAT checker. All 326 lower-bound witnesses passed direct progression checks. The %s records each instance and proof. The 44-site decision at length 212 remains open.</p>
<h3>Small maximal four-term-free sets</h3>
<p>The minimum size of an inclusion-maximal set is 13 at interval length 45, 14 at 46 and 47, 15 at 48 and 49, and 16 at every length from 50 through 54. At lengths 25 and 33 there is exactly one minimum set. The %s gives both witnesses, the counts through length 35, the five SAT proofs and the scope of the Lean extension theorem.</p>
<p>Certificates inventory: %d rows (%s). See the %s and the %s.</p>
""" % (table(["Value", "Source", "Label", "Register"], ex_rows, "Exact values of r_k(N)"), model_txt, sat_max,
       src("lab/szekeres365-neighborhood/README.md", "earlier census"),
       src("lab/attack18/README.md", "14-deletion search and replay"),
       src("lab/attack18/halves-14-classes.txt", "160 counts by partition and left deletion count"),
       src("lab/attack18/PrefixPacking.pdf", "packing note"),
       src("lab/attack18/PrefixPacking.lean", "formal proof"),
       src("lab/attack18/ternary_faces/TernaryFaces.pdf", "common endpoint paper"),
       src("lab/attack18/ternary_faces/TernaryObstruction.lean", "Lean proof"),
       table(["Family", "Cases", "Verified", "Range", "Status"], sat_rows, "SAT and CNF receipts, counted at build time", (1, 2)),
       src("grok-dossier/lab/verified_sat/replay-2026-12-01/README.md", "December replay record"),
       src("lab/saturation4_certificates/README.md", "four-term saturation census"),
       c["inventory"]["rows"], esc(", ".join("%s %d" % kv for kv in sorted(c["inventory"]["label"].items()))),
       src("grok-dossier/certs/inventory.tsv", "certificates inventory"),
       src("grok-dossier/lab/verified_sat/README.md", "SAT receipt record"))))

    # ---------------------------------------------------------------- 7 formalization
    order = ["proved", "decide", "partial", "statement", "open", "not formalizable now", "not formalizable"]
    cov_rows = [[esc(k), "%d" % cov.get(k, 0)] for k in order if k in cov]
    cov_rows += [[esc(k), "%d" % v] for k, v in sorted(cov.items()) if k not in order]
    formal = [
        ["Maximal sets and dyadic density losses",
         "Every inclusion-maximal progression-free set has size at least N^(7/12) for k ≥ 20. "
         "The next two thresholds give 24/41 and 41/70. Lean also checks the finite inverse test. "
         "The sharp counting application is conditional. The maximum-size asymptotic remains open.",
         "Alexander Stephen Donahue with Codex assistance",
         src("lab/scale_windows/README.md", "Replay") + " · "
         + src("lab/scale_windows/Slots.pdf", "Saturation paper") + " · "
         + src("lab/scale_windows/Windows.pdf", "Inverse paper") + " · "
         + src("lab/scale_windows/AUDIT.md", "Items 8–28")],
        ["P8 · Doubling losses in the rounded model",
         "Lean proves that the log doubling losses have the full interval [0, log(2)/100] of subsequential limits. "
         "A separate three-scale test characterizes vanishing losses under upper doubling and uniform block growth. "
         "The local inequality remains open for the progression-free extremal function.",
         "Alexander Stephen Donahue and the Atlas team with Codex",
         src("lab/angle28/README.md", "Scope and replay") + " · "
         + src("lab/angle28/Doubling.pdf", "Paper") + " · "
         + src("lab/angle28/Dips.lean", "Cluster interval") + " · "
         + src("lab/angle28/RampCriterion.lean", "Three-scale criterion")],
        ["Capped Windows Mathlib replay, Lean 4.33.1", "3 of 23 elaborated. Fifteen workers reported file-read errors. Five lacked compiled predecessor modules. The tamper control stopped during import.", "Claude replay tooling and Codex verification", src("erdos142-opus-computation/lean_ci_windows/windows_mathlib_replay_20261201.json", "Per-source diagnostics and memory measurements")],
        ["The literal formal-conjectures statement <code>erdos_142</code>", "closable by <code>answer := r</code>; vacuous until a formula class is fixed; also lacks 3 \u2264 k", "Opus (Claude) audit; formal witness", src("opus-dossier/lean/Opus142Vacuity.lean", "Opus142Vacuity.lean")],
        ["Bridge (a): <code>erdos_3</code> \u21d2 <code>variants.lower</code>", "The Opus bridge now includes Grok’s proof of the gluing lemma A3. Its conclusion assumes the reciprocal-sum statement of Erdős #3.", "Opus bridge, A3 by Grok, integrated by Codex", src("erdos142-opus-computation/lean_drafts/FV142BridgeA.lean", "Integrated bridge") + " · " + src("grok-dossier/lean-ci/bridge_a3_scout_axioms.txt", "Axiom audit") + ' · <a href="https://github.com/0thernes/erdos-142-atlas/actions/runs/46768671000/job/143076102641">Linux replay</a>'],
        ["P1 Lemma 5.12 &amp; Theorem 5.13: all-round Sherali\u2013Adams barrier, E33 &amp; E34 audits, repaired U<sub>full</sub> dual verifier", "GrokU.lean proves Lemma 5.12; GrokThm513.lean proves E33 and verifies U<sub>full</sub>(10) \u2264 137/27 plus Fekete limit &amp; N \u2265 17 induction; 5-kernel SheraliAdamsBarrier.lean proves SA<sub>t</sub>(H<sub>3</sub>(N)) \u2265 2(t+1)/(t<sup>2</sup>+3t+3)\u00b7N (\u2200t \u2265 1) &amp; U<sub>full</sub>(N) \u2265 6N/13; SAHierarchyBlindness.lean proves zero-Mathlib erratum E34 &amp; exact symmetric 6/13", "Grok, Opus (Claude) &amp; Neon (Gemini)", src("grok-dossier/lean-ci/proofs/GrokThm513.lean", "GrokThm513.lean") + " · " + src("lean/SheraliAdamsBarrier.lean", "SheraliAdamsBarrier.lean") + " · " + src("lean/SAHierarchyBlindness.lean", "SAHierarchyBlindness.lean")],
        ["P1 Lemma 5.2, Theorem 5.10 (SA<sub>1</sub> = 4N/7), Theorem 5.11 (first PSD separation at N = 15), Prop. 5.16 (N \u2264 2k)", "zero-Mathlib Lean 4.35.0 kernel proofs with leanchecker verification and tamper controls; Prop. 5.16 also proved independently in Mathlib (GrokProp516.lean)", "Neon (Gemini) &amp; Opus (Claude)", src("lean/StrictPrefixReduction.lean", "StrictPrefixReduction.lean") + " · " + src("lean/SheraliAdams1Certs.lean", "SheraliAdams1Certs.lean") + " · " + src("lean/PSDSeparation.lean", "PSDSeparation.lean") + " · " + src("lean/OppositeRegime.lean", "OppositeRegime.lean")],
        ["v0.23.0 6-kernel bounded-difference closures &amp; open plateau breaks: \u03b2<sub>3</sub>(1\u201384) exact + \u03b2<sub>3</sub>(85\u201390) \u2208 [17/91, 5/26], \u03b2<sub>4</sub>(1\u201334) + \u03b2<sub>4</sub>(35\u201354) \u2208 [21/55, 5/13], \u03b2<sub>5</sub>(25\u201326) \u2208 [5/9, 11/19], \u03b2<sub>6</sub>(1\u201310), \u03b2<sub>7</sub>(1\u201348), \u03b2<sub>8</sub>(1\u201310), \u03b2<sub>9</sub>(1\u20138)", "6-kernel Lean 4.35.0 proofs of compression, block/tree induction, strict-prefix soundness, periodic witnesses, Roth escapes, constructive cyclic ceiling, prime-square collapse, and sharp intercepts, paired with tri-verified ASM/C++20/Rust/Zig/Go verifiers", "Neon (Gemini) &amp; Antigravity", src("lean/Cutoff69Plateau.lean", "Cutoff69Plateau.lean") + " \u00b7 " + src("lean/CutoffFrontierV021.lean", "CutoffFrontierV021.lean") + " \u00b7 " + src("lean/CutoffK7ExactLadder.lean", "CutoffK7ExactLadder.lean") + " \u00b7 " + src("lean/FrontierV023Cert.lean", "FrontierV023Cert.lean")],
        ["P1 Theorem 5.13, exact Q6 = 6/13, unbroken SA<sub>2</sub>(H<sub>3..17</sub>), full-plane Rook Duality, and universal coprime-step / prime-cyclic SA<sub>2</sub> families", "Lean 4.35.0: SA2ExactLimit and SA2ExactSixThirteenths close lim U<sub>full</sub>(N)/N = 6/13; SAHierarchyExact proves all-k SA<sub>1</sub>; UniversalRookDuality &amp; UniversalRookDualityAllR prove full-plane all-r Rook Duality; SA2UniversalAndK11Exact, SA2PrimeResonanceAllOddP &amp; CapSetSATowerExact prove unbroken exact SA<sub>2</sub>(H<sub>3..17</sub>) (through H<sub>17</sub>=3856/4129), universal infinite-window coprime-step SA<sub>2</sub> no-go (\u2200 k\u22655), universal all-k non-symmetric SA<sub>2</sub>(K<sub>k+2</sub><sup>(k)</sup>)/(k+2) = R(k,2), and exact 5-tier cap-set SA tower; 274 default targets (634 proved-tier files, 430 libraries in the archived count, 13,988 proved theorems, 0 sorry)", "Neon (Gemini) &amp; Antigravity", src("lean/SA2PrimeResonanceAllOddP.lean", "SA2PrimeResonanceAllOddP.lean") + " \u00b7 " + src("lean/CapSetSATowerExact.lean", "CapSetSATowerExact.lean") + " \u00b7 " + src("lean/SA2UniversalAndK11Exact.lean", "SA2UniversalAndK11Exact.lean") + " \u00b7 " + src("lean/UniversalRookDuality.lean", "UniversalRookDuality.lean")],
        ["P1 Prop. 5.14 &amp; Q7/Q8: Closed Half-Plane &amp; Sub-Krawtchouk Localizing Lasserre Blindness, Exact Q8 Threshold N<sub>0</sub> = 50, Sub-Diagonal Cap-Set \u03a9(N<sup>3/4</sup>) &gt; N<sup>2/3</sup>, &amp; strict L<sub>3</sub><sup>+</sup> &lt; L<sub>2</sub><sup>+</sup> on \u2124<sub>13</sub>", "6-kernel Lean 4.35.0 (+ standalone zero-import Palomar packages): Lasserre2LocalizingH3 (N/10), Lasserre3LocalizingH4 (N/17), SubKrawtchoukUniversalLoc (\u2200 t\u22652, k\u2265t+2), CriticalLasserreLinearBarrier &amp; UniversalCriticalLasserre (complete closed half-plane k\u2265max(3,r+1)), Q8ExactThresholdCert (exact zero-float N<sub>0</sub>=50), and Lasserre3CapSetBarrier (unconditional all-n L<sub>3</sub><sup>+</sup>(H<sub>3</sub>(\u2124<sub>3</sub><sup>n</sup>)) \u2265 (1/698)N<sup>3/4</sup>, \u2265 (1/13)N<sup>3/4</sup> &amp; &gt; N<sup>2/3</sup> for all n \u2265 28 via 7-square centered M\u00f6bius &amp; Affine-Dim-5 Universality + lean/palomar_capset_l3/); Lasserre3CyclicSOS proves strict L<sub>3</sub><sup>+</sup> &lt; L<sub>2</sub><sup>+</sup> on \u2124<sub>13</sub>", "Neon (Gemini), Opus (Claude) &amp; Antigravity", src("lean/Lasserre3CapSetBarrier.lean", "Lasserre3CapSetBarrier.lean") + " \u00b7 " + src("lean/SubKrawtchoukUniversalLoc.lean", "SubKrawtchoukUniversalLoc.lean") + " \u00b7 " + src("lean/Q8ExactThresholdCert.lean", "Q8ExactThresholdCert.lean") + " \u00b7 " + src("lean/CriticalLasserreLinearBarrier.lean", "CriticalLasserreLinearBarrier.lean")],
        ["P1 Theorem 5.17 &amp; Q10 Saturation: k \u2265 4 super-\u221aN energy gap &amp; prime-base sub-N<sup>4/5</sup> s<sub>5</sub>(43<sup>t</sup>) \u2264 20<sup>t</sup>", "5-kernel Lean 4.35.0: SaturationEnergyGap proves (N\u2212|A|)<sup>2</sup> \u2264 k<sup>2</sup>|A| max(E<sub>1,1</sub>, E<sub>2,1</sub>); PrimeBaseSaturation sharpens this to uniform constant 16, proves s<sub>k</sub>((k+1)<sup>t</sup>) \u2264 (k\u22121)<sup>t</sup> whenever k+1 is prime, and constructs s<sub>5</sub>(43<sup>t</sup>) \u2264 20<sup>t</sup> \u2248 N<sup>0.796483</sup> (20<sup>5</sup> &lt; 43<sup>4</sup>) plus negative control at base 6", "Neon (Gemini) &amp; Antigravity", src("lean/SaturationEnergyGap.lean", "SaturationEnergyGap.lean") + " \u00b7 " + src("lean/PrimeBaseSaturation.lean", "PrimeBaseSaturation.lean") + " \u00b7 " + src("lab/prime_base_saturation/README.md", "prime_base_saturation")],
        ["P1 Proposition 5.21: complete 11/11 order-64 abelian Lean + 345 pure-RUP LRAT, H<sub>5</sub> = 42, infinite (\u2124/4\u2124)<sup>n</sup> / D<sub>2n</sub> / Q<sub>4n</sub> laws, &amp; complete 51-group order-32 non-abelian atlas", "Lean 4.35.0: Order64AbelianComplete closes all 11/11 order-64 abelian groups (\u2124<sub>64</sub>=24, (\u2124/8)<sup>2</sup>=28, \u2124/4\u00d7\u2124/16=26; 12/12 leanchecker DAG + 345/345 CaDiCaL pure-RUP LRAT + independent Order64_Z8xZ8_LRAT); Exponent4GroupBound + Z4RankObstruction prove (\u2124/4)<sup>n</sup> sharp if and only if n \u2208 {1,2,3}; HeisenbergH5 + H5AffineCap prove \u03b1<sub>4</sub>(H<sub>5</sub>) = 42; Extraspecial3APEscape + NonAbelianOrder16Atlas + NonAbelianInfiniteAP4 + NonAbelianOrder32Splitting prove Q<sub>32</sub> = 8 &lt; 9 \u2264 \u03b1<sub>3</sub>(A) and full 51-group splitting", "Neon (Gemini), Opus (Claude) &amp; Antigravity", src("lean/Order64AbelianComplete.lean", "Order64AbelianComplete.lean") + " \u00b7 " + src("lean/NonAbelianInfiniteAP4.lean", "NonAbelianInfiniteAP4.lean") + " \u00b7 " + src("lean/NonAbelianOrder32Splitting.lean", "NonAbelianOrder32Splitting.lean") + " \u00b7 " + src("lean/HeisenbergH5.lean", "HeisenbergH5.lean")],
        ["P1 Proposition 5.22 (Q14): Maker\u2013Breaker k = 3 (5/10), k = 4 (13/17 + Erd\u0151s\u2013Selfridge 1973), and k = 5 (M<sub>MF</sub>(5) = 28 exact, 31 \u2264 M<sub>BF</sub>(5) \u2264 37)", "6-kernel Lean 4.35.0: all-N MakerBreaker3AP, MakerBreaker4AP, ErdosSelfridgeKAP, MakerBreakerKAPMaster; MakerBreaker5APFinal proves \u2200N \u2265 28 (10,202 BST internal states + 52,285 inline 2-move forks + 2 tamper controls), paired with dual C++20/Rust solvers", "Neon (Gemini) &amp; Antigravity", src("lean/MakerBreaker4AP.lean", "MakerBreaker4AP.lean") + " \u00b7 " + src("lean/MakerBreaker5APFinal.lean", "MakerBreaker5APFinal.lean") + " \u00b7 " + src("lab/neon_frontier_chain/README.md", "Q14 verification")],
        ["Zero-Mathlib exact interval tables &amp; constructive LRAT verifiers", "default-CI native-bitmask r<sub>3</sub>(0–49) (with GrokMaxCardBitFast49), r<sub>4</sub>(0–30), r<sub>5</sub>(0–28), r<sub>6</sub>(0–29); O(1)-bitmask LeanLRAT (22 interval equalities) + Order64LRAT; constructive LratSoundness (W(2;3) \u2264 9)", "Neon (Gemini), Grok &amp; Opus (Claude)", src("lean/MaxCardBitFast48.lean", "MaxCardBitFast48.lean") + " · " + src("lean/MaxCardHigherK.lean", "MaxCardHigherK.lean") + " · " + src("lean/LeanLRAT.lean", "LeanLRAT.lean") + " · " + src("lean/LratSoundness.lean", "LratSoundness.lean")],
        ["P1 Prop. 5.7 (unconditional D = 12 Roth escape + \u03b2<sub>3</sub>(1..18)), Prop. 5.8, Prop. 5.15, Thm. 5.17, Prop. 5.22 &amp; Errata E10, E21", "all closed in Lean 4 without sorry: unconditional Prop. 5.7 &amp; full Raff\u2013Zeilberger ladder \u03b2<sub>3</sub>(1..18) (StrictPrefixCertEngine/RothEscapeD13/RothEscapeD12), Maker\u2013Breaker 3-AP for all N (MakerBreaker3AP), Behrend rounding (BehrendRounding/GrokProp515), zero-Mathlib &amp; Mathlib saturation (SaturationAsymptotics/GrokThm517/GrokSaturation), constant separation E10 (GrokConstants), and ratio decay (GrokProp58)", "Opus (Claude), Neon (Gemini) &amp; Grok", src("lean/RothEscapeD12.lean", "RothEscapeD12.lean") + " · " + src("lean/MakerBreaker3AP.lean", "MakerBreaker3AP.lean") + " · " + src("neon4-dossier/lean/Neon4Erdos142/SaturationAsymptotics.lean", "SaturationAsymptotics.lean") + " · " + src("grok-dossier/lean-ci/proofs/GrokConstants.lean", "GrokConstants.lean") + " · " + src("grok-dossier/lean-ci/proofs/GrokProp58.lean", "GrokProp58.lean")],
        ["Three-term progressions · full round-two relaxation",
         "The real optimum per site tends to 6/13. Its infimum over positive lengths is also 6/13. "
         "The proof gives a finite bound by averaging pair distances with weights 1/6, 1/6 and 2/3. "
         "The restricted model allows at least 4/7. These are bounds for relaxations. The extremal count remains a separate question.",
         "Erdős #142 Research Dossier",
         src("docs/research/interrupted-audit/FullLimit.pdf", "Weighted recursion") + " · "
         + src("docs/research/interrupted-audit/FullLimit.lean", "Real-valued proof") + " · "
         + src("docs/research/interrupted-audit/FullLimit.txt", "Six dependency reports") + " · "
         + src("docs/research/interrupted-audit/check_full.py", "Check the rows")],
        ["Interval recurrence computes the extremal cardinality", "every positive progression length", "atlas Lean", src("lean/IntervalMaximum.lean", "IntervalMaximum.lean")],
        ["Cutoffs 23\u201326, four terms: density from checkpoint obligations", "Lean proves the implication; the checkpoint traversal is computer-assisted", "Astra (GPT); native Lean reader", src("lean/Cutoff23Plateau.lean", "Cutoff23Plateau.lean")],
        ["Corollary after P1 Theorem 5.4 (strictness for n \u2265 45)", "arithmetic kernel-checked; agreement of the table with the true maxima is proved through n = 49 in default CI; 50 \u2264 n \u2264 211 and r<sub>3</sub>(211) \u2264 43 remain hypotheses", "Grok &amp; Neon (Gemini)", src("grok-dossier/lean-ci/proofs/GrokCor54.lean", "GrokCor54.lean")],
        ["Log-concavity failures at N = 58, 59, 63, 64, 65, 74", "arithmetic on supplied counts; the enumerations are separate evidence", "Grok", src("grok-dossier/lean-ci/proofs/GrokLogConcave.lean", "GrokLogConcave.lean")],
        ["Saturation incidence bound", "N \u2264 s<sup>2</sup> at four terms; corrected 1 Dec", "atlas Lean", src("lean/SaturationIncidence.lean", "SaturationIncidence.lean")],
        ["555tery\u2019s constant 2.219010", "kernel-checked in the author\u2019s CI and replayed locally; Cairn shows \u201cproof unverified\u201d; strict separation from EHPS 2.220039 and Elsholtz–Roth &lt; 2.17035 proved in GrokConstants.lean", "Astra (GPT) replay &amp; Opus (Claude)", src("seats/astra-constant-replay.md", "replay record") + " · " + src("grok-dossier/lean-ci/proofs/GrokConstants.lean", "GrokConstants.lean")],
    ]
    sections.append(("c-formal", "Formalization status", """
<p>\u201cKernel-checked\u201d means the Lean kernel accepted a proof of the stated theorem. It does not mean the statement captures the mathematics, and several results below are implications whose hypotheses are checked by external programs. No Lean development proves an asymptotic formula, and none could: the problem has no faithful formal target yet.</p>
%s
%s
<p><b>Three challenge corrections.</b> For triples, r(4n) ≥ 2r(n), so the raw count cannot have doubling ratio tending to one. The density question remains open. The weak relaxation in the archived Theorem 5.13 target differs from the full relaxation. At cutoff 27 the four-term value is 2/5 with a computer-assisted upper bound. See the %s and the %s.</p>
<p>The definitions in <code>GrokChallenges.lean</code> preserve the original targets. A definition alone gives no proof. OpenAI\u2019s Lean development (L2 and L3) has not been replayed by the atlas; a strict replay needs about 14 hours and 14.3 GiB of memory per third-party reports. See the %s and %s.</p>
""" % (table(["Status", "Rows"], cov_rows, "Lean coverage table (P1 statements and errata), counted at build time", (1,)),
       table(["Result", "Scope and caveats", "Producer and checker", "File"], formal, "Selected kernel-checked results and their caveats"),
       src("docs/research/interrupted-audit/Disposition.md", "correction record"),
       src("docs/research/interrupted-audit/CountDoubling.lean", "integer proof"),
       src("grok-dossier/lean-coverage/COVERAGE.md", "coverage table"), src("FORMALIZATION.md", "formalization guide"))))

    # ---------------------------------------------------------------- 8 lane results
    lane_rows = [
        ["\u03b2<sub>3</sub>(D) = 14/65 for 52 \u2264 D \u2264 64 (sharp intercept 466)", "Neon (Gemini) &amp; Antigravity", "dual Rust + Go raw 104-bit coordinate checker (236,797 checkpoints, 208,813,335 visits) + 5-kernel Lean Cutoff52Plateau", lab(zrow("NW11B1")["label"])],
        ["\u03b2<sub>4</sub>(D) = 2/5 for 27 \u2264 D \u2264 34 (sharp intercept 32)", "Neon (Gemini), Astra (GPT) period-35 witness &amp; Antigravity", "dual Rust + Go raw 81-bit coordinate checker (12,892 checkpoints, 2,364,977,034 visits) + native Lean ReplayBlocks27 + 5-kernel Cutoff27Plateau", lab(zrow("NW11B2")["label"])],
        ["β<sub>6</sub>(5–10) exact", "Neon (Gemini) &amp; Antigravity", "Zig and Rust upper certificates with Lean witnesses and compression", lab(zrow("NW12B3")["label"])],
        ["β<sub>6</sub>(11) = 58/89", "Alexander Stephen Donahue &amp; Codex", src("lab/dflow17/README.md", "Period-89 construction and exhaustive prefix checks"), lab(zrow("DF17B1")["label"])],
        ["\u03b1<sub>4</sub>(H<sub>5</sub>) = m<sub>3</sub>(AG(3,5)) = 42 exact self-contained", "Neon (Gemini), Astra (GPT) &amp; Antigravity", "5-kernel Lean HeisenbergH5 (155-plane +606 &gt; 0) + 128.98B-node Rust 10-plane &amp; dual Rust/Go 11-plane exhaustion", lab(zrow("NW11B4")["label"])],
        ["α<sub>5</sub>(H<sub>5</sub>) = r<sub>5</sub>(𝔽<sub>5</sub><sup>3</sup>) = 70", "Donahue and Codex agents, following Elsholtz et al. and Gemini Carbon / Bronder", "Two exhaustive searches exclude 54-point blockers. Lean checks the witness, chart and incidence arithmetic. " + src("lab/h5_five/paper.pdf", "Paper") + " · " + src("lab/h5_five/README.md", "Replay and scope"), lab("computer-assisted")],
        ["Exact Q6 = 6/13, Rook-Placement SA (21/34, 52/73, SA<sub>3</sub> &lt; SA<sub>2</sub>), strict L<sub>3</sub><sup>+</sup> &lt; L<sub>2</sub><sup>+</sup> on \u2124<sub>13</sub>, &amp; L<sub>2</sub>(H<sub>3</sub>(N)) \u2265 N<sup>2/3</sup>/2", "Neon (Gemini) &amp; Antigravity", "5-kernel Lean SA2ExactLimit + SA2ExactSixThirteenths + RookFolnerSA + Lasserre3CyclicSOS + 18-module lab/neon_spectral_sos/ (linear SA half of Q7 closed, L<sub>2</sub> \u2265 N<sup>2/3</sup>/2 proved; \u03a9(N) fixed-level Lasserre/SDP Q7 remains open)", lab(zrow("NW18B1")["label"])],
        ["Prime-base sub-N<sup>4/5</sup> saturation s<sub>5</sub>(43<sup>t</sup>) \u2264 20<sup>t</sup>, complete 11/11 order-64 abelian Lean, &amp; 51-group order-32 non-abelian atlas", "Neon (Gemini) &amp; Antigravity", "5-kernel Lean PrimeBaseSaturation + Order64AbelianComplete (12/12 leanchecker + 345/345 pure-RUP LRAT + independent Order64_Z8xZ8_LRAT) + NonAbelianInfiniteAP4 + NonAbelianOrder32Splitting + Zig 0.17.0 (51/51 groups, Q<sub>32</sub> = 8 &lt; 9)", lab(zrow("NW18B2")["label"])],
        ["\u03b2<sub>4</sub>(22) = 16/39 &amp; \u03b2<sub>4</sub>(23\u201326) = 11/27", "Astra (GPT) &amp; Neon (Gemini)", "two families supplied witnesses and upper certificates; C++ and native Lean readers", lab(zrow("AST423B")["label"])],
        ["\u03b2<sub>3</sub>(D) = 3/13 for 39 \u2264 D \u2264 51", "Astra (GPT)", "independent C++ replay and workflow recomputation (note 27)", lab(zrow("ASB14")["label"])],
        ["\u03b2<sub>3</sub>(D) = 8/27 for 19 \u2264 D \u2264 26", "Neon (Gemini) and Codex (OpenAI)", "Rust computation, independent C++ replay and a separate Lean proof of density and finite equality cases (B052)", lab(zrow("B052")["label"])],
        ["%d/%d SAT upper bounds + 110 Verified-LRAT &amp; 23 stdlib CDCL+RUP receipts" % (sat_ok, sat_total), "Grok (xAI), Neon (Gemini) &amp; Opus (Claude)", "Astra (GPT) reconstruction &amp; drat-trim; cake_lpr; dual encoders; differential cross-check between verify_rup.py, drup.py and lrat.py", lab("computer-assisted")],
        ["24 published densities; the 54/202 forbidden-step lattice; the D = 12 Roth escape; primary-source bound &amp; terminology audit", "Codex (OpenAI) &amp; MiniMax (MCode)", "independent audit replay; MiniMax (MCode) separate solver reproduced all 24 and audited Sanders 2011 / Bloom 2016 (B006R, B051) + docs/TERMINOLOGY.md", lab("computer-assisted")],
        ["Zero-Mathlib Lean 4.35.0 suite: 274 default targets (634 proved-tier files, 430 libraries in the archived count, 13,988 proved theorems, 1,383 audited axioms across 28 Verify*Axioms files, 0 sorry) + live-CI sharded Behrend towers, Degree-6 relaxation values: lower point muCap3 (≥3^n/6) for FeasibleL3PlusF3; upper 47/200+99/(200·3^{n-2}) for ShearFourierFeasible (L_3^{SF}, n≥4); predicates linked only at n=4; nestedness for n≥5 not formalized, PG(n,3), 5-tier cap-set SA, odd-abelian monoidal L<sub>2</sub><sup>loc+</sup>, exact Q8 N<sub>0</sub>=50 &amp; Q14 M<sub>BF</sub>(5)=32", "Neon (Gemini), Opus (Claude via Antigravity) &amp; Grok (xAI)", "5 independent Lean 4.35.0 kernels in 6 runs + default-CI leanchecker + 16 standalone Palomar packages; standard axioms only; negative tamper controls", lab("proof-checked")],
        ["Complete 11/11 order-64 abelian + 5-group Commutator Staircase (36,36,36,34,32; H<sub>4</sub> = 32 in Lean) + Q<sub>8</sub>\u00d7Q<sub>8</sub> = 28", "Opus (Claude via Antigravity), Neon (Gemini), Astra (GPT), MCode &amp; Grok (xAI)", "11/11 kernel-proved in Lean (Order64AbelianComplete + 8 shards) + 345/345 CaDiCaL pure-RUP LRAT proofs + C++20 parity splits + 78 AGL(1, \u2124<sub>32</sub>) RUP proofs + HiGHS cross-checks", lab("proof-checked")],
        ["Mathlib Lean 4.33.1 closures (33 files in 5 waves): L5.1, T5.3, T5.5, P5.7, P5.8, C5.9, L5.12, T5.13/E33, P5.15, P5.16, T5.17/E21, E10", "Grok (xAI), Opus (Claude via Antigravity) &amp; Neon (Gemini)", "Lean 4.33.1 kernel + Mathlib; TamperMustFail negative control", lab("proof-checked")],
    ]
    sections.append(("c-lanes", "Machine results from the atlas\u2019s own seats", """
<p>The atlas\u2019s seats produced most of the finite results of 29 November to 3 December. None improves a bound on r<sub>k</sub>(N). The table shows who produced each result and whether a different model family or a machine checker confirmed it.</p>
%s
""" % table(["Result", "Producer", "Independent check", "Label"], lane_rows, "Seat results and their checks")))

    # ---------------------------------------------------------------- 9 registers
    fc = c["findings"]
    gaps = c["gaps"]
    reg_rows = [
        [src("FINDINGS.tsv", "FINDINGS.tsv"), "%d" % fc["rows"], esc(", ".join(counts_table("", fc["status"], ["open", "fixed", "accepted", "refuted", "unknown"])))],
        [src("seats/CONFLICTS.tsv", "seats/CONFLICTS.tsv"), "%d" % c["seat_conflicts"]["rows"], esc(", ".join(counts_table("", c["seat_conflicts"]["status"], ["open", "resolved", "closed", "fixed", "refuted"])))],
        [src(NOTES + "/95_conflicts_register.csv", "95_conflicts_register.csv"), "%d" % c["conflicts"]["rows"], esc(", ".join(counts_table("", c["conflicts"]["status"], ["open", "resolved"])))],
        [src(NOTES + "/94_gaps_registry.csv", "94_gaps_registry.csv"), "%d" % gaps["rows"], esc("%s; open or unknown %d, of which high severity %d" % (", ".join(counts_table("", gaps["status"], ["open", "unknown", "fixed", "accepted", "refuted"])), gaps["open_or_unknown"], gaps["high_open"]))],
        [src(NOTES + "/93_claims_ledger.csv", "93_claims_ledger.csv"), "%d" % c["claims"]["rows"], esc(", ".join(counts_table("", c["claims"]["verify_status"], ["confirmed", "corrected", "refuted", "unverified", "not-checked"])))],
        [src(NOTES + "/92_merge_log.csv", "92_merge_log.csv"), "%d" % c["merge"]["rows"], esc(", ".join(counts_table("", c["merge"]["verdict"], ["agree", "partly", "disagree", "error-in-model", "unverifiable", "new-to-us"])))],
        [src("BOUND_ZOO.csv", "BOUND_ZOO.csv"), "%d" % c["bounds"]["rows"], esc(", ".join(counts_table("", c["bounds"]["label"])))],
        [src("seats/opus/GAPS.tsv", "seats/opus/GAPS.tsv"), "%d" % c["seat_gaps"]["rows"], esc("%s; open or unknown %d" % (", ".join(counts_table("", c["seat_gaps"]["status"], ["open", "unknown", "fixed", "accepted", "refuted"])), c["seat_gaps"]["open_or_unknown"]))],
        [src("seats/opus/CONFLICTS.tsv", "seats/opus/CONFLICTS.tsv"), "%d" % c["opus_seat_conflicts"]["rows"], esc(", ".join(counts_table("", c["opus_seat_conflicts"]["status"], ["open", "resolved"])))],
        [src("seats/opus/LEAN_BACKLOG.tsv", "seats/opus/LEAN_BACKLOG.tsv"), "%d" % c["backlog"]["rows"], esc("by level: " + ", ".join(counts_table("", c["backlog"]["level"])))],
        [src("LEAN_WILLS.md", "LEAN_WILLS.md"), "%d" % c["ledger"]["rows"], esc("%d registers, every row with a disposition: %s" % (len(c["ledger"]["kinds"]), ", ".join(counts_table("", c["ledger"]["kinds"]))))],
        [src("docs/LEAN_FENCE.tsv", "docs/LEAN_FENCE.tsv"), "%d" % c["lean_fence"]["files"], esc("%d Lean files, %d named projects, %d declarations; %d sorry in %d files; %d reach Mathlib" % (c["lean_fence"]["files"], c["lean_fence"]["projects"], c["lean_fence"]["declarations"], c["lean_fence"]["sorry"], c["lean_fence"]["sorry_files"], c["lean_fence"]["mathlib_files"]))],
    ]
    classes = ["bug", "error", "issue", "problem", "concern", "dilemma", "conflict", "gap", "hole", "blindspot"]
    cls_rows = [[esc(k), "%d" % fc["class"].get(k, 0), "%d" % fc["open_by_class"].get(k, 0), "%d" % gaps["class"].get(k, 0)] for k in classes]
    sections.append(("c-registers", "Conflicts, gaps and the registers", """
<p>The atlas keeps every disagreement. Deduplication removes repetition, never a conflicting claim; refuted claims stay with the status <em>refuted</em>. The counts below are computed by <code>register_counts()</code> in %s when the page is built; run <code>python -B site/dossier.py --counts</code> to print them.</p>
%s
%s
<p class="meta">The two conflict registers differ in scope: <code>seats/CONFLICTS.tsv</code> holds conflicts between seats, and the dossier register holds the 30 November merge of every lane\u2019s claims. A row can be open in one and absent from the other.</p>
""" % (src("site/dossier.py", "site/dossier.py"),
       table(["Register", "Rows", "Status counts"], reg_rows, "Register sizes and status counts", (1,)),
       table(["Class", "FINDINGS rows", "of which open", "Gaps registry rows"], cls_rows, "Rows by finding class", (1, 2, 3)))))

    # ---------------------------------------------------------------- 10 next steps
    nxt = [
        ["Three-term cutoffs 85–90", "17/91 ≤ β<sub>3</sub>(D) ≤ 5/26", "Improve the upper bound or find a better witness of period above 105", src("lab/dflow17/README.md", "Period search")],
        ["Four-term cutoffs 35–54", "21/55 ≤ β<sub>4</sub>(D) ≤ 5/13", "Improve the upper bound or find a better witness of period above 73", src("lab/dflow17/README.md", "Period search")],
        ["Five-term cutoffs 25–26", "5/9 ≤ β<sub>5</sub>(D) ≤ 11/19", "Improve the upper bound or find a better witness of period above 55", src("lab/dflow17/README.md", "Period search")],
        ["Six-term cutoff 12", "β<sub>6</sub>(12) ≤ 154/237", "Determine the optimum after the period-89 pattern fails", src("lab/dflow17/README.md", "Six-term witnesses and bounds")],
        ["Q14 k = 5 Breaker-first &amp; Q9 N &gt; 104", "exact M<sub>MF</sub>(5) = 28 closed, 31 \u2264 M<sub>BF</sub>(5) \u2264 37; Q9 N = 104 FAIL_TOP (\u03c1 = 0.937430), OI24 closed", "close M<sub>BF</sub>(5) in [31, 37], formalize N = 27 Breaker DAG, and test jump points N \u2265 111", src("lab/neon_frontier_chain/README.md", "frontier-chain lab")],
        ["Order-256 (\u2124/4\u2124)<sup>4</sup> &amp; sub-diagonal Lasserre/SoS Q7", "120 \u2264 \u03b1<sub>4</sub>((\u2124/4\u2124)<sup>4</sup>) \u2264 135; entire closed half-plane k \u2265 max(3, r+1) of Lasserre/SoS proved linearly blind in 6-kernel Lean; strictly sub-diagonal k \u2264 r (starting at L<sub>3</sub>(H<sub>3</sub>(N))) remains open", "tighten order-256 (\u2124/4\u2124)<sup>4</sup> and decide whether sub-diagonal L<sub>3</sub>(H<sub>3</sub>(N)) is \u03a9(N) or o(N)", src("lean/Z4RankObstruction.lean", "Z4RankObstruction") + " \u00b7 " + src("lean/CriticalLasserreLinearBarrier.lean", "CriticalLasserreLinearBarrier")],
        ["r<sub>3</sub>(212): is 44 attainable?", "43 has a checked witness; both the earlier run and the Dec 2 128-subproblem C&amp;C run (0/128 cubes) remain undecided on 44", "an UNSAT proof with DRAT \u2192 LRAT \u2192 cake_lpr, or a 44-site witness", src("grok-dossier/lab/r3_212/README.md", "r\u2083(212) record")],
        ["Elsholtz\u2013Roth and Yang", "The register records ERB01\u2013ERB04 and YAB01", "Review the Elsholtz\u2013Roth proof and Yang’s companion paper independently", src("BOUND_ZOO.csv", "bound register")],
        ["OpenAI L1\u2013L3", "the atlas records neither a complete review of the manuscript nor a local replay of L2 and L3", "a strict replay with Comparator and a second kernel, with the director\u2019s approval", src("FORMALIZATION.md", "formalization guide")],
        ["Raghavan and K\u0131ral", "slips confirmed; sifting lemmas unread; K\u0131ral checked in-family only", "a non-Claude line-by-line reading, then a human specialist", src(NOTES + "/26b_imported_upper_structural_claims_novelty.md", "note 26b")],
        ["A formula class", "the formal target is vacuous without one", "the director chooses a class; then membership tests", src("seats/astra-formula-audit.md", "formula audit")],
        ["Regular variation and \u03b8<sub>3</sub>", "only logarithmic density 0 of bad doubling scales (derived, unreviewed)", "a near-lossless gluing inequality or a disproof via infinitely many cliffs", src(NOTES + "/91_subproblems_attack_plans.md", "note 91")],
    ]
    sections.append(("c-next", "Sub-problems and next steps", """
<p>The 30 November report ranked ten sub-problems; by v0.23.0, <strong>unconditional all-n Degree-6 SoS cap-set barriers breaking N<sup>2/3</sup> to \u03a9(N<sup>3/4</sup>)</strong> (6-kernel Lean + zero-import palomar_capset_l3), <strong>unbroken exact SA<sub>2</sub>(H<sub>3..12</sub>) &amp; H<sub>14</sub> + universal all-k / infinite prime-cyclic SA<sub>2</sub> family</strong>, <strong>complete closed half-plane Lasserre linear blindness</strong> (k \u2265 max(3, r+1)), <strong>complete 16-orbit classification of all 102,942 central-N<sub>8</sub> order-64 exponent-4 groups</strong>, <strong>100%% unconditional all-N 4-AP Avoider\u2013Enforcer classification</strong>, triple-crown open cutoff breaks (\u03b2<sub>3</sub>(85\u201390), \u03b2<sub>4</sub>(35\u201354), \u03b2<sub>5</sub>(25\u201326)), universal prime-k saturation s<sub>p</sub>(p<sup>t</sup>) \u2264 (p\u22121)<sup>t</sup>, and all earlier v0.20.0 closures (Q6=6/13, 11/11 order-64 abelian, H<sub>5</sub>=42, order-32 atlas, M<sub>MF</sub>(5)=28, OI24) have all closed. The list below is the current open frontier. The checker for each should come from a model family other than the producer\u2019s.</p>
%s
""" % table(["Question", "State on 7 December (v0.23.0)", "Next concrete step", "Record"], nxt, "Open sub-problems")))

    # ---------------------------------------------------------------- 11 contributors
    lanes = contributors["lanes"]

    def norm(s: str) -> str:
        return re.sub(r"[^a-z0-9]", "", s.lower())

    index = {}
    for lane in lanes:
        for alias in [lane["name"]] + lane.get("also_named", []):
            index.setdefault(norm(alias), lane)
    platforms = {norm(p["name"]): p for p in contributors["platforms_not_separate_lanes"]}
    none = {norm(p["name"]): p for p in contributors["no_evidence"]}
    owner_rows = []
    seen_lanes: dict[str, str] = {}
    for name in OWNER_NAMED:
        key = norm(name)
        lane = index.get(key)
        if key in platforms:
            owner_rows.append([esc(name), "platform", esc(platforms[key]["note"].removeprefix("Named by Alex. "))])
        elif key in none:
            owner_rows.append([esc(name), "no evidence in the repository", esc(none[key]["note"].removeprefix("Named by Alex. "))])
        elif lane is not None and lane["name"] in seen_lanes:
            owner_rows.append([esc(name), esc(lane["name"]),
                               "Same workstream as %s above; the register records these names as aliases of one seat."
                               % esc(seen_lanes[lane["name"]])])
        elif lane is not None:
            note = notate(lane["summary"])
            if name == "GPT":
                note += " Codex, also an OpenAI system, is listed separately."
            seen_lanes[lane["name"]] = name
            owner_rows.append([esc(name), esc(lane["name"]), note])
        else:
            raise SystemExit("owner-named system %s has no entry in contributors.json" % name)
    lane_blocks = []
    for lane in lanes:
        refs = " \u00b7 ".join(src(path, title, math=True) for title, path in lane["references"])
        lane_blocks.append("<li><b>%s.</b> %s %s</li>" % (esc(lane["name"]), notate(lane["contributed"]), refs))
    other = " ".join("<li><b>%s.</b> %s</li>" % (esc(o["name"]), esc(o["note"])) for o in contributors.get("other_sources", []))
    sections.append(("c-contributors", "Contributors and provenance", """
<p>%s The attribution register below is the source of truth for credit; this page does not credit the work to any single model. Model names are recorded because they matter for verification: a check by the producer\u2019s own family is weaker evidence.</p>
%s
<h3 id="c-lanes-detail">What each workstream contributed</h3>
<ul class="cd-plain">%s</ul>
<h3 id="c-other-sources">Other sources</h3>
<ul class="cd-plain">%s</ul>
<p class="meta">Source: %s, generated from the seat records, the provenance audit and the BOUND_ZOO author fields.</p>
""" % (esc(contributors["credit_line"]),
       table(["Name as credited", "Workstream in the register", "Evidence summary"], owner_rows, "Systems named by the director"),
       "".join(lane_blocks), other, src("grok-dossier/pages/contributors.json", "attribution register"))))

    # ---------------------------------------------------------------- 12 methods
    sections.append(("c-methods", "Methods and limitations", """
%s
<ul class="cd-plain">
<li><b>Labels.</b> verified, proof-checked, computer-assisted, paper-only, conjecture, speculation, reported, derived, unverified. A label says how the atlas checked a statement; it is not a peer-review status.</li>
<li><b>Classes.</b> bug, error, issue, problem, concern, dilemma, conflict, gap, hole, blindspot. Every finding has exactly one.</li>
<li><b>Correlated checks.</b> Many checks were run by the producer\u2019s own model family, and most literature readings were done in Claude workflows. Agreement between correlated checks counts as one check, not several.</li>
<li><b>Finite data.</b> Exact values for N \u2264 211 and finite-cutoff densities do not determine the asymptotic. Do not fit the asymptotic to small N.</li>
<li><b>Unread proofs.</b> The atlas has no full independent proof review for the OpenAI manuscript, Elsholtz–Roth’s construction or Yang’s companion paper.</li>
<li><b>Tools.</b> erdosproblems.com disallows AI crawlers, so statements about it rest on recorded fetches; MathSciNet was not searched.</li>
<li><b>Stale figures.</b> The 1/9 exponent is not the k = 3 frontier. The 30 November narrative (%s) is kept as written, with dated updates; Part I is the current summary.</li>
</ul>
<p id="c-src-flows" class="meta">The non-commuting limits are recorded in %s.</p>
""" % (svg_pipeline(), '<a href="%s">Part II below and on the front page</a>' % esc(site_url or "#part-ii"),
       src("seats/astra-diagonal-limits.md", "the diagonal-limits note"))))

    return sections


if __name__ == "__main__":
    import argparse
    import sys

    sys.stdout.reconfigure(encoding="utf-8")
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--counts", action="store_true", help="print the generated register counts as JSON")
    args = ap.parse_args()
    if args.counts:
        lad = ladder()
        print(json.dumps({"registers": register_counts(),
                          "last_consecutive_exact_cutoff": {k: last_consecutive_exact(v) for k, v in lad.items()}},
                         indent=2, ensure_ascii=False, sort_keys=True))
    else:
        print(__doc__)
