#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Build grok-dossier/OPEN_ISSUES_REGISTER.md and docs/ERRATA.md from tracked inputs.

Inputs (all tracked): grok-dossier/open_issues_sweep.tsv, grok-dossier/alex_only.tsv,
grok-dossier/errata_status.tsv, FINDINGS.tsv, seats/CONFLICTS.tsv,
seats/grok-google-ai-conflicts.tsv, seats/grok-*.tsv (for ownership).
Standard library only. Deterministic: no clock, sorted output.
Usage: python grok-dossier/tools/make_open_issues.py [--check]
"""
import csv, re, sys, pathlib
from collections import Counter, defaultdict
from urllib.parse import quote

ROOT = pathlib.Path(__file__).resolve().parents[2]
CLOSED = {"fixed", "accepted", "refuted", "resolved", "closed", "decided", "not fixable"}
HANDED = {"handed off"}
# v0.3.7 baseline, recorded so the before/after counts stay visible (not closed per part).
BASELINE = {"A": 29, "B": 16, "C": 39, "D": 376, "E": 8}


def cat(status):
    s = (status or "").strip().lower()
    if s in CLOSED:
        return "closed"
    if s in HANDED:
        return "handed off"
    return "open"

def tsv(path):
    with open(ROOT / path, encoding="utf-8", newline="") as f:
        return list(csv.DictReader(f, delimiter="\t"))

def cell(s, n=None):
    s = re.sub(r"AKIA[0-9A-Z]{16}", "AKIA-shaped token (elided, see OI01)", s or "")
    s = s.replace("\r", " ").replace("\n", " ").replace("|", "\\|").strip()
    if n and len(s) > n:
        s = s[: n - 1].rstrip() + "…"
    return s


def disposition_summary(findings, reviews, root):
    """Count later decisions on source-open findings; validate all cited files."""
    source_by_id = {row["id"]: row["status"] for row in findings}
    if len(source_by_id) != len(findings):
        raise ValueError("Duplicate finding ID in the source register")
    root = root.resolve()
    seen_ids = set()
    counts = Counter()
    details = []
    for row in reviews:
        rid, decision = row["id"], row["disposition"]
        if rid not in source_by_id or rid in seen_ids or decision not in {"fixed", "partial", "open"}:
            raise ValueError(f"Invalid or duplicate finding disposition: {rid}")
        if not row["reason"].strip():
            raise ValueError(f"Missing disposition explanation for {rid}")
        seen_ids.add(rid)
        seen_refs = set()
        links = []
        for ref in row["evidence"].split(";"):
            path, _, anchor = ref.strip().partition("#")
            if not path or "\\" in path or pathlib.PureWindowsPath(path).anchor or "://" in path:
                raise ValueError(f"Expected a repository-relative evidence file for {rid}: {ref!r}")
            resolved = (root / path).resolve()
            if not resolved.is_relative_to(root) or not resolved.is_file():
                raise ValueError(f"Missing or out-of-repository evidence for {rid}: {ref!r}")
            key = (resolved, anchor)
            if key in seen_refs:
                raise ValueError(f"Duplicate evidence for {rid}: {ref!r}")
            seen_refs.add(key)
            destination = "../" + quote(path)
            if anchor:
                destination += "#" + quote(anchor)
            links.append(f"[{cell(ref.strip())}](<{destination}>)")
        if source_by_id[rid] == "open":
            counts[decision] += 1
        details.append(f"| {rid} | {source_by_id[rid]} | {decision} | {cell(row['reason'])} {' · '.join(links)} |")
    counts["unreviewed"] = sum(status == "open" for status in source_by_id.values()) - sum(counts.values())
    return counts, details

grok_ids = set()
for p in sorted((ROOT / "seats").glob("grok-*.tsv")):
    for r in tsv(p.relative_to(ROOT)):
        if r.get("id"):
            grok_ids.add(r["id"])

PREFIX_OWNER = [
    (("GR", "GA"), "Grok"),
    (("MCGA", "MC"), "MCode lane"),
    (("NE", "NT"), "Neon lane"),
    (("ASPB", "ACMP", "AHEIS", "AS", "AX", "RV"), "Astra lane"),
    (("S", "B", "D", "M", "C", "X"), "Atlas owners (original register)"),
    (("NOV",), "Shared (novelty gate)"),
]

def owner(rid):
    p = re.match(r"[A-Za-z]+", rid).group(0)
    for prefixes, who in PREFIX_OWNER:
        if p in prefixes:
            return who
    if rid in grok_ids:
        return "Grok"
    return "Unattributed (shared scripts/gen_tables.py)"

def main(check=False):
    sweep = tsv("grok-dossier/open_issues_sweep.tsv")
    alex = tsv("grok-dossier/alex_only.tsv")
    errata = tsv("grok-dossier/errata_status.tsv")
    findings = tsv("FINDINGS.tsv")
    conflicts = [dict(r, src="seats/CONFLICTS.tsv") for r in tsv("seats/CONFLICTS.tsv")]
    seen = {r["id"] for r in conflicts}
    dup = []
    for r in tsv("seats/grok-google-ai-conflicts.tsv"):
        if r["id"] in seen:
            dup.append(r["id"])  # same row mirrored in seats/CONFLICTS.tsv; count once
            continue
        conflicts.append(dict(r, src="seats/grok-google-ai-conflicts.tsv"))
    res = {r["id"]: r for r in tsv("grok-dossier/resolutions.tsv")}
    for group in (sweep, conflicts):
        for r in group:
            if r["id"] in res:
                r["source_status"] = r["status"]
                r["status"] = res[r["id"]]["status"]
                r["decision"] = res[r["id"]]["decision"]
    version = (ROOT / "VERSION").read_text(encoding="utf-8").strip()

    open_f = [r for r in findings if r["status"] not in CLOSED]
    finding_status = Counter(r["status"] for r in findings)
    open_c = [r for r in conflicts if r["status"] not in CLOSED]
    open_e = [r for r in errata if r["status"] not in CLOSED]
    def counts(rows):
        c = Counter(cat(r["status"]) for r in rows)
        return c["closed"], c["handed off"], c["open"]
    by_owner = defaultdict(list)
    for r in open_f:
        by_owner[owner(r["id"])].append(r)

    L = []
    w = L.append
    w("# Open issues register (Grok seat)")
    w("")
    w(f"Generated by `python grok-dossier/tools/make_open_issues.py` for atlas v{version}. Do not edit by hand; edit the input TSVs. Nothing is deleted: closed items stay in their source files with their status.")
    w("")
    w("Labels follow AGENTS.md and lab/dedupe.py (verified, proof-checked, paper-only, computer-assisted, conjecture, speculation, reported, derived, unverified). Owner is the lane that can fix the item; Grok fixes only Grok files and safe repo-wide files and corrects other lanes through handoffs and `Corrects:` rows.")
    w("")
    w("## Summary")
    w("")
    w("Closed items include fixes, accepted observations, refutations and recorded decisions. Handed-off items await action by the owning contributor. Open items await an answer or action. Unknown marks an unresolved assessment. Decisions and their reasons appear in `grok-dossier/resolutions.tsv`.")
    w("")
    w("| Part | Source | Items | Closed | Handed off | Open | Unknown | Not closed at v0.3.7 |")
    w("|---|---|---:|---:|---:|---:|---:|---:|")
    parts = [("A", "A. Sweep items", "grok-dossier/open_issues_sweep.tsv", sweep),
             ("B", "B. Consolidated errata", "grok-dossier/errata_status.tsv", errata),
             ("C", "C. Conflicts (unique ids)", "seats/CONFLICTS.tsv, seats/grok-google-ai-conflicts.tsv", conflicts)]
    for k, name, src, rows in parts:
        a, b, c = counts(rows)
        unknown = sum(r["status"].lower() == "unknown" for r in rows)
        w(f"| {name} | {src} | {len(rows)} | {a} | {b} | {c - unknown} | {unknown} | {BASELINE[k]} |")
    closed_findings = sum(finding_status[s] for s in CLOSED)
    w(f"| D. Findings register | FINDINGS.tsv | {len(findings)} | {closed_findings} | — | {finding_status['open']} | {finding_status['unknown']} | {BASELINE['D']} |")
    w(f"| E. Alex-only actions | grok-dossier/alex_only.tsv | {len(alex)} | 0 | 0 | {len(alex)} | — | {BASELINE['E']} |")
    w("")
    w(f"Conflict rows mirrored in both conflict files are counted once ({len(dup)} duplicates: {', '.join(dup) or 'none'}); the v0.3.7 count of 39 included them.")
    w("")
    w("The research register counts historical observations about mathematics, software, documentation and attribution. Several rows can concern the same question. A later correction can coexist with the original observation.")
    w("")
    w("| Finding status | Rows | Interpretation |")
    w("|---|---:|---|")
    for status, meaning in (
        ("open", "The recorded question or action is outstanding in its source row."),
        ("fixed", "The row records a repair or a resolved defect."),
        ("accepted", "The observation or result is retained under its stated evidence label."),
        ("refuted", "Evidence contradicts the recorded claim. Its history is preserved."),
        ("unknown", "The available evidence does not settle the recorded question."),
    ):
        w(f"| {status} | {finding_status[status]} | {meaning} |")
    w("")
    w("### Rechecked historical actions")
    w("")
    w("These dispositions concern the action requested in each cited row. The source counts above retain the original seat's status. Here, partial means that a specified part of the request still has work outstanding.")
    w("")
    reviews, details = disposition_summary(findings, tsv("docs/research/finding_dispositions.tsv"), ROOT)
    w(f"Of the {finding_status['open']} findings whose source row says open, the later review records the following outcomes.")
    w("")
    w("| Later review of a source-open finding | Rows |")
    w("|---|---:|")
    for label, key in (("Fixed", "fixed"), ("Partially resolved", "partial"), ("Still open after review", "open"),
                       ("No later adjudication recorded", "unreviewed")):
        w(f"| {label} | {reviews[key]} |")
    w("")
    w("| Finding | Source status | Review | Evidence and remaining work |")
    w("|---|---|---|---|")
    L.extend(details)
    w("")
    sc = Counter(r["status"] for r in sweep)
    w("Sweep status counts: " + ", ".join(f"{k} {v}" for k, v in sorted(sc.items())) + ".")
    w("")
    w("Findings not closed, by owner: " + ", ".join(f"{k} {len(v)}" for k, v in sorted(by_owner.items())) + ".")
    w("")
    w("## A. Sweep items")
    w("")
    w("| ID | Class | Label | Status | Owner | Item | Evidence | Next step | Decision (v0.4.0) |")
    w("|---|---|---|---|---|---|---|---|---|")
    for r in sweep:
        w(f"| {r['id']} | {r['class']} | {r['label']} | {r['status']} | {cell(r['owner'])} | {cell(r['item'])} | {cell(r['evidence'])} | {cell(r['next'])} | {cell(r.get('decision', ''))} |")
    w("")
    w("## B. Consolidated errata")
    w("")
    w("Re-checked against the tree at the commit named in the table. Recorded = the release that first carried the erratum.")
    w("")
    w("| ID | Recorded | Status | Owner | Residual or fix | Checked at |")
    w("|---|---|---|---|---|---|")
    for r in errata:
        w(f"| {r['id']} | {r['recorded']} | {r['status']} | {cell(r['owner'])} | {cell(r['note'])} | {r['checked_at']} |")
    w("")
    w("## C. Conflicts")
    w("")
    w("Every conflict whose source row is not closed, with the v0.4.0 decision. The source rows are not edited; the source status is shown beside the register status.")
    w("")
    w("| ID | Source | Type | Source status | Register status | Claim A | Claim B | Resolution so far | Decision (v0.4.0) |")
    w("|---|---|---|---|---|---|---|---|---|")
    for r in conflicts:
        if r.get("source_status", r["status"]) in CLOSED:
            continue
        w(f"| {r['id']} | {r['src']} | {cell(r['type'])} | {r.get('source_status', r['status'])} | {r['status']} | {cell(r['claim_a'], 160)} | {cell(r['claim_b'], 160)} | {cell(r['resolution'], 200)} | {cell(r.get('decision', ''))} |")
    w("")
    w("## D. Findings register rows not closed")
    w("")
    w("Text is cut at 240 characters; the full row is in FINDINGS.tsv. Next step is the row's own `next` field.")
    for who in sorted(by_owner):
        rows = sorted(by_owner[who], key=lambda r: (re.match(r"[A-Za-z]+", r["id"]).group(0), int(re.search(r"\d+", r["id"]).group(0)) if re.search(r"\d+", r["id"]) else 0, r["id"]))
        w("")
        w(f"### {who} ({len(rows)})")
        w("")
        w("| ID | Class | Label | Status | Finding | Evidence | Next step |")
        w("|---|---|---|---|---|---|---|")
        for r in rows:
            w(f"| {r['id']} | {r['class']} | {r['label']} | {r['status']} | {cell(r['finding'], 240)} | {cell(r['evidence'], 140)} | {cell(r['next'], 140)} |")
    w("")
    w("## E. Alex-only actions")
    w("")
    w("No agent creates accounts, deposits, timestamps or licence changes, or sends mail.")
    w("")
    w("| ID | Action | Why Alex-only |")
    w("|---|---|---|")
    for r in alex:
        w(f"| {r['id']} | {cell(r['item'])} | {cell(r['why_alex_only'])} |")
    w("")
    reg = "\n".join(L)

    def errata_note(row_id, rendered):
        """Typeset prose after truncation. Keep literal quotations such as GR196 intact."""
        if row_id in {"E07", "E16", "E21", "GR119", "GR181"}:
            return rendered.replace(" -> ", " → ").replace(" <= ", " ≤ ").replace(" >= ", " ≥ ")
        return rendered

    E = []
    e = E.append
    e("# Errata")
    e("")
    e(f"Versioned errata index for the atlas, generated by `python grok-dossier/tools/make_open_issues.py` (atlas v{version}). Corrections never rewrite another seat's row; they are separate rows that say `Corrects: ID`.")
    e("")
    e("## Consolidated errata")
    e("")
    e("| ID | Recorded in | Status | Owner | Note |")
    e("|---|---|---|---|---|")
    for r in errata:
        e(f"| {r['id']} | v{r['recorded']} | {r['status']} | {cell(r['owner'])} | {errata_note(r['id'], cell(r['note']))} |")
    e("")
    e("## Register rows that correct another row")
    e("")
    e("| ID | Status | Label | Finding |")
    e("|---|---|---|---|")
    for r in findings:
        if "Corrects:" in r["finding"] or "Corrects:" in r["next"]:
            e(f"| {r['id']} | {r['status']} | {r['label']} | {errata_note(r['id'], cell(r['finding'], 300))} |")
    e("")
    e("## Paper errata")
    e("")
    e("- Main white paper (P1 of the paper series): section 8 of [papers/suite/E142-P1-Main-White-Paper.md](../papers/suite/E142-P1-Main-White-Paper.md); the full errata and register in P5, [papers/suite/E142-P5-Open-Problems-Risk-Register.md](../papers/suite/E142-P5-Open-Problems-Risk-Register.md). Earlier editions of the Grok paper are kept in `grok-dossier/`.")
    e("- Astra academic edition: [white-paper/INDEX.md](../white-paper/INDEX.md) and [docs/research/EDITION_CHECKS.md](research/EDITION_CHECKS.md).")
    e("- Open residuals are tracked in [grok-dossier/OPEN_ISSUES_REGISTER.md](../grok-dossier/OPEN_ISSUES_REGISTER.md).")
    e("")
    err = "\n".join(E)

    out = {ROOT / "grok-dossier/OPEN_ISSUES_REGISTER.md": reg, ROOT / "docs/ERRATA.md": err}
    bad = 0
    for p, txt in out.items():
        if check:
            if not p.exists() or p.read_text(encoding="utf-8") != txt:
                print("stale:", p.relative_to(ROOT)); bad = 1
        else:
            p.write_text(txt, encoding="utf-8", newline="\n")
            print("wrote", p.relative_to(ROOT), len(txt), "bytes")
    return bad

if __name__ == "__main__":
    sys.exit(main("--check" in sys.argv))
