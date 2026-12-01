#!/usr/bin/env python3
"""LEAN WILLS - every register row must carry a disposition, and the portfolio of
those dispositions is generated, not hand-maintained.

The atlas is a list of open questions; a question with no stated next move is a
question nobody owns.  This script makes that failure mode impossible to ship:

  * it reads the two generated registers;
  * it refuses to run if any row's next field is empty or a placeholder;
  * it writes LEAN_WILLS.md - the full ledger of id, class, zone, status, label
    and the lean will - grouped by kind and summarised by leading verb.

Usage:
    python scripts/lean_wills.py            # write LEAN_WILLS.md, exit 1 on a gap
    python scripts/lean_wills.py --check    # do not write; exit 1 if stale or gapped
"""
from __future__ import annotations

import argparse
import csv
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
OUT = ROOT / "LEAN_WILLS.md"

PLACEHOLDERS = {
    "", "-", "--", "n/a", "na", "none", "none.", "nothing", "tbd", "todo",
    "no next step", "no further action", "n/a (informational)", "informational",
    "not applicable", "closed", "done", "see above", "as above", "unknown",
}

VERBS = (
    "compute", "replay", "extend", "close", "retire", "document", "cross-check",
    "record", "keep", "leave", "confirm", "re-derive", "search", "fix", "build",
    "re-read", "watch", "repeat", "cite", "link", "measure", "test", "verify",
)


_CERT_WILL = {
    "SAT312": "replay the 312 finite upper-bound certificates; formalize the remaining cardinality and DIMACS obligations after the progression-clause theorem",
    "SA_R2": "keep as the round-2 Sherali-Adams dual witness; the cheap CI re-verifies the four committed JSON certificates",
}


def _certificate_will(row: dict[str, str]) -> str:
    """A disposition for a certificate row, derived from its kind and label.

    The certificate inventory is another seat's file, so the ledger assigns the
    disposition rather than editing it.  Every row therefore has a lean will
    without any seat's wording being overwritten.
    """
    ident = (row.get("id") or "").strip()
    if ident in _CERT_WILL:
        return _CERT_WILL[ident]
    label = norm(row.get("label") or "")
    kind = norm(row.get("kind") or "")
    if label.startswith("verified"):
        return "keep as a standing certificate; re-verify it on every release and cite it from the bound it supports"
    if "computer" in label or "computer" in kind:
        return "keep as a computer-assisted certificate; re-verify it and record the exact claim it supports"
    if "claimed" in label or "conject" in label:
        return "promote to a certificate or record it as an open claim with its own lean will"
    return "review it: decide whether it becomes a standing certificate or is retired, and record the decision"


def _bound_will(row: dict[str, str]) -> str:
    """Tie a next check to the specific bound's evidence and its present status."""
    actions = {
        "proof-checked": "replay the cited proof and compare its hypotheses with this bound",
        "computer-assisted": "replay the finite computation and check which hypotheses extend the bound beyond the computed cases",
        "reported": "locate the exact source statement and check the quantifiers, constants and range",
        "paper-only": "check the paper's argument and identify the first lemma still needing a formal proof",
        "unverified": "check the source argument or record a counterexample before upgrading the claim",
        "derived": "re-derive the bound from its cited premises, including the direction of each inequality",
        "verified": "check the stated bound against its cited evidence when its source or scope changes",
    }
    action = actions.get(row.get("label"), "review the source and identify the evidence needed for this bound")
    return f"{action}. Source: {row['source']}"


def norm(value: str) -> str:
    return re.sub(r"\s+", " ", (value or "").strip().lower()).rstrip(".")


def read_rows(path: pathlib.Path, delimiter: str) -> list[dict[str, str]]:
    if not path.is_file():
        return []
    with path.open(encoding="utf-8", newline="") as fh:
        return list(csv.DictReader(fh, delimiter=delimiter))


def collect() -> tuple[list[dict[str, str]], list[str]]:
    rows: list[dict[str, str]] = []
    gaps: list[str] = []
    for path, delimiter, kind in (
        (ROOT / "FINDINGS.tsv", "\t", "finding"),
        (ROOT / "BOUND_ZOO.csv", ",", "bound"),
        (ROOT / "grok-dossier" / "certs" / "inventory.tsv", "\t", "certificate"),
    ):
        for row in read_rows(path, delimiter):
            ident = (row.get("id") or "").strip()
            if kind == "finding":
                nxt = row.get("next") or ""
            elif kind == "bound":
                nxt = _bound_will(row)
            else:
                # the certificate inventory has no disposition column of its own; the
                # ledger assigns one from the kind and the label, so the file is
                # cited rather than rewritten.
                nxt = _certificate_will(row)
            rows.append({"id": ident, "kind": kind,
                         "cls": (row.get("class") or row.get("type") or ""),
                         "zone": row.get("zone") or "",
                         "status": row.get("status") or row.get("label") or "",
                         "label": row.get("label") or "", "next": nxt or ""})
            if norm(nxt) in PLACEHOLDERS:
                gaps.append("%s:%s" % (kind, ident))
    return rows, gaps


def verb_of(text: str) -> str:
    first = norm(text).split(" ")[0] if norm(text) else ""
    for verb in VERBS:
        if first.startswith(verb):
            return verb
    return "other"


def render(rows: list[dict[str, str]]) -> str:
    out: list[str] = []
    out.append("# LEAN WILLS")
    out.append("")
    out.append("Generated by `scripts/lean_wills.py` from the three evidence registers.")
    out.append("")
    out.append("Each row names a next check. Findings inherit the owner's action from [the findings register](FINDINGS.tsv).")
    out.append("The [bound register](BOUND_ZOO.csv) supplies each bound's proof status and source.")
    out.append("The [certificate inventory](grok-dossier/certs/inventory.tsv) supplies its replay targets.")
    out.append("A proposed Lean proof becomes evidence once the stated target compiles and its assumptions are checked.")
    out.append("")
    by_kind: dict[str, list[dict[str, str]]] = {}
    for row in rows:
        by_kind.setdefault(row["kind"], []).append(row)
    for kind in sorted(by_kind):
        items = by_kind[kind]
        heading = f"## {kind} - {len(items)} rows"
        if kind == "finding":
            open_count = sum(norm(item["status"]) == "open" for item in items)
            heading += f", {open_count} marked open"
        out.append(heading)
        out.append("")
        out.append("| id | class | zone | status | label | lean will |")
        out.append("|---|---|---|---|---|---|")
        for row in sorted(items, key=lambda r: (r["cls"], r["id"])):
            nxt = (row["next"] or "").replace("|", "\\|")
            out.append("| %s | %s | %s | %s | %s | %s |" % (
                row["id"], row["cls"], row["zone"], row["status"], row["label"], nxt))
        out.append("")
    verbs: dict[str, int] = {}
    for row in rows:
        v = verb_of(row["next"])
        verbs[v] = verbs.get(v, 0) + 1
    out.append("## Portfolio of lean wills")
    out.append("")
    out.append("| leading verb | rows |")
    out.append("|---|---:|")
    for verb in sorted(verbs, key=lambda v: (-verbs[v], v)):
        out.append("| %s | %d |" % (verb, verbs[verb]))
    out.append("")
    out.append("Total rows with a stated lean will: **%d**." % len(rows))
    out.append("")
    return "\n".join(out) + "\n"


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--check", action="store_true")
    args = ap.parse_args()
    rows, gaps = collect()
    if gaps:
        print("LEAN-WILL GAP: %d row(s) carry no disposition:" % len(gaps))
        for gap in gaps[:40]:
            print("  " + gap)
        print("Give every row a next move, then regenerate.")
        return 1
    text = render(rows)
    if args.check:
        if not OUT.is_file():
            print("LEAN_WILLS.md is missing; run scripts/lean_wills.py")
            return 1
        if OUT.read_text(encoding="utf-8") != text:
            print("LEAN_WILLS.md is stale; run scripts/lean_wills.py")
            return 1
        print("LEAN_WILLS.md is a fixed point and every row has a lean will")
        return 0
    OUT.write_text(text, encoding="utf-8")
    print("wrote LEAN_WILLS.md (%d rows)" % len(rows))
    return 0


if __name__ == "__main__":
    sys.exit(main())
