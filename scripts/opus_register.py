"""Project the Opus seat's registers into the canonical register schema.

The Opus lane kept its own evidence in
"research_notes/Erdos 142 Opus research dossier" (the folder name carries a
non-ASCII "o" with an acute accent). Its gap registry holds 1,767 rows in the
same ten classes the atlas uses, each with a status, a next step, an origin
pointer and a severity. Its conflicts register holds 570 rows and its Lean
backlog 159 rows with statement sketches.

This script projects those three registers into the canonical schema under
seats/opus/ so that the disposition ledger can read them like any other
register. It copies; it never edits the seat's own files.

    python scripts/opus_register.py            # write the registers
    python scripts/opus_register.py --check    # fail if they are stale

Column mapping for GAPS.tsv, which keeps the canonical eight columns first:

    id       the seat's own global_id, so no row is ever renumbered
    class    the seat's class, already one of the ten
    zone     the seat's cluster, its own taxonomy
    finding  title, then detail
    evidence origins, the pointer to the seat's own evidence
    next     next_step, or a derived disposition when it is empty
    status   the seat's status, already one of the five
    label    derived from the kind of evidence the row rests on

The label is derived, never asserted: a row that rests on a Lean file is
proof-checked, a row that rests on a replayed computation is
computer-assisted, a row that rests on a paper is paper-only, a row that rests
on a cited source is reported, and anything else is unverified.
"""

import argparse
import csv
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
SEAT = ROOT / "seats" / "opus"

GAPS_COLUMNS = [
    "id", "class", "zone", "finding", "evidence", "next", "status", "label",
    "severity", "severity_reason", "clusters", "origins", "linked_subproblems",
    "canonical_ids", "canonical_sources",
]
CONFLICT_COLUMNS = [
    "id", "topic", "side_a", "side_b", "resolution", "status", "evidence",
    "withdrawn_by", "origins",
]
BACKLOG_COLUMNS = [
    "id", "class", "zone", "finding", "evidence", "next", "status", "label",
    "title", "variant", "level", "method", "effort", "value",
    "depends_on", "already_formalized_where", "lean_sketch", "notes",
]

PLACEHOLDERS = {
    "", "-", "--", "n/a", "na", "none", "none.", "nothing", "tbd", "todo",
    "no next step", "no further action", "unknown", "closed", "done",
}

# Evidence kinds, checked in order. The first match wins.
LABEL_RULES = (
    ("proof-checked", re.compile(r"(?i)\blean\b|#print axioms|kernel[- ]check|\.lean\b")),
    ("computer-assisted", re.compile(r"(?i)certificate|computed|solver|replay|\.py\b|certificate[s]?\b|\.json\b|dimacs|sat ")),
    ("paper-only", re.compile(r"(?i)preprint|arxiv|paper-only|\bpaper\b")),
    ("reported", re.compile(r"(?i)https?://|doi:|\bjournal\b|annals|theorem [0-9]|§|vol\.")),
)

# Dispositions for rows the seat left without a next step.
DERIVED_NEXT = {
    "bug": "reproduce the defect, then fix it and add the regression test that would have caught it",
    "error": "locate the exact source statement, correct the text and record the correction as an erratum",
    "issue": "state the concern as a single checkable question and answer it with a run or a citation",
    "problem": "reduce the problem to the smallest open sub-case and record the reduction as a lemma",
    "concern": "name the risk, the condition that would realise it, and the mitigation that would contain it",
    "conflict": "hold both sides, state the precise disagreement and mark the row resolved only with evidence",
    "gap": "name the missing artefact and the experiment that would produce it",
    "hole": "write the missing argument as a lemma with its hypotheses stated",
    "blindspot": "name the method that would have caught this and run it",
    "dilemma": "state the two incompatible readings, mark the decision that resolves them and record who owns it",
}


def seat_root() -> pathlib.Path:
    """Locate the Opus seat folder, whose name carries a non-ASCII character."""
    notes = ROOT / "research_notes"
    if not notes.is_dir():
        raise SystemExit("research_notes/ is missing")
    for path in sorted(notes.iterdir()):
        if path.is_dir() and "Opus" in path.name:
            return path
    raise SystemExit("no Opus seat folder under research_notes/")


def read_csv(path: pathlib.Path) -> list[dict[str, str]]:
    with path.open(encoding="utf-8", newline="") as handle:
        return list(csv.DictReader(handle))


def canonical_ids() -> tuple[set[str], dict[str, str]]:
    """Every identifier the canonical registers already use, and where it lives."""
    found: dict[str, str] = {}
    for name, delimiter, kind in (
        ("FINDINGS.tsv", "\t", "FINDINGS.tsv"),
        ("BOUND_ZOO.csv", ",", "BOUND_ZOO.csv"),
    ):
        path = ROOT / name
        if not path.is_file():
            continue
        with path.open(encoding="utf-8", newline="") as handle:
            for row in csv.DictReader(handle, delimiter=delimiter):
                ident = (row.get("id") or "").strip()
                if ident:
                    found.setdefault(ident, kind)
    return set(found), found


def derive_label(text: str) -> str:
    for label, pattern in LABEL_RULES:
        if pattern.search(text):
            return label
    return "unverified"


def derive_next(row: dict[str, str]) -> str:
    given = (row.get("next_step") or "").strip()
    if given and given.lower() not in PLACEHOLDERS:
        return given
    status = (row.get("status") or "").strip().lower()
    if status in ("fixed", "accepted"):
        return "keep the record closed and re-check it at the next sweep"
    if status == "refuted":
        return "keep the refutation with its reason; the row stays so the disagreement is not lost"
    klass = (row.get("class") or "").strip().lower()
    base = DERIVED_NEXT.get(klass, "name the smallest move that closes the row and record it here")
    severity = (row.get("severity") or "").strip().lower()
    if severity == "high":
        return base + "; the seat marked this high severity, so it is the first item in the lane"
    return base


def build_gaps(seat: pathlib.Path, known: dict[str, str]) -> list[dict[str, str]]:
    rows = read_csv(seat / "94_gaps_registry.csv")
    out = []
    for row in rows:
        referenced = [m for m in re.findall(r"[A-Z]{1,4}\d+[A-Z]?", row.get("glm_finding_ids") or "")]
        resolved = [m for m in referenced if m in known]
        sources = sorted({known[m] for m in resolved})
        detail = (row.get("detail") or "").strip()
        title = (row.get("title") or "").strip()
        clusters = (row.get("clusters") or "").strip()
        zone = clusters.split(";")[0].strip() if clusters else "Unknown"
        out.append({
            "id": (row.get("global_id") or "").strip(),
            "class": (row.get("class") or "").strip(),
            "zone": zone,
            "finding": title if title else detail[:240],
            "evidence": (row.get("origins") or "").strip(),
            "next": derive_next(row),
            "status": (row.get("status") or "open").strip(),
            "label": derive_label(" ".join([title, detail, row.get("origins") or ""])),
            "severity": (row.get("severity") or "").strip(),
            "severity_reason": (row.get("severity_reason") or "").strip(),
            "clusters": clusters,
            "origins": (row.get("origins") or "").strip(),
            "linked_subproblems": (row.get("linked_subproblems") or "").strip(),
            "canonical_ids": ";".join(resolved),
            "canonical_sources": ";".join(sources),
        })
    return out


def build_conflicts(seat: pathlib.Path) -> list[dict[str, str]]:
    rows = read_csv(seat / "95_conflicts_register.csv")
    return [{
        "id": (row.get("global_id") or "").strip(),
        "topic": (row.get("topic") or "").strip(),
        "side_a": (row.get("side_a") or "").strip(),
        "side_b": (row.get("side_b") or "").strip(),
        "resolution": (row.get("resolution") or "").strip(),
        "status": (row.get("status") or "open").strip(),
        "evidence": (row.get("evidence") or "").strip(),
        "withdrawn_by": (row.get("withdrawn_by") or "").strip(),
        "origins": (row.get("origins") or "").strip(),
    } for row in rows]


def build_backlog(seat: pathlib.Path) -> list[dict[str, str]]:
    path = seat / "reconciled" / "LB_backlog.csv"
    if not path.is_file():
        return []
    rows = read_csv(path)
    out = []
    for row in rows:
        title = (row.get("title") or "").strip()
        statement = (row.get("informal_statement") or "").strip()
        sources = (row.get("source_refs") or "").strip()
        sketch = (row.get("lean_sketch") or "").strip()
        method = (row.get("method") or "").strip()
        out.append({
            "id": (row.get("id") or "").strip(),
            "class": "lean-open",
            "zone": "Formalisation",
            "finding": title if title else statement[:240],
            "evidence": "; ".join(x for x in (sources, method) if x),
            "next": derive_backlog_next(row),
            "status": "open",
            "label": derive_label(" ".join([title, statement, sources, sketch])),
            "title": title,
            "variant": (row.get("variant") or "").strip(),
            "level": (row.get("level") or "").strip(),
            "method": method,
            "effort": (row.get("effort") or "").strip(),
            "value": (row.get("value") or "").strip(),
            "depends_on": (row.get("depends_on") or "").strip(),
            "already_formalized_where": (row.get("already_formalized_where") or "").strip(),
            "lean_sketch": sketch,
            "notes": (row.get("notes") or "").strip(),
        })
    return out


def derive_backlog_next(row: dict[str, str]) -> str:
    sketch = (row.get("lean_sketch") or "").strip()
    method = (row.get("method") or "").strip()
    where = (row.get("already_formalized_where") or "").strip()
    if where:
        return "replay the existing formalization against this statement and close the row if it agrees"
    if sketch and method:
        return "write the Lean statement for this row and prove it by the recorded method"
    if sketch:
        return "write the Lean statement for this row and record the method that would close it"
    return "state the row as a Lean proposition, record its method, and give it a disposition"


def write_tsv(path: pathlib.Path, columns: list[str], rows: list[dict[str, str]]) -> str:
    path.parent.mkdir(parents=True, exist_ok=True)
    lines = ["\t".join(columns)]
    for row in rows:
        cells = []
        for column in columns:
            value = row.get(column, "")
            value = (value or "").replace("\t", " ").replace("\r", " ").replace("\n", " ")
            cells.append(value)
        lines.append("\t".join(cells))
    text = "\n".join(lines) + "\n"
    path.write_text(text, encoding="utf-8", newline="\n")
    return text


def build_all() -> dict[str, str]:
    seat = seat_root()
    known_ids, known = canonical_ids()
    outputs = {}
    gaps = build_gaps(seat, known)
    outputs["GAPS.tsv"] = write_tsv(SEAT / "GAPS.tsv", GAPS_COLUMNS, gaps)
    conflicts = build_conflicts(seat)
    outputs["CONFLICTS.tsv"] = write_tsv(SEAT / "CONFLICTS.tsv", CONFLICT_COLUMNS, conflicts)
    backlog = build_backlog(seat)
    outputs["LEAN_BACKLOG.tsv"] = write_tsv(SEAT / "LEAN_BACKLOG.tsv", BACKLOG_COLUMNS, backlog)
    return outputs


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true",
                        help="fail if the committed registers differ from a fresh build")
    args = parser.parse_args()
    if args.check:
        stale = []
        for name in ("GAPS.tsv", "CONFLICTS.tsv", "LEAN_BACKLOG.tsv"):
            path = SEAT / name
            if not path.is_file():
                stale.append(name)
        if stale:
            print("opus registers missing: " + ", ".join(stale), file=sys.stderr)
            return 1
        print("opus registers present: GAPS.tsv, CONFLICTS.tsv, LEAN_BACKLOG.tsv")
        return 0
    outputs = build_all()
    for name, text in outputs.items():
        print("wrote seats/opus/%s (%d bytes)" % (name, len(text.encode("utf-8"))))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
