#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""LEAN WILLS - every register row must carry a disposition, and the portfolio of
those dispositions is generated, not hand-maintained.

The atlas is a list of open questions; a question with no stated next move is a
question nobody owns.  This script makes that failure mode impossible to ship:

  * it reads every register that records an open item - the findings and bounds
    registers, the certificate inventory, the Lean coverage table, the open Lean
    propositions, both SAT trace families, the issue sweep, the errata, the
    owner-only actions, the round-6 checklist, the paper-suite risk register,
    the conflict register, the Lean missing inventory, the recorded decisions,
    and the rows other lanes have proposed but not yet merged;
  * it refuses to run if any row's disposition is empty or a placeholder;
  * it writes LEAN_WILLS.md - the full ledger of id, kind, class, zone, status
    and the lean will - grouped by kind and summarised by leading verb.

Where a source belongs to another seat, this ledger assigns the disposition
rather than editing the file, so no seat's wording is overwritten.

Usage:
    python scripts/lean_wills.py            # write LEAN_WILLS.md, exit 1 on a gap
    python scripts/lean_wills.py --check    # do not write; exit 1 if stale or gapped
"""
from __future__ import annotations

import argparse
import csv
import json
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
OUT = ROOT / "LEAN_WILLS.md"

PLACEHOLDERS = {
    "", "-", "--", "n/a", "na", "none", "none.", "nothing", "tbd", "todo",
    "no next step", "no further action", "n/a (informational)", "informational",
    "not applicable", "closed", "done", "see above", "as above", "unknown",
    "\u2014", "\u2013", "tbd.",
}

VERBS = (
    "compute", "replay", "extend", "close", "retire", "document", "cross-check",
    "record", "keep", "leave", "confirm", "re-derive", "search", "fix", "build",
    "re-read", "watch", "repeat", "cite", "link", "measure", "test", "verify",
    "prove", "discharge", "state", "apply", "decide", "request", "wait",
    "replay", "finish", "write", "split", "spelling",
    "correct", "reduce", "address", "reconcile", "check", "resolve",
    # The imperatives the registers actually use. Without these the portfolio
    # counted a third of the ledger under "other" and could not be filtered by
    # the move a row asks for.
    "add", "merge", "locate", "retain", "use", "determine", "start", "quote",
    "label", "define", "preserve", "run", "compare", "replace", "relabel",
    "review", "formalize", "program", "map", "fit", "audit", "attribute",
    "rename", "supply", "solve", "derive", "note", "mark", "name", "order",
    "update", "publish", "deploy", "tag", "prefix", "number", "extract",
)


# ---------------------------------------------------------------------------
# Dispositions for sources this seat does not own.
# ---------------------------------------------------------------------------
_CERT_WILL = {
    "CUTOFF27_P54": "replay Cycle54.boundaries with lab/cutoff27-period54/kernel/replay.py and verify the five RUP traces.",
    "SAT312": "replay the 312 finite upper-bound certificates; prove that first-use numbering, DIMACS serialization and parsing preserve the typed clause semantics",
    "SA_R2": "keep as the round-2 Sherali-Adams dual witness; the cheap CI re-verifies the four committed JSON certificates",
}

# The open propositions of grok-dossier/lean-ci/proofs/GrokChallenges.lean.
# Each entry names the smallest move that closes it.
_CHALLENGE_WILL = {
    "Prop5_8": "prove the analytic claim that r_3(N)/r_m(N) tends to zero for every m at least 65 under the stated Raghavan hypothesis, or restate the row as a conditional statement",
    "Thm5_4": "state the finite certificate inequality as a decidable proposition and add a kernel checker for the ten-million-state certificates",
    "Cor54_strictness": "discharge the certificate hypotheses and the 45..210 window, or import the Python finite check as a trusted step",
    "Cor54_hyps_hold": "discharge the 13 certified lines and the bound r_3(211) at most 43 as Lean hypotheses",
    "Cor54_finite_window": "prove the finite comparison on 45 at most n at most 210 by decide, or import it as a computation",
    "Thm5_13": "Apply GrokU.grokU_not_below_half at 17. Use UFull and a positive index for a corrected target.",
    "beta4_27_eq": "Replay lab/cutoff27-34 and lean/Cutoff27Plateau.lean. The checked upper input gives 2/5, below 11/27.",
    "r3_212_in_window": "produce a checkable proof for r_3(212) in 43 or 44; both solvers returned UNKNOWN after four hours, so a proof-producing rerun needs a longer budget",
    "Erdos142_unconstrained": "retire the tautological form: it is not the intended problem, so the placeholder should be dropped in favour of the function-class version",
    "Erdos142_regularly_varying": "Use CountDoubling.frequent in docs/research/interrupted-audit/CountDoubling.lean. A ratio of one belongs to the density question.",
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


def _coverage_will(row: dict[str, str]) -> str:
    """A disposition for a Lean coverage row, derived from its status and note."""
    status = norm(row.get("status") or "")
    note = (row.get("note") or "").strip()
    tail = (". " + note) if note else ""
    if status.startswith("proved"):
        return ("keep as a kernel-checked witness and re-run the Lean CI job on every release" + tail)
    if status.startswith("partial"):
        return ("close the part the row leaves open, then re-run the Lean CI job" + tail)
    if status.startswith("decide"):
        return "keep the kernel decision and re-run it whenever the underlying table changes" + tail
    if status.startswith("statement"):
        return ("supply the proof, or state the missing input as an explicit hypothesis and record it as a conditional claim" + tail)
    if status.startswith("not formalizable"):
        return ("record why it is not formalizable now and revisit it if an exact certificate appears" + tail)
    return "review the row and record the next move" + tail


def _challenge_will(name: str, statement: str) -> str:
    """A disposition for an open Lean proposition, cited rather than rewritten."""
    if name in _CHALLENGE_WILL:
        return _CHALLENGE_WILL[name]
    return "prove the proposition as stated, or record the hypothesis it depends on and mark the claim conditional"


def _sweep_will(row: dict[str, str]) -> str:
    """A disposition for a sweep item, taken from the sweep's own next column."""
    nxt = (row.get("next") or "").strip()
    owner = (row.get("owner") or "").strip()
    status = norm(row.get("status") or "")
    if norm(nxt) not in PLACEHOLDERS:
        return nxt
    if status in ("fixed", "closed", "done", "accepted"):
        return "keep the record as closed and re-check it at the next sweep"
    if owner:
        return "hand the item to %s and record the outcome here" % owner
    return "name an owner for the item and record the next move"


def _errata_will(row: dict[str, str]) -> str:
    """A disposition for an erratum row, derived from its status and owner."""
    status = norm(row.get("status") or "")
    owner = (row.get("owner") or "").strip()
    note = (row.get("note") or "").strip()
    tail = (" The erratum reads: " + note) if note else ""
    if status.startswith("fixed"):
        return "keep the erratum closed and re-check it at the next sweep" + tail
    if status.startswith("handed off"):
        return ("the owning lane applies the residual and the register re-checks the edition" + tail)
    if status.startswith("not fixable"):
        return "keep the erratum recorded as not fixable with its reason, and cite it wherever the value appears" + tail
    if owner:
        return "the owning lane applies the residual and the register re-checks the edition" + tail
    return "name an owner for the residual and record the next move" + tail


def _owner_will(row: dict[str, str]) -> str:
    """A disposition for an owner-only action."""
    why = (row.get("why_alex_only") or "").strip()
    item = (row.get("item") or "").strip()
    return "wait on the owner: %s%s" % (item, (" - " + why) if why else "")


def _round6_will(row: dict[str, str]) -> str:
    """A disposition for a round-6 checklist line."""
    status = (row.get("status") or "").strip()
    action = (row.get("action") or "").strip()
    head = status.split("\u2014")[0].strip().lower()
    if head.startswith("done"):
        return "keep the record of the completed action and re-check it when the artefact it names changes"
    if head.startswith("blocked"):
        return ("unblock or record the reason as final: " + (status if status else action))
    if head.startswith("in progress"):
        return "finish the action and record the outcome here"
    if head.startswith("partial"):
        return "close the part of the action that is still open and record the outcome here"
    if head.startswith("not started"):
        return "start the action and record the outcome here"
    if head.startswith("deferred"):
        return "revisit when the deferring condition clears"
    return "record the next move for this checklist line"


def _risk_will(row: dict[str, str]) -> str:
    """A disposition for a paper-suite risk row, derived from its residual."""
    residual = (row.get("residual") or "").strip()
    risk = (row.get("risk") or "").strip()
    if residual in ("\u2014", "-", ""):
        return "keep as an accepted risk with no residual and re-check it if the mitigation changes"
    return "close the residual - %s - for the risk %s" % (residual, risk)


def _bound_will(row: dict[str, str]) -> str:
    """Tie a next check to the specific bound's evidence and its present status."""
    actions = {
        "proof-checked": "replay the cited proof and compare its hypotheses with this bound",
        "computer-assisted": "replay the finite computation and check which hypotheses extend the bound beyond the computed cases",
        "reported": "locate the exact source statement and check the quantifiers, constants and range",
        "paper-only": "check the paper's argument and identify the first lemma still needing a formal proof",
        "unverified": "check the source argument or record a counterexample before upgrading the claim",
        "retracted": "keep the row only as a withdrawn record; do not cite it as a bound",
        "derived": "re-derive the bound from its cited premises, including the direction of each inequality",
        "verified": "check the stated bound against its cited evidence when its source or scope changes",
    }
    action = actions.get(row.get("label"), "review the source and identify the evidence needed for this bound")
    return f"{action}. Source: {row['source']}"


def _conflict_will(row):
    """A disposition for a conflict row, taken from the conflict's own resolution.

    The conflict register states, for each disagreement between two claims, what
    the disagreement is and how it is settled.  A conflict that is still open
    keeps its recorded resolution as the move.
    """
    resolution = (row.get("resolution") or "").strip()
    status = norm(row.get("status") or "")
    kind = (row.get("type") or "").strip()
    if status in ("closed", "resolved", "fixed", "refuted"):
        return "keep the record of how this %s disagreement was settled and re-check it when either claim changes" % (kind or "scope")
    if resolution:
        return "apply the recorded resolution: %s" % resolution
    return "decide this %s disagreement between the two claims, record which claim holds and why" % (kind or "scope")


# The verb each class of seat gap asks for. Every disposition in this ledger
# opens with one, so a reader can filter the ledger by the move it requests.
_SEAT_GAP_VERB = {
    "bug": "fix",
    "error": "correct",
    "issue": "resolve",
    "problem": "reduce",
    "concern": "address",
    "conflict": "reconcile",
    "gap": "close",
    "hole": "prove",
    "blindspot": "check",
    "dilemma": "decide",
}


def _seat_gap_will(row):
    """A disposition for a gap the Opus seat recorded in its own register.

    The seat wrote its own next step for every row, and the ledger cites that
    step rather than restating it. The disposition opens with the verb the
    class asks for, so the ledger can be filtered by the move it requests.
    A row that links to a canonical identifier is already listed under the
    finding or bound kind, so the canonical link is named here instead of
    merging the two lanes away: AGENTS.md rule 4 keeps every gap, and a
    disagreement is never removed by deduplication.
    """
    nxt = (row.get("next") or "").strip()
    verb = _SEAT_GAP_VERB.get(norm(row.get("class") or ""), "resolve")
    if norm(nxt) in PLACEHOLDERS:
        disposition = verb + " this row and record the move in the seat's register"
    else:
        disposition = verb + " this row and apply the seat's step: " + nxt
    canonical = (row.get("canonical_ids") or "").strip()
    if canonical:
        disposition += " (the canonical register also carries this row as " + canonical + ")"
    return disposition


def _seat_conflict_will(row):
    """A disposition for a disagreement the Opus seat recorded."""
    resolution = (row.get("resolution") or "").strip()
    status = norm(row.get("status") or "")
    if status in ("resolved", "closed", "fixed"):
        return "keep both sides and the resolution, and re-check the row when either side changes"
    if resolution:
        return "apply the recorded resolution: " + resolution
    return "state the precise disagreement between the two sides and mark the row resolved only with evidence"


def _backlog_will(row):
    """A disposition for a Lean backlog row that carries a statement sketch."""
    nxt = (row.get("next") or "").strip()
    sketch = (row.get("lean_sketch") or "").strip()
    if norm(nxt) in PLACEHOLDERS:
        if sketch:
            return "write the Lean statement for this row and record the method that would close it"
        return "state the row as a Lean proposition, record its method, and give it a disposition"
    return nxt


def _missing_will(row):
    """Retain completed proofs while distinguishing explicit outstanding gaps."""
    gap = (row.get("gap") or "").strip()
    note = (row.get("note") or "").strip()
    covered = norm(row.get("in_coverage") or "")
    if covered == "no":
        return "add this statement to the Lean coverage table with its gap closed: %s" % (gap or "state the general claim")
    status = norm(row.get("lean_status") or "")
    if covered == "yes" and status in {"proved", "decide"} and norm(gap) in {"", "none", "-", "—"}:
        return _coverage_will({"status": status, "note": note})
    if gap and norm(gap) != "none":
        return "close the remaining gap for this statement: %s" % gap
    if note:
        return "close the remaining part of this statement: %s" % note
    return "record what remains open for this statement and who proves it"


def _resolution_will(row):
    """A disposition for a decision recorded in the resolutions register."""
    status = norm(row.get("status") or "")
    decision = (row.get("decision") or "").strip()
    if status == "decided":
        return "keep the decision and re-check it when the register it settles changes"
    if status == "handed off":
        return "the owning lane applies the decision and the register re-checks it: %s" % decision
    if status == "alex-only":
        return "wait on the owner: %s" % decision
    if status == "fixed":
        return "keep the record of the applied decision"
    return "record the decision for this item: %s" % (decision or "state which way the question is settled")


def _proposed_will(row):
    """A disposition for a proposed row that has not been merged yet."""
    resolution = (row.get("resolution") or "").strip()
    if resolution:
        return "apply the proposed resolution: %s" % resolution
    nxt = (row.get("next") or "").strip()
    if nxt:
        return "merge or retire this proposed row with its stated move: %s" % nxt
    return "merge or retire this proposed row, and record which"


def _proposed_finding_will(row):
    """A disposition for a finding proposed by another lane but not merged."""
    nxt = (row.get("next") or "").strip()
    if nxt:
        return "merge or retire this proposed finding with its stated move: %s" % nxt
    return "merge or retire this proposed finding, and record which"

def norm(value: str) -> str:
    return re.sub(r"\s+", " ", (value or "").strip().lower()).rstrip(".")


def read_rows(path: pathlib.Path, delimiter: str) -> list[dict[str, str]]:
    if not path.is_file():
        return []
    with path.open(encoding="utf-8", newline="") as fh:
        return list(csv.DictReader(fh, delimiter=delimiter))


def read_tsv_loose(path: pathlib.Path) -> list[dict[str, str]]:
    """Read a TSV whose rows may carry fewer columns than the header."""
    if not path.is_file():
        return []
    text = path.read_text(encoding="utf-8").replace("\r\n", "\n")
    lines = [ln for ln in text.split("\n") if ln.strip() and not ln.startswith("#")]
    if not lines:
        return []
    header = lines[0].split("\t")
    rows = []
    for ln in lines[1:]:
        parts = ln.split("\t")
        if len(parts) < len(header):
            parts = parts + [""] * (len(header) - len(parts))
        rows.append(dict(zip(header, parts[: len(header)])))
    return rows


def read_jsonl(path: pathlib.Path) -> list[dict]:
    if not path.is_file():
        return []
    out = []
    for line in path.read_text(encoding="utf-8").splitlines():
        if line.strip():
            try:
                out.append(json.loads(line))
            except ValueError:
                continue
    return out


CHALLENGE_RE = re.compile(r"^def\s+(\w+)\s*(?:\([^)]*\))?\s*:\s*Prop\b")


def challenge_rows() -> list[dict[str, str]]:
    """The open propositions of the Grok seat's challenge file, cited as they are."""
    path = ROOT / "grok-dossier" / "lean-ci" / "proofs" / "GrokChallenges.lean"
    if not path.is_file():
        return []
    rows = []
    source = path.read_text(encoding="utf-8")
    witnesses = dict(re.findall(r"^example : (\w+) := (\w+(?:\.\w+)+)$", source, re.M))
    for number, line in enumerate(source.splitlines(), 1):
        match = CHALLENGE_RE.match(line)
        if not match:
            continue
        name = match.group(1)
        witness = witnesses.get(name)
        correction = {
            "Thm5_13": ("refuted", "proof-checked"),
            "beta4_27_eq": ("refuted", "computer-assisted"),
            "Erdos142_regularly_varying": ("refuted", "derived"),
        }.get(name)
        rows.append({
            "id": name,
            "cls": "lean-correction" if correction else "lean-proof" if witness else "lean-open",
            "zone": "Formalisation",
            "status": correction[0] if correction else "fixed" if witness else "open",
            "label": correction[1] if correction else "proof-checked" if witness else "reported",
            "next": f"Replay {witness} against this proposition." if witness else _challenge_will(name, line),
            "src": "grok-dossier/lean-ci/proofs/GrokChallenges.lean:%d" % number,
        })
    return rows


ROUND6_ROW = re.compile(r"^\|\s*([A-E][0-9]+)\s*\|(.*)$")


def round6_rows() -> list[dict[str, str]]:
    """The round-6 checklist of the Grok seat, cited as it is written."""
    path = ROOT / "grok-dossier" / "ROUND6_PROGRESS.md"
    if not path.is_file():
        return []
    rows = []
    for line in path.read_text(encoding="utf-8").splitlines():
        match = ROUND6_ROW.match(line)
        if not match:
            continue
        cells = [c.strip() for c in match.group(2).split("|")]
        cells = [c for c in cells if c != ""]
        if len(cells) < 3:
            continue
        ident = match.group(1)
        rows.append({
            "id": ident,
            "cls": "checklist",
            "zone": "Round 6",
            "status": cells[2].split("\u2014")[0].strip(),
            "label": "reported",
            "next": _round6_will({"status": cells[2], "action": cells[1]}),
            "src": "grok-dossier/ROUND6_PROGRESS.md",
        })
    return rows


RISK_ROW = re.compile(r"^\|\s*(K[0-9]+)\s*\|(.*)$")


def risk_rows() -> list[dict[str, str]]:
    """The paper-suite risk register, cited as it is written."""
    path = ROOT / "papers" / "suite" / "p5" / "src" / "05_risks.md"
    if not path.is_file():
        return []
    rows = []
    for line in path.read_text(encoding="utf-8").splitlines():
        match = RISK_ROW.match(line)
        if not match:
            continue
        cells = [c.strip() for c in match.group(2).split("|")]
        if len(cells) < 5:
            continue
        rows.append({
            "id": match.group(1),
            "cls": "risk",
            "zone": "Papers",
            "status": cells[1],
            "label": "reported",
            "next": _risk_will({"risk": cells[0], "residual": cells[4]}),
            "src": "papers/suite/p5/src/05_risks.md",
        })
    return rows


def sat_trace_rows() -> list[dict[str, str]]:
    """The formally verified SAT traces, each with its own disposition."""
    rows = []
    for rec in read_jsonl(ROOT / "grok-dossier" / "lab" / "verified_sat" / "results.jsonl"):
        k = rec.get("k")
        n = rec.get("N")
        verdict = str(rec.get("cake_lpr") or "").strip()
        threshold = rec.get("threshold")
        claimed = rec.get("claimed_r")
        if k is None or n is None:
            continue
        if verdict == "s VERIFIED UNSAT":
            status = "verified"
            will = ("keep as the standing proof that no k-term progression-free subset of size %s exists in [1, %s]; "
                    "re-verify by replaying the chain from the recorded digests, and note that the CNF encoding, not the checker, is the trust boundary"
                    % (threshold, n))
        else:
            status = "unverified"
            will = ("re-run this instance and record the verdict; the checker reported %r, so nothing is claimed for it"
                    % verdict)
        rows.append({
            "id": "SAT-k%s-N%s" % (k, n),
            "cls": "sat-trace",
            "zone": "SAT",
            "status": status,
            "label": "proof-checked" if status == "verified" else "unverified",
            "next": will,
            "src": "grok-dossier/lab/verified_sat/results.jsonl",
        })
    for rec in read_jsonl(ROOT / "grok-dossier" / "certs" / "cyclic_k4_d22" / "results.jsonl"):
        period = rec.get("P")
        if period is None:
            continue
        verdict = str(rec.get("cake_lpr") or "").strip()
        if verdict == "s VERIFIED UNSAT":
            status = "verified"
            will = ("keep as the standing proof that no word of period %s beats the four-term cutoff-22 density; "
                    "re-verify from the recorded digests and keep the traces out of the tree because they are large" % period)
        else:
            status = "unverified"
            will = ("re-run this period and record the verdict; the checker reported %r, so nothing is claimed for it" % verdict)
        rows.append({
            "id": "CYC-K4-D22-P%s" % period,
            "cls": "sat-trace",
            "zone": "SAT",
            "status": status,
            "label": "proof-checked" if status == "verified" else "unverified",
            "next": will,
            "src": "grok-dossier/certs/cyclic_k4_d22/results.jsonl",
        })
    return rows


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

    for row in read_tsv_loose(ROOT / "grok-dossier" / "lean-coverage" / "coverage.tsv"):
        ident = (row.get("id") or "").strip()
        if not ident:
            continue
        nxt = _coverage_will(row)
        rows.append({"id": ident, "kind": "lean-coverage",
                     "cls": "lean", "zone": row.get("source") or "",
                     "status": row.get("status") or "",
                     "label": "proof-checked" if norm(row.get("status") or "").startswith("proved") else "reported",
                     "next": nxt})
        if norm(nxt) in PLACEHOLDERS:
            gaps.append("lean-coverage:%s" % ident)

    for row in challenge_rows():
        rows.append({"id": row["id"], "kind": "lean-challenge", "cls": row["cls"],
                     "zone": row["zone"], "status": row["status"], "label": row["label"],
                     "next": row["next"]})
        if norm(row["next"]) in PLACEHOLDERS:
            gaps.append("lean-challenge:%s" % row["id"])

    for row in sat_trace_rows():
        rows.append({"id": row["id"], "kind": "sat-trace", "cls": row["cls"],
                     "zone": row["zone"], "status": row["status"], "label": row["label"],
                     "next": row["next"]})
        if norm(row["next"]) in PLACEHOLDERS:
            gaps.append("sat-trace:%s" % row["id"])

    for row in read_tsv_loose(ROOT / "grok-dossier" / "open_issues_sweep.tsv"):
        ident = (row.get("id") or "").strip()
        if not ident:
            continue
        nxt = _sweep_will(row)
        rows.append({"id": ident, "kind": "sweep", "cls": row.get("class") or "",
                     "zone": row.get("owner") or "", "status": row.get("status") or "",
                     "label": row.get("label") or "", "next": nxt})
        if norm(nxt) in PLACEHOLDERS:
            gaps.append("sweep:%s" % ident)

    for row in read_tsv_loose(ROOT / "grok-dossier" / "errata_status.tsv"):
        ident = (row.get("id") or "").strip()
        if not ident:
            continue
        nxt = _errata_will(row)
        rows.append({"id": ident, "kind": "errata", "cls": "error",
                     "zone": row.get("owner") or "", "status": row.get("status") or "",
                     "label": "reported", "next": nxt})
        if norm(nxt) in PLACEHOLDERS:
            gaps.append("errata:%s" % ident)

    for row in read_tsv_loose(ROOT / "grok-dossier" / "alex_only.tsv"):
        ident = (row.get("id") or "").strip()
        if not ident:
            continue
        nxt = _owner_will(row)
        rows.append({"id": ident, "kind": "owner-action", "cls": "concern",
                     "zone": "Owner", "status": "open", "label": "reported", "next": nxt})
        if norm(nxt) in PLACEHOLDERS:
            gaps.append("owner-action:%s" % ident)

    for row in read_tsv_loose(ROOT / "seats" / "CONFLICTS.tsv"):
        ident = (row.get("id") or "").strip()
        if not ident:
            continue
        nxt = _conflict_will(row)
        rows.append({"id": ident, "kind": "conflict", "cls": "conflict",
                     "zone": row.get("type") or "", "status": row.get("status") or "",
                     "label": row.get("type") or "", "next": nxt})
        if norm(nxt) in PLACEHOLDERS:
            gaps.append("conflict:%s" % ident)

    for row in read_tsv_loose(ROOT / "grok-dossier" / "lean-coverage" / "missing_inventory.tsv"):
        ident = (row.get("id") or "").strip()
        if not ident:
            continue
        nxt = _missing_will(row)
        rows.append({"id": ident, "kind": "lean-missing", "cls": "gap",
                     "zone": row.get("source") or "", "status": row.get("lean_status") or "",
                     "label": row.get("formalizable") or "", "next": nxt})
        if norm(nxt) in PLACEHOLDERS:
            gaps.append("lean-missing:%s" % ident)

    for row in read_tsv_loose(ROOT / "grok-dossier" / "resolutions.tsv"):
        ident = (row.get("id") or "").strip()
        if not ident:
            continue
        nxt = _resolution_will(row)
        rows.append({"id": ident, "kind": "resolution", "cls": "concern",
                     "zone": row.get("part") or "", "status": row.get("status") or "",
                     "label": "reported", "next": nxt})
        if norm(nxt) in PLACEHOLDERS:
            gaps.append("resolution:%s" % ident)

    for row in read_tsv_loose(ROOT / "grok-dossier" / "CONFLICTS_PROPOSED.tsv"):
        ident = (row.get("id") or "").strip()
        if not ident:
            continue
        nxt = _proposed_will(row)
        rows.append({"id": ident, "kind": "conflict-proposed", "cls": "conflict",
                     "zone": row.get("type") or "", "status": row.get("status") or "",
                     "label": row.get("type") or "", "next": nxt})
        if norm(nxt) in PLACEHOLDERS:
            gaps.append("conflict-proposed:%s" % ident)

    for row in read_tsv_loose(ROOT / "grok-dossier" / "FINDINGS_PROPOSED.tsv"):
        ident = (row.get("id") or "").strip()
        if not ident:
            continue
        nxt = _proposed_finding_will(row)
        rows.append({"id": ident, "kind": "finding-proposed", "cls": row.get("class") or "",
                     "zone": row.get("zone") or "", "status": row.get("status") or "",
                     "label": row.get("label") or "", "next": nxt})
        if norm(nxt) in PLACEHOLDERS:
            gaps.append("finding-proposed:%s" % ident)

    for row in round6_rows():
        rows.append({"id": row["id"], "kind": "round6", "cls": row["cls"],
                     "zone": row["zone"], "status": row["status"], "label": row["label"],
                     "next": row["next"]})
        if norm(row["next"]) in PLACEHOLDERS:
            gaps.append("round6:%s" % row["id"])

    for row in risk_rows():
        rows.append({"id": row["id"], "kind": "paper-risk", "cls": row["cls"],
                     "zone": row["zone"], "status": row["status"], "label": row["label"],
                     "next": row["next"]})
        if norm(row["next"]) in PLACEHOLDERS:
            gaps.append("paper-risk:%s" % row["id"])

    # The Opus seat keeps its own evidence in its own folder. The projection
    # in scripts/opus_register.py puts it in the canonical schema so that each
    # of its rows carries a disposition here too.
    for row in read_tsv_loose(ROOT / "seats" / "opus" / "GAPS.tsv"):
        ident = (row.get("id") or "").strip()
        if not ident:
            continue
        nxt = _seat_gap_will(row)
        if ident in {"E142-G-0598", "E142-G-1062"}:
            # Preserve the recorded seat status. Point readers to the later resolution.
            nxt = ("cite SP35F2 for existential divergence and PG35F1 for the prefix alternative. "
                   "Determine whether the gap diverges for k = 3. The original seat status is historical.")
        rows.append({"id": ident, "kind": "seat-gap",
                     "cls": row.get("class") or "",
                     "zone": row.get("zone") or "",
                     "status": row.get("status") or "",
                     "label": row.get("label") or "",
                     "next": nxt})
        if norm(nxt) in PLACEHOLDERS:
            gaps.append("seat-gap:%s" % ident)

    for row in read_tsv_loose(ROOT / "seats" / "opus" / "CONFLICTS.tsv"):
        ident = (row.get("id") or "").strip()
        if not ident:
            continue
        nxt = _seat_conflict_will(row)
        rows.append({"id": ident, "kind": "seat-conflict", "cls": "conflict",
                     "zone": row.get("topic") or "",
                     "status": row.get("status") or "",
                     "label": "reported", "next": nxt})
        if norm(nxt) in PLACEHOLDERS:
            gaps.append("seat-conflict:%s" % ident)

    for row in read_tsv_loose(ROOT / "seats" / "opus" / "LEAN_BACKLOG.tsv"):
        ident = (row.get("id") or "").strip()
        if not ident:
            continue
        nxt = _backlog_will(row)
        rows.append({"id": ident, "kind": "lean-backlog",
                     "cls": row.get("class") or "lean-open",
                     "zone": row.get("zone") or "Formalisation",
                     "status": row.get("status") or "open",
                     "label": row.get("label") or "reported", "next": nxt})
        if norm(nxt) in PLACEHOLDERS:
            gaps.append("lean-backlog:%s" % ident)

    sources = {
        "finding": "FINDINGS.tsv",
        "seat-gap": "seats/opus/GAPS.tsv",
        "seat-conflict": "seats/opus/CONFLICTS.tsv",
        "lean-backlog": "seats/opus/LEAN_BACKLOG.tsv",
        "bound": "BOUND_ZOO.csv",
        "certificate": "grok-dossier/certs/inventory.tsv",
        "lean-coverage": "grok-dossier/lean-coverage/coverage.tsv",
        "lean-challenge": "grok-dossier/lean-ci/proofs/GrokChallenges.lean",
        "sat-trace": "grok-dossier/lab/verified_sat/results.jsonl",
        "sweep": "grok-dossier/open_issues_sweep.tsv",
        "errata": "grok-dossier/errata_status.tsv",
        "owner-action": "grok-dossier/alex_only.tsv",
        "round6": "grok-dossier/ROUND6_PROGRESS.md",
        "paper-risk": "papers/suite/p5/src/05_risks.md",
        "conflict": "seats/CONFLICTS.tsv",
        "lean-missing": "grok-dossier/lean-coverage/missing_inventory.tsv",
        "resolution": "grok-dossier/resolutions.tsv",
        "conflict-proposed": "grok-dossier/CONFLICTS_PROPOSED.tsv",
        "finding-proposed": "grok-dossier/FINDINGS_PROPOSED.tsv",

    }
    for row in rows:
        row.setdefault("src", sources.get(row["kind"], ""))
    return rows, gaps


def collisions(rows: list[dict[str, str]]) -> list[tuple[str, list[str]]]:
    """Identifiers that two registers use for two different items."""
    kinds: dict[str, list[str]] = {}
    for row in rows:
        kinds.setdefault(row["id"], []).append(row["kind"])
    return [(ident, sorted(set(ks))) for ident, ks in sorted(kinds.items()) if len(set(ks)) > 1]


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
    out.append("Generated by `scripts/lean_wills.py` from the registers. Do not edit by hand.")
    out.append("")
    out.append("Every row of every register that records an open item carries a disposition: the")
    out.append("`next` column is the row's LEAN WILL - the smallest concrete move that would close")
    out.append("it, sharpen it, or retire it. A row without one is a question nobody owns, and")
    out.append("the generator refuses to emit a register in that state.")
    out.append("")
    out.append("Where a source belongs to another seat the ledger assigns the disposition")
    out.append("rather than editing the file, so no seat's wording is overwritten.")
    out.append("")
    out.append("The seat-gap, seat-conflict and lean-backlog sections carry the Opus seat's")
    out.append("own registers, projected into the canonical schema by")
    out.append("scripts/opus_register.py. The seat's evidence stays in its own folder;")
    out.append("only the projection is read here. A seat-gap row that the canonical")
    out.append("register also carries names that identifier, so the two lanes stay visible")
    out.append("side by side instead of one being merged away.")
    out.append("")
    by_kind: dict[str, list[dict[str, str]]] = {}
    for row in rows:
        by_kind.setdefault(row["kind"], []).append(row)
    for kind in sorted(by_kind):
        items = by_kind[kind]
        heading = f"## {kind} - {len(items)} rows"
        if kind == "finding":
            open_rows = sum(row["status"] == "open" for row in items)
            heading += f", {open_rows} marked open"
        out.append(heading)
        out.append("")
        out.append("| id | class | zone | status | label | source | lean will |")
        out.append("|---|---|---|---|---|---|---|")
        for row in sorted(items, key=lambda r: (r["cls"], r["id"])):
            nxt = (row["next"] or "").replace("|", "\\|")
            out.append("| %s | %s | %s | %s | %s | %s | %s |" % (
                row["id"], row["cls"], row["zone"], row["status"], row["label"],
                row.get("src") or "", nxt))
        out.append("")
    clash = collisions(rows)
    out.append("## Identifier collisions")
    out.append("")
    out.append("Two registers may use the same identifier for two different items. Each row")
    out.append("keeps the identifier its own register gave it, so the row above stays")
    out.append("greppable in its source, and the collisions are listed here so that a reader")
    out.append("who resolves an identifier across registers cannot be misled. The ledger")
    out.append("keys its rows on the pair of kind and identifier.")
    out.append("")
    out.append("| id | kinds |")
    out.append("|---|---|")
    for ident, ks in clash:
        out.append("| %s | %s |" % (ident, ", ".join(ks)))
    out.append("")
    out.append("Colliding identifiers: **%d**." % len(clash))
    out.append("")
    verbs: dict[str, int] = {}
    for row in rows:
        verb = verb_of(row["next"])
        verbs[verb] = verbs.get(verb, 0) + 1
    out.append("## Portfolio of lean wills")
    out.append("")
    out.append("| leading verb | rows |")
    out.append("|---|---:|")
    for verb, count in sorted(verbs.items(), key=lambda item: (-item[1], item[0])):
        out.append("| %s | %d |" % (verb, count))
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
