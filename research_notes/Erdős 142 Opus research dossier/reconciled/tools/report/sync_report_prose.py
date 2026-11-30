#!/usr/bin/env python3
# AI-assisted working document, not peer-reviewed.
# Prepared for the user by claude-opus-5-5 (finalize pass, register, digest and report synchronizer), 2026-11-30 PT.
"""Re-synchronise the prose of the Erd\u0151s #142 report with the registers after the finalize pass.

Every number written into the report is computed here from the registers (read
only); every replacement is anchored on text that must occur exactly once, and a
replacement that is already present is skipped, so the script is idempotent.
The generated tables (<!-- BEGIN GEN:x --> blocks) are NOT touched here; run
fill_tables.py afterwards, then check_tables.py and assert_numbers.py.

Revised by claude-opus-5-5 (finalize pass, finalize fixer), 2026-11-30 PT: four
passages that this script wrote were later rewritten by
reconciled/tools/finalize_verifier_fixes.py (the author line, and verifier
findings FV-01, FV-05 and FV-07). Such an edit is now logged as "superseded" when neither its anchor nor its
replacement is present but the later wording is (SUPERSEDED below), instead of
stopping the run. Nothing else changed.

Usage (defaults resolve from this file's location):
  py -3.12 -I -B sync_report_prose.py --dry-run
  py -3.12 -I -B sync_report_prose.py --apply
"""
import argparse
import collections
import csv
import hashlib
import json
import re
import sys
from pathlib import Path

csv.field_size_limit(10**9)
sys.stdout.reconfigure(encoding="utf-8")

HERE = Path(__file__).resolve()
NOTES = HERE.parents[3]
ROOT = HERE.parents[5]
REC = NOTES / "reconciled"
REPORT = ROOT / "reports" / "Erd\u0151s 142 Opus research dossier.md"
LOG = HERE.parent / "sync_report_prose_log.json"
TAG = "Finalize pass 2026-11-30 PT"
FIN = "finalize-pass"
BANNER = "AI-assisted working document, not peer-reviewed."
AUTHOR = ("Prepared for the user by claude-opus-5-5 (finalize pass, register, digest and report "
          "synchronizer), 2026-11-30 PT.")


def rd(p):
    with open(p, encoding="utf-8", newline="") as fh:
        return list(csv.DictReader(fh))


def fmt(n):
    return f"{n:,}"


def values():
    claims = rd(NOTES / "93_claims_ledger.csv")
    gaps = rd(NOTES / "94_gaps_registry.csv")
    conf = rd(NOTES / "95_conflicts_register.csv")
    ml = rd(NOTES / "92_merge_log.csv")
    raw_claims = {p.name: rd(p) for p in REC.glob("*_claims.csv")}
    raw_gaps = sum(len(rd(p)) for p in REC.glob("*_gaps.csv"))
    vst = collections.Counter(r["verify_status"] for r in claims)
    gst = collections.Counter(r["status"] for r in gaps)
    cst = collections.Counter(r["status"] for r in conf)
    fin_c = [r for r in claims if r["clusters"] == FIN]
    fin_g = [r for r in gaps if r["clusters"] == FIN]
    b5 = next(r["global_id"] for r in fin_c if r["dedup_key"].startswith("DENSITY|k=5|beta_5(D=6)"))
    oeis = next(r["global_id"] for r in fin_c if r["dedup_key"].startswith("SOURCE|k=-|licence|OEIS"))
    g_paths = next(r["global_id"] for r in fin_g if "(QA-B-12)" in r["title"])
    g_ident = next(r["global_id"] for r in fin_g if r["title"].startswith("Inferred real identity"))
    reclass = sum(1 for r in gaps if f"[{TAG}: class " in r["detail"])
    status = sum(1 for r in gaps if re.search(r"\[" + re.escape(TAG) + r": status \w+ -> ", r["detail"]))
    adopted = [r for r in ml if r["decision"].strip().lower().startswith("adopted")]
    adopted_new = [r for r in adopted if r["verdict"] == "new-to-us"]
    fv = raw_claims["FV_claims.csv"]
    fv_share = round(100 * sum(1 for r in fv if r["verify_status"] in ("corrected", "refuted")) / len(fv), 1)
    n90 = sum(1 for r in conf for o in r["origins"].split(";") if o.strip().startswith("90-"))
    nm1 = sum(1 for r in conf for o in r["origins"].split(";") if o.strip().startswith("M1-"))
    raw_conf = sum(len(rd(p)) for p in REC.glob("*_conflicts.csv"))
    return {
        "raw_claims": sum(len(v) for v in raw_claims.values()), "n_claims": len(claims), "n_fin_c": len(fin_c),
        "merge_claims": len(claims) - len(fin_c), "conf": vst["confirmed"], "corr": vst["corrected"],
        "ref": vst["refuted"], "unv": vst["unverified"], "nc": vst["not-checked"],
        "unv_nc": vst["unverified"] + vst["not-checked"], "conf_in": raw_conf + n90 + nm1, "n_conf": len(conf),
        "open_conf": cst["open"], "raw_gaps": raw_gaps, "n_gaps": len(gaps), "n_fin_g": len(fin_g),
        "merge_gaps": len(gaps) - len(fin_g), "open_g": gst["open"], "unk_g": gst["unknown"],
        "openunk": gst["open"] + gst["unknown"], "high": sum(1 for r in gaps if r["severity"] == "high"),
        "reclass": reclass, "status": status, "b5": b5, "oeis": oeis, "g_paths": g_paths, "g_ident": g_ident,
        "adopted": len(adopted), "unl": sum(1 for r in adopted if not r["global_claim_id"].strip()),
        "adopted_new": len(adopted_new), "unl_new": sum(1 for r in adopted_new if not r["global_claim_id"].strip()),
        "fv": fv_share,
    }


ML_LINK = "[92_merge_log.csv](<../research_notes/Erd\u0151s 142 Opus research dossier/92_merge_log.csv>)"

# Edits whose passage a later pass rewrote: anchor start -> text that marks the later wording
# (reconciled/tools/finalize_verifier_fixes.py: the author line and verifier findings FV-07, FV-05 and FV-01).
SUPERSEDED = {
    "Prepared for the user by claude-opus-5-5 (workflow 2, report writer; QA findings applied by the workflow-2 "
    "QA fixer), 2026-11-30 PT.":
        "final verification findings applied by the finalize fixer), 2026-11-30 PT.",
    "Two uncorrected errors that a report writer would be likely to reuse":
        "(C19 itself is workflow task text and still says 52,406)",
    "lowest for the formal-variants note (2.3%) and the plateau note (0%)":
        "and, at 0%, the plateau note, note 97's own rows and the post-snapshot delta",
    "(no registry row lists all of them yet)":
        "They match the repository's `*.log` ignore rule, are untracked and appear in no commit",
}


def edits(v):
    """(kind, anchor, replacement or text). kinds: 'sub' (old -> new, old occurs once), 'line' (replace the whole
    line that starts with anchor), 'tail' (replace from anchor to the end of its line), 'after' (insert text after
    anchor), 'para' (insert or replace a paragraph line after the line starting with anchor)."""
    E = []
    E.append(("sub",
              "Prepared for the user by claude-opus-5-5 (workflow 2, report writer; QA findings applied by the workflow-2 "
              "QA fixer), 2026-11-30 PT.",
              "Prepared for the user by claude-opus-5-5 (workflow 2, report writer; QA findings applied by the workflow-2 "
              "QA fixer; registers and generated tables re-synchronised by the finalize pass), 2026-11-30 PT."))
    E.append(("sub",
              "1,870 claim rows became 1,717 global claims (28 refuted; 360 unverified or not checked), 837 conflict rows "
              "became 569 conflicts (65 still open), 1,943 gap rows became a 1,762-row registry (1,237 open and 13 of "
              "unknown status, 85 high severity)",
              f"{fmt(v['raw_claims'])} claim rows became {fmt(v['merge_claims'])} global claims ({fmt(v['n_claims'])} "
              f"ledger rows after the finalize pass; {v['ref']} refuted; {v['unv_nc']} unverified or not checked), "
              f"{fmt(v['conf_in'])} conflict rows became {v['n_conf']} conflicts ({v['open_conf']} still open), "
              f"{fmt(v['raw_gaps'])} gap rows became a {fmt(v['merge_gaps'])}-row registry ({fmt(v['n_gaps'])} rows "
              f"after the finalize pass; {fmt(v['open_g'])} open and {v['unk_g']} of unknown status, {v['high']} high "
              "severity)"))
    E.append(("sub",
              "of 1,717 merged claims, 1,029 are confirmed, 300 corrected, 28 refuted, 91 unverified and 269 not checked",
              f"of the {fmt(v['n_claims'])} claims in the ledger ({fmt(v['merge_claims'])} merged and {v['n_fin_c']} added "
              f"in the finalize pass), {fmt(v['conf'])} are confirmed, {v['corr']} corrected, {v['ref']} refuted, "
              f"{v['unv']} unverified and {v['nc']} not checked"))
    E.append(("sub", "recorded only in merge-log row XMC-C-046, with no claims-ledger row)",
              f"claims-ledger row {v['b5']}, added in the finalize pass from merge-log row XMC-C-046)"))
    E.append(("sub", "## 13. Errors, contradictions and refutations: 569 merged conflicts, 65 still open",
              f"## 13. Errors, contradictions and refutations: {v['n_conf']} merged conflicts, {v['open_conf']} still open"))
    E.append(("sub",
              "| E142-X-286 vs E142-X-470 | Rankin's publication year | 1961 by the publisher's page (E142-X-286, "
              "resolved); a duplicate row E142-X-470 was kept apart and still says \"open\": **an inconsistency inside "
              "the register** | resolved in substance |",
              "| E142-X-286 vs E142-X-470 | Rankin's publication year | 1961 by the publisher's page (E142-X-286, "
              "resolved); the duplicate row E142-X-470, kept apart by the merge, said \"open\" until the finalize pass "
              "closed it as resolved by E142-X-286 | resolved |"))
    E.append(("line", "The registers are honest about their own residue, and the report must be too.",
              "The registers are honest about their own residue, and the report must be too. Workflow 2 corrected but, by "
              "rule, did not edit the source notes; the finalize pass of 30 November then closed most of the residue this "
              "section used to list, keeping every row and adding dated notes: note 23 now carries a dated correction next "
              "to each j \u2264 2048 (gap E142-G-0024, fixed); every register statement of 52,406 now carries its window "
              "qualifier, so only cross-cutting resolution C19 itself, which is workflow task text rather than a project "
              "file, still quotes it bare (E142-G-0023, fixed); note 25's rows and text that called the grammar patch too "
              "weak are closed as refuted or resolved (SY-G-001); the Kelley\u2013Meka row that said \"proof-checked\" now says "
              "\"verified\" (SY-G-003); the six cluster files' stale rows on the 8/27 plateau, the D = 19 optimum and "
              "\u03b2\u2085(6) carry dated statuses (SY-G-033); and the two Rankin rows agree (E142-X-470 resolved by E142-X-286). "
              "Still open: the reconcilers map the other models' label vocabulary differently (SY-G-004). *QA note of 30 "
              "November (stale open rows): resolved in the finalize pass; E142-X-419 is resolved by E142-C-1471 and "
              "E142-X-460 by E142-X-100, gap E142-G-0862 is fixed and E142-G-0674 stays open with a dated note (both "
              f"partly superseded by note 26b \u00a71.5), so {v['open_conf']} conflicts remain open.* Critique 90's bottom line, "
              "\"two ledgers are wrong to say 1/12\", was correct about the v2 abstract but has been misread as a claim "
              "about the refereed exponent; the refereed exponent is 1/12. None of these residues changes a mathematical "
              "conclusion of this report, which uses the corrected values throughout."))
    E.append(("sub", "The 65 open conflicts, generated from the CSV;",
              f"The {v['open_conf']} open conflicts, generated from the CSV;"))
    E.append(("after",
              "44 merged groups were split again because their rows disagreed on tag, qualifier or status, each split "
              "recorded as a conflict.",
              f" The finalize pass of 30 November added {v['n_fin_c']} ledger rows for adopted facts that this report "
              f"states ({v['b5']} and {v['oeis']})."))
    E.append(("sub", "recorded in merge-log rows only, with no claims-ledger row)",
              f"claims-ledger row {v['oeis']}, added in the finalize pass; register E142-X-383)"))
    E.append(("tail", "**QA note (30 November).** Facts adopted from other teams",
              f"*QA note of 30 November (adopted facts traceable only through the merge log): resolved in the finalize "
              f"pass for the two facts it named, \u03b2\u2085(6) = 11/17 and the OEIS licence, which now have ledger rows {v['b5']} "
              f"and {v['oeis']}; the merge-log rows themselves were not re-linked, so {fmt(v['unl'])} of the "
              f"{fmt(v['adopted'])} adopted map rows, and {v['unl_new']} of the {v['adopted_new']} adopted \"new-to-us\" "
              f"rows, still carry no global claim ID in {ML_LINK}.*"))
    E.append(("sub", "| \u03b2\u2085(6) = 11/17 | XMC check A (merge-log XMC-C-046 only; no ledger row) |",
              f"| \u03b2\u2085(6) = 11/17 | {v['b5']} (XMC check A; merge-log XMC-C-046) |"))
    E.append(("sub", "| OEIS data are CC BY-SA 4.0 | glm-a check (merge-log only; no ledger row) |",
              f"| OEIS data are CC BY-SA 4.0 | {v['oeis']} (glm-a check; register E142-X-383) |"))
    E.append(("sub", "| the grammar-patched statement is vacuous | glm-a, note 97 |",
              "| the grammar-patched statement is vacuous | E142-C-0644 (note 97; glm-a) |"))
    E.append(("sub", "## 15. Gaps, holes and blindspots: 1,762 registered rows, 1,250 open or unknown, 85 high severity",
              f"## 15. Gaps, holes and blindspots: {fmt(v['n_gaps'])} registered rows, {fmt(v['openunk'])} open or "
              f"unknown, {v['high']} high severity"))
    E.append(("after", "14 statuses were updated from later evidence (notes 25, 27 and 97) with the old status kept in the row;",
              f" the finalize pass of 30 November reclassified {v['reclass']} rows, updated {v['status']} statuses and "
              f"added {v['n_fin_g']} rows ({fmt(v['n_gaps'])} rows in all), each with a dated note in the row;"))
    E.append(("sub", "### 15.1 The 85 high-severity rows", f"### 15.1 The {v['high']} high-severity rows"))
    E.append(("sub",
              "Two uncorrected errors that a report writer would be likely to reuse are also high: note 23's j \u2264 2048 and "
              "resolution C19's 52,406; this report uses 4096 and 51,219.",
              "Two errors that a report writer would have been likely to reuse, note 23's j \u2264 2048 and resolution C19's "
              "52,406, were high until the finalize pass corrected them in place and closed their rows (E142-G-0024, "
              "E142-G-0023); this report uses 4096 and 51,219."))
    E.append(("line", "**QA note (30 November): five rows are misclassified as bugs.**",
              "*QA note of 30 November (five rows misclassified as bugs): resolved in the finalize pass, which reclassified "
              "E142-G-0001, E142-G-0005 and E142-G-0013 as errors and E142-G-0012 and E142-G-0015 as issues, each with a "
              "dated note that keeps the origin's class (QA-A-21, QA-B-25); the class table above and the high-severity "
              "table below are regenerated from the CSV.*"))
    E.append(("sub", "lowest for the formal-variants note (2.3%) and the plateau note (0%)",
              f"lowest for the formal-variants note ({v['fv']}%, after the finalize pass closed FV-C-036 as refuted) and "
              "the plateau note (0%)"))
    E.append(("sub", "QA reviewer B's privacy scan of 119 workflow-2 files;",
              f"QA reviewer B's privacy scan of 119 workflow-2 files; the finalize privacy pass of the workflow-1 files "
              f"(registry {v['g_paths']}, {v['g_ident']});"))
    E.append(("sub", "(no registry row lists all of them yet)",
              f"(registry row {v['g_paths']} since the finalize pass; on 30 November the finalize privacy pass replaced "
              "these paths in every prose file and left only the three raw logs unchanged, because manifests pin their "
              "hashes)"))
    E.append(("sub", "(the unredacted lines remain in the repository history and in out-of-scope notes and ledgers)",
              f"(the unredacted lines remain in the repository history; the out-of-scope notes and ledgers were redacted "
              f"by the finalize privacy pass on 30 November, registry {v['g_ident']})"))
    E.append(("after", "a re-run of `fill_tables.py` would undo this unless the generator escapes Markdown characters.",
              " *Resolved in the finalize pass (30 November): the generator, now preserved in the project, escapes "
              "asterisks and was re-run on the final registers, and the assertion script was re-run (next paragraph).*"))
    E.append(("para", "**QA pass (30 November 2026 PT).**",
              "**Finalize pass (30 November 2026 PT).** A finalize pass (claude-opus-5-5) applied the register edits that "
              "the QA pass had left for the next pass and re-synchronised this report. The four report scripts were copied "
              "from the ephemeral scratchpad into `research_notes/Erd\u0151s 142 Opus research dossier/reconciled/tools/report/`, "
              "with their default paths resolved from the script location and `fill_tables.py` now escaping asterisks; "
              "the table above gives their current hashes, and 99_qa_audit.md records the hashes of the scratchpad "
              "originals. `reconciled/tools/finalize_registers.py` reclassified five gap rows, updated statuses in the gap "
              "and conflict registers, added two gap rows and two ledger rows, closed the stale cluster rows, qualified "
              "every register statement of 52,406 and regenerated the counts and tables of notes 93, 94 and 95; "
              "`reconciled/tools/finalize_text.py` added dated inline corrections to notes 23, 25 and 97, to three "
              "cluster digests and to two rows of note 92's consensus table; both keep JSON logs next to them. `reconciled/tools/report/sync_report_prose.py` then "
              "updated the prose counts and the passages listed in 99_qa_audit.md \u00a77, `fill_tables.py` re-filled the "
              "generated tables, and `check_tables.py` and `assert_numbers.py`, adapted to the new counts, were re-run; "
              "their outputs are kept in 99_qa_audit.md \u00a77. A separate finalize privacy pass scrubbed absolute paths and "
              f"the inferred identity from the workflow-1 files (registry {v['g_paths']} and {v['g_ident']})."))
    return E


def apply(text, E):
    lines = text.split("\n")
    log = []
    for kind, anchor, new in E:
        joined = "\n".join(lines)
        if kind == "sub":
            if new in joined:
                log.append((kind, anchor[:60], "present"))
                continue
            later = next((m for a, m in SUPERSEDED.items() if anchor.startswith(a)), None)
            if later and later in joined and anchor not in joined:
                log.append((kind, anchor[:60], "superseded"))
                continue
            if joined.count(anchor) != 1:
                sys.exit(f"anchor occurs {joined.count(anchor)} times: {anchor[:90]!r}")
            joined = joined.replace(anchor, new)
            lines = joined.split("\n")
            log.append((kind, anchor[:60], "applied"))
        elif kind in ("line", "tail"):
            idx = [i for i, ln in enumerate(lines) if (ln.startswith(anchor) if kind == "line" else anchor in ln)]
            done = [i for i, ln in enumerate(lines) if new in ln]
            if done:
                log.append((kind, anchor[:60], "present"))
                continue
            if len(idx) != 1:
                sys.exit(f"{kind} anchor matches {len(idx)} lines: {anchor[:90]!r}")
            i = idx[0]
            lines[i] = new if kind == "line" else lines[i][:lines[i].index(anchor)] + new
            log.append((kind, anchor[:60], "applied"))
        elif kind == "after":
            if (anchor + new) in joined:
                log.append((kind, anchor[:60], "present"))
                continue
            if joined.count(anchor) != 1:
                sys.exit(f"anchor occurs {joined.count(anchor)} times: {anchor[:90]!r}")
            joined = joined.replace(anchor, anchor + new)
            lines = joined.split("\n")
            log.append((kind, anchor[:60], "applied"))
        elif kind == "para":
            head = new.split("**")[1]
            idx = [i for i, ln in enumerate(lines) if ln.startswith(anchor)]
            if len(idx) != 1:
                sys.exit(f"para anchor matches {len(idx)} lines")
            exist = [i for i, ln in enumerate(lines) if ln.startswith("**" + head + "**")]
            if exist:
                if lines[exist[0]] == new:
                    log.append((kind, head, "present"))
                else:
                    lines[exist[0]] = new
                    log.append((kind, head, "replaced"))
                continue
            i = idx[0]
            assert lines[i + 1] == "", "expected a blank line after the anchor paragraph"
            lines[i + 1:i + 1] = ["", new]
            log.append((kind, head, "applied"))
    return "\n".join(lines), log


def main():
    ap = argparse.ArgumentParser()
    g = ap.add_mutually_exclusive_group(required=True)
    g.add_argument("--dry-run", action="store_true")
    g.add_argument("--apply", action="store_true")
    ap.add_argument("--report", default=str(REPORT))
    args = ap.parse_args()
    rp = Path(args.report)
    raw = rp.read_bytes()
    text = raw.decode("utf-8")
    assert "\r\n" not in text, "report is expected to use LF line endings"
    v = values()
    new, log = apply(text, edits(v))
    for k, a, r in log:
        print(f"{r:8s} {k:5s} {a}")
    print(json.dumps(v))
    if args.apply:
        data = new.encode("utf-8")
        if data != raw:
            rp.write_bytes(data)
        run = {"script": HERE.relative_to(ROOT).as_posix(), "script_sha256": hashlib.sha256(HERE.read_bytes()).hexdigest(),
               "report": rp.relative_to(ROOT).as_posix(), "report_sha256_before": hashlib.sha256(raw).hexdigest(),
               "report_sha256_after": hashlib.sha256(data).hexdigest(), "values": v,
               "edits": [{"kind": k, "anchor": a, "result": r} for k, a, r in log]}
        runs = []
        if LOG.exists():
            old = json.loads(LOG.read_text(encoding="utf-8"))
            runs = old.get("runs") or [{k: old[k] for k in old if k not in ("banner", "author", "date_pt")}]
        if data != raw or not runs:
            runs.append(run)
        out = {"banner": BANNER, "author": AUTHOR, "date_pt": "2026-11-30", "runs": runs}
        LOG.write_bytes((json.dumps(out, ensure_ascii=True, indent=1) + "\n").encode("ascii"))
        print("written; log:", LOG.relative_to(ROOT).as_posix())


if __name__ == "__main__":
    main()
