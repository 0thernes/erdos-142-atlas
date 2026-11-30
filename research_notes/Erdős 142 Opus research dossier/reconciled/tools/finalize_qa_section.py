# AI-assisted working document, not peer-reviewed.
# Prepared for the user by claude-opus-5-5 (finalize pass, register, digest and report synchronizer), 2026-11-30 PT.
"""Write section 7, "Finalize pass (2026-11-30 PT)", of 99_qa_audit.md from the finalize logs.

Every count, hash and table in the section is computed here from the registers, the JSON logs
of finalize_registers.py, finalize_text.py, report/sync_report_prose.py and the privacy scrub,
and from fresh runs of the checkers (check_tables.py, assert_numbers.py, the finalize scripts in
their no-op modes and count_registers.py). The narrative paragraphs are fixed text. Re-running
replaces section 7 and the one-line status note at the end of section 4; nothing else in the
file changes.

Revised by claude-opus-5-5 (finalize pass, finalize fixer), 2026-11-30 PT: a re-run now
keeps any later top-level section (section 8, "Finalize fixes", written by
reconciled/tools/finalize_verifier_fixes.py) after the regenerated section 7 instead of
dropping it. Nothing else changed; note that section 7's fixed text predates section 8.

Usage: py -3.12 -I -B finalize_qa_section.py --dry-run | --apply
"""
import argparse
import collections
import csv
import hashlib
import json
import re
import subprocess
import sys
from pathlib import Path

csv.field_size_limit(10**9)
sys.stdout.reconfigure(encoding="utf-8")

HERE = Path(__file__).resolve()
TOOLS = HERE.parent
REC = TOOLS.parent
NOTES = REC.parent
ROOT = NOTES.parents[1]
QA = NOTES / "99_qa_audit.md"
REPORT = ROOT / "reports" / "Erd\u0151s 142 Opus research dossier.md"
SCRATCH_ORIG = {  # SHA-256 of the report writer's scratchpad originals, as recorded in report \u00a720
    "fill_tables.py": "3bca8761e095a44d4c2efa629c3aa4e5236a92e0681c4718d696f76ce4e40b46",
    "count_registers.py": "a62112c19dcd3a319bb8798b0ae62ee15b457bcd2076c64edac9c1858d1eea68",
    "check_tables.py": "41437a2a2de8d98bf68f5b3645438275423ba73e42d8ba167665f93ff758829e",
    "assert_numbers.py": "a3fa1c2f0fb30d843a72d00af7e3c5580f2f57855a5fef20d1135ec985efbda9",
}
TAG = "Finalize pass 2026-11-30 PT"
WORDS = {1: "one", 2: "two", 3: "three", 4: "four", 5: "five", 6: "six", 7: "seven", 8: "eight", 9: "nine"}


def rel(p):
    return Path(p).resolve().relative_to(ROOT).as_posix()


def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def rd(p):
    with open(p, encoding="utf-8", newline="") as fh:
        return list(csv.DictReader(fh))


def cell(s, n=None):
    s = " ".join(str(s).split()).replace("|", "\\|")
    if n and len(s) > n:
        s = s[: n - 1].rstrip().rstrip("\\") + "\u2026"
    return s


def trunc(s, n=None):
    s = " ".join(str(s).split())
    if n and len(s) > n:
        s = s[: n - 1].rstrip() + "\u2026"
    return s


def table(headers, rows):
    out = ["| " + " | ".join(headers) + " |", "|" + "|".join("---" for _ in headers) + "|"]
    for r in rows:
        out.append("| " + " | ".join(cell(x) for x in r) + " |")
    return out


def run(args):
    p = subprocess.run([sys.executable, "-I", "-B", *map(str, args)], capture_output=True, text=True,
                       encoding="utf-8", cwd=str(TOOLS))
    if p.returncode != 0:
        sys.exit(f"command failed: {args}\n{p.stderr}")
    return p.stdout.strip(), p.stderr.strip()


def privacy_scan(files):
    """Count identifier and path hits in the given files. The identifiers are read at run time from the
    environment and from the project's agent file; they are never written anywhere."""
    import os
    ids = []
    if os.environ.get("USERNAME"):
        ids.append(os.environ["USERNAME"])
    m = re.search(r"\*\*Owner:\*\*\s*([^\n(]+?)\s*\(([^)]+)\)", (ROOT / "AGENTS.md").read_text(encoding="utf-8"))
    if m:
        full = m.group(1).strip()
        ids += [full, m.group(2).strip(), full.split()[0], full.split()[-1]]
    pats = [re.compile(r"(?<![A-Za-z])" + re.escape(v) + r"(?![A-Za-z])", re.I) for v in ids]
    pats += [re.compile(r"(?<![A-Za-z])[A-Za-z]:[\\/](?=[A-Za-z0-9\[_])"),
             re.compile(r"[A-Za-z0-9._%+-]+@[A-Za-z0-9.-]+\.[A-Za-z]{2,}")]
    users = re.compile(r"[\\/]users[\\/]", re.I)
    url = re.compile(r"https?://\S*?[\\/]users[\\/]", re.I)
    ident = seg = pub = 0
    for p in files:
        t = Path(p).read_text(encoding="utf-8", errors="replace")
        ident += sum(len(rx.findall(t)) for rx in pats)
        seg += len(users.findall(t))
        pub += len(url.findall(t))
    return {"files": len(files), "identifier_or_path_hits": ident, "users_segments": seg,
            "users_segments_in_public_urls": pub}


def report_scripts():
    rows = []
    for name, orig in SCRATCH_ORIG.items():
        rows.append((name, f"`{orig}`", f"`{rel(TOOLS / 'report' / name)}`", f"`{sha(TOOLS / 'report' / name)}`"))
    return rows


def main():
    ap = argparse.ArgumentParser()
    g = ap.add_mutually_exclusive_group(required=True)
    g.add_argument("--dry-run", action="store_true")
    g.add_argument("--apply", action="store_true")
    g.add_argument("--preview", metavar="FILE")
    args = ap.parse_args()

    lr = json.loads((TOOLS / "finalize_registers_log.json").read_text(encoding="utf-8"))
    lt_raw = json.loads((TOOLS / "finalize_text_log.json").read_text(encoding="utf-8"))
    runs = lt_raw.get("runs") or [lt_raw]
    first = {f["file"]: f for f in runs[0]["files"]}
    files_t = {}
    for r in runs:
        for f in r["files"]:
            files_t.setdefault(f["file"], dict(first.get(f["file"], f)))
            files_t[f["file"]]["sha256_after"] = f["sha256_after"]
    lt = {"files": list(files_t.values()), "events": [e for r in runs for e in r["events"] if e["applied"]],
          "runs": len(runs)}
    ls_raw = json.loads((TOOLS / "report" / "sync_report_prose_log.json").read_text(encoding="utf-8"))
    sruns = ls_raw.get("runs") or [ls_raw]
    lp = json.loads((TOOLS / "privacy_scrub_w1_log.json").read_text(encoding="utf-8"))
    claims, gaps = rd(NOTES / "93_claims_ledger.csv"), rd(NOTES / "94_gaps_registry.csv")
    conf, ml = rd(NOTES / "95_conflicts_register.csv"), rd(NOTES / "92_merge_log.csv")

    # fresh checker runs
    ct, _ = run([TOOLS / "report" / "check_tables.py"])
    an, _ = run([TOOLS / "report" / "assert_numbers.py"])
    fr_md, _ = run([TOOLS / "finalize_registers.py", "--check-md"])
    fr_dry, _ = run([TOOLS / "finalize_registers.py", "--dry-run"])
    ft_dry, _ = run([TOOLS / "finalize_text.py", "--dry-run"])
    sr_dry, _ = run([TOOLS / "report" / "sync_report_prose.py", "--dry-run"])
    _, cr_err = run([TOOLS / "report" / "count_registers.py"])
    assert "ALL OK" in an and "bad rows 0" in ct
    assert "edits applied in memory: 0" in fr_dry and "'94': False, '95': False, '93': False" in fr_dry
    assert "md reproduction: {'94': True, '95': True, '93': True} | severity rule mismatches: 0" in fr_md
    ft_present = sum(1 for ln in ft_dry.splitlines() if ln.startswith("present "))
    ft_applied = sum(1 for ln in ft_dry.splitlines() if ln.startswith("applied "))
    sr_present = sum(1 for ln in sr_dry.splitlines() if ln.startswith("present"))
    sr_applied = sum(1 for ln in sr_dry.splitlines() if ln.startswith("applied"))
    assert ft_applied == 0 and sr_applied == 0

    # register edit tables from the log
    file_rows, edit_rows = [], []
    n_applied = 0
    for f in lr["files"]:
        if "rows_before" in f:
            file_rows.append((f"`{f['file']}`", f["rows_before"], f["rows_after"], f["rows_changed"], f["rows_added"],
                              f"`{f['sha256_before'][:16]}`", f"`{f['sha256_after'][:16]}`"))
            short = f["file"].split("/")[-1]
            for e in f["events"]:
                if e["result"] != "applied":
                    continue
                n_applied += 1
                if e["op"] == "set":
                    what = f"{e['before']} \u2192 {e['after']}"
                elif e["op"] == "append":
                    what = "appended: " + trunc(e["after"][len(e["before"]):].strip(), 150)
                elif e["op"] == "replace":
                    b, a = e["before"], e["after"]
                    k = 0
                    while k < min(len(b), len(a)) and b[k] == a[k]:
                        k += 1
                    what = "inserted: " + trunc(a[k:k + len(a) - len(b)].strip(), 150)
                else:
                    row = e["row"]
                    what = "new row: " + trunc(" / ".join(x for x in (row.get("class", ""), row.get("status", ""),
                                                                      row.get("title") or row.get("statement", ""))
                                                         if x), 150)
                edit_rows.append((short, e["key"], e.get("column", "(row)"), what, trunc(e.get("why", ""), 60)))
        else:
            file_rows.append((f"`{f['file']}`", "", "", "regenerated", f.get("line_ending", ""),
                              f"`{f['sha256_before'][:16]}`", f"`{f['sha256_after'][:16]}`"))
    n_gen = REPORT.read_text(encoding="utf-8").count("<!-- BEGIN GEN:")
    n_path = sum(1 for e in lt["events"] if e["text"].startswith("docs/159.md ->"))
    written = set()
    for lg in (lr, lt):
        for f in lg["files"]:
            written.add(ROOT / f["file"])
    written.add(REPORT)
    written |= set(TOOLS.glob("finalize_*")) | set((TOOLS / "report").glob("*"))
    scan = privacy_scan(sorted(written))
    assert scan["identifier_or_path_hits"] == 0 and scan["users_segments"] == scan["users_segments_in_public_urls"], scan
    n_corr = sum(1 for e in lt["events"] if e["applied"] and not e["text"].startswith("docs/159.md ->"))
    text_rows = [(f"`{e['file']}`:{e['line']}", e["reason"], trunc(e["text"], 160)) for e in lt["events"] if e["applied"]]
    sync_rows = [(str(i), e["kind"], trunc(e["anchor"], 70), e["result"]) for i, r in enumerate(sruns, 1)
                 for e in r["edits"] if e["result"] != "present"]
    n_sync = len(sync_rows)
    first_applied = sum(1 for e in sruns[0]["edits"] if e["result"] == "applied")
    later = [(i, sum(1 for e in r["edits"] if e["result"] != "present")) for i, r in enumerate(sruns[1:], 2)]

    # counts
    vst = collections.Counter(r["verify_status"] for r in claims)
    gst = collections.Counter(r["status"] for r in gaps)
    gcl = collections.Counter(r["class"] for r in gaps)
    gsv = collections.Counter(r["severity"] for r in gaps)
    cst = collections.Counter(r["status"] for r in conf)
    fin_c = sum(1 for r in claims if r["clusters"] == "finalize-pass")
    fin_g = sum(1 for r in gaps if r["clusters"] == "finalize-pass")
    count_rows = [("claims ledger rows", len(claims)), ("\u2026 from the M1 merge", len(claims) - fin_c),
                  ("\u2026 added in the finalize pass", fin_c)]
    count_rows += [(f"claims {k}", vst[k]) for k in ("confirmed", "corrected", "refuted", "unverified", "not-checked")]
    count_rows += [("gap registry rows", len(gaps)), ("\u2026 from the M2 merge", len(gaps) - fin_g),
                   ("\u2026 added in the finalize pass", fin_g)]
    count_rows += [(f"gaps {k}", gst[k]) for k in ("open", "unknown", "accepted", "fixed", "refuted")]
    count_rows += [("gaps open or unknown", gst["open"] + gst["unknown"])]
    count_rows += [(f"gaps severity {k}", gsv[k]) for k in ("high", "medium", "low")]
    count_rows += [(f"gaps class {k}", gcl[k]) for k in ("bug", "error", "issue", "problem", "concern", "dilemma",
                                                         "conflict", "gap", "hole", "blindspot")]
    count_rows += [("conflicts", len(conf))] + [(f"conflicts {k}", cst[k]) for k in
                                                ("resolved", "open", "source-dependent", "moving-target", "equivocation")]
    count_rows += [("merge-log rows", len(ml))]
    counts_json = {k: v for k, v in count_rows}

    # remaining-issue lookups
    led = {r["global_id"]: r for r in claims}
    stale_827 = [g for g, r in led.items() if "CO-C-166" in r["merged_from"] and r["verify_status"] == "not-checked"]
    adopted = [r for r in ml if r["decision"].strip().lower().startswith("adopted")]
    unl = sum(1 for r in adopted if not r["global_claim_id"].strip())

    # privacy log cross-checks
    pa = sum(f["replacements_task_A"] for f in lp["files"])
    pb = sum(f["replacements_task_B"] for f in lp["files"])
    pfa = sum(1 for f in lp["files"] if f["replacements_task_A"])
    pfb = sum(1 for f in lp["files"] if f["replacements_task_B"])
    sc = lp["scan_after_apply"]

    # final hashes
    hash_files = [NOTES / n for n in ("92_merge_log.csv", "93_claims_ledger.csv", "93_CLAIMS.md", "94_gaps_registry.csv",
                                      "94_gaps_registry.md", "95_conflicts_register.csv", "95_conflicts_register.md",
                                      "96_null_search_register.md", "92_cross_model_dedup.md", "23_ratio_question_and_erdos_sources.md",
                                      "25_formal_variants_fidelity_bridge.md", "97_synthesis_reasoning_modes.md")]
    hash_files += [REC / n for n in ("R_k3-lower_digest.md", "R_analogues-connections_digest.md", "R_formal-ai_digest.md")]
    hash_files += [REPORT]
    hash_files += sorted(TOOLS.glob("finalize_*")) + sorted((TOOLS / "report").glob("*"))
    hash_files = [p for p in hash_files if p.resolve() != HERE]
    hash_rows = [(f"`{rel(p)}`", f"`{sha(p)}`") for p in hash_files] + [(f"`{rel(HERE)}` (this generator)", f"`{sha(HERE)}`")]

    L = ["## 7. Finalize pass (2026-11-30 PT)", "",
         "Prepared by claude-opus-5-5 (finalize pass, register, digest and report synchronizer), 2026-11-30 PT. "
         "This section was generated by `research_notes/Erd\u0151s 142 Opus research dossier/reconciled/tools/"
         "finalize_qa_section.py` from the logs and checker runs it cites; its narrative paragraphs are fixed text.", "",
         "**What this pass did.** It made the register, digest and report edits that \u00a74 left for the next pass, closed "
         "the residue that the synthesis rows SY-G-001, SY-G-003 and SY-G-033 prescribe, preserved the report's "
         "generators in the project and re-synchronised the report. Rules followed: nothing was deleted, and every "
         f"changed row keeps its text and carries a dated note beginning '[{TAG}'; every number written was computed "
         "by a script and asserted against its source; only files in the three dossier folders were edited; no git "
         "command that changes state was run; no other model's code was run; nothing was fetched from the web.", "",
         "**A process hazard found during the pass.** While this pass's first script was still untracked, another "
         "agent's repository maintenance (a reset to origin/main and a rebase, visible in the local reflog, read only) "
         "removed it for a moment and restored it double-encoded: its UTF-8 bytes were read as code page 437 and "
         "written back as UTF-8, and that copy was committed (commit a1d03aa). The script was restored from a master "
         "copy in the session scratchpad. Every script and log this pass wrote is now pure ASCII, with non-ASCII "
         "characters written as escapes, so that re-encoding cannot change them. A scan of the three dossier folders "
         "for the typical double-encoding marks found no other damaged file.", ""]

    L += ["### 7.1 Generators preserved in the project", "",
          "The four report scripts were copied from the report writer's ephemeral scratchpad into "
          "`research_notes/Erd\u0151s 142 Opus research dossier/reconciled/tools/report/`. Changes: a banner and author "
          "line; default paths that resolve from the script's own location (no absolute path remains); `fill_tables.py` "
          "regenerates existing GEN blocks, escapes asterisks (QA-B-23) and names the scripts by project path; "
          "`count_registers.py` puts the banner keys first and prints when no output path is given; "
          "`assert_numbers.py` builds every phrase whose number changed from the computed value and checks that stale "
          "phrases are gone; `check_tables.py` is unchanged apart from its default path. A fifth script, "
          "`sync_report_prose.py`, makes the anchored prose edits of \u00a77.4.", ""]
    L += table(["Script", "SHA-256 of the scratchpad original", "Preserved as", "SHA-256 now"], report_scripts())
    L += ["", "The finalize scripts are `reconciled/tools/finalize_registers.py`, `reconciled/tools/finalize_text.py`, "
          "`reconciled/tools/report/sync_report_prose.py` and this generator; their current hashes are in \u00a77.9. The "
          "hashes stored in the first two scripts' logs are those of the versions that made the edits; the scripts were "
          "revised afterwards (a deterministic \u00a78 table in 94, an anchor fix, ASCII escapes and the banner on line 1), "
          "and a re-run of the final versions changes nothing (\u00a77.8).", ""]

    L += ["### 7.2 Register edits", "",
          f"`reconciled/tools/finalize_registers.py` (log `finalize_registers_log.json`) applied {n_applied} edits. "
          "Each CSV record was rewritten in its own quoting style and line terminator; every other record of every file "
          "was verified to be byte-identical, and the md digests keep their CRLF line endings. Before editing, "
          "regenerating the md sections from the unedited CSVs reproduced the existing files exactly, and M2's own "
          "`severity_for()` reproduced every stored severity; severity was then recomputed with it for each row whose "
          "class or status changed. Rows of a merged group were kept at one status so that a re-run of merge_gaps.py "
          "would not fail. The merged registers record a few decisions that their cluster files do not (the class "
          "changes, E142-G-0862, E142-X-419, E142-X-460 and E142-X-470), as M1 and M2 did; after any re-run of "
          "merge_claims.py or merge_gaps.py, re-run finalize_registers.py.", ""]
    L += table(["File", "Rows before", "Rows after", "Rows changed", "Rows added or line ending", "SHA-256 before (16)",
                "SHA-256 after (16)"], file_rows)
    L += ["", "Every applied edit (appended notes and inserted qualifiers shortened; the CSVs hold the full text):", ""]
    L += table(["File", "Row", "Field", "Before \u2192 after", "Reason"], edit_rows)
    L += ["", "Decisions worth stating:",
          "- E142-G-0862 is fixed because the gap it names (no check beyond one counterexample) was closed by note 26b; "
          "K\u0131ral's claim itself stays unverified, and that residue is carried by E142-G-0674 (kept open, with a dated "
          "note on what 26b superseded) and E142-G-0861.",
          "- E142-G-1334 (XNE-G-042) is fixed: \u03b2\u2083(19..26), \u03b2\u2085(6) and \u03b2\u2084(7..8) now have this dossier's own exact checks "
          "and \u03b2\u2084(9..10) is derived; E142-G-0361 (XCA-G-047) is accepted, because the Codex corpus's interval contains "
          "the value and is another model's file.",
          "- E142-G-1763 (absolute paths, QA-B-12) is accepted with medium severity: the prose files are scrubbed and the "
          f"{WORDS[len(lp['left_unchanged'])]} raw logs stay as pinned evidence until the user decides. E142-G-1764 (identity redaction in older "
          "files) is fixed, reversible from history, and the decision is the user's.",
          "- The OEIS licence conflict asked for by the task already exists as E142-X-383 (resolved), so no conflict "
          "row was added; the licence now has ledger row E142-C-1719.",
          "- The 52,406 qualifier was added wherever a register row, merge-log reason or map row stated 52,406 as the "
          "first win without saying that it holds for bottom or symmetric windows only; conflict sides that quote the "
          "disputed value inside a row that already resolves it were left as quotes, except E142-X-102 and its origin "
          "BG-X-025, which got the qualifier as an editorial bracket.", ""]

    L += ["### 7.3 Dated corrections in notes and digests", "",
          f"`reconciled/tools/finalize_text.py` (log `finalize_text_log.json`) appended {n_corr} dated corrections "
          "inside the lines they correct, so that no sentence was deleted and no line number moved (registers cite note "
          f"lines by number), and replaced {n_path} bare `docs/159.md` paths; two of the corrections cite the new "
          "ledger rows in the consensus table of note 92, whose generator (merge_claims.py) still has the old "
          "fallback text. Numbers in the corrections were computed and "
          "asserted against ledger rows E142-C-0574, E142-C-0783, E142-C-0706 and E142-C-0716.", ""]
    L += table(["File:line", "Reason", "Inserted text (shortened)"], text_rows)

    L += ["", "### 7.4 Report re-synchronisation", "",
          f"`reconciled/tools/report/sync_report_prose.py` made {n_sync} anchored edits to the report in "
          f"{len(sruns)} runs (log `sync_report_prose_log.json`): {first_applied} in the first run"
          + "".join(f", {n} in run {i}" for i, n in later)
          + (" (the later run rewrote the new \u00a720 paragraph after note 92's consensus cells were added)" if later else "")
          + f"; `fill_tables.py` then regenerated all {n_gen} "
          "GEN blocks, including the \u00a720 hash table with the final register hashes. QA notes resolved, each now a "
          "one-line record in place: \u00a713.2 (stale open rows), \u00a714.2 (adopted facts without ledger rows), \u00a715.1 (five "
          "rows misclassified as bugs) and \u00a720 (the generator not re-run; asterisk escaping). Also updated: the author "
          "line, the abstract's and \u00a71's counts, \u00a73.7 and \u00a714.1 (ledger rows for \u03b2\u2085(6) and the OEIS licence), the \u00a713 "
          "and \u00a715 headings, the \u00a713.1 Rankin row, \u00a713.4, \u00a714's merge summary, \u00a715's build summary and \u00a715.1, the "
          "\u00a717.2 formal-variants share, \u00a717.5's P9 row, two privacy sentences in \u00a718.1, and a new \u00a720 paragraph on this "
          f"pass. Report SHA-256 before the pass `{sruns[0]['report_sha256_before']}`, after the last prose edit "
          f"`{sruns[-1]['report_sha256_after']}`, final `{sha(REPORT)}`"
          + (f"; the first run's log entry was rebuilt from the first generation of this section ({sruns[0]['source']}), "
             "because the second run had overwritten the log" if sruns[0].get("reconstructed") else "")
          + ".", ""]
    L += table(["Run", "Kind", "Anchor (start)", "Result"], sync_rows)

    L += ["", "### 7.5 QA findings and \u00a74 items closed", ""]
    L += table(["Item", "Done in this pass"], [
        ("QA-A-04", "reconciled/R_k3-lower_digest.md \u00a71.5, line 110: the EHPS-type row is marked as compared against "
                    "Behrend's torus construction, tagged numerical_approximation (E142-C-0723), and gives the base-3 "
                    "crossover of EHPS's explicit formula (E142-C-0716)."),
        ("QA-A-05", "Ledger rows E142-C-1718 (\u03b2\u2085(6) = 11/17) and E142-C-1719 (OEIS licence); the report cites them in "
                    "\u00a73.7, \u00a714.1 and \u00a714.2. No other QA-A finding names an adopted fact without a ledger row; QA-A-03 "
                    "and QA-A-22 restate content of rows E142-C-0348, E142-C-0706 and E142-C-0065."),
        ("QA-A-16", "E142-X-419 and E142-X-460 resolved, E142-X-470 resolved by E142-X-286 (cross-referenced), "
                    "E142-G-0862 fixed, E142-G-0674 reviewed and kept open with a dated note."),
        ("QA-A-21, QA-B-25", "E142-G-0001, -0005 and -0013 reclassified as error, -0012 and -0015 as issue, each with a "
                             "dated note that keeps the origin's class; tables regenerated."),
        ("QA-A-22", "reconciled/R_analogues-connections_digest.md line 36: \u03b4/n window corrected in a dated bracket."),
        ("QA-A-24", "reconciled/R_formal-ai_digest.md lines 78 and 187: lean/docs/159.md."),
        ("QA-B-12", "Registry row E142-G-1763 (accepted, medium); report \u00a718.1 updated."),
        ("QA-B-11 (older files)", "Registry row E142-G-1764 (fixed); report \u00a717.5 and \u00a718.1 updated."),
        ("QA-B-23", "fill_tables.py escapes asterisks and was re-run."),
        ("\u00a74, report and tooling", "Generator and assertion script re-run on the final registers."),
        ("SY-G-001, SY-G-003, SY-G-033", "Closed in the cluster files and the registers (E142-G-0349, -0032, -0350)."),
        ("E142-G-0023, E142-G-0024", "52,406 qualified in every register statement; note 23 corrected inline; both fixed."),
    ])

    L += ["", "### 7.6 Counts after the pass", ""]
    L += table(["Quantity", "Value"], count_rows)

    L += ["", "### 7.7 The finalize privacy pass (reported by the privacy-scrub agent)", "",
          "Another finalize-pass agent scrubbed the workflow-1 files before this pass, with "
          "`reconciled/tools/privacy_scrub_w1.py` (log `privacy_scrub_w1_log.json`). Its report, condensed:",
          "- Task A (paths): drive-letter paths and shortened scratchpad references replaced by the placeholders "
          "<session scratchpad>/, <project root>/, <user's white-papers folder>/ and <user's repo-checklist folder>/, "
          "keeping the rest of each path (and, in note 00, file names, versions and hashes).",
          "- Task B (identity): every known line naming the inferred identity of the forum account, plus the further "
          "lines its scan found, now reads 'the forum user jleng01', 'a named researcher' or '[name]', followed by a "
          "redaction mark dated 2026-11-30; citations of the LSS paper and of the mathematician's own published work, "
          "and the author of Conceptual Blockbusting in note 12, were not touched; the replacements that remove a "
          "first-name form of address read 'name redacted 2026-11-30'.",
          "- Method: one rule per line, located between two anchors and checked by SHA-256, so the script stores no "
          "path and no name; asserted that line counts, '|' counts and backtick counts did not change and that only the "
          "targeted lines changed; a dry run before --apply; a second --apply changes nothing; the three raw logs were "
          "not edited and still match their manifests.",
          "- Left unchanged: the raw Python logs under `erdos142-opus-computation/cross_model_audit/` (Python "
          "tracebacks with the project-root path; pinned by manifests); false positives in third-party words, public "
          "university URLs and one published third-party e-mail address; a file URL of the user-profile kind whose user "
          "segment is an ellipsis (V_meaning-logic.md); an untracked bytecode cache "
          "(`erdos142-opus-computation/verify_rerun/src/__pycache__/`) that embeds the project-root path; compiler "
          "build paths inside the compiled executables (third-party).",
          "- Its own problems: a transient bytecode cache of its script, deleted before the apply run; one judgement "
          "call on a sibling-workspace path; the pre-scrub text remains in the repository history; the QA-B-12 registry "
          "row and this status update were left for this pass (now done); the remaining 'a leading expert' wording and "
          "other forum handles shown as surnames are for the user to decide.",
          "",
          f"Cross-check from its log: {pa} path replacements in {pfa} files, {pb} identity replacements in {pfb} files, "
          f"{lp['lines_changed']} lines in {lp['files_changed']} files changed in all; its post-apply scan covered "
          f"{sc['text_files_scanned']} text files with {len(sc['decode_errors'])} decode errors, and each of the "
          f"{len(lp['left_unchanged'])} raw logs matches its manifest: "
          f"{all(x['matches'] for x in lp['left_unchanged'])}. This pass did not re-run that script. Its own scan of "
          f"the {scan['files']} files it wrote or regenerated (identifiers read at run time, never written) found "
          f"{scan['identifier_or_path_hits']} user identifiers, absolute paths or e-mail addresses, and "
          f"{scan['users_segments_in_public_urls']} 'users' path segments, all in public university URLs "
          "(third-party, as in QA-B-29).", ""]

    L += ["### 7.8 Generator and checker outputs (fresh runs)", "",
          "`check_tables.py` on the report:", "", "```", ct, "```", "",
          "`assert_numbers.py` on the report and the registers:", "", "```", an, "```", "",
          "`finalize_registers.py --check-md` and `--dry-run` (summary lines):", "", "```", fr_md,
          "\n".join(ln for ln in fr_dry.splitlines() if ln.startswith(("edits applied", "md changes", "{"))), "```", "",
          f"`finalize_text.py --dry-run`: {ft_present} corrections present, {ft_applied} to apply. "
          f"`sync_report_prose.py --dry-run`: {sr_present} edits present, {sr_applied} to apply. "
          f"`count_registers.py`: `{cr_err}`.", ""]

    L += ["### 7.9 Hashes of the files this pass wrote or regenerated", ""]
    L += table(["File", "SHA-256"], hash_rows)
    L += ["", "The hash of this file is not given here, because writing it would change it.", ""]

    L += ["### 7.10 Remaining known issues", "",
          "- Cross-cutting resolution C19 still says 52,406: it is text in the workflow-2 task, not a project file.",
          f"- Ledger row{'s' if len(stale_827) != 1 else ''} {', '.join(stale_827)} (CO-C-166, DL-C-003: other teams' "
          f"8/27 claim) still {'say' if len(stale_827) != 1 else 'says'} not-checked although note 27 confirms the value; a next ledger pass should mark {'them' if len(stale_827) != 1 else 'it'} "
          "confirmed.",
          "- SY-G-004 stays open: the reconcilers map the other models' label vocabulary differently.",
          f"- The merge-log rows behind the two new ledger rows were not re-linked; {unl:,} of {len(adopted):,} adopted "
          "map rows still carry no global claim ID.",
          "- A re-run of merge_claims.py or merge_gaps.py would drop the decisions recorded only in the merged registers "
          "and regenerate 92's consensus table with its old fallback text; re-run finalize_registers.py and "
          "finalize_text.py afterwards. merge_gaps.py also re-reads the GLM FINDINGS.tsv, which other agents "
          "keep changing.",
          "- The 'SHA-256 at read time' input tables in 94 \u00a71 and 96 \u00a71 describe the cluster files as merged, before "
          "this pass (and partly before the QA redaction); the row counts in 93 \u00a71.1 and 95 \u00a71 are unchanged.",
          "- Note 90's contradiction row C-31 still reads open; note 90 was not edited (its merged row E142-X-001 is resolved).",
          "- E142-G-0674 stays open: K\u0131ral's claim needs a human or non-Claude check; E142-G-0861 likewise.",
          f"- Privacy, for the user: the {WORDS[len(lp['left_unchanged'])]} raw logs (E142-G-1763), the untracked bytecode cache, the repository history "
          "that holds the pre-scrub and pre-redaction texts and the corrupted first copy of finalize_registers.py, the "
          "'a leading expert' wording and the other forum handles shown as surnames.",
          "- Report QA notes still open: the time zone of the Pollard\u2013Codex record date (QA-A-13) and the \u00a710 works "
          "without a reference row (QA-B-13). Report \u00a718.1 still cites commit 2e40860 as the state of the shared "
          "repository; other agents have committed since.",
          "- Other agents commit and push this folder on their own schedule and their maintenance can rewrite untracked "
          "files; future agents writing here should keep master copies and verify hashes after writing.", ""]

    block = "\n".join(L) + "\n"
    old = QA.read_bytes().decode("utf-8")
    assert "\r\n" not in old
    k = old.find("\n## 7. Finalize pass (2026-11-30 PT)")
    base = old[:k + 1] if k >= 0 else old
    later = ""
    if k >= 0:
        j = old.find("\n## ", k + 1)  # a later top-level section (section 8) is kept
        later = old[j + 1:] if j >= 0 else ""
    if not base.endswith("\n\n"):
        base = base.rstrip("\n") + "\n\n"
    status = ("**Status after the finalize pass (2026-11-30 PT).** The register, digest and tooling items above were "
              "done in the finalize pass, and the out-of-scope scrub by the finalize privacy pass; \u00a77 lists every edit "
              "and what is still open.")
    if status not in base:
        anchor = "\n## 5. Checks after editing\n"
        assert base.count(anchor) == 1
        base = base.replace(anchor, "\n" + status + "\n" + anchor)
    new = base + block
    if later:
        new = new.rstrip("\n") + "\n\n" + later
    print(f"section 7: {len(L)} lines; register edits {n_applied}; text edits {len(text_rows)}; sync edits "
          f"{len(sync_rows)}")
    print(json.dumps(counts_json, ensure_ascii=False))
    if args.preview:
        Path(args.preview).write_bytes(new.encode("utf-8"))
    if args.apply:
        QA.write_bytes(new.encode("utf-8"))
        print("written", rel(QA))


if __name__ == "__main__":
    main()
