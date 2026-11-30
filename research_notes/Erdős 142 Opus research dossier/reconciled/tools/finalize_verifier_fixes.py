# AI-assisted working document, not peer-reviewed.
# Prepared for the user by claude-opus-5-5 (finalize pass, finalize fixer), 2026-11-30 PT.
"""Apply the findings FV-01 to FV-13 of the workflow's final verification (2026-11-30 PT).

The final verification read the report and 99_qa_audit.md in full and reported 13 findings
(two medium, eleven low). This script applies them with exact, anchored edits. Every number
it writes is computed here from the registers, the privacy-scrub log or read-only git, and
asserted; every edit is logged in finalize_verifier_fixes_log.json next to this script.

  registers  94_gaps_registry.csv: a dated FV-01 note on E142-G-1763; the eight older privacy
             rows closed (six) or reviewed and kept open (two) with dated notes, severity
             recomputed with M2's own severity_for(), 'See also' links both ways (FV-02); the
             six single-member origin rows in BG, KR, LO, SC and XOO_gaps.csv closed with the
             same date; 94_gaps_registry.md sections 2, 3.10, 4 and 5 regenerated, a bullet and
             section 9 added.
  note 97    a dated note in section (j.2) (FV-05).
  report     the passages named in FV-01 and FV-03 to FV-13, the prose counts that FV-02
             changes, the author line and a section 20 paragraph; then fill_tables.py,
             check_tables.py and assert_numbers.py are run.
  99         dated closure notes in nine section 2 Outcome cells (FV-12) and section 8.

Nothing is deleted: every changed register row keeps its text and gets a note beginning
'[Finalize pass 2026-11-30 PT'. Git is used read-only (status, grep, check-ignore, ls-files,
log, rev-parse, hash-object); nothing is fetched; no other model's code is run. A second
--apply changes nothing except the repository-state sentence and section 8.6 (time of the
git check), the checker outputs and the hashes. After any re-run of merge_gaps.py or
finalize_registers.py, re-run this script.

Usage: py -3.12 -I -B finalize_verifier_fixes.py --dry-run | --apply
"""
import argparse
import collections
import csv
import datetime
import hashlib
import json
import math
import os
import re
import subprocess
import sys
from pathlib import Path
from zoneinfo import ZoneInfo

csv.field_size_limit(10**9)
sys.stdout.reconfigure(encoding="utf-8")

HERE = Path(__file__).resolve()
TOOLS = HERE.parent
RECON = TOOLS.parent
NOTES = RECON.parent
ROOT = NOTES.parents[1]
RTOOLS = TOOLS / "report"
REPORT = ROOT / "reports" / "Erd\u0151s 142 Opus research dossier.md"
QA = NOTES / "99_qa_audit.md"
N97 = NOTES / "97_synthesis_reasoning_modes.md"
G94 = NOTES / "94_gaps_registry.csv"
M94 = NOTES / "94_gaps_registry.md"
LOG = TOOLS / "finalize_verifier_fixes_log.json"
PT = ZoneInfo("America/Los_Angeles")

sys.path.insert(0, str(TOOLS))
import finalize_registers as FR  # noqa: E402  (RawCSV, severity, gen_94, members_of, table_md, put_tail)

MG = FR.MG
BANNER = "AI-assisted working document, not peer-reviewed."
AUTHOR = "Prepared for the user by claude-opus-5-5 (finalize pass, finalize fixer), 2026-11-30 PT."
DATE = "2026-11-30"
TAG = "Finalize pass 2026-11-30 PT"
FIN = "finalize-pass"
SEC = "\u00a7"
NREL = "../research_notes/Erd\u0151s 142 Opus research dossier"
SPECS = ["research_notes/Erd\u0151s 142 Opus research dossier", "erdos142-opus-computation", "reports"]
PRE_SCRUB = "68c2e6c"
WORDS = {0: "no", 1: "one", 2: "two", 3: "three", 4: "four", 5: "five", 6: "six", 7: "seven", 8: "eight",
         9: "nine", 10: "ten", 11: "eleven", 12: "twelve", 13: "thirteen"}
DRIVE = re.compile(r"(?<![A-Za-z0-9])[A-Za-z]:[\\/](?!/)")


def rel(p):
    return Path(p).resolve().relative_to(ROOT).as_posix()


def sha(b):
    return hashlib.sha256(b).hexdigest()


def rd(p):
    with open(p, encoding="utf-8", newline="") as fh:
        return list(csv.DictReader(fh))


def fmt(n):
    return f"{n:,}"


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


def hashes_79(qa_text):
    """SHA-256 values recorded in 99_qa_audit.md section 7.9 (the finalize pass), by project path."""
    rx = re.compile(r"^\| `(research_notes/[^`]+)`(?: \(this generator\))? \| `([0-9a-f]{64})` \|$", re.M)
    return {m.group(1): m.group(2) for m in rx.finditer(qa_text)}


def registers_changed_since_delivery(qa_text):
    """Registers whose hash differs from the 'SHA-256 before' column of 99 section 3.2 (delivery-time
    versions, first 16 hex digits). 96 is not in that table; git shows it unchanged (git_facts)."""
    rx = re.compile(r"^\| `(9[2-5]_[a-z_]+\.csv)` \| [^|]+ \| \d+ \| `([0-9a-f]{16})` \| `[0-9a-f]{16}` \|$", re.M)
    before = {m.group(1): m.group(2) for m in rx.finditer(qa_text)}
    assert sorted(before) == ["92_merge_log.csv", "93_claims_ledger.csv", "94_gaps_registry.csv",
                              "95_conflicts_register.csv"], before
    return sorted(f for f, h in before.items() if sha((NOTES / f).read_bytes())[:16] != h)


def mergelog_unlinked():
    ml = rd(NOTES / "92_merge_log.csv")
    adopted = [r for r in ml if r["decision"].strip().lower().startswith("adopted")]
    return sum(1 for r in adopted if not r["global_claim_id"].strip()), len(adopted)


# ----------------------------------------------------------------------------- read-only git
GIT_READ_ONLY = {"status", "grep", "check-ignore", "ls-files", "log", "rev-parse", "hash-object"}


def git(args, ok=(0,)):
    assert args[0] in GIT_READ_ONLY, args
    p = subprocess.run(["git", "-c", "core.quotepath=off", *args], cwd=str(ROOT), capture_output=True)
    if p.returncode not in ok:
        sys.exit(f"git {args[0]} failed ({p.returncode}): {p.stderr.decode('utf-8', 'replace')[:300]}")
    return p.returncode, p.stdout.decode("utf-8", "replace")


def drive_files(rev):
    """Files of the three dossier folders that contain a drive-letter path at a revision (names only)."""
    args = ["grep", "-I", "-n", "-E", r"[A-Za-z]:[\\/]"] + ([rev] if rev else []) + ["--"] + SPECS
    _, out = git(args, ok=(0, 1))
    files = set()
    for line in out.splitlines():
        rest = line[len(rev) + 1:] if rev else line
        m = re.match(r"^(.*?):(\d+):(.*)$", rest)
        if m and DRIVE.search(m.group(3)):
            files.add(m.group(1))
    return sorted(files)


def git_facts(kept):
    f = {"head": git(["rev-parse", "--short", "HEAD"])[1].strip(),
         "origin_main": git(["rev-parse", "--short", "origin/main"])[1].strip(), "logs": []}
    git(["rev-parse", "--verify", "--quiet", PRE_SCRUB + "^{commit}"])
    for p in kept:
        _, ign = git(["check-ignore", "-v", "--", p], ok=(0,))
        m = re.match(r"^(\.gitignore):(\d+):(\S+)\t", ign)
        assert m and m.group(3) == "*.log", ign
        rc, _ = git(["ls-files", "--error-unmatch", "--", p], ok=(0, 1))
        _, lg = git(["log", "--all", "--oneline", "--", p])
        assert rc == 1 and not lg.strip(), (p, rc, lg)
        f["logs"].append({"file": p, "ignore_rule": f"{m.group(1)}:{m.group(2)}:{m.group(3)}", "tracked": False,
                          "commits": 0})
    f["ignore_line"] = sorted({x["ignore_rule"].split(":")[1] for x in f["logs"]})
    assert len(f["ignore_line"]) == 1
    f["ignore_line"] = f["ignore_line"][0]
    f["drive_head"] = drive_files("HEAD")
    f["drive_pre"] = drive_files(PRE_SCRUB)
    f["drive_worktree_tracked"] = drive_files(None)
    assert f["drive_head"] == [] and f["drive_worktree_tracked"] == [], (f["drive_head"], f["drive_worktree_tracked"])
    p96 = "research_notes/Erd\u0151s 142 Opus research dossier/96_null_search_register.md"
    _, lg96 = git(["log", "--format=%h %cI", "--", p96])
    commits96 = [ln.split() for ln in lg96.splitlines() if ln.strip()]
    blob_head = git(["rev-parse", "HEAD:" + p96])[1].strip()
    blob_wt = git(["hash-object", "--", p96])[1].strip()
    assert len(commits96) == 1 and blob_head == blob_wt, (commits96, blob_head, blob_wt)
    f["c96"], f["c96_time"] = commits96[0][0], commits96[0][1]
    return f


def git_state():
    _, out = git(["status", "--porcelain=v1", "-z", "-uall", "--"] + SPECS)
    ent = [e for e in out.split("\0") if e]
    untracked, modified = [], []
    for e in ent:
        code, path = e[:2], e[3:]
        (untracked if code == "??" else modified).append((code.strip(), path))
    return sorted(untracked), sorted(modified)


# ----------------------------------------------------------------------------- privacy scan
def privacy_scan(texts):
    """Count identifier, path and e-mail hits. Identifiers are read at run time from the environment and
    from the project's agent file; they are never written anywhere."""
    ids = []
    if os.environ.get("USERNAME"):
        ids.append(os.environ["USERNAME"])
    m = re.search(r"\*\*Owner:\*\*\s*([^\n(]+?)\s*\(([^)]+)\)", (ROOT / "AGENTS.md").read_text(encoding="utf-8"))
    if m:
        full = m.group(1).strip()
        ids += [full, m.group(2).strip(), full.split()[0], full.split()[-1]]
    pid = [re.compile(r"(?<![A-Za-z])" + re.escape(v) + r"(?![A-Za-z])", re.I) for v in ids]
    mail = re.compile(r"[A-Za-z0-9._%+-]+@[A-Za-z0-9.-]+\.[A-Za-z]{2,}")
    users = re.compile(r"[\\/]users[\\/]", re.I)
    url = re.compile(r"https?://\S*?[\\/]users[\\/]", re.I)
    res = {"files": len(texts), "identifiers": 0, "drive_letter_paths": 0, "email_addresses": 0, "users_segments": 0,
           "users_segments_in_public_urls": 0, "files_with_identifiers": []}
    for name, t in texts.items():
        n = sum(len(rx.findall(t)) for rx in pid)
        res["identifiers"] += n
        if n:
            res["files_with_identifiers"].append(name)
        res["drive_letter_paths"] += len(DRIVE.findall(t))
        res["email_addresses"] += len(mail.findall(t))
        res["users_segments"] += len(users.findall(t))
        res["users_segments_in_public_urls"] += len(url.findall(t))
    return res


# ----------------------------------------------------------------------------- the findings
FINDINGS = [  # id, severity, location, problem (shortened from the verifier's findings)
    ("FV-01", "medium", f"report {SEC}18.1 (public repository and privacy); registry E142-G-1763",
     "The paragraph said committed files carry absolute local paths and counted the {logs} cross-model-audit logs "
     "among them, but the logs match the repository's `*.log` ignore rule and were never committed, and the main "
     "branch already holds the scrubbed prose files."),
    ("FV-02", "medium", "94_gaps_registry.csv E142-G-0287, -0289, -0656, -0658, -0659, -0667, -0669, -0672; report "
     f"{SEC}15.1",
     "The {rows} older privacy rows whose files the finalize privacy pass scrubbed were still open and high, with no "
     "dated note or link to E142-G-1763 or E142-G-1764, which overstated the open privacy items."),
    ("FV-03", "low", f"report {SEC}1 table (k = 3 lower bound); {SEC}11.10",
     "EHPS's {ehps} was presented as the refereed or baseline constant; EHPS is arXiv v1 only (register "
     "E142-X-426, open) and the refereed constant is Behrend's {behrend}."),
    ("FV-04", "low", f"report {SEC}20, delivery sentence and QA paragraph",
     "After the regenerated hash table, the delivery sentence claimed the registers still had the listed hashes "
     "and that the scripts were not preserved, and the QA paragraph called superseded hashes current."),
    ("FV-05", "low", f"report {SEC}17.2",
     "The unverified-or-not-checked ranking left out note 97's own rows (SY, {sy}%) and the post-snapshot delta "
     "(DL, all {dl} rows), which also tie with the plateau note at 0% corrected or refuted."),
    ("FV-06", "low", f"report {SEC}18, Fable/Opus handoff",
     "The handoff still assigned the note-25 grammar rows and the duplicate Rankin rows, which the finalize pass had "
     "closed."),
    ("FV-07", "low", f"report {SEC}15.1 prose",
     "It said the finalize pass corrected C19's 52,406 in place; C19 is workflow task text and still says 52,406."),
    ("FV-08", "low", f"report {SEC}13.1, row E142-X-018, -039",
     "The status cell said source-dependent; both register rows are resolved."),
    ("FV-09", "low", f"report {SEC}9.1",
     "The kernel checks load Mathlib oleans built in another agent's workspace (fork-only commit b33be91), not "
     "rebuilt and not integrity-checked (E142-G-0712); the report did not say so."),
    ("FV-10", "low", f"report {SEC}18.1",
     "The repository state was stale (2e40860 called equal to origin/main; 'the whole notes folder'), and the "
     "finalize files were untracked or uncommitted."),
    ("FV-11", "low", f"report {SEC}6, {SEC}11.6, {SEC}12 Psycho",
     "Three absence claims were stated as fact although they rest on limited searches recorded as nulls in 96."),
    ("FV-12", "low", f"99_qa_audit.md {SEC}2, Outcome cells of nine findings",
     "Findings closed in the finalize pass (listed in {s}7.5) still read 'Not fixed' or 'Partly fixed', and "
     "QA-A-21's cell gave four high errors."),
    ("FV-13", "low", f"report {SEC}21, QA note under 'Other works cited'",
     "Works named in the section 10 tables still had no reference row."),
]

# rows of FV-02: registry row -> (kind, new status, origin cluster file and row, files the scrub log must show)
FV02 = {
    "E142-G-0658": ("path", "fixed", ("BG_gaps.csv", "BG-G-111"), ["V_beliefs-games.md", "V_blockbusting.md"]),
    "E142-G-0667": ("path", "fixed", ("KR_gaps.csv", "KR-G-086"), ["V_extra-ratio-question-and-erdos-sources.md"]),
    "E142-G-0669": ("path", "fixed", ("LO_gaps.csv", "LO-G-094"),
                    ["24_construction_frontier_compute.md", "V_extra-construction-frontier-compute.md"]),
    "E142-G-0672": ("path", "fixed", ("SC_gaps.csv", "SC-G-106"),
                    ["09_structure_counting_inverse_opposite_variants.md", "V_structure-variants.md", "V_critique.md"]),
    "E142-G-0289": ("ident", "fixed", ("XOO_gaps.csv", "XOO-G-127"), ["01_primary_sources_history.md"]),
    "E142-G-0656": ("ident", "fixed", ("BG_gaps.csv", "BG-G-094"),
                    ["12_conceptual_blockbusting_divergent.md", "V_blockbusting.md"]),
    "E142-G-0287": ("ident", "open", None,
                    ["08a_meaning_wellposedness_logic.md", "22_asymptotic_existence_regular_variation.md",
                     "13_adversarial_critique_errors_inconsistencies.md", "V_openai-2026-preprint.md",
                     "V_formal-ai.md", "V_critique.md"]),
    "E142-G-0659": ("ident", "open", None,
                    ["01_primary_sources_history.md", "04_k_ge4_bounds_and_ratio_question.md",
                     "90_completeness_critique.md"]),
}
WHAT = {"path": "path strings", "ident": "inferred name"}
UMBRELLA = {"path": "E142-G-1763", "ident": "E142-G-1764"}
SUBJECT = {"path": "absolute local paths in workflow-1 files (finalize privacy pass)",
           "ident": "inferred identity of a forum account in workflow-1 files (finalize privacy pass)"}
STILL_OPEN = {"E142-G-0287": "other forum handles shown as surnames",
              "E142-G-0659": "how older notes characterise identifiable forum users and list reaction handles, and "
                             "other forum handles shown as surnames"}


def note_fixed(kind):
    return (f" [{TAG}: status open -> fixed (FV-02). The finalize privacy pass replaced the {WHAT[kind]} in the "
            f"files this row names (reconciled/tools/privacy_scrub_w1_log.json; see {UMBRELLA[kind]}); the main "
            "branch holds the scrubbed text and earlier versions remain in the repository history, which is the "
            f"user's decision (report {SEC}18.1).]")


def note_open(gid):
    return (f" [{TAG}: status reviewed (FV-02) and kept open. The finalize privacy pass replaced the inferred name "
            "in the files this row names (reconciled/tools/privacy_scrub_w1_log.json; see E142-G-1764); the main "
            "branch holds the scrubbed text and earlier versions remain in the repository history, which is the "
            f"user's decision (report {SEC}18.1). Still open for the user: {STILL_OPEN[gid]} (99_qa_audit.md "
            f"{SEC}7.7, {SEC}7.10).]")


def note_cluster(kind, gid):
    return (f" [{TAG}: status open -> fixed (FV-02), matching registry row {gid}: the finalize privacy pass "
            f"replaced the {WHAT[kind]} in the files this row names (reconciled/tools/privacy_scrub_w1_log.json; see "
            f"{UMBRELLA[kind]}); earlier versions remain in the repository history, which is the user's decision "
            f"(report {SEC}18.1).]")


def note_1763(n_logs, line):
    return (f" [{TAG} (FV-01): the {WORDS[n_logs]} raw logs named above match the repository's *.log ignore rule "
            f"(.gitignore line {line}), are untracked and appear in no commit (read-only git check, {DATE} PT), so "
            "their project-root paths have not been published; the main branch holds the scrubbed prose files, whose "
            "earlier versions remain in the repository history.]")


FV01_NOTE = re.compile(r" \[" + re.escape(TAG) + r" \(FV-01\): [^\]]*\]")


# reference rows for FV-13: cells, ledger rows, substrings each ledger row must contain
REF_ROWS = [
    (("Beigel\u2013Gasarch; Lewko (square differences, lower exponent 0.733412)",
      "[arXiv:0804.4892](https://arxiv.org/abs/0804.4892); EJC 22(1) (2015) P1.32, "
      "[doi:10.37236/4656](https://doi.org/10.37236/4656)",
      "refereed; exponents recomputed by a ledger (E142-C-0308)"),
     {"E142-C-0308": ["arXiv:0804.4892", "doi:10.37236/4656", "EJC 22(1) P1.32, 2015", "0.733412", "peer-reviewed",
                      "recomputed"]}),
    (("Naslund, square differences (lower exponent 0.7580758, claimed)",
      "Hexagon 2610.00151v1 (not arXiv), as recorded on "
      "[teorth/optimizationproblems](https://github.com/teorth/optimizationproblems) constants/4b",
      "recorded on the constants page, not replayed; grade *Unverified* (E142-C-0309)"),
     {"E142-C-0309": ["hexagon:2610.00151v1", "0.7580758", "constants/4b.md", "not replayed"]}),
    (("Green; Thorner\u2013Zaman (shifted-prime differences, N^{1\u221210^{\u221218}})",
      "Green: [arXiv:2206.08001](https://arxiv.org/abs/2206.08001), J. Amer. Math. Soc. 37(4) 1121\u20131201; "
      "Thorner\u2013Zaman: [arXiv:2208.11123](https://arxiv.org/abs/2208.11123), Forum Math. 36 (2024) 1059\u20131080",
      "bound and venue confirmed by a ledger (E142-C-0365, E142-C-0366)"),
     {"E142-C-0365": ["arXiv:2206.08001", "J. Amer. Math. Soc. 37(4) 1121-1201", "confirmed the bound and venue"],
      "E142-C-0366": ["arXiv:2208.11123", "Forum Math. 36 (2024) 1059-1080", "N^(1-10^(-18))"]}),
    (("Carter\u2013O'Bryant\u2013Tao (Sidon sets, \u221aN + 0.94304\u00b7N^{1/4})",
      "[arXiv:2610.36207](https://arxiv.org/abs/2610.36207)",
      "recorded on [teorth/optimizationproblems](https://github.com/teorth/optimizationproblems) constants/5a; "
      "preprint, grade *Unverified* (E142-C-0339)"),
     {"E142-C-0339": ["arXiv:2610.36207", "0.94304", "Carter-O'Bryant-Tao", "constants/5a.md"]}),
    (("Naslund\u2013Sawin (3-sunflower-free sets, upper 1.8898816\u207f)",
      "Forum Math. Sigma 5 (2017) e15; [arXiv:1606.09575](https://arxiv.org/abs/1606.09575)",
      "as recorded on the constants page 49a (E142-C-0349)"),
     {"E142-C-0349": ["Naslund-Sawin, Forum Math. Sigma 5 (2017) e15", "arXiv:1606.09575", "1.8898816", "49a.md"]}),
    (("Rohrig (3-sunflower-free sets, lower 1.5678684\u207f; Codex-assisted, 24 Nov 2026)",
      "identifier not recorded; as recorded on "
      "[teorth/optimizationproblems](https://github.com/teorth/optimizationproblems) constants/49a",
      "certificates not replayed; grade *Unverified* (E142-C-0349)"),
     {"E142-C-0349": ["1.567868436", "Rohrig, 24 Nov 2026, Codex-assisted", "certificates not replayed"]}),
    (("Alman\u2013Duan\u2013Vassilevska Williams\u2013Xu\u2013Xu\u2013Zhou (\u03c9 < 2.371339)",
      "[arXiv:2404.16349](https://arxiv.org/abs/2404.16349); SODA 2025",
      "confirmed by a ledger (E142-C-0323)"),
     {"E142-C-0323": ["arXiv:2404.16349", "SODA 2025", "2.371339", "confirmed"]}),
    (("Dupont et al. (\u03c9 < 2.371177, AlphaEvolve-assisted)",
      "[arXiv:2608.16884](https://arxiv.org/abs/2608.16884) v1",
      "preprint; grade *Unverified* (E142-C-0324)"),
     {"E142-C-0324": ["arXiv:2608.16884", "2.371177", "AlphaEvolve-assisted", "arXiv v1"]}),
    (("OpenAI, \"The matrix multiplication exponent is nine fourths\" (\u03c9 = 9/4; 24 Nov 2026)",
      "[openai/math README](https://github.com/openai/math/blob/main/preprints/"
      "The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026/README.md)",
      "README read; unrefereed; grade *Unverified* (E142-C-0581)"),
     {"E142-C-0581": ["https://github.com/openai/math/blob/main/preprints/The-matrix-multiplication-exponent-is-nine-"
                      "fourths-November-24-2026/README.md", "omega = 9/4", "unrefereed", "README"]}),
    (("Erd\u0151s Problem #1178 (the Brown\u2013Erd\u0151s\u2013S\u00f3s portal)",
      "[erdosproblems.com/1178](https://www.erdosproblems.com/1178) (last edited 26 Jan 2026, per a ledger)",
      "recorded fetch by a ledger; not re-fetched (robots.txt) (E142-C-1412)"),
     {"E142-C-1412": ["https://www.erdosproblems.com/1178", "last edited 26 Jan 2026", "robots.txt"]}),
    (("Brown\u2013Erd\u0151s\u2013S\u00f3s conjecture f\u2083(n; 6, 3) = o(n\u00b2) and Ruzsa's lower bounds",
      "stated in Er75b ([R\u00e9nyi archive scan](https://www.renyi.hu/~p_erdos/1975-30.pdf)); the original papers: "
      "identifier not recorded",
      "OCR read (E142-C-1418)"),
     {"E142-C-1418": ["https://www.renyi.hu/~p_erdos/1975-30.pdf", "f_3(n; 6, 3) = o(n^2)", "Ruzsa", "OCR"]}),
]

QA_CLOSE = ["QA-A-04", "QA-A-05", "QA-A-16", "QA-A-21", "QA-A-22", "QA-A-24", "QA-B-12", "QA-B-23", "QA-B-25"]


# ----------------------------------------------------------------------------- text editing
class Doc:
    def __init__(self, name, text):
        self.name, self.text, self.events = name, text, []

    def _log(self, kind, key, result, fv):
        self.events.append({"file": self.name, "kind": kind, "anchor": " ".join(key.split())[:70], "result": result,
                            "finding": fv})

    def sub(self, old, new, fv):
        if old in self.text:
            if self.text.count(old) != 1:
                sys.exit(f"{self.name}: anchor occurs {self.text.count(old)} times: {old[:90]!r}")
            self.text = self.text.replace(old, new)
            self._log("sub", old, "applied", fv)
        elif new in self.text:
            self._log("sub", old, "present", fv)
        else:
            sys.exit(f"{self.name}: neither anchor nor replacement found: {old[:90]!r}")

    def rsub(self, pattern, new, fv):
        ms = list(re.finditer(pattern, self.text))
        if len(ms) != 1:
            sys.exit(f"{self.name}: pattern matches {len(ms)} times: {pattern[:90]!r}")
        m = ms[0]
        if m.group(0) == new:
            self._log("count", new, "present", fv)
        else:
            self.text = self.text[:m.start()] + new + self.text[m.end():]
            self._log("count", new, "applied", fv)

    def after(self, anchor, ins, fv, marker=None):
        marker = marker or ins
        if marker in self.text:
            self._log("insert", anchor, "present", fv)
            return
        if self.text.count(anchor) != 1:
            sys.exit(f"{self.name}: insert anchor occurs {self.text.count(anchor)} times: {anchor[:90]!r}")
        k = self.text.index(anchor) + len(anchor)
        self.text = self.text[:k] + ins + self.text[k:]
        self._log("insert", anchor, "applied", fv)

    def upsert_sentence(self, anchor, prefix, end, sentence, fv):
        if self.text.count(anchor) != 1:
            sys.exit(f"{self.name}: sentence anchor occurs {self.text.count(anchor)} times")
        k = self.text.index(anchor) + len(anchor)
        if self.text.startswith(" " + prefix, k):
            j = self.text.index(end, k) + len(end)
            old = self.text[k:j]
            if old == " " + sentence:
                self._log("sentence", sentence, "present", fv)
                return
            self.text = self.text[:k] + " " + sentence + self.text[j:]
            self._log("sentence", sentence, "replaced", fv)
        else:
            self.text = self.text[:k] + " " + sentence + self.text[k:]
            self._log("sentence", sentence, "applied", fv)

    def para_after(self, start, new_para, fv):
        lines = self.text.split("\n")
        head = new_para.split("**")[1]
        exist = [i for i, ln in enumerate(lines) if ln.startswith("**" + head + "**")]
        if exist:
            if lines[exist[0]] == new_para:
                self._log("paragraph", head, "present", fv)
                return
            lines[exist[0]] = new_para
            self._log("paragraph", head, "replaced", fv)
        else:
            idx = [i for i, ln in enumerate(lines) if ln.startswith(start)]
            if len(idx) != 1 or lines[idx[0] + 1] != "":
                sys.exit(f"{self.name}: paragraph anchor problem: {start[:60]!r}")
            lines[idx[0] + 1:idx[0] + 1] = ["", new_para]
            self._log("paragraph", head, "applied", fv)
        self.text = "\n".join(lines)


# ----------------------------------------------------------------------------- values
def gap_values(rows):
    st = collections.Counter(r["status"] for r in rows)
    sv = collections.Counter(r["severity"] for r in rows)
    links = set()
    for r in rows:
        t = " ".join(r.values())
        for m in re.finditer(r"See also[^.]*", t):
            for i in re.findall(r"E142-G-\d{4}", m.group(0)):
                links.add(tuple(sorted((r["global_id"], i))))
    fin_ids = {r["global_id"] for r in rows if r["clusters"] == FIN}
    hi = [r for r in rows if r["severity"] == "high"]
    hi_cls = collections.Counter(r["class"] for r in hi)
    return {"n": len(rows), "fin": len(fin_ids), "merge": len(rows) - len(fin_ids), "open": st["open"],
            "unknown": st["unknown"], "accepted": st["accepted"], "fixed": st["fixed"], "refuted": st["refuted"],
            "openunk": st["open"] + st["unknown"], "high": sv["high"], "medium": sv["medium"], "low": sv["low"],
            "links": len(links), "m2_links": sum(1 for a, b in links if a not in fin_ids and b not in fin_ids),
            "status_updates": sum(1 for r in rows if re.search(r"\[" + re.escape(TAG) + r": status \w+ -> ",
                                                                 r["detail"])),
            "reclass": sum(1 for r in rows if f"[{TAG}: class " in r["detail"]),
            "hi_concern_dilemma": hi_cls["concern"] + hi_cls["dilemma"],
            "hi_abs_path": sum(1 for r in hi if "absolute" in (r["title"] + " " + r["detail"]).lower()),
            "err_rows": sum(1 for r in rows if r["class"] == "error"),
            "err_high": sum(1 for r in hi if r["class"] == "error")}


def claim_shares():
    files = {p.name.split("_")[0]: rd(p) for p in sorted(RECON.glob("*_claims.csv"))}

    def share(rows, sts):
        return round(100 * sum(1 for r in rows if r["verify_status"] in sts) / len(rows), 1)

    corr = {k: share(v, ("corrected", "refuted")) for k, v in files.items()}
    unv = {k: share(v, ("unverified", "not-checked")) for k, v in files.items()}
    rank_unv = [p for p, _ in sorted(unv.items(), key=lambda kv: (-kv[1], kv[0]))][:5]
    rank_corr = [p for p, _ in sorted(corr.items(), key=lambda kv: (-kv[1], kv[0]))][:3]
    assert rank_unv == ["DL", "AC", "SY", "SC", "IU"], rank_unv
    assert rank_corr == ["BG", "LO", "KR"], rank_corr
    assert sorted(p for p, v in corr.items() if v == 0.0) == ["DL", "PL", "SY"]
    assert min((v, p) for p, v in corr.items() if v > 0)[1] == "FV"
    n_dl, n_sy = len(files["DL"]), len(files["SY"])
    assert unv["DL"] == 100.0
    total = sum(len(v) for v in files.values())
    return {"corr": corr, "unv": unv, "n_dl": n_dl, "n_sy": n_sy, "total": total,
            "dl_unv": sum(1 for r in files["DL"] if r["verify_status"] in ("unverified", "not-checked"))}


def constants():
    b = 2 * math.sqrt(2 * math.log(2))
    e = 2 * math.sqrt(math.log(24 / 7))
    t = 2 * math.sqrt(math.log(250 / 73))
    out = {"behrend": f"{b:.6f}", "ehps": f"{e:.6f}", "tery": f"{t:.6f}"}
    assert out == {"behrend": "2.354820", "ehps": "2.220039", "tery": "2.219010"}, out
    return out


def run(script, *args, cwd=None):
    p = subprocess.run([sys.executable, "-I", "-B", str(script), *args], capture_output=True, cwd=str(cwd or TOOLS))
    out, err = p.stdout.decode("utf-8", "replace").strip(), p.stderr.decode("utf-8", "replace").strip()
    if p.returncode != 0:
        sys.exit(f"{rel(script)} {' '.join(args)} failed:\n{out[-1500:]}\n{err[-1500:]}")
    return out, err


# ----------------------------------------------------------------------------- register edits (FV-01, FV-02)
def register_edits(gf, pc):
    G = FR.RawCSV(G94)
    before_rows = G.dicts()
    md_raw = M94.read_bytes()
    md = md_raw.decode("utf-8").replace("\r\n", "\n")
    n_merge = sum(1 for r in before_rows if r["clusters"] != FIN)
    plog = json.loads((TOOLS / "privacy_scrub_w1_log.json").read_text(encoding="utf-8"))
    by_file = {Path(f["file"]).name: f for f in plog["files"]}
    changes, cl_files = [], {}
    for gid, (kind, new, origin, files) in FV02.items():
        task = "replacements_task_A" if kind == "path" else "replacements_task_B"
        for fn in files:
            assert by_file[fn][task] > 0, (gid, fn)
            if kind == "path":
                assert not DRIVE.search((NOTES / fn).read_text(encoding="utf-8")), fn
        row = G.row(gid)
        members = FR.members_of(row["origins"])
        sev_open = FR.severity(row, status="open")
        if new == "fixed":
            assert members == [origin[1]], (gid, members)
            sev_new = FR.severity(row, status="fixed")
            assert (row["severity"], row["severity_reason"]) in (sev_open, sev_new), gid
            G.set(gid, "status", "open", "fixed", "FV-02")
            G.set(gid, "severity", sev_open[0], sev_new[0], "severity rule for the new status")
            G.set(gid, "severity_reason", sev_open[1], sev_new[1], "severity rule for the new status")
            G.append(gid, "detail", note_fixed(kind), "FV-02")
            changes += [(gid, "status", "open", "fixed", "FV-02: " + note_fixed(kind).strip()[1:-1]),
                        (gid, "severity", sev_open[0], sev_new[0], "severity rule for the new status (severity_for)")]
            f, lid = origin
            if f not in cl_files:
                cl_files[f] = FR.RawCSV(RECON / f)
            C = cl_files[f]
            assert C.get(lid, "class") == row["class"], (lid, gid)
            C.set(lid, "status", "open", "fixed", "FV-02")
            C.append(lid, "detail", note_cluster(kind, gid), "FV-02")
            changes.append((f"reconciled/{f} {lid}", "status", "open", "fixed", f"origin of {gid} (FV-02)"))
        else:
            assert row["status"] == "open" and (row["severity"], row["severity_reason"]) == sev_open, gid
            G.append(gid, "detail", note_open(gid), "FV-02")
            changes.append((gid, "detail (note)", "", "", note_open(gid).strip()[1:-1]))
        see = f" [See also {UMBRELLA[kind]} (finalize pass): {SUBJECT[kind]}.]"
        G.append(gid, "detail", see, "FV-02")
        back = f" [See also {gid} ({members[0]}): {SUBJECT[kind]}.]"
        G.append(UMBRELLA[kind], "detail", back, "FV-02")
        changes.append((gid, "detail (See also)", "", "", f"both ways with {UMBRELLA[kind]}"))
        after = G.row(gid)
        assert FR.severity(after) == (after["severity"], after["severity_reason"]), gid
    # exactly one FV-01 note, placed after the 'See also' links (a re-run rewrites it, never adds a second one)
    n1763 = note_1763(len(pc["kept"]), gf["ignore_line"])
    cur = G.get("E142-G-1763", "detail")
    G.set("E142-G-1763", "detail", cur, FV01_NOTE.sub("", cur) + n1763, "FV-01")
    assert len(FV01_NOTE.findall(G.get("E142-G-1763", "detail"))) == 1
    changes.append(("E142-G-1763", "detail (note)", "", "", n1763.strip()[1:-1]))
    for gid in ("E142-G-1763", "E142-G-1764"):
        r = G.row(gid)
        assert FR.severity(r) == (r["severity"], r["severity_reason"]), gid
    # merge-group consistency: each edited single-member row agrees with its origin's cluster status
    for gid, (kind, new, origin, files) in FV02.items():
        if origin:
            assert cl_files[origin[0]].get(origin[1], "status") == G.get(gid, "status")
    stats = {"94_gaps_registry.csv": G.verify()}
    for f, C in cl_files.items():
        stats[f] = C.verify()
    rows = G.dicts()
    new94 = FR.gen_94(rows, md, n_merge)
    gv = gap_values(rows)
    n_fixed = sum(1 for v in FV02.values() if v[1] == "fixed")
    n_open = len(FV02) - n_fixed
    n_links = gv["links"] - gv["m2_links"]
    bullet = (f"- Finalize fixes ({DATE} PT; verifier findings FV-01 and FV-02): {n_fixed} statuses updated, "
              f"{n_open} rows reviewed and kept open, {n_links} 'See also' links added and a note added to "
              f"E142-G-1763, each dated in the row ({SEC}9).")
    lines = new94.split("\n")
    fx = [i for i, ln in enumerate(lines) if ln.startswith("- Finalize fixes (")]
    if fx:
        lines[fx[0]] = bullet
    else:
        k = [i for i, ln in enumerate(lines) if ln.startswith("- Finalize pass (")]
        assert len(k) == 1
        lines.insert(k[0] + 1, bullet)
    new94 = "\n".join(lines)
    L = [f"## 9. Finalize fixes ({DATE} PT)", "",
         f"Section 9 was added by claude-opus-5-5 (finalize pass, finalize fixer), {DATE} PT. The workflow's final "
         f"verification found that the finalize privacy pass had scrubbed the files that {WORDS[len(FV02)]} older "
         "privacy rows name without closing those rows (FV-02), and that the raw logs kept by that pass match the "
         "repository's `*.log` ignore rule and were never committed (FV-01). "
         "`research_notes/Erd\u0151s 142 Opus research dossier/reconciled/tools/finalize_verifier_fixes.py` therefore "
         f"closed {WORDS[n_fixed]} of the rows as fixed and kept {WORDS[n_open]} open, each with a dated note; added "
         "the FV-01 fact to E142-G-1763; added 'See also' links in both directions between the older rows and "
         f"E142-G-1763 or E142-G-1764; closed the {WORDS[n_fixed]} single-member origin rows in their cluster files "
         "with the same date; recomputed severity with M2's own `severity_for()`; and regenerated "
         f"{SEC}2, {SEC}3.10, {SEC}4 and {SEC}5 above (its log is `finalize_verifier_fixes_log.json` in the same "
         "folder). Nothing was deleted. merge_gaps.py and finalize_registers.py were not re-run; after a re-run of "
         "either, re-run finalize_verifier_fixes.py.", ""]
    L += FR.table_md(["Registry or cluster row", "Field", "Old", "New", "Reason or note"],
                     [(a, b, c, d, MG.md_cell(e, 300)) for a, b, c, d, e in changes])
    L += ["", f"Rows now: {gv['n']} ({gv['merge']} from the M2 merge, {gv['fin']} added in the finalize pass); "
              f"{gv['high']} high severity, {gv['openunk']} open or unknown.", ""]
    new94 = FR.put_tail(new94, f"## 9. Finalize fixes ({DATE} PT)", "\n".join(L) + "\n")
    eol = "\r\n" if md_raw.count(b"\r\n") == md_raw.count(b"\n") else "\n"
    data94 = new94.replace("\n", eol).encode("utf-8")
    return {"G": G, "clusters": cl_files, "stats": stats, "md_new": data94, "md_old": md_raw, "changes": changes,
            "before": gap_values(before_rows), "after": gv, "n_fixed": n_fixed, "n_open": n_open,
            "n_links": n_links}


# ----------------------------------------------------------------------------- note 97 (FV-05)
def note97_edit(sh):
    raw = N97.read_bytes()
    text = raw.decode("utf-8")
    lines = text.split("\n")
    claims_ln = [ln for ln in lines if ln.startswith("- **Claims** (")]
    m = re.search(r"\*\*Claims\*\* \((\d+) files, (\d+) rows\)", claims_ln[0])
    assert int(m.group(2)) == sh["total"] - sh["n_sy"], m.group(0)
    u, c = sh["unv"], sh["corr"]
    after = f"IU ({u['IU']}%)."
    ins = (f" [{TAG} (FV-05): this census counts {m.group(1)} claim files and leaves out SY_claims.csv "
           f"({sh['n_sy']} rows), and its cluster shares also leave out DL_claims.csv ({sh['n_dl']} rows); with "
           f"both, the highest unverified-or-not-checked shares are DL ({sh['dl_unv']} of {sh['n_dl']} rows), AC "
           f"({u['AC']}%), SY ({u['SY']}%), SC ({u['SC']}%) and IU ({u['IU']}%), and DL and SY have "
           f"{c['DL']:.0f}% corrected or refuted (report {SEC}17.2).]")
    idx = [i for i, ln in enumerate(lines) if ln.startswith("- **Corrected or refuted, by cluster:**")]
    assert len(idx) == 1
    ln = lines[idx[0]]
    if ins.strip() in ln:
        res = "present"
    else:
        assert ln.count(after) == 1, after
        k = ln.index(after) + len(after)
        lines[idx[0]] = ln[:k] + ins + ln[k:]
        res = "applied"
    new = "\n".join(lines).encode("utf-8")
    assert len(new.decode("utf-8").split("\n")) == len(lines)
    return new, raw, [{"file": rel(N97), "kind": "insert", "anchor": "(j.2) Corrected or refuted, by cluster",
                       "result": res, "finding": "FV-05"}]


# ----------------------------------------------------------------------------- report edits
def report_edits(doc, v, sh, k, gf, pc):
    u, c = sh["unv"], sh["corr"]
    L96 = lambda t: f"[96 {t}](<{NREL}/96_null_search_register.md>)"  # noqa: E731
    t96 = (NOTES / "96_null_search_register.md").read_text(encoding="utf-8")
    assert "### T08 \u00b7 Expert beliefs" in t96 and "### T10 \u00b7 k >= 4 bounds and the ratio question" in t96
    conf = {r["global_id"]: r for r in rd(NOTES / "95_conflicts_register.csv")}
    assert conf["E142-X-018"]["status"] == conf["E142-X-039"]["status"] == "resolved"
    assert conf["E142-X-426"]["status"] == "open" and conf["E142-X-470"]["status"] == "resolved"
    sy = {r["local_id"]: r for r in rd(RECON / "SY_gaps.csv")}
    assert sy["SY-G-001"]["status"] == "fixed" and sy["SY-G-002"]["status"] == "open"
    assert sy["SY-G-004"]["status"] == "open" and "Dedup keys" in sy["SY-G-002"]["title"]
    n_logs = len(pc["kept"])
    W = WORDS
    # author line
    doc.sub("Prepared for the user by claude-opus-5-5 (workflow 2, report writer; QA findings applied by the workflow-2 "
            "QA fixer; registers and generated tables re-synchronised by the finalize pass), 2026-11-30 PT.",
            "Prepared for the user by claude-opus-5-5 (workflow 2, report writer; QA findings applied by the workflow-2 "
            "QA fixer; registers and generated tables re-synchronised by the finalize pass; final verification "
            "findings applied by the finalize fixer), 2026-11-30 PT.", "FV-all")
    # FV-02 counts: abstract, section 15 heading and build summary, section 15.1 heading
    doc.rsub(r"\([\d,]+ rows after the finalize pass; [\d,]+ open and \d+ of unknown status, \d+ high severity\)",
             f"({fmt(v['n'])} rows after the finalize pass; {fmt(v['open'])} open and {v['unknown']} of unknown "
             f"status, {v['high']} high severity)", "FV-02")
    doc.rsub(r"## 15\. Gaps, holes and blindspots: [\d,]+ registered rows, [\d,]+ open or unknown, \d+ high severity",
             f"## 15. Gaps, holes and blindspots: {fmt(v['n'])} registered rows, {fmt(v['openunk'])} open or unknown, "
             f"{v['high']} high severity", "FV-02")
    doc.rsub(r"the finalize pass of 30 November reclassified \d+ rows, updated \d+ statuses and added \d+ rows "
             r"\([\d,]+ rows in all\), each with a dated note in the row; and \d+ \"see also\" links"
             r"(?: \(\d+ from the merge and \d+ added in the finalize pass\))? join",
             f"the finalize pass of 30 November reclassified {v['reclass']} rows, updated {v['status_updates']} "
             f"statuses and added {v['fin']} rows ({fmt(v['n'])} rows in all), each with a dated note in the row; and "
             f"{v['links']} \"see also\" links ({v['m2_links']} from the merge and {v['links'] - v['m2_links']} added "
             "in the finalize pass) join", "FV-02")
    doc.rsub(r"### 15\.1 The \d+ high-severity rows", f"### 15.1 The {v['high']} high-severity rows", "FV-02")
    # FV-03
    doc.sub(f"| k = 3 lower bound, N\u00b7exp(\u2212(C+o(1))\u221aln N) | C = {k['ehps']} (EHPS, \"Duke Math. J., to "
            f"appear\" per author pages; no DOI) | C = {k['tery']} (555tery, Lean in the author's CI); C = 2.219927 "
            f"(Strjker) | C \u2208 [0, {k['ehps']}]; C = 0 is not excluded |",
            f"| k = 3 lower bound, N\u00b7exp(\u2212(C+o(1))\u221aln N) | C = {k['behrend']} (Behrend 1946, refereed); "
            f"C = {k['ehps']} (EHPS, accepted per two author pages, unpublished, no DOI; register E142-X-426, open) | "
            f"C = {k['tery']} (555tery, Lean in the author's CI); C = 2.219927 (Strjker) | C \u2208 [0, "
            f"{k['behrend']}] on refereed work, [0, {k['ehps']}] counting EHPS; C = 0 is not excluded |", "FV-03")
    doc.sub(f"and the lower constant is {k['ehps']} or {k['tery']} depending on whether one admits an unreplayed Lean "
            "proof.",
            f"and the lower constant is {k['behrend']}, {k['ehps']} or {k['tery']} depending on whether one admits "
            "refereed work only, an accepted but unpublished paper, or an unreplayed Lean proof.", "FV-03")
    # FV-11
    doc.sub("The question has essentially no literature of its own, and no version of `142.lean`",
            f"In the sources searched ({L96('T10')}), the question has essentially no literature of its own, and no "
            "version of `142.lean`", "FV-11")
    doc.sub("and \"Behrend is sharp\" has no published heuristic model at all; lower-bound constants stall",
            f"and no published heuristic model for \"Behrend is sharp\" was found ({L96('T08')}); lower-bound "
            "constants stall", "FV-11")
    doc.sub("Folklore without a model: \"Behrend is sharp\" has no published heuristic model, and the 2009 poll",
            f"Folklore without a model: no published heuristic model for \"Behrend is sharp\" was found "
            f"({L96('T08')}), and the 2009 poll", "FV-11")
    # FV-09
    doc.sub("against a prebuilt Mathlib `0df444a` (formal-conjectures' pinned build, found outside the project and "
            "used read-only), with the exact",
            "against a prebuilt Mathlib `0df444a` (formal-conjectures' pinned build in another agent's workspace "
            "outside the project, a checkout at the fork-only commit `b33be91`; used read-only through `LEAN_PATH`, "
            "not rebuilt, olean integrity not verified, registry E142-G-0712), with the exact", "FV-09")
    # FV-08
    doc.sub("| resolved / source-dependent by version |",
            "| resolved (both rows; the value depends on the version) |", "FV-08")
    # FV-07
    doc.sub("were high until the finalize pass corrected them in place and closed their rows (E142-G-0024, "
            "E142-G-0023); this report uses 4096 and 51,219.",
            "were high until the finalize pass added dated corrections next to every j \u2264 2048 in note 23 and the "
            "window qualifier to every register statement of 52,406 (C19 itself is workflow task text and still says "
            "52,406), and closed both rows (E142-G-0024, E142-G-0023); this report uses 4096 and 51,219.", "FV-07")
    # FV-05
    link97 = f"[97 {SEC}(j.2)](<{NREL}/97_synthesis_reasoning_modes.md>)"
    doc.sub(f"and lowest for the formal-variants note ({c['FV']}%, after the finalize pass closed FV-C-036 as refuted) "
            f"and the plateau note (0%); the share unverified or not checked was highest for analogues ({u['AC']}%), "
            f"structure and critique ({u['SC']}%) and the imported upper bounds ({u['IU']}%) ({link97}).",
            f"and lowest for the formal-variants note ({c['FV']}%, after the finalize pass closed FV-C-036 as refuted) "
            "and, at 0%, the plateau note, note 97's own rows and the post-snapshot delta; the share unverified or "
            f"not checked was highest for the {W[sh['n_dl']]}-row post-snapshot delta (all {W[sh['n_dl']]} rows), "
            f"analogues ({u['AC']}%), note 97's own rows ({u['SY']}%), structure and critique ({u['SC']}%) and the "
            f"imported upper bounds ({u['IU']}%) ({link97}, whose census leaves out SY_claims.csv and whose shares "
            "leave out the delta; the figures for note 97's rows and the delta come from the finalize pass's recount "
            "of the reconciled claim files).", "FV-05")
    # FV-06
    doc.sub("Close the note-25 rows that still call the grammar patch too weak, harmonise label mappings and dedup "
            "keys across the reconciled files, merge the duplicate rows on Rankin's year, and fold note 23's "
            "Proposition D into Lemma G.",
            "The note-25 grammar rows and the duplicate Rankin-year rows were closed in the finalize pass of 30 "
            "November (SY-G-001; E142-X-470). Harmonise label mappings and dedup keys across the reconciled files "
            "(SY-G-004, SY-G-002), and fold note 23's Proposition D into Lemma G.", "FV-06")
    # FV-10 and FV-01 (section 18.1)
    doc.sub("The local git index shows that other agents have committed the whole notes folder (including the `X_*` "
            "inventories, the registers and `reconciled/`), this report and the computation folder to the shared "
            "repository's main branch (commit 2e40860, 30 November 07:25 PT, equal to origin/main as last fetched; "
            "the repository is public per registry E142-G-0661).",
            "The local git index shows that other agents have committed the notes folder (including the `X_*` "
            "inventories, the registers and `reconciled/`), this report and the computation folder to the shared "
            "repository's main branch (first observed at commit 2e40860, 30 November 07:25 PT; other agents have "
            "committed since; the repository is public per registry E142-G-0661).", "FV-10")
    pre = [Path(p).name for p in gf["drive_pre"]]
    assert sum(p.startswith("X_") for p in pre) == 2 and sum(p.startswith("V_") for p in pre) >= 3, pre
    assert all(any(p.startswith(n + "_") for p in pre) for n in ("00", "05", "09", "24")), pre
    redaction = ("Until the QA fixer's redaction of 30 November, 32 lines of the registers and `reconciled/` files "
                 "named the inferred real identity of a forum account; those lines now read \"a named researcher "
                 "(inference unverified)\", but earlier versions remain in the repository history.")
    doc.sub("Committed files carry absolute local paths in note 00's source table, notes 05, 09 and 24, several "
            "`V_*` ledgers, two `X_*` inventories and three cross-model-audit logs (registry row E142-G-1763 since the "
            "finalize pass; on 30 November the finalize privacy pass replaced these paths in every prose file and left "
            "only the three raw logs unchanged, because manifests pin their hashes), and, until the QA fixer's "
            "redaction of 30 November, 32 lines of the registers and `reconciled/` files that named the inferred real "
            "identity of a forum account; those lines now read \"a named researcher (inference unverified)\", but "
            "earlier versions remain in the repository history.",
            "Earlier committed versions of note 00's source table, notes 05, 09 and 24, several `V_*` ledgers and two "
            "`X_*` inventories carried absolute local paths. On 30 November the finalize privacy pass replaced these "
            "paths in every prose file, and the main branch now holds the scrubbed versions; the earlier versions "
            "remain in the repository history (registry row E142-G-1763). "
            f"{W[n_logs].capitalize()} cross-model-audit logs still hold the project-root path in Python tracebacks "
            "and were left unchanged because manifests pin their hashes. They match the repository's `*.log` ignore "
            "rule, are untracked and appear in no commit, so they have not been published. " + redaction, "FV-01")
    # FV-04
    changed = registers_changed_since_delivery(QA.read_text(encoding="utf-8"))
    assert len(changed) == 4, changed
    doc.sub("; the five register files above still had the hashes listed. Both scripts live in the same ephemeral "
            "scratchpad as the generator, so these hashes identify them but do not preserve them.",
            f"; the five register files were then at their delivery-time versions, {WORDS[len(changed)]} of which the "
            f"QA redaction and the finalize pass have since changed (the first 16 hex digits of their earlier hashes are in "
            f"99_qa_audit.md {SEC}3.2, column 'SHA-256 before'; 96_null_search_register.md is unchanged); the table "
            "above lists the current hashes. Both scripts then lived only in the ephemeral scratchpad; adapted copies "
            "are now preserved in the project (finalize paragraph below).", "FV-04")
    doc.sub("That redaction changed four of the hashed registers, which now have these SHA-256 values:",
            "That redaction changed four of the hashed registers, which then had these SHA-256 values (superseded by "
            "the finalize pass; current values in the table above):", "FV-04")
    # FV-13
    doc.sub("**Other works cited** (added in QA on 30 November; identifiers and read status as recorded in the claims "
            "ledger rows named, not re-resolved by the QA fixer)",
            "**Other works cited** (added in QA on 30 November and completed in the finalize pass; identifiers and "
            "read status as recorded in the claims ledger rows named, not re-resolved by the QA fixer or the finalize "
            "pass)", "FV-13")
    ledger = {r["global_id"]: r for r in rd(NOTES / "93_claims_ledger.csv")}
    new_rows = []
    for cells, need in REF_ROWS:
        for gid, subs in need.items():
            blob = " ".join(ledger[gid][x] for x in ("statement", "qualifier", "sources", "correction_note",
                                                      "verify_status"))
            for s in subs:
                assert s in blob, (gid, s)
            assert gid in cells[2], (gid, cells[2])
        assert all("|" not in x for x in cells)
        new_rows.append("| " + " | ".join(cells) + " |")
    gr = ("| Green\u2013Ruzsa, sum-free sets in abelian groups | [arXiv:math/0307142](https://arxiv.org/abs/math/0307142) "
          "| arXiv record (title and authors) read by the QA fixer on 30 Nov; source of E142-C-0348; the cyclic-group "
          "formula applied by QA reviewer A |")
    doc.after(gr + "\n", "\n".join(new_rows) + "\n", "FV-13", marker=new_rows[0])
    doc.sub("QA note: other works named in the section 10 tables (the square-difference, shifted-prime, Sidon and "
            "3-sunflower records, the matrix-multiplication preprints and the Brown\u2013Erd\u0151s\u2013S\u00f3s portal) "
            "still have no row here; each should get an identifier or \"identifier not recorded\" in the next "
            "references pass.",
            "*QA note of 30 November (works named in the section 10 tables without a reference row): resolved in the "
            "finalize pass, which added the rows above for the square-difference, shifted-prime, Sidon and "
            "3-sunflower records, the matrix-multiplication results and the Brown\u2013Erd\u0151s\u2013S\u00f3s portal, "
            "with identifiers and read status from the claims-ledger rows named (FV-13).*", "FV-13")
    return redaction, len(new_rows)


def methods_paragraph(r):
    n = len(FINDINGS)
    sev = collections.Counter(f[1] for f in FINDINGS)
    return (f"**Finalize fixes (30 November 2026 PT).** The workflow's final verification of this report and of "
            f"99_qa_audit.md reported {n} findings ({sev['medium']} medium, {sev['low']} low). "
            "`reconciled/tools/finalize_verifier_fixes.py` applied them as anchored edits: it closed "
            f"{WORDS[r['n_fixed']]} older privacy rows of the gap registry as fixed and added dated notes to "
            f"{WORDS[r['n_open']]} more and to E142-G-1763 (FV-01, FV-02), corrected the passages that "
            f"99_qa_audit.md {SEC}8 lists, added reference rows for the works named in the section 10 tables "
            "(FV-13), and re-ran `fill_tables.py`, `check_tables.py` and `assert_numbers.py`, the last extended to the "
            f"corrected passages; 99_qa_audit.md {SEC}8 records every finding, its outcome and the checker outputs.")


def state_sentence(untracked, modified, now, head, n_cl):
    upaths = [p for _, p in untracked]
    mpaths = [p for _, p in modified]
    nd = "research_notes/Erd\u0151s 142 Opus research dossier/"
    assert all(p.startswith(nd + "reconciled/tools/") for p in upaths), upaths
    for p in ("reconciled/tools/report/fill_tables.py", "reconciled/tools/finalize_text.py",
              "reconciled/tools/finalize_verifier_fixes.py"):
        assert nd + p in upaths, p
    need = ["reports/Erd\u0151s 142 Opus research dossier.md"] + [nd + x for x in (
        "94_gaps_registry.csv", "94_gaps_registry.md", "23_ratio_question_and_erdos_sources.md",
        "25_formal_variants_fidelity_bridge.md", "92_cross_model_dedup.md", "97_synthesis_reasoning_modes.md",
        "99_qa_audit.md", "reconciled/R_analogues-connections_digest.md", "reconciled/R_formal-ai_digest.md",
        "reconciled/R_k3-lower_digest.md", "reconciled/tools/finalize_registers.py")]
    for p in need:
        assert p in mpaths, p
    digests = [p for p in mpaths if re.fullmatch(re.escape(nd) + r"reconciled/R_[A-Za-z0-9_-]+_digest\.md", p)]
    gapfiles = [p for p in mpaths if re.fullmatch(re.escape(nd) + r"reconciled/[A-Z0-9]+_gaps\.csv", p)]
    assert len(gapfiles) == n_cl, gapfiles
    return (f"When the finalize pass ended (`git status` read on 30 November 2026 at {now} PT, HEAD {head}), "
            f"{len(upaths)} of its files were untracked (its scripts and logs under `reconciled/tools/`, including "
            f"`reconciled/tools/report/` and `finalize_verifier_fixes.py`) and {len(mpaths)} tracked files carried its "
            f"uncommitted edits (among them this report, the gap registry and {WORDS[n_cl]} cluster gap files, notes "
            f"23, 25, 92, 97 and 99, {WORDS[len(digests)]} digests and `finalize_registers.py`); 99_qa_audit.md "
            f"{SEC}8.6 lists them all. Keep master copies until they are committed.")


# ----------------------------------------------------------------------------- 99 edits (FV-12 and section 8)
def qa_cells(text, gv):
    lines = text.split("\n")
    end2 = lines.index("## 3. Privacy fixes in workflow-2 files")
    ev = []
    for qid in QA_CLOSE:
        extra = ""
        if qid == "QA-A-21":
            extra = f"; the class table now shows error {gv['err_rows']} with {WORDS[gv['err_high']]} high rows"
        if qid == "QA-B-12":
            extra = f"; FV-01 and FV-02 in {SEC}8 complete it"
        add = f" [Closed in the finalize pass, 2026-11-30 PT: see {SEC}7.5{extra}.]"
        idx = [i for i in range(end2) if lines[i].startswith(f"| {qid} | ")]
        assert len(idx) == 1, qid
        ln = lines[idx[0]]
        if add.strip() in ln:
            ev.append({"file": rel(QA), "kind": "cell", "anchor": qid, "result": "present", "finding": "FV-12"})
            continue
        assert ln.endswith(" |")
        lines[idx[0]] = ln[:-2] + add + " |"
        ev.append({"file": rel(QA), "kind": "cell", "anchor": qid, "result": "applied", "finding": "FV-12"})
    return "\n".join(lines), ev


def section8(ctx):
    v0, v1, sh, k = ctx["gv_before"], ctx["gv_after"], ctx["shares"], ctx["const"]
    gf, now = ctx["git"], ctx["now"]
    W = WORDS
    n_cl = W[len(ctx["reg"]["clusters"])]
    pfx = sorted(f.split("_")[0] for f in ctx["reg"]["clusters"])
    cl_names = ", ".join(pfx[:-1]) + f" and {pfx[-1]}_gaps.csv"
    unl, adopted = mergelog_unlinked()
    sev = collections.Counter(f[1] for f in FINDINGS)
    fmtv = {"logs": W[len(ctx["kept"])], "rows": W[len(FV02)], "ehps": k["ehps"], "behrend": k["behrend"],
            "sy": sh["unv"]["SY"], "dl": W[sh["n_dl"]], "s": SEC}
    out_rows = {
        "FV-01": (f"Fixed. Before editing, read-only git showed that each of the {W[len(ctx['kept'])]} logs matches "
                  f"`.gitignore:{gf['ignore_line']}` (`*.log`), is unknown to `git ls-files` and appears in no commit "
                  f"(`git log --all`), and that `git grep` finds drive-letter paths in {len(gf['drive_head'])} files of "
                  f"the three dossier folders at HEAD ({gf['head']}) and in {len(gf['drive_pre'])} files at the "
                  f"pre-scrub commit {PRE_SCRUB}. The sentence now uses the verifier's text, and E142-G-1763 carries a "
                  "dated note with the same fact."),
        "FV-02": (f"Fixed. {W[ctx['reg']['n_fixed']].capitalize()} rows set to fixed and {W[ctx['reg']['n_open']]} "
                  "reviewed and kept open (other forum handles shown as surnames, and the characterisation of forum "
                  "users, stay with the user), each with a dated note; severity recomputed with M2's "
                  f"`severity_for()`; {ctx['reg']['n_links']} 'See also' links added in both directions with "
                  f"E142-G-1763 and E142-G-1764; the {W[ctx['reg']['n_fixed']]} single-member origin rows closed in "
                  f"{cl_names} with the same note (beyond the verifier's fix, so that a re-run of "
                  f"merge_gaps.py keeps the status); 94_gaps_registry.md regenerated with a bullet and {SEC}9; the "
                  f"report's tables and counts regenerated: high severity {v0['high']} -> {v1['high']}, open "
                  f"{fmt(v0['open'])} -> {fmt(v1['open'])}, finalize-pass status updates {v0['status_updates']} -> "
                  f"{v1['status_updates']}, 'see also' links {v0['links']} -> {v1['links']}."),
        "FV-03": (f"Fixed with the verifier's wording; the constants were recomputed here: 2\u221a(2 ln 2) = "
                  f"{k['behrend']}, 2\u221a(ln(24/7)) = {k['ehps']} and 2\u221a(ln(250/73)) = {k['tery']}."),
        "FV-04": ("Fixed. The delivery sentence now says that the registers were then at their delivery-time "
                  f"versions, that {W[len(registers_changed_since_delivery(QA.read_text(encoding='utf-8')))]} of them "
                  f"changed later (first 16 hex digits of the earlier hashes in {SEC}3.2) "
                  f"and that 96 is unchanged (one commit, {gf['c96']} at {gf['c96_time']}, before delivery, and the "
                  "working copy equals it), and that adapted copies of the scripts are preserved; the QA paragraph's "
                  "hashes are marked superseded. The verifier's text was refined to name 96 as unchanged."),
        "FV-05": (f"Fixed. The shares were computed from the {len(sh['corr'])} reconciled claim files and checked "
                  "against count_registers.py; assert_numbers.py now asserts both rankings over every claim file. 97 "
                  f"{SEC}(j.2) carries a dated note. Refined wording: 'note 97's own rows' in both lists."),
        "FV-06": ("Fixed with the verifier's wording, citing SY-G-002 (dedup keys) next to SY-G-004 (label mappings), "
                  "because both rows are open."),
        "FV-07": "Fixed with the verifier's wording; assert_numbers.py checks the new phrase and its condition.",
        "FV-08": "Fixed; both rows read resolved in 95_conflicts_register.csv (asserted).",
        "FV-09": (f"Fixed with the verifier's wording; note 25 {SEC}5 and registry E142-G-0712 support it (no Lean was "
                  "run in this pass)."),
        "FV-10": (f"Fixed: 'first observed at commit 2e40860 ...; other agents have committed since', 'the notes "
                  f"folder', and a sentence generated from `git status` at {now} PT ({len(ctx['untracked'])} untracked "
                  f"files, {len(ctx['modified'])} tracked files with uncommitted edits; {SEC}8.6)."),
        "FV-11": ("Fixed: the three absence claims now cite their null-search groups, linked as 96 T10 and 96 T08 "
                  "(the verifier's text, with links)."),
        "FV-12": (f"Fixed: '[Closed in the finalize pass, 2026-11-30 PT: see {SEC}7.5.]' appended to the "
                  f"{W[len(QA_CLOSE)]} Outcome cells, keeping their text; QA-A-21's adds error {v1['err_rows']} with "
                  f"{W[v1['err_high']]} high rows, and QA-B-12's points to FV-01 and FV-02."),
        "FV-13": (f"Fixed: {ctx['n_refs']} rows added to 'Other works cited' from claims-ledger rows "
                  f"{', '.join(sorted({g for _, need in REF_ROWS for g in need}))}, every identifier asserted against "
                  "its row; 'identifier not recorded' where the ledger has none; the QA note replaced by a dated "
                  "closure line."),
    }
    L = [f"## 8. Finalize fixes ({DATE} PT)", "",
         "Prepared by claude-opus-5-5 (finalize pass, finalize fixer), 2026-11-30 PT. This section was generated by "
         "`research_notes/Erd\u0151s 142 Opus research dossier/reconciled/tools/finalize_verifier_fixes.py` from its "
         "edits and fresh checker runs; its narrative paragraphs are fixed text.", "",
         f"**What this pass did.** The workflow's final verification read the report (SHA-256 "
         f"`{ctx['first_before']['report'][:16]}`) and this file (`{ctx['first_before']['qa'][:16]}`) in full, "
         f"recounted the register counts, re-checked primary sources and reported {len(FINDINGS)} findings: "
         f"{sev['medium']} medium and {sev['low']} low. This pass applied all of them as exact, anchored edits to files "
         f"in the three dossier folders: the report, the gap registry and {n_cl} cluster gap files, note 97, this file "
         "and the report scripts. Every number written was computed by the script from the registers, the privacy-scrub "
         "log or read-only git, and asserted; `assert_numbers.py` was extended to the corrected passages and re-run. "
         "Nothing was deleted: every changed register row keeps its text and carries a dated note beginning "
         f"'[{TAG}', and every closed finding keeps its row. No git command that changes state was run (git was used "
         "only for status, grep, check-ignore, ls-files, log, rev-parse and hash-object); no other model's code was "
         "run; nothing was fetched from the web. Two earlier runs of the script in the same session were rolled back "
         "from master copies of the files taken before the pass: the first stopped at the re-run check of "
         "sync_report_prose.py (the author line was not yet listed as superseded), and the second appended the FV-01 "
         "note to E142-G-1763 a second time because the note named the moving HEAD commit; the note now names none and "
         "is rewritten, never added, on a re-run.", "",
         "**Tool revisions.** Three earlier finalize scripts were made safe to re-run after this pass, each with a "
         "dated note in its docstring: `reconciled/tools/finalize_registers.py` (add_row accepts later dated notes and "
         f"'See also' links on its new rows; put_tail keeps 94 {SEC}9), `reconciled/tools/report/sync_report_prose.py` "
         f"(its {W[ctx['superseded']]} passages rewritten here, the author line among them, are logged as superseded) "
         "and `reconciled/tools/finalize_qa_section.py` "
         f"(a re-run keeps this section). The hashes in {SEC}7.1 and {SEC}7.9 of these scripts and of "
         f"`assert_numbers.py` are superseded by {SEC}8.8.", "",
         f"### 8.1 Findings and outcomes", ""]
    L += table(["ID", "Severity", "Location", "Problem", "Outcome"],
               [(i, s, loc, prob.format(**fmtv), out_rows[i]) for i, s, loc, prob in FINDINGS])
    L += ["", "No finding was left unfixed. Deviations from the verifier's suggested texts are named in the "
              "Outcome column (FV-02, FV-04, FV-05, FV-06, FV-10, FV-11).", "", "### 8.2 Register edits", ""]
    L += table(["Registry or cluster row", "Field", "Old", "New", "Reason or note (shortened)"],
               [(a, b, c, d, trunc(e, 220)) for a, b, c, d, e in ctx["reg"]["changes"]])
    L += ["", f"94_gaps_registry.md: {SEC}2, {SEC}3.10, {SEC}4 and {SEC}5 regenerated with finalize_registers.gen_94(); "
              f"a bullet and {SEC}9 added.", "", "### 8.3 Report, note and section 2 edits", ""]
    L += table(["File", "Kind", "Anchor or row (start)", "Result", "Finding"],
               [(e["file"], e["kind"], e["anchor"], e["result"], e["finding"]) for e in ctx["text_events"]])
    L += ["", "Then `fill_tables.py` re-filled the generated blocks of the report (the gap class table, the "
              f"high-severity table and the {SEC}20 hash table changed).", "", "### 8.4 Counts after the fixes", ""]
    L += table(["Quantity", "Before this pass", "After"],
               [("gap registry rows", v0["n"], v1["n"]), ("gaps open", v0["open"], v1["open"]),
                ("gaps unknown", v0["unknown"], v1["unknown"]), ("gaps accepted", v0["accepted"], v1["accepted"]),
                ("gaps fixed", v0["fixed"], v1["fixed"]), ("gaps refuted", v0["refuted"], v1["refuted"]),
                ("gaps open or unknown", v0["openunk"], v1["openunk"]), ("gaps severity high", v0["high"], v1["high"]),
                ("gaps severity medium", v0["medium"], v1["medium"]), ("gaps severity low", v0["low"], v1["low"]),
                ("high rows that are concerns or dilemmas", v0["hi_concern_dilemma"], v1["hi_concern_dilemma"]),
                ("class error: rows / high", f"{v0['err_rows']} / {v0['err_high']}", f"{v1['err_rows']} / {v1['err_high']}"),
                ("'see also' links (from the merge)", f"{v0['links']} ({v0['m2_links']})",
                 f"{v1['links']} ({v1['m2_links']})"),
                ("finalize-pass status updates", v0["status_updates"], v1["status_updates"]),
                ("claims ledger rows", ctx["n_claims"], ctx["n_claims"]), ("conflicts", ctx["n_conf"], ctx["n_conf"]),
                ("conflicts open", ctx["conf_open"], ctx["conf_open"])])
    L += ["", "### 8.5 Checker outputs (fresh runs)", "", "`check_tables.py` on the report:", "", "```",
          ctx["check_tables"], "```", "", "`assert_numbers.py` on the report and the registers:", "", "```",
          ctx["assert_numbers"], "```", "", "Re-run checks of the earlier finalize scripts (summary lines):", "", "```"]
    L += ctx["noop_lines"] + ["```", "", "### 8.6 Repository state when the pass ended", "",
                              f"`git status` (read only) on 30 November 2026 at {now} PT; HEAD {gf['head']}, "
                              f"origin/main as last fetched {gf['origin_main']}. The raw logs kept by the finalize "
                              f"privacy pass: ignored by `.gitignore:{gf['ignore_line']}`, untracked, in no commit. "
                              f"Drive-letter paths in the three dossier folders: {len(gf['drive_head'])} files at HEAD "
                              f"and in the tracked working tree, {len(gf['drive_pre'])} files at {PRE_SCRUB}.", ""]
    L += table(["State", "File"], [("untracked", p) for _, p in ctx["untracked"]] +
               [(f"modified ({c})", p) for c, p in ctx["modified"]])
    L += ["", "### 8.7 Privacy scan of the files this pass wrote", "",
          f"{ctx['privacy']['files']} files scanned (identifiers read at run time from the environment and the agent "
          f"file, never written): {ctx['privacy']['identifiers']} user identifiers, "
          f"{ctx['privacy']['drive_letter_paths']} drive-letter paths, {ctx['privacy']['email_addresses']} e-mail "
          f"addresses, {ctx['privacy']['users_segments']} 'users' path segments, of which "
          f"{ctx['privacy']['users_segments_in_public_urls']} in public university URLs (third-party).", "",
          "### 8.8 Hashes of the files this pass wrote or regenerated", ""]
    L += table(["File", "SHA-256 before this pass", "SHA-256 after"],
               [(f"`{p}`", f"`{ctx['first_before'].get('files', {}).get(p, '(new)')}`", f"`{h}`")
                for p, h in ctx["hashes_after"]])
    L += ["", "This file's own hash and the log's are not given here, because writing them would change them; "
              "the log `reconciled/tools/finalize_verifier_fixes_log.json` records this file's hash.", "",
          "### 8.9 Remaining known issues", "",
          "- The Pollard\u2013Codex record date: the Diderot record shows no time zone, so the PT date in the report "
          "stays a QA note (QA-A-13).",
          "- Cross-cutting resolution C19 still says 52,406; it is workflow task text, not a project file.",
          "- Ledger row E142-C-0461 still says not-checked although note 27 confirms the value; SY-G-004 (label "
          f"mappings) and SY-G-002 (dedup keys) stay open; {fmt(unl)} of {fmt(adopted)} adopted map rows still carry no "
          "global claim ID.",
          "- Open for a human or a non-Claude check: E142-G-0674 and E142-G-0861 (K\u0131ral), E142-G-0712 (olean "
          "integrity of the shared Mathlib build).",
          "- For the user: E142-G-0287 and E142-G-0659 (other forum handles shown as surnames; how older notes "
          f"characterise forum users), E142-G-1763 (the {W[len(ctx['kept'])]} raw logs are git-ignored and untracked, "
          "so a forced add would publish their paths), the repository history that holds pre-scrub and pre-redaction "
          "texts, and the untracked bytecode cache.",
          f"- The 'SHA-256 at read time' input tables in 94 {SEC}1 and 96 {SEC}1 now also predate this pass's edits of "
          f"{n_cl} cluster gap files.",
          f"- Re-run order: merge_gaps.py, then finalize_registers.py, then this script. finalize_qa_section.py now "
          f"keeps this section, but its fixed text in {SEC}7.10 predates these fixes (its QA-B-13 and 2e40860 items "
          "are closed here).",
          f"- Other agents commit and push these folders on their own schedule; {SEC}8.6 lists what was uncommitted "
          "when this pass ended. Keep master copies and verify hashes after writing.", ""]
    return "\n".join(L) + "\n"


# ----------------------------------------------------------------------------- main
def main():
    ap = argparse.ArgumentParser()
    g = ap.add_mutually_exclusive_group(required=True)
    g.add_argument("--dry-run", action="store_true")
    g.add_argument("--apply", action="store_true")
    args = ap.parse_args()
    started = datetime.datetime.now(PT)

    runs = []
    if LOG.exists():
        runs = json.loads(LOG.read_text(encoding="utf-8")).get("runs", [])
        for r in runs:
            if r.get("status") == "in progress":
                r["status"] = "stopped before completion (a check failed); a later run completed the pass"
    targets = {"report": REPORT, "qa": QA, "n97": N97, "g94": G94, "m94": M94}
    raw0 = {k: p.read_bytes() for k, p in targets.items()}
    if runs:
        first_before = runs[0]["first_before"]
    else:
        first_before = {"report": sha(raw0["report"]), "qa": sha(raw0["qa"]), "files": {}}

    pc = FR.privacy_counts()
    gf = git_facts(pc["kept"])
    k = constants()
    sh = claim_shares()
    cr = json.loads(run(RTOOLS / "count_registers.py")[0])
    for p in ("SY", "DL"):
        st = cr["per_file_status"][f"{p}_claims.csv"]
        n = sum(st.values())
        assert round(100 * (st.get("unverified", 0) + st.get("not-checked", 0)) / n, 1) == sh["unv"][p], p
        assert round(100 * (st.get("corrected", 0) + st.get("refuted", 0)) / n, 1) == sh["corr"][p], p

    # ---- registers (in memory)
    reg = register_edits(gf, pc)
    first_before.setdefault("gap_values", reg["before"])  # counts before the first run of this pass
    gv1 = reg["after"]
    assert gv1["hi_concern_dilemma"] * 2 > gv1["high"], "section 15 says concerns and dilemmas carry most high rows"
    assert gv1["hi_abs_path"] > 0, "section 15.1 still names absolute paths among the high-severity themes"
    # ---- note 97 (in memory)
    n97_new, n97_raw, n97_ev = note97_edit(sh)
    # ---- report (in memory)
    rdoc = Doc(rel(REPORT), raw0["report"].decode("utf-8"))
    assert "\r\n" not in rdoc.text
    redaction, n_refs = report_edits(rdoc, gv1, sh, k, gf, pc)
    rdoc.para_after("**Finalize pass (30 November 2026 PT).**", methods_paragraph(reg), "FV-all")

    if args.dry_run:
        for e in reg["G"].events + [e for C in reg["clusters"].values() for e in C.events]:
            if e["result"] == "applied":
                print("  register", e["key"], e.get("column", ""), e["op"])
        for e in n97_ev + rdoc.events:
            print("  text", e["result"], e["kind"], e["finding"], e["anchor"])
        print(json.dumps({"before": reg["before"], "after": gv1}, ensure_ascii=False))
        print("dry run: nothing written")
        return

    # ---- write registers, note 97 and the report
    written = {}

    def put(path, data, old):
        if data != old:
            Path(path).write_bytes(data)
        written[rel(path)] = sha(data)

    for path, R in [(G94, reg["G"])] + [(RECON / f, C) for f, C in reg["clusters"].items()]:
        if rel(path) not in first_before["files"]:
            first_before["files"][rel(path)] = sha(R.before)
        put(path, R.text().encode("utf-8"), R.before)
    for key, path in (("m94", M94), ("n97", N97), ("report", REPORT)):
        first_before["files"].setdefault(rel(path), sha(raw0[key]))
    put(M94, reg["md_new"], reg["md_old"])
    put(N97, n97_new, n97_raw)
    put(REPORT, rdoc.text.encode("utf-8"), raw0["report"])
    h79 = hashes_79(raw0["qa"].decode("utf-8"))
    for p in (RTOOLS / "assert_numbers.py", TOOLS / "finalize_registers.py", RTOOLS / "sync_report_prose.py",
              TOOLS / "finalize_qa_section.py", HERE):
        written[rel(p)] = sha(p.read_bytes())
        if p != HERE:  # hashes before this pass, as recorded in 99 section 7.9
            first_before["files"].setdefault(rel(p), h79[rel(p)])
    run_rec = {"script": rel(HERE), "script_sha256": sha(HERE.read_bytes()),
               "started_pt": started.strftime("%Y-%m-%d %H:%M:%S"), "first_before": first_before}
    LOG.write_bytes((json.dumps({"banner": BANNER, "author": AUTHOR, "date_pt": DATE,
                                 "runs": runs + [dict(run_rec, status="in progress")]},
                                ensure_ascii=True, indent=1) + "\n").encode("ascii"))

    # ---- generated tables and checks
    ft = run(RTOOLS / "fill_tables.py")[0]
    assert "missing []" in ft and "left []" in ft, ft
    ct = run(RTOOLS / "check_tables.py")[0]
    assert ct.endswith("bad rows 0"), ct
    an = run(RTOOLS / "assert_numbers.py")[0]
    assert an.endswith("ALL OK"), an[-2000:]

    # ---- repository-state sentence (FV-10)
    rtext = REPORT.read_bytes().decode("utf-8")
    rdoc2 = Doc(rel(REPORT), rtext)
    untracked, modified = git_state()
    now = datetime.datetime.now(PT).strftime("%H:%M")
    sent = state_sentence(untracked, modified, now, gf["head"], len(reg["clusters"]))
    rdoc2.upsert_sentence(redaction, "When the finalize pass ended (", "Keep master copies until they are committed.",
                          sent, "FV-10")
    put(REPORT, rdoc2.text.encode("utf-8"), rtext.encode("utf-8"))
    ct = run(RTOOLS / "check_tables.py")[0]
    assert ct.endswith("bad rows 0"), ct
    an = run(RTOOLS / "assert_numbers.py")[0]
    assert an.endswith("ALL OK"), an[-2000:]
    written[rel(REPORT)] = sha(REPORT.read_bytes())
    for p in (G94, M94):
        written[rel(p)] = sha(p.read_bytes())

    # ---- no-op checks of the earlier finalize scripts
    noop = []
    o, _ = run(TOOLS / "finalize_registers.py", "--check-md")
    noop.append("finalize_registers.py --check-md: " + o.splitlines()[-1])
    assert "{'94': True, '95': True, '93': True}" in o and "mismatches: 0" in o, o
    o, _ = run(TOOLS / "finalize_registers.py", "--dry-run")
    tail = [x for x in o.splitlines() if x.startswith(("edits applied", "md changes"))]
    noop += ["finalize_registers.py --dry-run: " + x for x in tail]
    assert "edits applied in memory: 0" in o and "md changes: {'94': False, '95': False, '93': False}" in o, o[-800:]
    o, _ = run(TOOLS / "finalize_text.py", "--dry-run")
    ev = [x for x in o.splitlines() if x.startswith(("applied ", "present "))]
    noop.append(f"finalize_text.py --dry-run: {sum(x.startswith('present ') for x in ev)} corrections present, "
                f"{sum(x.startswith('applied ') for x in ev)} to apply")
    assert not any(x.startswith("applied ") for x in ev)
    o, _ = run(RTOOLS / "sync_report_prose.py", "--dry-run")
    res = collections.Counter(x.split()[0] for x in o.splitlines() if x.split() and x.split()[0] in
                              ("present", "applied", "superseded", "replaced"))
    noop.append(f"sync_report_prose.py --dry-run: {dict(sorted(res.items()))}")
    assert set(res) <= {"present", "superseded"} and res["superseded"] == 4, res
    _, e = run(RTOOLS / "count_registers.py")
    noop.append("count_registers.py: " + e.splitlines()[-1])

    # ---- 99: FV-12 cells and section 8
    qa_old = QA.read_bytes().decode("utf-8")
    assert "\r\n" not in qa_old
    qa_text, qa_ev = qa_cells(qa_old, gv1)
    first_before["files"].setdefault(rel(QA), sha(raw0["qa"]))
    ctx = {"gv_before": first_before["gap_values"], "gv_after": gv1, "shares": sh, "const": k, "git": gf, "now": now,
           "kept": pc["kept"], "reg": reg, "n_refs": n_refs, "untracked": untracked, "modified": modified,
           "first_before": first_before, "check_tables": ct, "assert_numbers": an, "noop_lines": noop,
           "superseded": res["superseded"],
           "n_claims": len(rd(NOTES / "93_claims_ledger.csv")), "n_conf": None, "conf_open": None,
           "reg_events": [dict(e, file=rel(R.path)) for R in [reg["G"]] + list(reg["clusters"].values())
                          for e in R.events],
           "text_events": n97_ev + rdoc.events + rdoc2.events + qa_ev}
    # on a re-run, edits found present keep the result of the first complete run that applied them
    prev = next((r for r in runs if r.get("status") == "complete"), None)
    if prev:
        first_res = {(e["file"], e["kind"], e["finding"], e["anchor"]): e["result"] for e in prev["text_events"]}
        for e in ctx["text_events"]:
            if e["result"] == "present" and first_res.get((e["file"], e["kind"], e["finding"], e["anchor"])) in (
                    "applied", "applied (first complete run)"):
                e["result"] = "applied (first complete run)"
    conf = rd(NOTES / "95_conflicts_register.csv")
    ctx["n_conf"], ctx["conf_open"] = len(conf), sum(1 for r in conf if r["status"] == "open")
    ctx["hashes_after"] = sorted(written.items())
    # privacy scan over every file written (99 in memory, with its section 8 as it will be written)
    probe = section8(dict(ctx, privacy={"files": 0, "identifiers": 0, "drive_letter_paths": 0, "email_addresses": 0,
                                        "users_segments": 0, "users_segments_in_public_urls": 0}))
    base = qa_text
    kk = base.find("\n## 8. Finalize fixes (")
    if kk >= 0:
        base = base[:kk + 1]
    base = base.rstrip("\n") + "\n\n"
    texts = {p: (ROOT / p).read_text(encoding="utf-8") for p in written}
    texts[rel(QA)] = base + probe
    texts[rel(LOG)] = LOG.read_text(encoding="utf-8")
    pv = privacy_scan(texts)
    assert pv["identifiers"] == 0 and pv["drive_letter_paths"] == 0, {k2: v2 for k2, v2 in pv.items()
                                                                       if k2 != "files_with_identifiers"}
    ctx["privacy"] = pv
    qa_new = base + section8(ctx)
    QA.write_bytes(qa_new.encode("utf-8"))
    written[rel(QA)] = sha(qa_new.encode("utf-8"))

    run_rec.update({"status": "complete", "finished_pt": datetime.datetime.now(PT).strftime("%Y-%m-%d %H:%M:%S"),
                    "values": {"before": reg["before"], "after": gv1, "shares": sh, "constants": k,
                               "git": {kx: vx for kx, vx in gf.items()}, "privacy_scan": {kx: vx for kx, vx in pv.items()
                                                                                    if kx != "files_with_identifiers"}},
                    "register_stats": reg["stats"], "register_events": ctx["reg_events"],
                    "text_events": ctx["text_events"], "fill_tables": ft, "check_tables": ct,
                    "assert_numbers_tail": an.splitlines()[-4:], "noop_checks": noop,
                    "git_status": {"untracked": untracked, "modified": modified, "at_pt": now},
                    "sha256_after": dict(sorted(written.items()))})
    LOG.write_bytes((json.dumps({"banner": BANNER, "author": AUTHOR, "date_pt": DATE, "runs": runs + [run_rec]},
                                ensure_ascii=True, indent=1) + "\n").encode("ascii"))
    print(ct)
    print(an.splitlines()[-1])
    print("\n".join(noop))
    print(json.dumps({"high": [reg["before"]["high"], gv1["high"]], "open": [reg["before"]["open"], gv1["open"]],
                      "links": [reg["before"]["links"], gv1["links"]], "privacy": pv["identifiers"]}))
    print("written:", len(written), "files; log:", rel(LOG))


if __name__ == "__main__":
    main()
