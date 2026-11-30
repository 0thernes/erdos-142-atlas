# AI-assisted working document, not peer-reviewed.
# Prepared for the user by claude-opus-5-5 (finalize pass, register, digest and report synchronizer), 2026-11-30 PT.
"""Finalize pass for the registers of the Erd\u0151s #142 dossier (2026-11-30 PT).

What it does (standard library only; deterministic; idempotent):

1. Applies the registry corrections that the QA pass left for the next pass
   (99_qa_audit.md \u00a74) and the closures that the synthesis rows SY-G-001,
   SY-G-003 and SY-G-033 prescribe. Every edit is declared below with the
   expected old value; nothing is deleted. Changed rows keep their text and get
   a dated note "[Finalize pass 2026-11-30 PT: ...]". New rows are appended
   with the next free IDs.
     - 94_gaps_registry.csv: five class changes (QA-A-21, QA-B-25), status
       updates, two new concern rows (QA-B-12 and the identity redaction).
     - 95_conflicts_register.csv: E142-X-419, -460 and -470 closed, notes.
     - 93_claims_ledger.csv: two new rows (beta_5(6) = 11/17 and the OEIS
       licence), the Kelley-Meka glm_label (SY-G-003), FV-C-036 refuted.
     - 92_merge_log.csv and reconciled/*.csv: the stale cluster rows and the
       52,406 window qualifier (E142-G-0023).
2. Regenerates the counts and tables of 93_CLAIMS.md, 94_gaps_registry.md and
   95_conflicts_register.md from the CSVs, keeping every hand-written part,
   and appends a dated "Finalize pass" section to each. merge_gaps.py and
   merge_claims.py are NOT re-run: they rebuild the registers from the cluster
   files and would drop hand decisions recorded only in the merged registers
   (for example QA-B-11's redaction notes and this pass's new rows). After any
   re-run of those mergers, re-run this script.
3. Writes a JSON log next to this script (first two keys: banner and author).

Every CSV edit rewrites only the edited record, in the record's own quoting
style and line terminator; the whole file is re-parsed afterwards and every
other record must be byte-identical. The md generators are checked against
the current files first (--check-md): regenerating from unedited CSVs must
reproduce the existing generated sections exactly.

Revised by claude-opus-5-5 (finalize pass, finalize fixer), 2026-11-30 PT, so
that a re-run stays idempotent after finalize_verifier_fixes.py: add_row()
accepts an existing new row whose cells differ from the declared row only by
later dated notes or 'See also' links appended to them, and put_tail() keeps
any later top-level section (94 section 9) instead of truncating it. The edits
and the generated text are otherwise unchanged.

Usage (paths resolve from this file's location; nothing outside the notes
folder is written; no network access):
  py -3.12 -I -B finalize_registers.py --check-md   # reproduction check only
  py -3.12 -I -B finalize_registers.py --dry-run    # list the edits, write nothing
  py -3.12 -I -B finalize_registers.py --apply      # apply, regenerate, write the log
"""
import argparse
import collections
import csv
import datetime
import hashlib
import io
import json
import math
import re
import sys
from pathlib import Path
from zoneinfo import ZoneInfo

csv.field_size_limit(10**9)
sys.stdout.reconfigure(encoding="utf-8")

PT = ZoneInfo("America/Los_Angeles")
HERE = Path(__file__).resolve()
TOOLS = HERE.parent
RECON = TOOLS.parent
NOTES = RECON.parent
ROOT = NOTES.parents[1]
LOG = TOOLS / "finalize_registers_log.json"

sys.path.insert(0, str(TOOLS))
import merge_gaps as MG  # noqa: E402  (constants, md helpers and severity rules only; main() is not run)
import merge_claims as MC  # noqa: E402  (md helpers, qclass, counts_table only; main() is not run)

BANNER = "AI-assisted working document, not peer-reviewed."
AUTHOR = ("Prepared for the user by claude-opus-5-5 (finalize pass, register, digest and report "
          "synchronizer), 2026-11-30 PT.")
DATE = "2026-11-30"
TAG = "Finalize pass 2026-11-30 PT"
FIN_CLUSTER = "finalize-pass"
# a dated note or 'See also' link appended to a cell by a later pass (finalize_verifier_fixes.py)
LATER_NOTE = re.compile(r" \[(?:" + re.escape(TAG) + r"|See also E142-G-\d{4} )[^\]]*\]")


def rel(p):
    return Path(p).resolve().relative_to(ROOT).as_posix()


def sha_bytes(b):
    return hashlib.sha256(b).hexdigest()


def sha_file(p):
    return sha_bytes(Path(p).read_bytes())


# ----------------------------------------------------------------------------- raw CSV editing
class RawCSV:
    """A CSV file edited record by record. Untouched records stay byte-identical."""

    def __init__(self, path):
        self.path = Path(path)
        self.before = self.path.read_bytes()
        text = self.before.decode("utf-8")
        parts = text.split("\n")
        lines = [p + "\n" for p in parts[:-1]] + ([parts[-1]] if parts[-1] else [])
        recs, buf, q = [], [], 0
        for ln in lines:
            buf.append(ln)
            q += ln.count('"')
            if q % 2 == 0:
                recs.append("".join(buf))
                buf, q = [], 0
        if buf:
            sys.exit(f"{rel(self.path)}: unbalanced quotes at the end of the file")
        self.recs = recs
        self.rows = [self._parse(r) for r in recs]
        if list(csv.reader(io.StringIO(text, newline=""))) != self.rows:
            sys.exit(f"{rel(self.path)}: record split disagrees with the csv module")
        self.orig_rows = [list(r) for r in self.rows]
        self.n_orig = len(self.rows)
        self.header = self.rows[0]
        self.idx = {}
        for i, row in enumerate(self.rows[1:], 1):
            if row[0] in self.idx:
                sys.exit(f"{rel(self.path)}: duplicate key {row[0]}")
            self.idx[row[0]] = i
        self.events = []

    @staticmethod
    def _parse(rec):
        rows = list(csv.reader(io.StringIO(rec, newline="")))
        if len(rows) != 1:
            sys.exit(f"record does not parse to one row: {rec[:80]!r}")
        return rows[0]

    @staticmethod
    def _term(rec):
        return "\r\n" if rec.endswith("\r\n") else ("\n" if rec.endswith("\n") else "")

    @staticmethod
    def _ser(row, quoting, term):
        buf = io.StringIO(newline="")
        csv.writer(buf, quoting=quoting, lineterminator=term or "\n").writerow(row)
        s = buf.getvalue()
        return s if term else s[:-1]

    def _style(self, i):
        rec, row = self.recs[i], self.rows[i]
        term = self._term(rec)
        for quoting in (csv.QUOTE_MINIMAL, csv.QUOTE_ALL):
            if self._ser(row, quoting, term) == rec:
                return quoting, term
        sys.exit(f"{rel(self.path)}: record {i} matches no standard quoting style")

    def has(self, key):
        return key in self.idx

    def row(self, key):
        return dict(zip(self.header, self.rows[self.idx[key]]))

    def get(self, key, col):
        return self.rows[self.idx[key]][self.header.index(col)]

    def _put(self, key, col, new, op, why):
        i = self.idx[key]
        c = self.header.index(col)
        old = self.rows[i][c]
        if old == new:
            self.events.append({"key": key, "column": col, "op": op, "result": "already applied"})
            return False
        quoting, term = self._style(i)
        row = list(self.rows[i])
        row[c] = new
        self.recs[i] = self._ser(row, quoting, term)
        self.rows[i] = row
        self.events.append({"key": key, "column": col, "op": op, "result": "applied", "before": old,
                            "after": new, "why": why})
        return True

    def set(self, key, col, old, new, why=""):
        cur = self.get(key, col)
        if cur == new:
            return self._put(key, col, new, "set", why)
        if cur != old:
            sys.exit(f"{rel(self.path)} {key}.{col}: expected {old!r}, found {cur!r}")
        return self._put(key, col, new, "set", why)

    def append(self, key, col, text, why=""):
        cur = self.get(key, col)
        if text.strip() in cur:
            return self._put(key, col, cur, "append", why)
        return self._put(key, col, cur + text, "append", why)

    def replace(self, key, col, old, new, why=""):
        cur = self.get(key, col)
        if new in cur:
            return self._put(key, col, cur, "replace", why)
        if cur.count(old) != 1:
            sys.exit(f"{rel(self.path)} {key}.{col}: {old!r} occurs {cur.count(old)} times")
        return self._put(key, col, cur.replace(old, new), "replace", why)

    def add_row(self, values, why=""):
        key = values[self.header[0]]
        row = [values.get(h, "") for h in self.header]
        if key in self.idx:
            cur = self.rows[self.idx[key]]
            # later passes may append dated notes or 'See also' links to a row added here
            if cur != row and [LATER_NOTE.sub("", c) for c in cur] != row:
                sys.exit(f"{rel(self.path)}: {key} exists with different content")
            self.events.append({"key": key, "op": "add_row", "result": "already applied"})
            return False
        last = len(self.recs) - 1
        quoting, term = self._style(last)
        if not self._term(self.recs[last]):
            sys.exit(f"{rel(self.path)}: last record has no line terminator")
        self.recs.append(self._ser(row, quoting, term))
        self.rows.append(row)
        self.idx[key] = len(self.rows) - 1
        self.events.append({"key": key, "op": "add_row", "result": "applied", "row": values, "why": why})
        return True

    def text(self):
        return "".join(self.recs)

    def verify(self):
        text = self.text()
        parsed = list(csv.reader(io.StringIO(text, newline="")))
        if parsed != self.rows:
            sys.exit(f"{rel(self.path)}: re-parse differs after edits")
        changed = 0
        for i in range(self.n_orig):
            if parsed[i] != self.orig_rows[i]:
                changed += 1
        old_recs = RawCSV._split(self.before.decode("utf-8"))
        for i in range(self.n_orig):
            if parsed[i] == self.orig_rows[i] and self.recs[i] != old_recs[i]:
                sys.exit(f"{rel(self.path)}: untouched record {i} changed bytes")
        return {"rows_before": self.n_orig - 1, "rows_after": len(parsed) - 1, "rows_changed": changed,
                "rows_added": len(parsed) - self.n_orig}

    @staticmethod
    def _split(text):
        parts = text.split("\n")
        lines = [p + "\n" for p in parts[:-1]] + ([parts[-1]] if parts[-1] else [])
        recs, buf, q = [], [], 0
        for ln in lines:
            buf.append(ln)
            q += ln.count('"')
            if q % 2 == 0:
                recs.append("".join(buf))
                buf, q = [], 0
        return recs

    def dicts(self):
        return [dict(zip(self.header, r)) for r in self.rows[1:]]


# ----------------------------------------------------------------------------- inputs and shared values
def privacy_counts():
    log = json.loads((TOOLS / "privacy_scrub_w1_log.json").read_text(encoding="utf-8"))
    files = log["files"]
    a_rep = sum(f["replacements_task_A"] for f in files)
    b_rep = sum(f["replacements_task_B"] for f in files)
    assert a_rep == log["replacements"]["task_A"] and b_rep == log["replacements"]["task_B"]
    a_files = sum(1 for f in files if f["replacements_task_A"] > 0)
    b_files = sum(1 for f in files if f["replacements_task_B"] > 0)
    kept = [x["file"] for x in log["left_unchanged"]]
    assert all(x["matches"] for x in log["left_unchanged"]), "a raw log no longer matches its manifest"
    for k in kept:
        assert (ROOT / k).is_file(), k
    return {"a_rep": a_rep, "a_files": a_files, "b_rep": b_rep, "b_files": b_files, "kept": kept,
            "script": log["script"]}


def ratio_threshold():
    """Refereed exponent 1/12: r_3 = o(r_k) once ceil(log2 k) > 12, i.e. k >= 2^12 + 1."""
    n = 12 + 1
    k = 2 ** (n - 1) + 1
    j = k - 1
    assert math.ceil(math.log2(k)) == n and math.ceil(math.log2(k - 1)) == n - 1
    return {"k": k, "j": j, "density_indices": j - 2}


# ----------------------------------------------------------------------------- declared edits
def q52(short=False):
    if short:
        return (f"[{TAG}: for bottom or symmetric windows; with an arbitrary translate the first win is "
                "51,219 (E142-X-103, E142-G-0023)]")
    return (f"[{TAG}: 52,406 holds for bottom or symmetric windows; with an arbitrary translate the first win "
            "is 51,219 (E142-X-103, E142-G-0023)]")


MAZZANTI = ("the grammar contains Mazzanti's basis (binary pow, truncated subtraction and floor division, with "
            "0^0 = 1 and x/0 = 0), so it expresses r_k itself and erdos_142_patched holds by relOne_refl: the "
            "patched statement is vacuous, not too weak or unsatisfiable (SY-C-001 = E142-C-0644; E142-X-216). "
            "This is a derived argument (paper proof of this dossier, unreviewed; Mazzanti's 2002 paper not "
            "read), not kernel-checked")

NOTE_827 = ("Note 27 settles beta_3(D) = 8/27 exactly for 19 <= D <= 26 (numerical, exact over the D = 19 "
            "window graph; not certificate-checked, because one author wrote generator and checker); merged "
            "register row E142-X-001")
NOTE_D19 = ("Note 27 (PL-X-002): Neon's word has no affine image of the Cantor set mod 27 among 486 maps and "
            "is a two-of-three-lifts set, which is what Astra's 'ternary' names, so both sides are true; "
            "merged register row E142-X-539")


def gap_reclass():
    """(registry row, old class, new class, origin rows that keep the old class, reason)."""
    return [
        ("E142-G-0001", "bug", "error", ["XOO-G-059"],
         "printed errors in a preprint are errors, not code defects"),
        ("E142-G-0005", "bug", "error", ["XG1-G-017", "XG1-G-020", "XNE-G-002"],
         "a missing 3 <= k hypothesis in a formal statement is an error in the statement, not a code defect"),
        ("E142-G-0013", "bug", "error", ["XOO-G-085"],
         "a theorem printed false in a preprint is an error, not a code defect"),
        ("E142-G-0012", "bug", "issue", ["XOO-G-003"],
         "a misnamed formal variant is a naming issue, not a code defect"),
        ("E142-G-0015", "bug", "issue", ["XNE-G-003"],
         "a definitional degeneracy of Z/NZ (two conventions that disagree for even N) is an issue, not a "
         "code defect"),
    ]


def gap_status_updates(rt):
    """(registry row, old status, new status, note). A new status equal to the old one records a review."""
    return [
        ("E142-G-0862", "open", "fixed",
         "status open -> fixed (QA-A-16). The gap as titled is closed by note 26b \u00a71.4-\u00a71.6: Kiral's three "
         "errata to Raghavan v3 were confirmed on the primary text, his Example 3.1 was checked, and his "
         "repaired Lemma 4.4 inequalities and new steps (Lemma 3.2, Prop 5.1 Step 4, \u00a76 bookkeeping) were "
         "re-derived on one same-family reading with no error found. This does not verify Kiral's claim "
         "(grade Partly, label unverified; 26b \u00a71.6). What remains open is carried by E142-G-0674 (no human or "
         "non-Claude check of the claim) and E142-G-0861 (Raghavan's black-box lemmas)."),
        ("E142-G-0674", "open", "open",
         "status reviewed (QA-A-16) and kept open. Partly superseded by note 26b \u00a71.4-\u00a71.6: Example 3.1 was "
         "checked (26b E2), the repaired Lemma 4.4 and its H\u00f6lder step were re-derived (26b E3), and Kiral's "
         "new steps were checked on one same-family reading with no error found, so the sentences above "
         "saying that only the Theorem 4.9 counterexample was checked and that Example 3.1 and the repaired "
         "H\u00f6lder lifting are unchecked are out of date. Still open: no human or non-Claude check of the "
         "argument, and the black-box lemmas (E142-G-0861); grade Partly, label unverified (26b \u00a71.6)."),
        ("E142-G-0024", "open", "fixed",
         f"status open -> fixed. Note 23 now carries a dated inline correction next to each statement of "
         f"j <= 2048, and the original sentences are kept: the refereed-only answer is j <= {rt['j']} "
         f"(k >= {rt['k']}), because 1/11 appears only in the arXiv v1 and v2 abstracts of the Bloom-Sisask "
         f"exposition and the published version states 1/12 (E142-X-212, resolved; E142-C-0783)."),
        ("E142-G-0023", "open", "fixed",
         "status open -> fixed. Every register statement of 52,406 as the first win of the centred even-m "
         "sphere now carries the window qualifier: 52,406 holds for bottom or symmetric windows, and with an "
         "arbitrary translate the first win is 51,219 (E142-X-103). The report uses 51,219 with that caveat. "
         "Cross-cutting resolution C19 itself is text in the workflow-2 task, not a project file, so it is "
         "unchanged."),
        ("E142-G-0349", "open", "fixed",
         "status open -> fixed. FV-C-036 (ledger E142-C-0647) is marked refuted, FV-G-026 (E142-G-0713) "
         "refuted and FV-X-012 resolved (E142-X-216 was already resolved), each with the date and SY-C-001 "
         "(E142-C-0644); note 25's text carries dated inline corrections; every row is kept."),
        ("E142-G-0713", "open", "refuted",
         f"status open -> refuted (SY-G-001): {MAZZANTI}."),
        ("E142-G-0032", "open", "fixed",
         "status open -> fixed. AC-C-021 in reconciled/AC_claims.csv and its ledger row E142-C-0141 now carry "
         "glm_label verified instead of proof-checked, with a dated note (refereed and confirmed maps to "
         "verified, as in UP-C-024, LO-C-098 and IU-C-036)."),
        ("E142-G-0350", "open", "fixed",
         "status open -> fixed. The stale cluster rows now carry dated statuses: conflicts CO-X-035, "
         "SC-X-022, XG1-X-009, XG2-X-020, XCA-X-010 and XNE-X-001 are resolved (as E142-X-001); CO-X-037 and "
         "XG1-X-011 are equivocations (as E142-X-539); gaps CO-G-051, XG2-G-002, CO-G-093, XNE-G-096, "
         "XG2-G-192 and XNE-G-082 are fixed in their cluster files too (M2 had fixed them in this registry); "
         "XNE-G-042 (E142-G-1334) is fixed and XCA-G-047 (E142-G-0361) accepted. beta_5(6) = 11/17 now has "
         "ledger row E142-C-1718."),
        ("E142-G-1334", "open", "fixed",
         "status open -> fixed (SY-G-033, SY-X-010). The values now have this dossier's own exact checks: "
         "beta_3(19..26) = 8/27 (note 27; E142-C-0458), beta_5(6) = 11/17 (XMC check A; E142-X-045; ledger row "
         "E142-C-1718), beta_4(7) and beta_4(8) = 6/11 (XMC check K4; reconciled/XM_mcode.md \u00a72), with "
         "beta_4(9..10) = 6/11 derived (reconciled/XM_neon.md \u00a72). All are Claude-family code; a third-family "
         "replay is still missing (report \u00a714.3)."),
        ("E142-G-0361", "open", "accepted",
         "status open -> accepted (SY-G-033, SY-X-004). Our records are settled by note 27 (E142-C-0458; "
         "E142-X-001). The Codex corpus files keep the interval [8/27, 875/2774], which contains the value and "
         "is therefore stale but not wrong; they are another model's files and are not edited here."),
    ]


def new_gap_rows(pc):
    k1, k2, k3 = pc["kept"]
    return [
        {"class": "concern",
         "title": "Absolute local paths in out-of-scope files that the report links (QA-B-12)",
         "detail": (
             "QA reviewer B found drive-letter paths in workflow-1 notes, ledgers and inventories that the "
             "report links, and no registry row listed them (QA-B-12; 99_qa_audit.md \u00a74). The finalize privacy "
             f"pass of {DATE} PT replaced {pc['a_rep']} such path strings in {pc['a_files']} files with "
             f"placeholders (reconciled/tools/privacy_scrub_w1.py; its log is privacy_scrub_w1_log.json in the "
             f"same folder). Left unchanged by design: three raw Python logs whose tracebacks hold the project-root "
             f"path, {k1}, {k2} and {k3}; their SHA-256 values are pinned in manifests that still match, and "
             "editing them would break that evidence. The pre-scrub text also remains in the shared "
             "repository's history, and an untracked Python bytecode cache in the computation folder embeds "
             "the project-root path."),
         "origins": ("QA-B-12 (99_qa_audit.md \u00a72, \u00a74); finalize privacy pass 2026-11-30 "
                     "(reconciled/tools/privacy_scrub_w1_log.json)"),
         "status": "accepted",
         "next_step": ("User decision: keep the three raw logs as pinned evidence, or regenerate them on a "
                       "path-neutral machine and update their manifests; and whether to rewrite the repository "
                       "history (report \u00a718.1)."),
         "linked_subproblems": "", "glm_finding_ids": "", "clusters": FIN_CLUSTER},
        {"class": "concern",
         "title": "Inferred real identity of a forum account in older files (redacted 2026-11-30)",
         "detail": (
             "Workflow-1 notes, ledgers and inventories repeated an inferred real identity for the forum "
             "account jleng01 (the workflow-2 files were redacted under QA-B-11; 99_qa_audit.md \u00a74 listed the "
             f"older files). The finalize privacy pass of {DATE} PT replaced {pc['b_rep']} such strings in "
             f"{pc['b_files']} files with 'the forum user jleng01', 'a named researcher' or '[name]', each "
             "followed by a dated redaction mark; citations of the mathematician's own published work and of "
             "the LSS paper were kept. The redaction is reversible from the repository history, which still "
             "holds the earlier versions; keeping or reversing it is the user's decision (report \u00a718.1)."),
         "origins": ("99_qa_audit.md \u00a74 (older files); finalize privacy pass 2026-11-30 "
                     "(reconciled/tools/privacy_scrub_w1_log.json)"),
         "status": "fixed",
         "next_step": ("User decision: keep or reverse the redaction, and whether to purge the earlier "
                       "versions from the repository history (report \u00a718.1)."),
         "linked_subproblems": "", "glm_finding_ids": "", "clusters": FIN_CLUSTER},
    ]


def conflict_edits():
    """(row, column, op, payload, reason) for 95_conflicts_register.csv."""
    return [
        ("E142-X-419", "status", "set", ("open", "resolved"), "QA-A-16"),
        ("E142-X-419", "resolution", "append",
         f" [{TAG} (QA-A-16): settled for side B by ledger row E142-C-1471 (UP-C-044, confirmed against "
         "arXiv:2302.07211v3 pp. 5-6), which reads the 1/7 that Bloom and Sisask call the natural limit of these "
         "methods as the integer exponent of their Theorem 1, so Raghavan's 1/6 - o(1) exceeds it; QA reviewer A "
         "judged the open status stale on this basis. Status open -> resolved.]", "QA-A-16"),
        ("E142-X-419", "evidence", "append", "; E142-C-1471 (UP-C-044)", "QA-A-16"),
        ("E142-X-460", "status", "set", ("open", "resolved"), "QA-A-16"),
        ("E142-X-460", "resolution", "append",
         f" [{TAG} (QA-A-16): settled by E142-X-100. Green-Sawhney's exponent-3/4 barrier (arXiv:2411.17448v2 "
         "\u00a79, Prop 9.1) concerns square-difference-free sets and density increment on long progressions, while "
         "Bloom-Sisask's 1/3 (or perhaps 1/4) is a heuristic ceiling for Bohr-set increments for 3-APs; the two "
         "sides describe different settings and do not conflict. The open question of the Bohr-set ceiling "
         "itself stays in E142-X-444. Status open -> resolved.]", "QA-A-16"),
        ("E142-X-460", "evidence", "append", "; E142-X-100", "QA-A-16"),
        ("E142-X-470", "status", "set", ("open", "resolved"), "duplicate of E142-X-286"),
        ("E142-X-470", "resolution", "append",
         f" [{TAG}: same subject as E142-X-286, which is resolved: Proc. Roy. Soc. Edinburgh Sect. A 65(4) "
         "(1961), per the Cambridge article page re-checked 2026-11-30 (DOI 10.1017/S0080454100017726); nothing "
         "supports 1962. Kept as a separate row; status open -> resolved.]", "duplicate of E142-X-286"),
        ("E142-X-470", "evidence", "append", "; E142-X-286", "duplicate of E142-X-286"),
        ("E142-X-286", "resolution", "append",
         f" [{TAG}: the duplicate row E142-X-470 (origin SC-X-035, 1961 or 1962) is now closed as resolved by "
         "this row.]", "cross-reference"),
        ("E142-X-001", "resolution", "append",
         f" [{TAG}: the origin rows CO-X-035, SC-X-022, XG1-X-009, XG2-X-020, XCA-X-010 and XNE-X-001 are now "
         "closed as resolved in their cluster files, with the date (SY-G-033).]", "SY-G-033"),
        ("E142-X-539", "resolution", "append",
         f" [{TAG}: the origin rows CO-X-037 and XG1-X-011 are now closed as equivocations in their cluster "
         "files, with the date (SY-G-033).]", "SY-G-033"),
        ("E142-X-216", "resolution", "append",
         f" [{TAG}: the origin row FV-X-012 in reconciled/FV_conflicts.csv is now closed as resolved, with the "
         "date (SY-G-001).]", "SY-G-001"),
        ("E142-X-102", "side_b", "replace",
         ("note 24: 52,406 for an even-m centred sphere.", f"note 24: 52,406 for an even-m centred sphere {q52()}."),
         "E142-G-0023"),
    ]


KM_NOTE = (f" [{TAG} (SY-G-003, SY-C-010): glm_label proof-checked -> verified. No formal proof of "
           "Kelley-Meka exists (LeanAPAP's integer theorem is sorry); under the ledger's mapping a refereed, "
           "confirmed result is 'verified', as in UP-C-024, LO-C-098 and IU-C-036.]")
FV_NOTE = (f" [{TAG} (SY-G-001): unverified -> refuted. {MAZZANTI}. Statement kept as written.]")


def claims_new_rows(mlog):
    a = mlog["XMC-C-046"]["reason"]
    for s in ("78 iterations", "7,316,300 states", "13,606,518 edges", "16/25", "1500 iterations",
              "period-34 witness with 22 ones"):
        assert s in a, s
    lic = mlog["XG2-C-063"]["reason"]
    assert "CC-BY-SA-4.0" in lic and "approved 24 Feb 2023" in lic
    assert "non-share-alike uses need an arrangement" in mlog["XG1-C-218"]["reason"]
    return [
        {"dedup_key": "DENSITY|k=5|beta_5(D=6)|MCode2026+XMCcheckA|11/17",
         "statement": ("beta_5(6) = 11/17: the largest density of an infinite 0/1 word with no five ones at "
                       "positions x, x+d, ..., x+4d for any 1 <= d <= 6 is exactly 11/17. Upper bound: XMC check A "
                       "(this dossier's own exact code), Bellman-Ford on the window graph, converges at 11/17 in "
                       "78 iterations on 7,316,300 states and 13,606,518 edges, while the control 16/25 does not "
                       "converge in 1500 iterations. Lower bound: a period-34 witness with 22 ones avoids every "
                       "5-AP of step <= 6. Reported first by MiniMax Code (mcode-lab) and by Neon 4; absent from "
                       "the Raff-Zeilberger table (its k = 5 column stops at D = 5), Raff's 2009 thesis and "
                       "Zeilberger's 2024 addendum."),
         "claim_tag": "numerical",
         "qualifier": ("exact (own exact code, Claude family; producers in two other families, MiniMax Code and "
                       "Neon 4); not certificate-checked by a second author"),
         "glm_label": "computer-assisted", "verify_status": "confirmed",
         "correction_note": (f"[{TAG}] Added because the report states the value as fact (QA-A-05). Source rows: "
                             "merge-log row XMC-C-046 (adopted, new-to-us) and conflict E142-X-045 (resolved). "
                             "New to our knowledge only."),
         "sources": "reconciled/XMC_map.csv XMC-C-046; reconciled/XM_mcode.md \u00a72; arXiv:0907.2831v2",
         "where_in_dossier": "92_merge_log.csv XMC-C-046; 95 E142-X-045; report \u00a73.7, \u00a714.1, \u00a714.2",
         "falsifier": ("A 0/1 word with no 5-AP of step at most 6 and density above 11/17, or a 5-AP of step at "
                       "most 6 in the period-34 witness."),
         "merged_from": "", "clusters": FIN_CLUSTER, "other_models": "mcode:new-to-us"},
        {"dedup_key": "SOURCE|k=-|licence|OEIS-EULA|CC BY-SA 4.0",
         "statement": ("The OEIS (sequence data and b-files, for example A003002-A003005) is made available under "
                       "the Creative Commons Attribution-ShareAlike 4.0 licence (CC BY-SA 4.0), per the OEIS "
                       "End-User License Agreement (wiki revision approved 24 Feb 2023); reuse credits the "
                       "OEIS with a link, and non-share-alike uses need an arrangement with the OEIS Foundation. "
                       "The GLM atlas's 'OEIS data is CC-BY-NC 4.0' (AGENTS.md known traps; FINDINGS C13) is an "
                       "error in another model's file (E142-X-383)."),
         "claim_tag": "documentary",
         "qualifier": ("primary (oeis.org/wiki/The_OEIS_End-User_License_Agreement, read 2026-11-30 by the XG1 "
                       "and XG2 mappers and re-read by QA reviewer A)"),
         "glm_label": "verified", "verify_status": "confirmed",
         "correction_note": (f"[{TAG}] Added because the report states the licence as fact (QA-A-05). Source "
                             "rows: merge-log rows XG1-C-218 and XG2-C-063 (error-in-model) and XG2-C-372; "
                             "conflict E142-X-383 (resolved); gap E142-G-0575 (refuted model issue)."),
         "sources": "https://oeis.org/wiki/The_OEIS_End-User_License_Agreement",
         "where_in_dossier": ("92_merge_log.csv XG1-C-218, XG2-C-063, XG2-C-372; 95 E142-X-383; report \u00a714.1, "
                              "\u00a714.2, \u00a717.5, \u00a718.1"),
         "falsifier": "An OEIS licence page naming a different licence for the sequence data.",
         "merged_from": "", "clusters": FIN_CLUSTER, "other_models": "GLM:error-in-model"},
    ]


def ledger_edits():
    return [
        ("E142-C-0141", "glm_label", "set", ("proof-checked", "verified"), "SY-G-003"),
        ("E142-C-0141", "correction_note", "append", KM_NOTE, "SY-G-003"),
        ("E142-C-0647", "verify_status", "set", ("unverified", "refuted"), "SY-G-001"),
        ("E142-C-0647", "correction_note", "append", FV_NOTE, "SY-G-001"),
        ("E142-C-0848", "statement", "replace",
         ("already win at N = 51,219-52,406 and", f"already win at N = 51,219-52,406 {q52()} and"), "E142-G-0023"),
    ]


def mergelog_edits():
    return [
        ("XG2-C-155", "reason", "replace",
         ("first beats base 3 at N=52,406 and wins on", f"first beats base 3 at N=52,406 {q52(True)} and wins on"),
         "E142-G-0023"),
        ("XNE-C-167", "reason", "replace",
         ("24 (centred spheres beat base-3 from 52,406);", f"24 (centred spheres beat base-3 from 52,406 {q52(True)});"),
         "E142-G-0023"),
    ]


def cluster_edits(rt):
    """(file in reconciled/, key, column, op, payload, reason)."""
    E = []
    for f, key, old in (("CO_conflicts.csv", "CO-X-035", "open"), ("SC_conflicts.csv", "SC-X-022", "open"),
                        ("XG1_conflicts.csv", "XG1-X-009", "moving-target"), ("XG2_conflicts.csv", "XG2-X-020", "open"),
                        ("XCA_conflicts.csv", "XCA-X-010", "moving-target"), ("XNE_conflicts.csv", "XNE-X-001", "open")):
        E.append((f, key, "status", "set", (old, "resolved"), "SY-G-033"))
        E.append((f, key, "resolution", "append",
                  f" [{TAG}: status {old} -> resolved (SY-G-033, SY-X-004). {NOTE_827}.]", "SY-G-033"))
    for f, key in (("CO_conflicts.csv", "CO-X-037"), ("XG1_conflicts.csv", "XG1-X-011")):
        E.append((f, key, "status", "set", ("open", "equivocation"), "SY-G-033"))
        E.append((f, key, "resolution", "append",
                  f" [{TAG}: status open -> equivocation (SY-G-033, SY-X-009). {NOTE_D19}.]", "SY-G-033"))
    m2 = {"CO-G-051": ("CO_gaps.csv", "E142-G-1459",
                       "note 27 recomputed beta_3(D) = 8/27 for 19 <= D <= 26 (numerical, exact; not certificate-checked)"),
          "XG2-G-002": ("XG2_gaps.csv", "E142-G-1459",
                        "note 27 recomputed beta_3(D) = 8/27 for 19 <= D <= 26 (numerical, exact; not certificate-checked)"),
          "CO-G-093": ("CO_gaps.csv", "E142-G-0518",
                       "note 27 has been on disk since 2026-11-30 04:40 PT and its verdict is in ledger row E142-C-0458"),
          "XNE-G-096": ("XNE_gaps.csv", "E142-G-1524",
                        "note 27 has been on disk since 2026-11-30 04:40 PT and its verdict is in ledger row E142-C-0458"),
          "XG2-G-192": ("XG2_gaps.csv", "E142-G-0798",
                        "note 27 adds this dossier's own exact recomputation of 8/27 (numerical, not certificate-checked)"),
          "XNE-G-082": ("XNE_gaps.csv", "E142-G-0572",
                        "beta_3(20..26) = 8/27 is recomputed in note 27 (numerical, exact; not certificate-checked)")}
    for key, (f, gid, why) in m2.items():
        E.append((f, key, "status", "set", ("open", "fixed"), "SY-G-033"))
        E.append((f, key, "detail", "append",
                  f" [{TAG}: status open -> fixed, matching registry row {gid}, which M2 fixed on {DATE}: {why} "
                  "(SY-G-033).]", "SY-G-033"))
    upd = {u[0]: u for u in gap_status_updates(rt)}
    E.append(("XNE_gaps.csv", "XNE-G-042", "status", "set", ("open", "fixed"), "SY-G-033"))
    E.append(("XNE_gaps.csv", "XNE-G-042", "detail", "append", f" [{TAG}: {upd['E142-G-1334'][3]}]", "SY-G-033"))
    E.append(("XCA_gaps.csv", "XCA-G-047", "status", "set", ("open", "accepted"), "SY-G-033"))
    E.append(("XCA_gaps.csv", "XCA-G-047", "detail", "append", f" [{TAG}: {upd['E142-G-0361'][3]}]", "SY-G-033"))
    # SY-G-001: note 25 rows
    E.append(("FV_claims.csv", "FV-C-036", "verify_status", "set", ("unverified", "refuted"), "SY-G-001"))
    E.append(("FV_claims.csv", "FV-C-036", "correction_note", "append", FV_NOTE, "SY-G-001"))
    E.append(("FV_gaps.csv", "FV-G-026", "status", "set", ("open", "refuted"), "SY-G-001"))
    E.append(("FV_gaps.csv", "FV-G-026", "detail", "append", f" [{TAG}: {upd['E142-G-0713'][3]}]", "SY-G-001"))
    E.append(("FV_conflicts.csv", "FV-X-012", "status", "set", ("open", "resolved"), "SY-G-001"))
    E.append(("FV_conflicts.csv", "FV-X-012", "resolution", "append",
              f" [{TAG}: status open -> resolved (SY-G-001): {MAZZANTI}.]", "SY-G-001"))
    # SY-G-003: Kelley-Meka label
    E.append(("AC_claims.csv", "AC-C-021", "glm_label", "set", ("proof-checked", "verified"), "SY-G-003"))
    E.append(("AC_claims.csv", "AC-C-021", "correction_note", "append", KM_NOTE, "SY-G-003"))
    # the synthesis rows themselves, the note-23 row and the C19 row
    for f, key, gid in (("SY_gaps.csv", "SY-G-001", "E142-G-0349"), ("SY_gaps.csv", "SY-G-003", "E142-G-0032"),
                        ("SY_gaps.csv", "SY-G-033", "E142-G-0350"), ("UP_gaps.csv", "UP-G-042", "E142-G-0024"),
                        ("SC_gaps.csv", "SC-G-109", "E142-G-0023")):
        E.append((f, key, "status", "set", ("open", "fixed"), gid))
        E.append((f, key, "detail", "append", f" [{TAG}: {upd[gid][3]}]", gid))
    # 52,406 window qualifier (E142-G-0023)
    E.append(("CO_claims.csv", "CO-C-108", "statement", "replace",
              ("already win at N = 51,219-52,406 and", f"already win at N = 51,219-52,406 {q52()} and"), "E142-G-0023"))
    E.append(("XNE_gaps.csv", "XNE-G-036", "detail", "replace",
              ("from 52,406 (51,219), note 24", f"from 52,406 (51,219) {q52()}, note 24"), "E142-G-0023"))
    E.append(("BG_conflicts.csv", "BG-X-025", "side_b", "replace",
              ("note 24: 52,406 for an even-m centred sphere.", f"note 24: 52,406 for an even-m centred sphere {q52()}."),
              "E142-G-0023"))
    E.append(("XG2_conflicts.csv", "XG2-X-046", "resolution", "append",
              f" [{TAG}: the centred even-digit sphere's 52,406 holds for bottom or symmetric windows; with an "
              "arbitrary translate its first win is 51,219 (E142-X-103, E142-G-0023).]", "E142-G-0023"))
    E.append(("XG2_map.csv", "XG2-C-155", "evidence", "replace",
              ("first beats base 3 at N=52,406 and wins on", f"first beats base 3 at N=52,406 {q52(True)} and wins on"),
              "E142-G-0023"))
    E.append(("XNE_map.csv", "XNE-C-167", "our_reference", "replace",
              ("24 (centred spheres beat base-3 from 52,406);", f"24 (centred spheres beat base-3 from 52,406 {q52(True)});"),
              "E142-G-0023"))
    return E


GAP_1759 = ("E142-G-1759", "detail", "replace",
            ("from 52,406 (51,219), note 24", f"from 52,406 (51,219) {q52()}, note 24"), "E142-G-0023")


# ----------------------------------------------------------------------------- helpers on registry rows
SEE_ALSO = re.compile(r" \[See also E142-G-\d{4} \([^)]*\): [^\]]*\.\]")
FIN_NOTE = re.compile(r" \[" + re.escape(TAG) + r"[^\]]*\]")


def members_of(origins):
    out = []
    for seg in origins.split(" || "):
        m = re.match(r"^([A-Z][A-Z0-9]*-G-\d+[a-z]?)\s*:", seg.strip())
        if m:
            out.append(m.group(1))
    return out


def rec_for(row, status=None, cls=None):
    members = members_of(row["origins"])
    if members:
        kinds = {"ours" if m.split("-")[0] in MG.OURS else "cross" for m in members}
    elif row["origins"].startswith("FINDINGS.tsv"):
        kinds = {"glm"}
    else:
        kinds = {"critique"}
    detail = FIN_NOTE.sub("", SEE_ALSO.sub("", row["detail"]))
    return {"status": status or row["status"], "class": cls or row["class"], "title": row["title"],
            "detail": detail, "next_step": row["next_step"], "kinds": kinds, "members": members,
            "linked_sps": [s for s in row["linked_subproblems"].split("; ") if s]}


def severity(row, status=None, cls=None):
    rec = rec_for(row, status, cls)
    sev, why = MG.severity_for(rec)
    for m in rec["members"]:
        if m in MG.SEVERITY_OVERRIDES:
            sev, why = MG.SEVERITY_OVERRIDES[m]
    return sev, why


def origin_ids(row):
    mem = members_of(row["origins"])
    if mem:
        return ", ".join(mem)
    if row["origins"].startswith("FINDINGS.tsv"):
        return f"GLM FINDINGS {row['glm_finding_ids']}"
    return row["origins"].split(" (")[0]


def source_label(row):
    mem = members_of(row["origins"])
    if mem:
        return sorted({m.split("-")[0] for m in mem})
    if row["origins"].startswith("FINDINGS.tsv"):
        return ["glm-import"]
    if row["clusters"] == FIN_CLUSTER:
        return [FIN_CLUSTER]
    return ["critique-90"]


# ----------------------------------------------------------------------------- md generators
def section(text, start, end=None):
    i = text.index(start)
    j = text.index(end, i) if end else len(text)
    return i, j


def gen_94(rows, md, n_merge, fin_rows_spec=None):
    """Regenerate the counts, \u00a73.10, \u00a74 and \u00a75 of 94_gaps_registry.md from the CSV rows."""
    CL, ST, SV = MG.CLASSES, list(MG.STATUS_ORDER), list(MG.SEV_ORDER)
    cls_c = collections.Counter(r["class"] for r in rows)
    st_c = collections.Counter(r["status"] for r in rows)
    sev_c = collections.Counter(r["severity"] for r in rows)
    T = MG.table
    L = ["## 2. Counts", "", "### 2.1 By class", ""]
    L += T(["Class", "Rows", "Open or unknown", "High"],
           [(c, cls_c[c], sum(1 for r in rows if r["class"] == c and r["status"] in ("open", "unknown")),
             sum(1 for r in rows if r["class"] == c and r["severity"] == "high")) for c in CL]
           + [("**total**", len(rows), st_c["open"] + st_c["unknown"], sev_c["high"])])
    L += ["", "### 2.2 By status", ""]
    L += T(["Status", "Rows"], [(s, st_c[s]) for s in ST] + [("**total**", len(rows))])
    L += ["", "### 2.3 By severity", ""]
    L += T(["Severity", "Rows"], [(s, sev_c[s]) for s in SV] + [("**total**", len(rows))])
    L += ["", "### 2.4 Class by status", ""]
    L += T(["Class"] + ST, [[c] + [sum(1 for r in rows if r["class"] == c and r["status"] == s) for s in ST]
                            for c in CL])
    L += ["", "### 2.5 Rows by source", ""]
    src = collections.Counter()
    for r in rows:
        for p in source_label(r):
            src[p] += 1
    L += T(["Source prefix", "Registry rows containing it"], sorted(src.items()))
    gap_files = sorted(p for p in RECON.iterdir() if re.fullmatch(r"[A-Z][A-Z0-9]*_gaps\.csv", p.name))
    L += ["", "Phase-1 rows by file (before merging): " + ", ".join(
        f"{p.name.split('_')[0]} {len(MG.load_csv(p))}" for p in gap_files) + ".", ""]
    block2 = "\n".join(L) + "\n"
    line310 = (", ".join(f"{c}: {cls_c[c]}" for c in CL)
               + ". No class is empty, so no blindspot row was needed for an empty class.")
    high = [r for r in rows if r["severity"] == "high"]
    order = {r["global_id"]: i for i, r in enumerate(rows)}
    high.sort(key=lambda r: (CL.index(r["class"]), order[r["global_id"]]))
    L = ["## 4. High-severity rows with next steps", "",
         f"{len(high)} rows, ordered by class. The reason column gives the rule that fired.", ""]
    L += T(["ID", "Class", "Status", "Title", "Next step", "Reason"],
           [(r["global_id"], r["class"], r["status"], MG.md_cell(r["title"], 160), MG.md_cell(r["next_step"], 260),
             r["severity_reason"]) for r in high])
    L += ["", "## 5. All rows, by class", "",
          "Columns: ID; severity; status; title; member rows (phase-1 local IDs, or the import or critique source); "
          "next step (shortened; the CSV has the full text); linked sub-problems.", ""]
    for c in CL:
        rs = [r for r in rows if r["class"] == c]
        L += [f"### 5.{CL.index(c) + 1} {c} ({len(rs)} rows)", ""]
        L += T(["ID", "Sev", "Status", "Title", "Members", "Next step", "SP"],
               [(r["global_id"], r["severity"], r["status"], MG.md_cell(r["title"], 180), origin_ids(r),
                 MG.md_cell(r["next_step"], 200),
                 "; ".join(s.replace("E142-", "") for s in r["linked_subproblems"].split("; ") if s))
                for r in rs])
        L += [""]
    block45 = "\n".join(L) + "\n"
    n = len(rows)
    total_line = (f"- Total: **{n} rows**, of which {st_c['open'] + st_c['unknown']} are open or unknown and "
                  f"**{sev_c['high']} are high severity**. All ten classes are present.")
    if n != n_merge:
        total_line = (f"- Total: **{n} rows** ({n_merge} from the M2 merge and {n - n_merge} added in the finalize "
                      f"pass, \u00a78), of which {st_c['open'] + st_c['unknown']} are open or unknown and "
                      f"**{sev_c['high']} are high severity**. All ten classes are present.")
    out = md
    out = re.sub(r"(?m)^- Total: \*\*.*$", lambda m: total_line, out, count=1)
    i, j = section(out, "## 2. Counts\n", "## 3. Coverage checks\n")
    out = out[:i] + block2 + out[j:]
    out = re.sub(r"(?m)(### 3\.10 The ten classes\n\n)[^\n]*\n", lambda m: m.group(1) + line310 + "\n", out, count=1)
    i, j = section(out, "## 4. High-severity rows with next steps\n", "## 6. Merge log\n")
    out = out[:i] + block45 + out[j:]
    return out


def gen_95(rows, md):
    st = collections.Counter(r["status"] for r in rows)
    multi = sum(1 for r in rows if len([o for o in r["origins"].split(";") if o.strip()]) > 1)
    out = re.sub(r"(?m)^\| global conflicts \| \d+ \|$", f"| global conflicts | {len(rows)} |", md, count=1)
    out = re.sub(r"(?m)^\| \u2026 built from 2 or more origins \| \d+ \|$", f"| \u2026 built from 2 or more origins | {multi} |",
                 out, count=1)
    i = out.index("| status | Rows |")
    j = out.index("\n\n", i)
    out = out[:i] + MC.counts_table("status", st, MC.CONFLICT_STATUS) + out[j:]
    names = {"resolved": "Resolved", "open": "Open", "source-dependent": "Source-dependent",
             "moving-target": "Moving target", "equivocation": "Equivocation"}
    L = []
    for s in MC.CONFLICT_STATUS:
        rs = [c for c in rows if c["status"] == s]
        L += [f"## {MC.CONFLICT_STATUS.index(s) + 2}. {names[s]} ({len(rs)})", ""]
        for c in rs:
            L += [f"### {c['global_id']} \u00b7 {MC.md_cell(c['topic'])}", "",
                  f"- **Side A:** {MC.md_cell(c['side_a'])}",
                  f"- **Side B:** {MC.md_cell(c['side_b'])}",
                  f"- **Resolution:** {MC.md_cell(c['resolution'])}",
                  f"- **Evidence:** {MC.md_cell(c['evidence'])}",
                  f"- **Withdrawn by:** {MC.md_cell(c['withdrawn_by'])}",
                  f"- **Origins:** {MC.md_cell(c['origins'])}", ""]
    block = "\n".join(L) + "\n"
    i = out.index("## 2. Resolved (")
    m = re.search(r"\n## 7\. Finalize pass", out)
    j = m.start() + 1 if m else len(out)
    return out[:i] + block + out[j:]


def gen_93(rows, md, n_merge):
    tag_c = collections.Counter(r["claim_tag"] for r in rows)
    vs_c = collections.Counter(r["verify_status"] for r in rows)
    gl_c = collections.Counter(r["glm_label"] for r in rows)
    ty_c = collections.Counter(MC.parse_key(r["dedup_key"])[0] for r in rows)
    L = ["### 1.3 Global claims by claim_tag", "", MC.counts_table("claim_tag", tag_c, MC.CLAIM_TAGS), "",
         "### 1.4 Global claims by verify_status", "", MC.counts_table("verify_status", vs_c, MC.VERIFY), "",
         "### 1.5 Global claims by glm_label", "", MC.counts_table("glm_label", gl_c, MC.GLM_LABELS), "",
         "### 1.6 Global claims by TYPE", "", MC.counts_table("TYPE", ty_c, MC.TYPE_ORDER), ""]
    cross = collections.Counter((r["claim_tag"], r["verify_status"]) for r in rows)
    L += ["### 1.7 claim_tag \u00d7 verify_status", "",
          "| claim_tag | " + " | ".join(MC.VERIFY) + " |", "|---|" + "---:|" * len(MC.VERIFY)]
    for t in MC.CLAIM_TAGS:
        L.append(f"| {t} | " + " | ".join(str(cross.get((t, v), 0)) for v in MC.VERIFY) + " |")
    L.append("")
    cl_c = collections.Counter()
    for r in rows:
        for c in r["clusters"].split("; "):
            cl_c[c] += 1
    L += ["### 1.8 Global claims touched by each cluster (a claim can count for several)", "",
          MC.counts_table("cluster", cl_c), ""]
    block18 = "\n".join(L) + "\n"
    L = ["## 3. All claims, by TYPE", "",
         "Columns: global ID; statement; claim tag (qualifier class); verify status; GLM label; "
         "local rows merged (cluster CSV IDs). Corrections, sources, falsifiers and cross-model "
         "verdicts are in `93_claims_ledger.csv`.", ""]
    by_type = collections.defaultdict(list)
    for r in rows:
        by_type[MC.parse_key(r["dedup_key"])[0]].append(r)
    for t in MC.TYPE_ORDER + sorted(set(by_type) - set(MC.TYPE_ORDER)):
        if not by_type.get(t):
            continue
        L += [f"### 3.{(MC.TYPE_ORDER.index(t) + 1) if t in MC.TYPE_ORDER else 99} {t} ({len(by_type[t])})", "",
              "| Global ID | Statement | Tag | Status | GLM | From |", "|---|---|---|---|---|---|"]
        for r in by_type[t]:
            qc = MC.qclass(r)
            tag = r["claim_tag"] + (f" ({qc})" if qc else "")
            frm = r["merged_from"] or f"none ({FIN_CLUSTER})"
            L.append(f"| {r['global_id']} | {MC.md_cell(r['statement'])} | {MC.md_cell(tag)} | "
                     f"{r['verify_status']} | {r['glm_label']} | {MC.md_cell(frm)} |")
        L.append("")
    block3 = "\n".join(L) + "\n"
    out = md
    i, j = section(out, "### 1.3 Global claims by claim_tag\n", "## 2. Headline claims\n")
    out = out[:i] + block18 + out[j:]
    i = out.index("## 3. All claims, by TYPE\n")
    m = re.search(r"\n## 4\. Finalize pass", out)
    j = m.start() + 1 if m else len(out)
    out = out[:i] + block3 + out[j:]
    if len(rows) != n_merge:
        add = (f"| ledger rows added after the merge (finalize pass, \u00a74) | {len(rows) - n_merge} |\n"
               f"| ledger rows now | {len(rows)} |\n")
        if "| ledger rows now |" in out:
            out = re.sub(r"\| ledger rows added after the merge \(finalize pass, \u00a74\) \| \d+ \|\n\| ledger rows now \| \d+ \|\n",
                         lambda m: add, out, count=1)
        else:
            k = out.index("| \u2026 linked by wording |")
            k = out.index("\n", k) + 1
            out = out[:k] + add + out[k:]
    return out


def table_md(headers, rows):
    out = ["| " + " | ".join(headers) + " |", "|" + "|".join("---" for _ in headers) + "|"]
    for r in rows:
        out.append("| " + " | ".join(MG.md_cell(x) for x in r) + " |")
    return out


# ----------------------------------------------------------------------------- main
def main():
    ap = argparse.ArgumentParser()
    g = ap.add_mutually_exclusive_group(required=True)
    g.add_argument("--check-md", action="store_true")
    g.add_argument("--dry-run", action="store_true")
    g.add_argument("--apply", action="store_true")
    g.add_argument("--preview", metavar="DIR", help="write the would-be outputs into DIR (outside the project)")
    args = ap.parse_args()

    p94, p95, p93, p92 = (NOTES / "94_gaps_registry.csv", NOTES / "95_conflicts_register.csv",
                          NOTES / "93_claims_ledger.csv", NOTES / "92_merge_log.csv")
    m94, m95, m93 = NOTES / "94_gaps_registry.md", NOTES / "95_conflicts_register.md", NOTES / "93_CLAIMS.md"
    G, X, C, M = RawCSV(p94), RawCSV(p95), RawCSV(p93), RawCSV(p92)
    raw_md = {p: p.read_bytes() for p in (m94, m95, m93)}
    eol = {p: ("\r\n" if b.count(b"\r\n") == b.count(b"\n") and b"\r\n" in b else "\n") for p, b in raw_md.items()}
    md94, md95, md93 = (raw_md[p].decode("utf-8").replace("\r\n", "\n") for p in (m94, m95, m93))

    n_merge_g = sum(1 for r in G.dicts() if r["clusters"] != FIN_CLUSTER)
    n_merge_c = sum(1 for r in C.dicts() if r["clusters"] != FIN_CLUSTER)

    if args.check_md:
        # regenerate from the current CSVs and compare with the current md files
        res = {}
        for name, new, old in (("94", gen_94(G.dicts(), md94, n_merge_g), md94), ("95", gen_95(X.dicts(), md95), md95),
                               ("93", gen_93(C.dicts(), md93, n_merge_c), md93)):
            same = new == old
            res[name] = same
            if not same:
                a, b = old.splitlines(), new.splitlines()
                diffs = [(i + 1, x, y) for i, (x, y) in enumerate(zip(a, b)) if x != y]
                print(f"{name}: {len(a)} vs {len(b)} lines; {len(diffs)} differing lines")
                for i, x, y in diffs[:8]:
                    print(f"  line {i}\n   old: {x[:220]}\n   new: {y[:220]}")
        # severity rule reproduction on the registry
        mism = [r["global_id"] for r in G.dicts() if severity(r) != (r["severity"], r["severity_reason"])]
        print("md reproduction:", res, "| severity rule mismatches:", len(mism), mism[:12])
        return

    rt = ratio_threshold()
    pc = privacy_counts()
    ml = {r["map_row"]: r for r in M.dicts()}
    assert f"k >= {rt['k']}, j <= {rt['j']}" in C.row("E142-C-0574")["statement"]
    assert f"1/{rt['density_indices']}" in C.row("E142-C-0783")["statement"]

    # ---- 94: reclassification
    gap_changes = []  # for \u00a78
    for gid, old, new, origins, why in gap_reclass():
        row = G.row(gid)
        for o in origins:
            pref = o.split("-")[0]
            cl = MG.load_csv(RECON / f"{pref}_gaps.csv")
            src = next(r for r in cl if r["local_id"] == o)
            assert src["class"] == old, (o, src["class"])
            assert o in members_of(row["origins"]), (gid, o)
        sev_old, sev_new = severity(row, cls=old), severity(row, cls=new)
        assert (row["severity"], row["severity_reason"]) in (sev_old, sev_new), gid
        if len(origins) == 1:
            keep = f"The origin row {origins[0]} keeps class {old} in its cluster file."
        else:
            keep = (f"The origin rows {', '.join(origins[:-1])} and {origins[-1]} keep class {old} in their "
                    "cluster files.")
        note = (f" [{TAG}: class {old} -> {new} (QA-A-21, QA-B-25): {why}; under the user's definition a bug is "
                f"code that runs but does something other than its spec. {keep}]")
        G.set(gid, "class", old, new, "QA-A-21, QA-B-25")
        G.append(gid, "detail", note, "QA-A-21, QA-B-25")
        gap_changes.append((gid, "class", old, new, f"{why} (QA-A-21, QA-B-25)"))
        if sev_old != sev_new:
            G.set(gid, "severity", sev_old[0], sev_new[0], "severity rule for the new class")
            G.set(gid, "severity_reason", sev_old[1], sev_new[1], "severity rule for the new class")
            if sev_old[0] != sev_new[0]:
                gap_changes.append((gid, "severity", sev_old[0], sev_new[0], "severity rule for the new class"))
            if sev_old[1] != sev_new[1]:
                gap_changes.append((gid, "severity_reason", sev_old[1], sev_new[1], "severity rule for the new class"))

    # ---- 94: status updates
    for gid, old, new, note in gap_status_updates(rt):
        row = G.row(gid)
        if new != old:
            sev_old, sev_new = severity(row, status=old), severity(row, status=new)
            assert (row["severity"], row["severity_reason"]) in (sev_old, sev_new), gid
            G.set(gid, "status", old, new, note.split(".")[0])
            gap_changes.append((gid, "status", old, new, note))
            if sev_old != sev_new:
                G.set(gid, "severity", sev_old[0], sev_new[0], "severity rule for the new status")
                G.set(gid, "severity_reason", sev_old[1], sev_new[1], "severity rule for the new status")
                if sev_old[0] != sev_new[0]:
                    gap_changes.append((gid, "severity", sev_old[0], sev_new[0], "severity rule for the new status"))
        else:
            assert G.get(gid, "status") == old
            gap_changes.append((gid, "detail (note)", "", "", note))
        G.append(gid, "detail", f" [{TAG}: {note}]", note.split(".")[0])
    G.replace(*GAP_1759[:2], *GAP_1759[3], GAP_1759[4])
    gap_changes.append(("E142-G-1759", "detail (note)", "", "", "52,406 window qualifier added (E142-G-0023)"))

    cl_edits = cluster_edits(rt)

    # ---- 94: new rows
    used = sorted(int(k.split("-")[-1]) for k in G.idx)
    existing_fin = [r for r in G.dicts() if r["clusters"] == FIN_CLUSTER]
    nxt = (used[-1] + 1) if not existing_fin else min(int(r["global_id"].split("-")[-1]) for r in existing_fin)
    for k, spec in enumerate(new_gap_rows(pc)):
        gid = f"E142-G-{nxt + k:04d}"
        row = dict(spec)
        row["global_id"] = gid
        sev, why = severity({**row, "severity": "", "severity_reason": ""})
        row["severity"], row["severity_reason"] = sev, why
        G.add_row(row, "QA-B-12" if k == 0 else "identity redaction")
        gap_changes.append((gid, "new row", "", f"{spec['class']}, {spec['status']}, {sev}", spec["title"]))

    # ---- 95
    conf_changes = []
    for key, col, op, payload, why in conflict_edits():
        if op == "set":
            X.set(key, col, payload[0], payload[1], why)
            conf_changes.append((key, col, payload[0], payload[1], why))
        elif op == "append":
            X.append(key, col, payload, why)
            if col == "resolution":
                conf_changes.append((key, "resolution (note)", "", "", payload.strip()))
        else:
            X.replace(key, col, payload[0], payload[1], why)
            conf_changes.append((key, f"{col} (qualifier)", "", "", payload[1]))

    # ---- 93
    claim_changes = []
    for key, col, op, payload, why in ledger_edits():
        if op == "set":
            C.set(key, col, payload[0], payload[1], why)
            claim_changes.append((key, col, payload[0], payload[1], why))
        elif op == "append":
            C.append(key, col, payload, why)
        else:
            C.replace(key, col, payload[0], payload[1], why)
            claim_changes.append((key, f"{col} (qualifier)", "", "", why))
    used = sorted(int(k.split("-")[-1]) for k in C.idx)
    existing_fin = [r for r in C.dicts() if r["clusters"] == FIN_CLUSTER]
    nxt = (used[-1] + 1) if not existing_fin else min(int(r["global_id"].split("-")[-1]) for r in existing_fin)
    for k, spec in enumerate(claims_new_rows(ml)):
        gid = f"E142-C-{nxt + k:04d}"
        row = {"global_id": gid, **spec}
        assert MC.parse_key(row["dedup_key"])[0] in MC.TYPE_ORDER
        assert row["claim_tag"] in MC.CLAIM_TAGS and row["verify_status"] in MC.VERIFY
        assert row["glm_label"] in MC.GLM_LABELS
        C.add_row(row, "QA-A-05")
        claim_changes.append((gid, "new row", "", f"{spec['claim_tag']}, {spec['verify_status']}",
                              spec["statement"].split(":")[0] if spec["dedup_key"].startswith("DENSITY")
                              else "OEIS licence CC BY-SA 4.0"))
    assert C.row("E142-C-1718")["dedup_key"].startswith("DENSITY|k=5|beta_5"), "\u03b25(6) row must be E142-C-1718"
    assert C.row("E142-C-1719")["dedup_key"].startswith("SOURCE|k=-|licence|OEIS"), "OEIS row must be E142-C-1719"

    # ---- 92
    for key, col, op, payload, why in mergelog_edits():
        M.replace(key, col, payload[0], payload[1], why)

    # ---- cluster files
    clusters = {}
    for f, key, col, op, payload, why in cl_edits:
        if f not in clusters:
            clusters[f] = RawCSV(RECON / f)
        R = clusters[f]
        if op == "set":
            R.set(key, col, payload[0], payload[1], why)
        elif op == "append":
            R.append(key, col, payload, why)
        else:
            R.replace(key, col, payload[0], payload[1], why)

    # ---- merge-group consistency: a re-run of merge_gaps.py needs one status inside each merged group,
    # so every registry row with an edited member must agree with all of its members' cluster statuses.
    cache = {}

    def member_status(m):
        f = f"{m.split('-')[0]}_gaps.csv"
        if f in clusters:
            return clusters[f].get(m, "status")
        if f not in cache:
            cache[f] = {r["local_id"]: r["status"] for r in MG.load_csv(RECON / f)}
        return cache[f][m]

    touched = {key for f, key, col, op, payload, why in cl_edits if f.endswith("_gaps.csv") and col == "status"}
    for r in G.dicts():
        mem = members_of(r["origins"])
        if any(m in touched for m in mem):
            sts = {member_status(m) for m in mem}
            assert sts == {r["status"]}, (r["global_id"], sts, r["status"])

    # ---- verify CSVs and regenerate md text
    files = {"94": G, "95": X, "93": C, "92": M}
    files.update({f: R for f, R in clusters.items()})
    stats = {k: R.verify() for k, R in files.items()}

    g_rows, x_rows, c_rows = G.dicts(), X.dicts(), C.dicts()
    new94 = gen_94(g_rows, md94, n_merge_g)
    new95 = gen_95(x_rows, md95)
    new93 = gen_93(c_rows, md93, n_merge_c)

    # finalize sections and notes
    fin94 = finalize_section_94(gap_changes, g_rows, n_merge_g)
    new94 = put_tail(new94, "## 8. Finalize pass", fin94)
    bullet = (f"- Finalize pass ({DATE} PT): {sum(1 for x in gap_changes if x[1] == 'class')} rows reclassified, "
              f"{sum(1 for x in gap_changes if x[1] == 'status')} statuses updated and "
              f"{sum(1 for x in gap_changes if x[1] == 'new row')} rows added, each with a dated note in the row "
              "(\u00a78).")
    if "- Finalize pass (" in new94:
        new94 = re.sub(r"(?m)^- Finalize pass \(.*$", lambda m: bullet, new94, count=1)
    else:
        k = new94.index("\n\n## 1. How it was built")
        new94 = new94[:k] + "\n" + bullet + new94[k:]
    fin95 = finalize_section_95(conf_changes)
    new95 = put_tail(new95, "## 7. Finalize pass", fin95)
    fin93 = finalize_section_93(claim_changes, c_rows, n_merge_c)
    new93 = put_tail(new93, "## 4. Finalize pass", fin93)
    s93 = (" (The finalize pass of 2026-11-30 regenerated \u00a71.3 to \u00a71.8 and \u00a73, and added two rows to the \u00a71.2 table, "
           "with `research_notes/Erd\u0151s 142 Opus research dossier/reconciled/tools/finalize_registers.py` after adding "
           "and correcting ledger rows; see \u00a74.)")
    anchor = "none was typed by hand."
    if s93 not in new93:
        new93 = new93.replace(anchor, anchor + s93, 1)

    summary = {
        "claims": dict(collections.Counter(r["verify_status"] for r in c_rows)), "claims_total": len(c_rows),
        "gaps_total": len(g_rows), "gaps_status": dict(collections.Counter(r["status"] for r in g_rows)),
        "gaps_class": dict(collections.Counter(r["class"] for r in g_rows)),
        "gaps_severity": dict(collections.Counter(r["severity"] for r in g_rows)),
        "conflicts_total": len(x_rows), "conflicts_status": dict(collections.Counter(r["status"] for r in x_rows)),
    }
    print(json.dumps(summary, ensure_ascii=False))
    for k, s in stats.items():
        print(k, s)
    applied = sum(1 for R in files.values() for e in R.events if e["result"] == "applied")
    print("edits applied in memory:", applied)

    if args.preview:
        out = Path(args.preview)
        out.mkdir(parents=True, exist_ok=True)
        for k, R in files.items():
            (out / (k if k.endswith('.csv') else R.path.name)).write_bytes(R.text().encode('utf-8'))
        for path, new in ((m94, new94), (m95, new95), (m93, new93)):
            (out / path.name).write_bytes(new.replace('\n', eol[path]).encode('utf-8'))
        print('preview written to', out)
        return

    if args.dry_run:
        for k, R in files.items():
            for e in R.events:
                if e["result"] == "applied":
                    print(f"  {k} {e.get('key')} {e.get('column', '')} {e['op']}")
        print("md changes:", {"94": new94 != md94, "95": new95 != md95, "93": new93 != md93})
        return

    # ---- write
    log = {"banner": BANNER, "author": AUTHOR, "date_pt": DATE, "script": rel(HERE),
           "script_sha256": sha_file(HERE), "run_at_pt": datetime.datetime.now(PT).strftime("%Y-%m-%d %H:%M:%S"),
           "files": [], "summary": summary}
    for k, R in files.items():
        before = sha_bytes(R.before)
        data = R.text().encode("utf-8")
        if data != R.before:
            R.path.write_bytes(data)
        log["files"].append({"file": rel(R.path), "sha256_before": before, "sha256_after": sha_bytes(data),
                             **stats[k], "events": R.events})
    for path, new, old in ((m94, new94, md94), (m95, new95, md95), (m93, new93, md93)):
        before = sha_bytes(raw_md[path])
        data = new.replace("\n", eol[path]).encode("utf-8")
        if data != raw_md[path]:
            path.write_bytes(data)
        log["files"].append({"file": rel(path), "sha256_before": before, "sha256_after": sha_bytes(data), "line_ending": "CRLF" if eol[path] == "\r\n" else "LF",
                             "regenerated": "counts and tables from the CSV; finalize section"})
    # ASCII-only JSON (non-ASCII escaped), LF line endings
    LOG.write_bytes((json.dumps(log, ensure_ascii=True, indent=1) + "\n").encode("ascii"))
    print("written; log:", rel(LOG))


def put_tail(text, heading, block):
    k = text.find("\n" + heading)
    rest = ""
    if k >= 0:
        j = text.find("\n## ", k + 1)  # keep any later top-level section (added by a later pass)
        rest = text[j + 1:] if j >= 0 else ""
        text = text[:k + 1]
    if not text.endswith("\n\n"):
        text = text.rstrip("\n") + "\n\n"
    out = text + block
    if rest:
        if not out.endswith("\n\n"):
            out = out.rstrip("\n") + "\n\n"
        out += rest
    return out


def finalize_section_94(changes, rows, n_merge):
    L = ["## 8. Finalize pass (2026-11-30 PT)", "",
         f"Section 8 was added by claude-opus-5-5 (finalize pass, register, digest and report synchronizer), {DATE} PT. "
         "The QA pass (99_qa_audit.md \u00a74) left these registry edits for the next pass, and the synthesis rows "
         "SY-G-001, SY-G-003 and SY-G-033 prescribed closures that the merge had not made. The edits were made by "
         "`research_notes/Erd\u0151s 142 Opus research dossier/reconciled/tools/finalize_registers.py`, which also "
         "regenerated \u00a72, \u00a73.10, \u00a74 and \u00a75 above from the CSV (its log is `finalize_registers_log.json` in the same "
         "folder). Nothing was deleted: each changed row keeps its text and carries a dated note beginning "
         f"'[{TAG}'; reclassified rows keep the origin's class in the cluster files. Severity was recomputed "
         "with M2's own `severity_for()` for every row whose class or status changed. merge_gaps.py was not "
         "re-run, because it would rebuild the registry from the phase-1 files and drop the QA redaction notes and "
         "these edits; after any re-run of it, re-run finalize_registers.py.", ""]
    L += table_md(["Registry row", "Field", "Old", "New", "Reason"],
                  [(a, b, c, d, MG.md_cell(e, 300)) for a, b, c, d, e in changes])
    L += ["", f"Rows now: {len(rows)} ({n_merge} from the M2 merge, {len(rows) - n_merge} added here).", ""]
    return "\n".join(L) + "\n"


def finalize_section_95(changes):
    L = ["## 7. Finalize pass (2026-11-30 PT)", "",
         f"Section 7 was added by claude-opus-5-5 (finalize pass, register, digest and report synchronizer), {DATE} PT. "
         "The QA pass found E142-X-419 and E142-X-460 settled elsewhere and E142-X-470 a duplicate of the resolved "
         "E142-X-286 (QA-A-16; 99_qa_audit.md \u00a74); the finalize pass closed them and added cross-references, with "
         "`research_notes/Erd\u0151s 142 Opus research dossier/reconciled/tools/finalize_registers.py`, which also "
         "regenerated the counts and \u00a72 to \u00a76 above from the CSV. Every row is kept, and each changed row carries "
         f"a dated note beginning '[{TAG}'. The OEIS licence conflict asked for by the finalize task already "
         "exists as E142-X-383 (resolved), so no conflict row was added. merge_claims.py was not re-run; after any "
         "re-run of it, re-run finalize_registers.py.", ""]
    L += table_md(["Register row", "Field", "Old", "New", "Reason or note"],
                  [(a, b, c, d, MG.md_cell(e, 400)) for a, b, c, d, e in changes])
    L.append("")
    return "\n".join(L) + "\n"


def finalize_section_93(changes, rows, n_merge):
    L = ["## 4. Finalize pass (2026-11-30 PT)", "",
         f"Section 4 was added by claude-opus-5-5 (finalize pass, register, digest and report synchronizer), {DATE} PT. "
         "The report states two adopted cross-model facts that had no ledger row (QA-A-05): they are added below "
         "with the cluster label 'finalize-pass' and no merged_from rows. The Kelley-Meka row's glm_label is "
         "corrected (SY-G-003) and FV-C-036's row is closed as refuted (SY-G-001). New IDs continue after the "
         "last merge ID in the order added, not in TYPE order. The merge-log rows behind the new rows were not "
         "re-linked, so the merge statistics in \u00a71.2 are unchanged. merge_claims.py was not re-run; after any "
         "re-run of it, re-run `reconciled/tools/finalize_registers.py`.", ""]
    L += table_md(["Ledger row", "Field", "Old", "New", "Reason"],
                  [(a, b, c, d, MG.md_cell(e, 300)) for a, b, c, d, e in changes])
    L += ["", f"Ledger rows now: {len(rows)} ({n_merge} from the M1 merge, {len(rows) - n_merge} added here).", ""]
    return "\n".join(L) + "\n"


if __name__ == "__main__":
    main()
