# AI-assisted working document, not peer-reviewed.
# Prepared for the user by claude-opus-5-5 (finalize pass, privacy scrubber), 2026-11-30 PT.
"""Privacy scrub of the first-workflow notes, ledgers and inventories of the Erdős #142 dossier.

Scope: research_notes/Erdős 142 Opus research dossier/, notes 00-24, 90, 91 and the V_* and X_*
files. The workflow-2 files (reconciled/, notes 25-27, 92-97, the report) were scrubbed by the
QA fixer (99_qa_audit.md, QA-B-11 and QA-B-12). All paths here are relative to the project root.

Task A. Each drive-letter absolute path becomes a neutral placeholder that keeps its meaning:
  <project root>/...                  the project root, rest of the path in forward slashes
  <session scratchpad>/...            the ephemeral scratchpad of an earlier session, tail kept
  <user's white-papers folder>/...    the user's standards folder cited in note 00
  <user's repo-checklist folder>/...  the user's build-standard folder cited in note 00
  Two elided continuations of a scratchpad path on the same lines are rewritten the same way.
Task B. The inferred real name attached to the forum account jleng01 is removed, as register
  row E142-X-425 and QA-B-11 ask: "the forum user jleng01", "a named researcher" or "[name]",
  with "inferred name redacted 2026-11-30" in the same line ("name redacted 2026-11-30" where
  the removed text is a first-name form of address). Citations of the mathematician's
  published work and the false positive in note 12, line 3 are not touched.

Method (standard library only; no file-wide regex substitution):
- One rule per replaced span, bound to one line of one file.
- A "span" rule finds the text between two anchors in that line and checks its SHA-256
  before replacing it. The removed text is an absolute local path or the inferred name, so
  this file keeps only its hash; the replacement text is stored in full. Hashing is not
  secrecy: it only keeps this file from repeating the removed text.
- An "exact" rule replaces a plain substring that holds nothing private.
- Checks, all asserted: each anchor occurs once in its line; each hash matches; each Task A
  replacement keeps the tail of the old path; all scratchpad spans share one prefix; each
  file keeps its line count; the changed lines are exactly the targeted lines; the counts
  of '|' and '`' in a changed line do not change; no Task A line keeps a drive-letter path;
  every Task B line carries the redaction mark and keeps no trace of the inferred name.

Usage (Python 3.12; run with the absolute path of this file):
  py -3.12 -I privacy_scrub_w1.py           dry run: print each changed line before and after
  py -3.12 -I privacy_scrub_w1.py --apply   write the files, re-scan, write privacy_scrub_w1_log.json
  py -3.12 -I privacy_scrub_w1.py --scan    re-scan every file of the three dossier folders
The scan reads the owner's identifiers at run time (the owner line of AGENTS.md and the
USERNAME environment variable). They are never stored here and are masked in the output.
After a successful apply, a second --apply finds nothing to do and keeps the log.
Never edited: the three raw logs under erdos142-opus-computation/cross_model_audit/ that hold
absolute paths. Their hashes are recorded in manifests, and the scan checks that they match.
"""
import argparse
import gzip
import hashlib
import json
import os
import re
import sys
from pathlib import Path

DATE = "2026-11-30"
MARK = "redacted " + DATE
BANNER = "AI-assisted working document, not peer-reviewed."
AUTHOR = "Prepared for the user by claude-opus-5-5 (finalize pass, privacy scrubber), 2026-11-30 PT."

HERE = Path(__file__).absolute().parent          # .../reconciled/tools
NOTES = HERE.parents[1]                          # research_notes/Erdős 142 Opus research dossier
ROOT = HERE.parents[3]                           # project root
LOG = HERE / "privacy_scrub_w1_log.json"
SCAN_DIRS = [NOTES, ROOT / "erdos142-opus-computation", ROOT / "reports"]
HANDLE = "jleng01"

RAW_LOGS = [  # (file, manifest, manifest entry): raw evidence, never edited
    ("erdos142-opus-computation/cross_model_audit/logs/half_extension_py39.log",
     "erdos142-opus-computation/cross_model_audit/MANIFEST.sha256", "logs/half_extension_py39.log"),
    ("erdos142-opus-computation/cross_model_audit/verify_rerun/codex_half/half_py39.log",
     "erdos142-opus-computation/cross_model_audit/verify_rerun/V_MANIFEST.sha256", "codex_half/half_py39.log"),
    ("erdos142-opus-computation/cross_model_audit/verify_rerun/codex_p19/p19_py39.log",
     "erdos142-opus-computation/cross_model_audit/verify_rerun/V_MANIFEST.sha256", "codex_p19/p19_py39.log"),
]
RAW_LOG_SET = {f for f, _, _ in RAW_LOGS}


def S(rid, file, line, left, right, sha, new):
    """Span rule: replace the text between `left` and `right` in one line (hash-checked)."""
    return {"id": rid, "task": rid[0], "file": file, "line": line, "kind": "span",
            "left": left, "right": right, "sha": sha, "new": new}


def X(rid, file, line, old, new):
    """Exact rule: replace one plain substring (nothing private) in one line."""
    return {"id": rid, "task": rid[0], "file": file, "line": line, "kind": "exact", "old": old, "new": new}


F00 = "00_user_playbook_standards.md"
F01 = "01_primary_sources_history.md"
F04 = "04_k_ge4_bounds_and_ratio_question.md"
F05 = "05_exact_values_and_computation_literature.md"
F08A = "08a_meaning_wellposedness_logic.md"
F09 = "09_structure_counting_inverse_opposite_variants.md"
F10 = "10_formalization_ai_and_database.md"
F12 = "12_conceptual_blockbusting_divergent.md"
F13 = "13_adversarial_critique_errors_inconsistencies.md"
F14 = "14_openai_2026_quasipolynomial_preprint.md"
F22 = "22_asymptotic_existence_regular_variation.md"
F24 = "24_construction_frontier_compute.md"
F90 = "90_completeness_critique.md"
F91 = "91_subproblems_attack_plans.md"
VBG = "V_beliefs-games.md"
VBB = "V_blockbusting.md"
VCL = "V_computation-lit.md"
VCO = "V_computation.md"
VCR = "V_critique.md"
VEC = "V_extra-construction-frontier-compute.md"
VER = "V_extra-ratio-question-and-erdos-sources.md"
VFA = "V_formal-ai.md"
VOP = "V_openai-2026-preprint.md"
VSO = "V_sources.md"
VSV = "V_structure-variants.md"
XCA = "X_codex_astra_top_level.md"
XOO = "X_other_opus_dossier.md"

WP = "<user's white-papers folder>/"
RC = "<user's repo-checklist folder>/"
SP = "<session scratchpad>/"
PR = "<project root>/"

RULES = [
    # ---- Task A: drive-letter absolute paths -------------------------------------------
    S("A01", F00, 11, "| D | `", "` | v1.3 merged", "08d715efd0d7d983c25eadaf347a6b10af4ab15381a36adf12bdce7874ec452d",
      WP + "DEFENSIBLE_INDEPENDENT_AI_RESEARCH_PLAYBOOK.md"),
    S("A02", F00, 12, "| G | `", "` | original plus added sections", "7f2d48362dcc23dfee22a27399faa048e8b1de29b0bef62cfa4bf69e5fb87686",
      WP + "Gemini Verification Playbook/GEMINI_INDEPENDENT_SCIENTIST_VERIFICATION_PLAYBOOK.txt"),
    S("A03", F00, 13, "| HL | `", "` | v1.3 |", "3a888cb4a826100abbfac51aeff302ef04cb69fe2156039d369acb62a6b48a00", WP + "HARDENING_LOG.md"),
    S("A04", F00, 14, "| WP-INDEX | `", "` | v1.3 |", "0448d8b1c5dae47538d2c5d19f4e0ff6e774ec20a3cc5da40748c426ca60ed3f", WP + "INDEX.md"),
    S("A05", F00, 15, "| BS | `", "` | Build Standard 1.2.0", "fa569251fa6bc00eddc3e49b184d25c519bbf23fb8ea6830f53e0b3cbd6f39c3",
      RC + "build-standard/build-standard-prompt.md"),
    S("A06", F00, 19, "White Papers hashes match `", "` (checked 2026-11-29 PT)", "b527767e70186b4ae579fe6fdcad937d4ce29206e7e74017613211c9359f65c7",
      WP + "RELEASE_MANIFEST.sha256"),
    S("A07", F05, 3, "scripts in the session scratchpad `", "` — `verify_wr.py`", "025097bc514e1b87d62a1f3184a67413b3c927cd428ef177544372e0f88efafd", SP + "scripts/"),
    S("A08", F09, 7, "Python 3.12 scripts in the session scratchpad `", "` (maxsets.py", "949d5e426152ec0fd682f367c42b57f25edc3ca7dd42168b34517b11a84094a4", SP + "comp/"),
    S("A09", F24, 10, "in the project folder): `", "`", "f1fa1564036a41996e2fef073f02986960701ea0f5b22304a19da1a0a89d8d4e", SP + "e142_24/"),
    S("A10", VBG, 4, "with a scratch script (`", "`, ephemeral)", "26e5b29fa6d131167a0b4a5f9a957b33021024c08f00bed1f950c365e5d6bc8c", SP + "scripts/verify08b.py"),
    S("A11", VBB, 7, "in the checker's scratchpad (`", "`). The outputs", "f8495918c74362f079bc7e5411879b20791dd81d7f3c9dea02fe3eedeb3948b8", SP + "v12/"),
    S("A12", VCL, 9, "The scripts are in `", "` (`apcheck.py`", "723ed43dd4306ab73f29b7139efe66a175e232d019f5153b4fa4a459ef5e3274", SP + "vfscripts/"),
    X("A13", VCL, 9, "`...\\scratchpad\\vf\\`", "`" + SP + "vf/`"),
    S("A14", VCO, 155, "* **Files.** All under `", "`:", "46936fcf6fa645f94f3f8868eb625c00dafdc213cc977ee78150f3013591432a",
      PR + "erdos142-opus-computation/verify_rerun/"),
    S("A15", VCR, 88, "**Working files.** Kept under `", "` (subfolders", "c0126f11f3b4642feca0428681f06693ce5d757a3bf1c2c62720345c473de006", SP),
    S("A16", VEC, 11, "not in the project folder): `", "`. They are", "878d4c6fea9ff387a0ad066d5df7a8f057ad932c50b59616667927cf4a8d92aa", SP + "vf24_ledger/"),
    S("A17", VER, 19, "in the session scratchpad (`", "`), not in this folder", "6b4a4342322b34cbd9e0040c392994bf928fca0062d05416e2b1e48ceb52b5cb", SP + "v23/"),
    S("A18", VSV, 13, "They are in `", "`:", "f826c8e1c1daeba035208c640b0f0c6081565b314b9f22ad167bdb5948f1233b", SP + "factcheck09/"),
    S("A19", XCA, 668, "Scratch output from this read: `", "` (the PDF text)", "60a4ce4969f30e7660e0d5b0dd68aa00af0cbbe2225a50ee76b5ca8133296f2e",
      SP + "codex_pdf/research.txt"),
    X("A20", XCA, 668, "`…\\scratchpad\\crc_check.py`", "`" + SP + "crc_check.py`"),
    S("A21", XOO, 4, "**Corpus:** `", "` (60 files)", "67a1f39aa3a25c6f8443c91af0c81eea1b3eea90eb8f1da90620f58e9fd10bf1", PR + "opus-dossier/"),
    S("A22", XOO, 11, "that the corpus says it built against (`", "`, HEAD `b33be91`", "c5f4e70fc378e038f64543373b1d09e6082a2a32df724bdda27dc0935ce65d11",
      PR + "../../ANTIGRAVITY/formal-conjectures"),
    S("A23", XOO, 554, "That checkout exists at `", "` (HEAD `b33be91`)", "c5f4e70fc378e038f64543373b1d09e6082a2a32df724bdda27dc0935ce65d11",
      PR + "../../ANTIGRAVITY/formal-conjectures"),
    # ---- Task B: the inferred identity of the forum account jleng01 --------------------
    S("B01", F01, 131, "- jleng01 is presumably ", ". [UNVERIFIED]", "4c4742654b49c5483cc4ff0e911771bfd1ff940a6441a7219417a24a14ec190f",
      "a named researcher (inference unverified; inferred name redacted 2026-11-30)"),
    S("B02", F04, 203, "(user \"jleng01\", 9 Aug 2026; plausibly ", ") asks whether one should expect", "cb8080ab455e011f09a7a1fd991948a562bf2bfa96798559c792b42927e7ccd3",
      "a named researcher, identity UNVERIFIED; inferred name redacted 2026-11-30"),
    S("B03", F04, 289, "**Is \"→ 0\" even the right shape?** ", " r_k/r_{k+1} could oscillate", "0943b135aa198f742c731b11326099c8bf29bd9b827f4894b061f2860959200e",
      "The question of the forum user jleng01 (asymptotics only along subsequences?) applies equally"
      " to the ratio (inferred name redacted 2026-11-30)."),
    S("B04", F08A, 345, "(09 Aug 2026), by jleng01, presumably ", ": \"Is there a good reason", "052d4091774998c816d08487c66b5f5a10ee5fc55d24df3e6f67243c3a480908",
      "a named researcher (inference unverified; inferred name redacted 2026-11-30)"),
    S("B05", F10, 720, "from Tao, Sawhney and ", ".", "2f21ccb58c4228f519fdd12ad0864706906353360389ae7c9ebb8c3685740bf8",
      "the forum user jleng01 (inferred name redacted 2026-11-30)"),
    S("B06", F12, 114, "(intellectual/emotional: intolerance of ambiguity) | ",
      "; the Lean `answer := sorry` loophole", "7a84bea663a5d522decdb39850cd87726a3d7ec2b804bdc1d010a03ca7b5a922",
      "the question of the forum user jleng01 (inferred name redacted 2026-11-30)"),
    S("B07", F12, 498, "**I-01. Does an asymptotic exist at all? (", ")**", "7bd9e8488cdf34c4bb647087035a95ab906b3cbbb9724d9dff0cacf4555a2fb6",
      "the question of the forum user jleng01; inferred name redacted 2026-11-30"),
    S("B08", F12, 814, "\"Looks difficult\" reactors (Tao, Sawhney, Bloom, ", "). The live page lists nine", "2f21ccb58c4228f519fdd12ad0864706906353360389ae7c9ebb8c3685740bf8",
      "[name] for the forum user jleng01; inferred name redacted 2026-11-30"),
    S("B09", F13, 394, "a problem that Tao, Sawhney, Bloom and ", " marked \"Looks difficult\".", "2f21ccb58c4228f519fdd12ad0864706906353360389ae7c9ebb8c3685740bf8",
      "the forum user jleng01 (inferred name redacted 2026-11-30)"),
    S("B10", F14, 214, "a forum user `jleng01`, whom Bloom addresses ", ") describe it as a synthesis", "31d53d55d31dcecd850867922036392b4ef4d868e8de7b9ad79c24f1db53646b",
      "by a first name; name redacted 2026-11-30"),
    S("B11", F14, 231, "[PROVEN that these comments exist; `jleng01` = ", "]", "f6987704854408c0fc83a1b19c438422eb2d0d17a50178f2d549a17f77e89825",
      "a named researcher is UNVERIFIED; inferred name redacted 2026-11-30"),
    S("B12", F22, 392, "Comments are now suspended. Identification with ", " — [forum/thread/142]", "46232ee3cfc9f31e5f3a00707afb4d2e1eb84e480a9874c6f2a430d7f55f182d",
      "a named researcher is [UNVERIFIED] (inferred name redacted 2026-11-30)."),
    S("B13", F90, 651, "What do Bloom (17 Jul 2026) and ", " say about the existence", "b9cfa95c874f546200a5d86de0a3fbb9fcb9df16c8186ae849014dac8becc269",
      "the forum user jleng01 (forum, 9 Aug 2026; inferred name redacted 2026-11-30)"),
    S("B14", F91, 595, "- **Why it matters.** ", ", whether a full-sequence asymptotic is plausible", "7bd9e8488cdf34c4bb647087035a95ab906b3cbbb9724d9dff0cacf4555a2fb6",
      "The question of the forum user jleng01 (inferred name redacted 2026-11-30)"),
    S("B15", F91, 1415, "X_codex X8 notes that identifying it with ", " is unverified.", "22a6fc6648a80675187b666f5ad0053381002d550306e40faf53e58d7e475009",
      "a named researcher (inferred name redacted 2026-11-30)"),
    S("B16", F91, 1716, "  - ", ".", "2ad2ccc97d6ac5c173be2c509a29c9de8bd66d3b9c4b9bc4763d732d3db1ad3f",
      "\"[name]\" for the forum account jleng01 is plausible but unverified"
      " (X_codex X8; inferred name redacted 2026-11-30)"),
    S("B17", VBB, 39, "| CORRECT | The note calls this ", " | Live thread:", "b212845c4d559eed94bc69f22739225cafb577fdecdb996a1e8b97b5f8eb0eb6",
      "\"[name]'s question\", which assumes the handle jleng01 belongs to a named researcher"
      " (see U01; inferred name redacted 2026-11-30)."),
    S("B18", VBB, 131, "| U01 | The forum comment is ", " | UNVERIFIED |", "efa290b37cbeb1a2b79802961227a068ea3767eab965d84a940bd47d969885da",
      "\"[name]'s question\" (I-01, B3; inferred name redacted 2026-11-30)"),
    S("B19", VBB, 164, "17. **Identity inference.** ", " assumes who the handle jleng01 belongs to", "59a619ce5c057cd47e1ea90e19ec59ef7f3317c8509382cc7105311a1a32450d",
      "\"[name]'s question\" (inferred name redacted 2026-11-30)"),
    S("B20", VCR, 28, "The page does not say who jleng01 is (", "). | https://", "ca8ac9980238ad22e0ec6a6405cd91113e2b70f26e6dfefda6f809b03e7bad89",
      "presumably a named researcher; unverified; inferred name redacted 2026-11-30"),
    S("B21", VCR, 68, "Treat it as presumed (", "), not established.", "22a6fc6648a80675187b666f5ad0053381002d550306e40faf53e58d7e475009",
      "a named researcher; inferred name redacted 2026-11-30"),
    S("B22", VFA, 97, "7. **", "** treats the usernames", "f70a5f8d107e232fa4889d4e0aa42244756d74c435254bb111ad6cd525cf45ee",
      "\"Looks difficult from Tao, Sawhney and [name]\" (inferred name redacted 2026-11-30)"),
    S("B23", VOP, 109, "para.: Bloom agrees with ", " that a simpler proof is more appealing", "c684b08077824ac490708d49f976392a60a99d563c0dc1bac078b4d83354402c",
      "\"[name]\" (the forum user jleng01; name redacted 2026-11-30)"),
    S("B24", VOP, 110, "| R5 | `jleng01` is ", ". | UNVERIFIED |", "22a6fc6648a80675187b666f5ad0053381002d550306e40faf53e58d7e475009",
      "a named researcher (inferred name redacted 2026-11-30)"),
    S("B25", VOP, 110, "| UNVERIFIED | Bloom addresses him ", ", and jleng01 says", "31d53d55d31dcecd850867922036392b4ef4d868e8de7b9ad79c24f1db53646b",
      "by a first name (name redacted 2026-11-30)"),
    S("B26", VOP, 215, "Two items remain unverified: whether `jleng01` is ", ", and the #3 forum thread", "22a6fc6648a80675187b666f5ad0053381002d550306e40faf53e58d7e475009",
      "a named researcher (inferred name redacted 2026-11-30)"),
    S("B27", VSO, 101, "the handle identities (", "), the first counterexample", "e97d715554179a6767f0a229cbde25356260c81381fee6b96a99d69b5eae6736",
      "jleng01 as a named researcher; inferred name redacted 2026-11-30"),
    S("B28", XCA, 183, "August discussion: ", " asks whether a full-sequence asymptotic", "22a6fc6648a80675187b666f5ad0053381002d550306e40faf53e58d7e475009", "[name]"),
    S("B29", XCA, 183, "should be expected` | ", " | stated | forum thread", "7bd9e8488cdf34c4bb647087035a95ab906b3cbbb9724d9dff0cacf4555a2fb6",
      "[name]'s question (inferred name redacted 2026-11-30)"),
    S("B30", XCA, 532, "**An identity is stated as fact.** ", " — the comment is by forum account", "13268212db10158449b17303b2dc9cf9ee716b10fdf8d27378e9f0291dba7536",
      "\"[name] asks…\" (inferred name redacted 2026-11-30)"),
    S("B31", XCA, 532, "(9 Aug 2026). Identifying it with ", " is plausible but unverified.", "22a6fc6648a80675187b666f5ad0053381002d550306e40faf53e58d7e475009",
      "a named researcher"),
    S("B32", XCA, 580, "- G08. ", ": is there reason to expect", "7bd9e8488cdf34c4bb647087035a95ab906b3cbbb9724d9dff0cacf4555a2fb6",
      "The question of the forum user jleng01 (inferred name redacted 2026-11-30)"),
    S("B33", XOO, 167, "| C012 | `META\\|", " | The only comment on the problem page", "7ecfc182c4f2b9f2babb99c02e962b234e2a555ef841924980920d41a1fac8ca",
      "[name] comment 9 Aug 2026\\|why expect an asymptotic, not a subsequence?`"
      " (the forum user jleng01; inferred name redacted 2026-11-30)"),
    S("B34", XOO, 203, "fails to converge` | ", " | [P] framing", "7f1556d42768eef32d567680c983c271b248a5d9efbf3b9c545516f8ce9c0a41",
      "the forum user jleng01's angle (inferred name redacted 2026-11-30)"),
    S("B35", XOO, 833, "rarely considered (", ") | — |", "2f21ccb58c4228f519fdd12ad0864706906353360389ae7c9ebb8c3685740bf8",
      "the forum user jleng01; inferred name redacted 2026-11-30"),
]

# ---- patterns ------------------------------------------------------------------------------
DRIVE = re.compile(r"(?<![A-Za-z0-9])[A-Za-z]:(?:\\\\|\\|/)")               # any slash style
POSIX_MOUNT = re.compile(r"(?<![\w.])/(?:mnt|cygdrive)/[a-z]/")
UNC = re.compile(r"(?<![\\\w])\\\\[A-Za-z0-9.-]+\\[A-Za-z0-9$_.-]+\\")
USERS = re.compile(r"(?i)[\\/](?:users|home)[\\/]")
# bracketed letters keep these patterns from matching their own source line
HOME_MISC = re.compile(r"(?i)app[d]ata[\\/]|%user[p]rofile%|\$env:user[p]rofile|(?<![\w~])~[/]")
EMAIL = re.compile(r"[A-Za-z0-9._%+-]+@[A-Za-z0-9-]+(?:\.[A-Za-z0-9-]+)+")
SCRATCH = re.compile(r"[A-Za-z]:/Temp/claude/[0-9a-f]{16}/[0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-"
                     r"[0-9a-f]{4}-[0-9a-f]{12}/scratchpad/")
PLACEHOLDERS = [(SP, "scratch"), (PR + "../../", "root_up2"), (PR, "root"), (WP, "white"), (RC, "repo")]

# The inferred first name and surname are matched by SHA-256 of a candidate word, so that this
# file does not itself attach the name to the handle.
NAME_HASH = {
    "9345a35a6fdf174dff7219282a3ae4879790dbb785c70f6fff91e32fafd66eab": "first name",
    "2f21ccb58c4228f519fdd12ad0864706906353360389ae7c9ebb8c3685740bf8": "surname",
}
NAME_CAND = re.compile(r"(?<![A-Za-z])[A-Z][a-z]{3,4}(?![A-Za-z])")
LSS_AFTER = re.compile(r"\s*[–\-‐‑—/&]\s*Sah|,\s*Sah|\s+and\s+Sah")         # author lists of the LSS paper
ADAMS_AFTER = re.compile(r" L\. Adams")                                    # Conceptual Blockbusting author
PUB_AFTER = re.compile(r"['’]s (?:efficient )?equidistribution|['’]s 20\d\d nilsequence|,? \(?20\d\d\)"
                       r"|,? arXiv|,? v\d|,? \[\d+\]|, \"Efficient")             # forms citing his papers
PUB_BEFORE = re.compile(r"Manners, $")                                     # "(GTZ, Manners, <surname>, LSS)"
FORUM = re.compile(r"jleng01|[Ff]orum|[Cc]omment|Looks (?:difficult|tractable)|[Rr]eaction|\basks\b"
                   r"|addresses|\baccount\b|\bthread\b|'s question|'s angle")
HINT = re.compile(r"[Cc]o-?author|LSS author|Sawhney author")
LSS_CLS = "citation of the LSS paper (author list)"

# Third-party words that contain the OS user name as a substring (hashes of the lower-cased word).
TOKEN_ALLOW = {
    "9f2a08fde416cef2158943241fee1dd8f3cca092afddef1d53ae82318e05f63e": "third-party given name (an arXiv author)",
    "7796b432be08d9f553732aaf77e1e6245902fc7fab2ab31ce73d3d582b690b07": "third-party GitHub handle in citation URLs",
    "8b385a38b090208f97ec70c82316b3812ee2dccaf51e7f4c2a91c1d5a3e5d0e2": "third-party surname (a mathematician)",
}
EMAIL_ALLOW = {
    "6da11bffcd9fbe5f765ba7739957f1f2bb2cdff3412e1fab3f683dfb191b0622":
        "third-party public address quoted from a published survey",
}


def sha(b: bytes) -> str:
    return hashlib.sha256(b).hexdigest()


def sha_t(s: str) -> str:
    return sha(s.encode("utf-8"))


def rel(p: Path) -> str:
    return p.relative_to(ROOT).as_posix()


def fail(msg):
    raise SystemExit("ABORT: " + msg)


# ---- Task A tail check ---------------------------------------------------------------------
def tail_check(rule, old, ctx):
    o = old.replace("\\", "/")
    if not re.match(r"[A-Za-z]:/", o):
        fail(f"{rule['id']}: the old span is not a drive-letter path")
    new = rule["new"]
    for ph, kind in PLACEHOLDERS:
        if new.startswith(ph):
            tail = new[len(ph):]
            break
    else:
        fail(f"{rule['id']}: the new text has no known placeholder")
    if kind == "scratch":
        m = SCRATCH.match(o)
        if not m or o[m.end():] != tail:
            fail(f"{rule['id']}: scratchpad tail mismatch")
        ctx["scratch"].add(sha_t(m.group(0)))
    elif kind == "root":
        if o != ROOT.as_posix() + "/" + tail:
            fail(f"{rule['id']}: project-root tail mismatch")
    elif kind == "root_up2":
        if o != ROOT.parents[1].as_posix() + "/" + tail:
            fail(f"{rule['id']}: tail mismatch for the folder two levels above the project root")
    else:  # white, repo
        if not o.endswith("/" + tail) or len(o) <= len(tail) + 3:
            fail(f"{rule['id']}: folder tail mismatch")
        ctx[kind].add(sha_t(o[: -len(tail)]))


# ---- inferred-identity detector (shared by the residue check and the scan) -------------------
def name_hits(line):
    out = []
    for m in NAME_CAND.finditer(line):
        kind = NAME_HASH.get(sha_t(m.group(0)))
        if not kind:
            continue
        if kind == "surname" and LSS_AFTER.match(line[m.end():m.end() + 12]):
            cls = LSS_CLS
        elif kind == "surname" and (PUB_AFTER.match(line[m.end():m.end() + 30])
                                    or PUB_BEFORE.search(line[max(0, m.start() - 12):m.start()])):
            cls = "citation of the mathematician's published work"
        elif kind == "first name" and ADAMS_AFTER.match(line[m.end():m.end() + 9]):
            cls = "false positive: author of Conceptual Blockbusting"
        elif FORUM.search(line):
            cls = "REVIEW: name next to forum context"
        elif kind == "surname":
            cls = "citation of the mathematician's published work (no forum context)"
        else:
            cls = "REVIEW: first name without forum context"
        out.append((kind, cls, m.start(), m.end()))
    if HANDLE in line and HINT.search(line):
        out.append(("hint", "REVIEW: identifying hint next to the handle", 0, 0))
    return out


# ---- rule application ----------------------------------------------------------------------
def locate(s, rule):
    left, right = rule["left"], rule["right"]
    if s.count(left) != 1:
        fail(f"{rule['id']}: left anchor found {s.count(left)} times in {rule['file']}:{rule['line']}")
    a = s.index(left) + len(left)
    b = s.find(right, a)
    if b < 0:
        fail(f"{rule['id']}: right anchor not found after the left anchor")
    return a, b, s[a:b]


def apply_file(name, rules, ctx):
    path = NOTES / name
    raw = path.read_bytes()
    text = raw.decode("utf-8")
    lines = text.split("\n")
    before = list(lines)
    applied, already = [], []
    for r in rules:
        i = r["line"] - 1
        s = lines[i]
        if r["kind"] == "exact":
            if s.count(r["old"]) == 0 and r["new"] in s:
                already.append(r["id"])
                continue
            if s.count(r["old"]) != 1:
                fail(f"{r['id']}: exact text found {s.count(r['old'])} times in {name}:{r['line']}")
            lines[i] = s.replace(r["old"], r["new"])
        else:
            if (r["left"] + r["new"] + r["right"]) in s:
                already.append(r["id"])
                continue
            a, b, old = locate(s, r)
            if r["sha"].startswith("@@"):
                fail(f"{r['id']}: no hash recorded for this rule")
            if sha_t(old) != r["sha"]:
                fail(f"{r['id']}: SHA-256 of the old span does not match ({name}:{r['line']})")
            if r["task"] == "A":
                tail_check(r, old, ctx)
            lines[i] = s[:a] + r["new"] + s[b:]
        applied.append(r["id"])
    if len(lines) != len(before):
        fail(f"{name}: line count changed")
    changed = [k + 1 for k, (x, y) in enumerate(zip(before, lines)) if x != y]
    targeted = sorted({r["line"] for r in rules if r["id"] in applied})
    if changed != targeted:
        fail(f"{name}: changed lines {changed} differ from targeted lines {targeted}")
    for ln in changed:
        x, y = before[ln - 1], lines[ln - 1]
        if x.count("|") != y.count("|") or x.count("`") != y.count("`"):
            fail(f"{name}:{ln}: table pipes or backticks changed")
        tasks = {r["task"] for r in rules if r["line"] == ln and r["id"] in applied}
        if "A" in tasks and (DRIVE.search(y) or SCRATCH.search(y.replace("\\", "/"))):
            fail(f"{name}:{ln}: a drive-letter path remains")
        if "B" in tasks:
            if MARK not in y:
                fail(f"{name}:{ln}: redaction mark missing")
            bad = [c for _, c, _, _ in name_hits(y) if c != LSS_CLS]
            if bad:
                fail(f"{name}:{ln}: inferred-name residue {bad}")
    new_text = "\n".join(lines)
    rec = {
        "file": rel(path),
        "line_count": len(lines),
        "sha256_before": sha(raw),
        "sha256_after": sha(new_text.encode("utf-8")),
        "changed_lines": changed,
        "rules_applied": applied,
        "rules_already_applied": already,
        "replacements_task_A": sum(1 for r in rules if r["id"] in applied and r["task"] == "A"),
        "replacements_task_B": sum(1 for r in rules if r["id"] in applied and r["task"] == "B"),
    }
    return rec, before, lines, new_text


def run_rules(apply):
    ids = [r["id"] for r in RULES]
    if len(ids) != len(set(ids)):
        fail("duplicate rule ids")
    by_file = {}
    for r in RULES:
        by_file.setdefault(r["file"], []).append(r)
    ctx = {"scratch": set(), "white": set(), "repo": set()}
    recs, writes = [], []
    for name in sorted(by_file):
        rules = sorted(by_file[name], key=lambda r: (r["line"], r["id"]))
        rec, before, after, new_text = apply_file(name, rules, ctx)
        recs.append(rec)
        print(f"== {rec['file']}  (A {rec['replacements_task_A']}, B {rec['replacements_task_B']},"
              f" already applied {len(rec['rules_already_applied'])})")
        for ln in rec["changed_lines"]:
            print(f"  L{ln} - {before[ln - 1]}")
            print(f"  L{ln} + {after[ln - 1]}")
        if rec["changed_lines"]:
            writes.append((NOTES / name, new_text))
    if len(ctx["scratch"]) > 1 or len(ctx["white"]) > 1 or len(ctx["repo"]) > 1:
        fail("old spans of one placeholder do not share one prefix")
    if ctx["white"] and ctx["white"] == ctx["repo"]:
        fail("the white-papers and repo-checklist prefixes coincide")
    if apply:
        for p, t in writes:
            p.write_bytes(t.encode("utf-8"))
    return recs, writes


# ---- scan ----------------------------------------------------------------------------------
def owner_ids():
    t = (ROOT / "AGENTS.md").read_text(encoding="utf-8")
    m = re.search(r"\*\*Owner:\*\*\s*(.+?)\s*\((.+?)\)\s*$", t, re.M)
    user = os.environ.get("USERNAME", "")
    if not m or not user:
        fail("owner identifiers not available; scan aborted")
    full, handle = m.group(1).strip(), m.group(2).strip()
    parts = full.split()
    if len(parts) < 2:
        fail("owner name not parsed; scan aborted")
    return {"full": full, "first": parts[0], "last": parts[-1], "handle": handle, "user": user}


def word_at(line, a, b):
    while a > 0 and line[a - 1].isalnum():
        a -= 1
    while b < len(line) and line[b].isalnum():
        b += 1
    return line[a:b]


def is_binary(p, raw):
    return p.suffix.lower() in {".exe", ".gz", ".pyc", ".dll", ".so", ".bin"} or b"\x00" in raw[:8192]


def manifest_check():
    out = []
    for f, man, entry in RAW_LOGS:
        cur = sha((ROOT / f).read_bytes())
        rec = None
        for ln in (ROOT / man).read_text(encoding="utf-8").splitlines():
            parts = ln.split(None, 1)
            if len(parts) == 2 and parts[1].strip().lstrip("*") == entry:
                rec = parts[0].lower()
        out.append({"file": f, "sha256": cur, "manifest": man, "manifest_sha256": rec, "matches": cur == rec})
    return out


def scan(quiet=False):
    ids = owner_ids()
    pats = {
        "os_user_name": re.compile(re.escape(ids["user"]), re.I),
        "owner_full_name": re.compile(re.escape(ids["full"]), re.I),
        "owner_first_name": re.compile(r"(?<![A-Za-z])" + re.escape(ids["first"]) + r"(?![A-Za-z])", re.I),
        "owner_surname": re.compile(re.escape(ids["last"]), re.I),
        "owner_handle": re.compile(re.escape(ids["handle"]), re.I),
    }
    folders = [p for p in ROOT.parts[1:-1] if len(p) > 3]        # workspace folder names, not typed here
    hits, counts, nfiles, binaries, errors = [], {}, 0, [], []

    def add(f, ln, cat, cls, snippet=None):
        counts.setdefault(cat, {}).setdefault(cls, 0)
        counts[cat][cls] += 1
        if cls != LSS_CLS:
            hits.append({"file": f, "line": ln, "category": cat, "class": cls})
        if not quiet and (cls.startswith("REVIEW") or cls.startswith("UNEXPECTED")):
            print(f"  ! {cat} | {cls} | {f}:{ln} | {snippet or ''}")

    def mask(line, a, b, tag):
        lo, hi = max(0, a - 50), min(len(line), b + 50)
        return (line[lo:a] + "[" + tag + "]" + line[b:hi]).replace("\n", " ")

    for d in SCAN_DIRS:
        for p in sorted(d.rglob("*")):
            if not p.is_file():
                continue
            raw = p.read_bytes()
            f = rel(p)
            if is_binary(p, raw):
                data = raw
                if p.suffix.lower() == ".gz":
                    try:
                        data = gzip.decompress(raw)
                    except OSError:
                        pass
                strings = re.findall(rb"(?<![A-Za-z0-9])[A-Za-z]:[\\/][\x20-\x7e]{3,}", data)
                root_b = [s for s in strings if str(ROOT).encode("utf-8") in s or ROOT.as_posix().encode("utf-8") in s]
                tool_b = [s for s in strings if b"winlibs" in s.lower()]
                binaries.append({"file": f, "drive_letter_strings": len(strings),
                                 "with_project_root": len(root_b), "compiler_toolchain_build_paths": len(tool_b),
                                 "other": len(strings) - len(root_b) - len(tool_b),
                                 "os_user_name": len(re.findall(re.escape(ids["user"].encode()), data, re.I))})
                continue
            nfiles += 1
            text = raw.decode("utf-8", errors="replace")
            if "�" in text and b"\xef\xbf\xbd" not in raw:
                errors.append(f)
            for ln, line in enumerate(text.split("\n"), 1):
                for m in DRIVE.finditer(line):
                    add(f, ln, "drive_letter_path",
                        "expected: raw evidence log, left unchanged" if f in RAW_LOG_SET else "UNEXPECTED",
                        mask(line, m.start(), m.end() + 1, "drive"))
                for rx, cat in ((POSIX_MOUNT, "posix_drive_mount"), (UNC, "unc_path")):
                    for m in rx.finditer(line):
                        add(f, ln, cat, "UNEXPECTED", mask(line, m.start(), m.end(), cat))
                for m in USERS.finditer(line):
                    before = line[max(0, m.start() - 40):m.start()]
                    after = line[m.end():m.end() + 3]
                    if "cs.umd.edu" in before:
                        cls = "false positive: public university URL (third party)"
                    elif after.startswith("…") or after.startswith("..."):
                        cls = "REVIEW: elided user-profile path, no user name"
                    else:
                        cls = "UNEXPECTED"
                    add(f, ln, "user_profile_path", cls, mask(line, m.start(), m.end(), "users"))
                for m in HOME_MISC.finditer(line):
                    add(f, ln, "user_profile_path", "UNEXPECTED", mask(line, m.start(), m.end(), "home"))
                for cat, rx in pats.items():
                    for m in rx.finditer(line):
                        w = word_at(line, m.start(), m.end())
                        why = TOKEN_ALLOW.get(sha_t(w.lower())) if len(w) > len(m.group(0)) else None
                        add(f, ln, cat, ("false positive: " + why) if why else "UNEXPECTED",
                            mask(line, m.start(), m.end(), cat))
                for m in EMAIL.finditer(line):
                    e = m.group(0)
                    why = EMAIL_ALLOW.get(sha_t(e.lower()))
                    own = any(re.search(re.escape(v), e, re.I) for v in (ids["user"], ids["first"], ids["last"], ids["handle"]))
                    cls = ("false positive: " + why) if why else ("UNEXPECTED: owner address" if own else "REVIEW: unknown address")
                    add(f, ln, "email_address", cls, mask(line, m.start(), m.end(), "email"))
                for part in folders:
                    k = line.find(part)
                    if k >= 0:
                        add(f, ln, "workspace_folder_name",
                            "expected: raw evidence log, left unchanged" if f in RAW_LOG_SET else "UNEXPECTED",
                            mask(line, k, k + len(part), "folder"))
                for kind, cls, a, b in name_hits(line):
                    add(f, ln, "inferred_identity_" + kind.replace(" ", "_"), cls, mask(line, a, b, kind))
    summary = {"text_files_scanned": nfiles, "decode_errors": errors, "counts": counts,
               "hits": hits, "binary_files": binaries, "raw_logs": manifest_check()}
    if not quiet:
        print(f"\nSCAN: {nfiles} text files, {len(binaries)} binary files (informational)")
        for cat in sorted(counts):
            for cls, n in sorted(counts[cat].items()):
                print(f"  {cat:34s} {n:5d}  {cls}")
        for b in binaries:
            if b["drive_letter_strings"] or b["os_user_name"]:
                print(f"  binary {b['file']}: {b}")
        for r in summary["raw_logs"]:
            print(f"  raw log {r['file']}: matches manifest = {r['matches']}")
        if errors:
            print("  decode errors:", errors)
    return summary


def main():
    sys.stdout.reconfigure(encoding="utf-8", errors="replace")
    ap = argparse.ArgumentParser()
    ap.add_argument("--apply", action="store_true")
    ap.add_argument("--scan", action="store_true")
    a = ap.parse_args()
    if NOTES.parent.name != "research_notes" or not (ROOT / "AGENTS.md").is_file():
        fail("run this file from its place in reconciled/tools/")
    if a.scan:
        scan()
        return
    recs, writes = run_rules(a.apply)
    na = sum(r["replacements_task_A"] for r in recs)
    nb = sum(r["replacements_task_B"] for r in recs)
    print(f"\nTOTAL: {len(writes)} files to change, {na} Task A and {nb} Task B replacements,"
          f" {sum(len(r['changed_lines']) for r in recs)} lines; mode {'apply' if a.apply else 'dry run'}")
    if not a.apply:
        return
    if not writes:
        print("Nothing to apply; the log is kept as it is.")
        return
    summary = scan()
    log = {
        "banner": BANNER,
        "author": AUTHOR,
        "date_pt": DATE,
        "script": rel(Path(__file__).absolute()),
        "script_sha256": sha(Path(__file__).read_bytes()),
        "mode": "apply",
        "rules": {"task_A": sum(1 for r in RULES if r["task"] == "A"),
                  "task_B": sum(1 for r in RULES if r["task"] == "B")},
        "replacements": {"task_A": na, "task_B": nb},
        "lines_changed": sum(len(r["changed_lines"]) for r in recs),
        "files_changed": len(writes),
        "files": recs,
        "left_unchanged": summary["raw_logs"],
        "scan_after_apply": summary,
    }
    LOG.write_text(json.dumps(log, indent=1, ensure_ascii=False) + "\n", encoding="utf-8")
    print("log:", rel(LOG))


if __name__ == "__main__":
    main()
