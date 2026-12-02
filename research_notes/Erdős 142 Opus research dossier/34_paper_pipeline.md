AI-assisted working document, not peer-reviewed.

Prepared for the user by claude-sonnet-5-5 (repo campaign, paper and white-paper pipeline mapper), 2026-12-01 11:25 PT.

# 34. The paper and white-paper pipelines: inventory, contradictions, build trial, quality review, target shape

**Status.** Erdős Problem #142 is open and nothing in this note changes a bound on r_k(N). This note maps how the repository's papers are made, which one a visitor meets, where they disagree, what builds on this machine, and what to change. It is a scouting and design pass. It changed nothing outside the notes folder and the scratchpad.

**Worked from.** Commit `c2aa10bf7735549c4288f9a298005f264be1a764` (c2aa10b, 2026-12-01 10:46 PT). `main` had moved to `fb4c61d` when I stopped writing, so line numbers below refer to c2aa10b. All builds ran in exported snapshots (a `git archive` export, plus a local clone of c2aa10b for the steps that need git history). Nothing ran in the working tree. No file was downloaded; Tectonic ran with `--only-cached`.

**Privacy.** The repository is public and its papers carry the owner's full name, ORCID, home town and (in one paper) e-mail and web address. I do not repeat them here; "the owner" is used throughout (finding PP-17).

**Labels.** Findings use one class each: bug, error, issue, problem, concern, dilemma, conflict, gap, hole, blindspot. Evidence labels follow `AGENTS.md`: verified, computer-assisted, derived, unverified, and so on.

**Contents.** 1 Inventory. 2 Which paper is "the white paper"; overlaps and contradictions. 3 Build trial on this machine. 4 Quality review. 5 Target shape and how to change it safely. 6 What I could not do.

---

## 1. Inventory of every paper and edition

### 1.1 Table

"S" = hand-edited source; "G" = generated output. Lengths are from the PDF unless noted. "Team" is the lane that wrote the builder, from the file headers and the registers.

| # | Document (path) | Title and purpose | Audience | Length | Formats | Team | Sources (S) | Generated (G) |
|---|---|---|---|---|---|---|---|---|
| A | **Atlas academic edition** (`white-paper/`) | "Erdős #142: The Joint Fixed Point". Prose of `ATLAS.md` plus 21 appendices plus both registers. A compendium, not a single argument. | Reviewers who want the whole record | 98 pp PDF (4.0 MB); `ERDOS_142_ATLAS.md` 2,694 lines, about 48,000 words | md, html, pdf, txt, csv, json, xml, xsd, yaml, xlsx, zip (11) | GLM/OpenCode lane (`scripts/build_white_paper.py`); `papers/suite/tools/suite_data.py:328` labels it "Astra edition" | `ATLAS.md`; the 21 appendix files listed in `scripts/white_paper_sources.json` (HYPOTHESES.md, PROGRAMS.md, CROSS_MODEL.md, FORMALIZATION.md, MYTHS.md, DEDUPE.md, SELF_MODEL.md, SOURCES.md, google-ai-search/DIGEST.md, tsotchke/REPO_MAP.md, lab/BETA_DECAY.md, lab/RATIO_NOTE.md, neon4-dossier/notes/SA_ROUND2_HALF_BARRIER_BREAK.md, seats/astra-short-intervals.md, lab/astra_complement/README.md, seats/astra-research-synthesis.md, docs/research/{SCIENTIFIC_REVIEW,ECOSYSTEM,RESEARCH_PROVENANCE}.md, lab/astra_prefix_crosscheck/cutoff39.md, papers/suite/FRONTIER-ADDENDUM.md); `FINDINGS.tsv`; `BOUND_ZOO.csv`; hard-coded prose in `scripts/build_white_paper.py:664-671`; `white-paper/{README,LICENSE,NOTICE}` | everything else in `white-paper/` (`INDEX.md` and `MANIFEST.sha256` and `CHANGELOG.md` rewritten by the builder), `LINK_STATUS.tsv` (network) |
| B1 | **P1 Main White Paper** (`papers/suite/E142-P1-*`) | "Erdős Problem #142 at the Finite Frontier". Problem, frontier, 19 claims with evidence tags, theorems, records, novelty, errata, open questions. Called "edition 3.2 of the Grok-seat white paper". | A mathematician | 29 pp, about 15,600 words | md, pdf, tex (+bbl) | Grok seat | `p1/src/00_front.md` .. `13_refs.md` (13 files) | `E142-P1-*.{md,pdf}`, `tex/E142-P1-*.{tex,bbl}`, `p1/src/90_appendix.md` (digests), `generated/*` |
| B2 | P2 Methods, Verification and Audit | How claims were produced, checked, falsified, reproduced | Auditor | 14 pp | md, pdf, tex | Grok seat | `p2/src/00..10` | same pattern |
| B3 | P3 Navigator | Summary, reading guide, generated contents, repository map, glossary, notation, index | Newcomer ("start here" per README) | 8 pp | md, pdf, tex | Grok seat | `p3/src/00,01,03,04,07`; `common/notation.md` | `p3/src/02_contents,05_notation,06_index` by `tools/navigator.py` |
| B4 | P4 Atlas maps | Taxonomy, entity model, 10 figures and graphs from the registers | Maintainer | 16 pp | md, pdf, tex | Grok seat | `p4/src/00..04`; `data/theorem_deps.tsv`; `figures/*.dot` | `figures/*.{pdf,png}`, `generated/*.md` |
| B5 | P5 Open Problems, Errata and Risk Register | Research agenda, register state, errata, conflicts, risks, owner-only actions | Maintainer and next contributor | 12 pp | md, pdf, tex | Grok seat | `p5/src/00..05` | same |
| B6 | `papers/suite/FRONTIER-ADDENDUM.md` (42 KB) and `ERRATA-v0.4.0.md` | Later tables; corrections to v0.4.0 | Reader of P1 | md only; the addendum is also Appendix U of A | md | Astra and Grok | S | none |
| C | **Local-density specialist paper** (`papers/local-density/`) | "The Local Density Function of Bounded-Difference Progression-Free Sets", edition 2.1 (30 Nov). Exact beta_k(D) tables and relaxations. | Specialist | 9 pp (44,000 characters) | md, html, pdf, tex, txt, csv, json, xml, xsd, yaml, xlsx, zip (11) | MCode (edition 1), Astra review (edition 2.x) | `_source/ERDOS_142_LOCAL_DENSITY.md` (byte-identical to the published `.md`); `_source/*.py` | all other files |
| D | **Astra audit paper** (`seats/astra-audit-white-paper/`) | "What bounded differences reveal about Erdős #142", 6 sections | Mathematician | 7 pp | md, pdf, png | Astra | `white-paper.md` | `white-paper.pdf` (**no builder in the repository**) |
| E1-E3 | **Grok editions** 1, 2.0, 2.1 (`grok-dossier/WHITE_PAPER_edition*.{md,pdf}`), pointer `WHITE_PAPER.md`, frozen sources `white-paper-build/` | Earlier versions of P1 | Historical | 7, 22, 25 pp | md, pdf | Grok seat | `white-paper-build/src/*` (frozen; `build.sh` refuses to run unless `REBUILD_EDITION21=1`) | md and pdf |
| F | **Root research note** (`Erdos-142-research.pdf`, `Erdos-142-research-packet.zip`, `build_report.py`) | "Progression-free sets and the cost of changing scale", 29 Nov, atlas v0.1.0 era | None now | 12 pp | pdf, zip | first atlas pass | `ERDOS_142.md`, `FRONTIER.md`, `SCALE_COMPARISON.md`, `RESEARCH_ROUTES.md` | pdf, zip (Pandoc plus the `typst` PyPI package, which is not in `requirements.txt`) |
| G | `MEGA_REPORT.md` (3,755 words), `CLAIMS.md` (712 lines, 240 KB) | G1 is an internal hand-off headed "For Abliterated Uncensored Heretic OpenCode Go", "Edition 0.3.6"; G2 is the generated claims ledger | Agents / auditors | md | md | GLM lane | `scripts/make_standard_docs.py` for CLAIMS.md; MEGA_REPORT.md is hand-written | CLAIMS.md is generated from `FINDINGS.tsv` and `BOUND_ZOO.csv` |
| H | Out of my scope but part of the family: `neon4-dossier/paper/NEON4_ERDOS142_WHITE_PAPER.{md,html,pdf,tex}` (19 pp, 9,182 words, `render_paper.py`), `mcode-lab/WHITE_PAPER_Erdos142.md` (7,580 words) | Lane papers | Specialists | md/html/pdf | Neon 4; MCode | | |

So there are **eight** documents called or treated as a "white paper", about **280 pages of PDF** (98 + 79 + 9 + 7 + 54 + 12 + 19), and three distinct build systems for what is, at its core, one article.

### 1.2 Commands that regenerate each output, and the tools they need

Everything is run from the repository root.

**A. Atlas academic edition.**
```
python -B scripts/gen_tables.py ; python -B lab/dedupe.py ; python -B scripts/make_standard_docs.py --claims-and-data   # `just tables`
python -B scripts/build_white_paper.py --source-ref HEAD          # `just pack`: builds 10 formats, zip, INDEX, manifests, then runs the verifier
python -B scripts/verify_academic_pack.py . --require-zip [--strict-current]   # `just verify-pack`
python -B scripts/build_white_paper.py --source-ref HEAD --refresh-links       # also re-fetches LINK_STATUS.tsv (network)
```
Needs: git history (the builder reads the inputs at the commit through `scripts/paper_snapshot.py`), Chrome, Chromium or Edge (set `CHROME_BIN`), and the hash-locked packages `markdown 3.11.3`, `pymdown-extensions 13.1.2`, `latex2mathml 3.81.1`, `PyYAML`, `openpyxl 3.1.5`, `pypdf 7.1.1`, `lxml 6.2.1` (`requirements.lock`).

**B. Five-paper suite.**
```
pip install -r papers/suite/requirements.txt          # matplotlib 3.11.2, numpy 2.5.4, pypdf 7.1.1
python papers/suite/build.py                          # all five, `just papers`
python papers/suite/build.py p1 p4                    # preview in .tmp/
python -B papers/suite/tools/verify_appendices.py --pdf
python -B papers/suite/tools/verify_glyphs.py
```
Steps in `papers/suite/build.py:render_volumes`: `grok-dossier/lean-coverage/lean_coverage.py --paper-only` -> `tools/suite_data.py` (facts, tables, figures) -> `tools/appendix.py` (digest appendix) -> `tools/navigator.py` -> for each volume `pandoc` twice (GFM with citeproc for the Markdown, then LaTeX with `--natbib` and `common/widths.lua`, `common/amsthm.lua`) -> typeset with Tectonic, or XeLaTeX plus BibTeX (`build.py:94-95`). P3 is built last and repeated until its page count is stable.
Needs: git history, **pandoc 3.x**, **Graphviz `dot`**, **Tectonic or (xelatex and bibtex)** with TeX Gyre Pagella, TeX Gyre Pagella Math and DejaVu Sans Mono, matplotlib. The authors used pandoc 3.1 and XeTeX from TeX Live 2024 (`xdvipdfmx (20240305)` in the Grok PDFs).
Fast checks (stdlib only), `just check`: `lint_text.py --repo`, `check_numbers.py`, `grok-dossier/tools/no_sorry_gate.py`, `grok-dossier/lean-coverage/lean_coverage.py`, `scripts/novelty_gate.py`.

**C. Local-density paper.**
```
python -B papers/local-density/_source/gen_erdos142.py       # WP_OUT and WP_SRC_MD are optional environment variables
python -B papers/local-density/_source/finalize_erdos142.py  # zip, MANIFEST.sha256, RELEASE_MANIFEST.sha256
python -B papers/local-density/_source/validate_erdos142.py
```
Needs: PyYAML, openpyxl, lxml, pypdf; **Tectonic** (the generator calls `tectonic -X compile`, `gen_erdos142.py:412-415`) and the **Cambria** font (`gen_erdos142.py:362`, `\setmainfont{Cambria}`), which ships with Microsoft Office or Windows only.

**D. Astra audit paper.** No generator exists. The PDF has no producer string (pypdf). It cannot be regenerated from tracked files.

**E. Grok editions.** `REBUILD_EDITION21=1 bash grok-dossier/white-paper-build/build.sh` (pandoc, XeLaTeX, python3). The README of that folder says a rebuild no longer reproduces the v0.3.7 bytes.

**F. Root note.** `python build_report.py` (Pandoc and the `typst` package).

**G.** `python scripts/make_standard_docs.py` regenerates `CLAIMS.md` and the rest of the standard document set (`just standard`). `MEGA_REPORT.md` has no generator.

### 1.3 What is a source and what is a copy

Duplicated or committed-generated files that will drift if edited in one place:

| Duplicate | Copies | Observation |
|---|---|---|
| `refs.bib` | `grok-dossier/white-paper-build/src/refs.bib`, `papers/suite/common/refs.bib`, `papers/suite/tex/refs.bib` | byte-identical (SHA-256 equal) |
| `refs_verified.json` | `grok-dossier/white-paper-build/`, `papers/suite/tools/` | identical |
| `lc_table.json` | `grok-dossier/white-paper-build/`, `papers/suite/data/` | identical |
| `widths.lua` | `grok-dossier/white-paper-build/`, `papers/suite/common/` | differ (the suite copy is newer) |
| local-density manuscript | `_source/ERDOS_142_LOCAL_DENSITY.md` and `ERDOS_142_WHITE_PAPER.md` | identical; the generator copies the source to the output |
| `LICENSE`, `NOTICE` | repository root and `white-paper/` | identical |
| `tex/*.tex`, `*.bbl`, `figures/*.{pdf,png}`, `generated/*` | committed although generated | needed for GitHub rendering, but not marked as generated |
| `papers/suite/FRONTIER-ADDENDUM.md` | also Appendix U of A | one source, two readers |
| `papers/suite/p1/_build/`, `__pycache__` | on disk, ignored by `.gitignore:25` and `:2` | stale local build products, harmless |

---

## 2. Which document is "the white paper"; overlaps and contradictions

### 2.1 What a visitor meets

There is no single answer, and that is the first problem.

* **On GitHub.** `README.md` (198 lines, about 2,700 words) opens with a status table, then a long block of recent results, then commands. The first sentence that names a paper series is at `README.md:36` ("Paper series (v0.5.0) ... P3 Navigator (start here)"). The first link labelled "White paper" (in the section headed "Usage") points to `white-paper/ERDOS_142_ATLAS.pdf`, the 98-page compendium (A).
* **On the Pages site.** `site/index.html` is the "Research Dossier" and its only paper link is `white-paper/ERDOS_142_ATLAS.html` (A). `/white-paper/` has no `index.html`, so the folder URL has no landing page (not verified live).
* **By name.** `grok-dossier/WHITE_PAPER.md` calls P1 "the main white paper"; P1 calls itself "the flagship"; `CITATION.cff` cites the repository, not a paper; `papers/suite/README.md` names P1 "Main White Paper (edition 3.2 ...)".

Answer for planning: **A is the document a visitor most often reaches** (README link, Pages link, 4 MB PDF); **B1 (P1) is the document that is meant to be the white paper**; and the README tells newcomers to start at **B3 (P3)**. A is not an article (no thesis, 21 appendices of working notes), P3 contains "no new mathematics" (its own words), and P1 is not linked from the Pages site.

### 2.2 Contradictions and stale editions kept side by side

Each row is a conflict I checked in the files at c2aa10b.

| ID | Statement A | Statement B | Resolution I recommend |
|---|---|---|---|
| X-1 | `papers/local-density/ERDOS_142_WHITE_PAPER.md:53`: four-term values certified through D=21; "At D = 22 a period-27 word attains 11/27, while the 7/16 upper run ... Thus 11/27 <= beta_4(22) <= 7/16, with exact value undetermined." Also INDEX.md: "The four-term table is exact through D = 21." | `README.md`, P1 Table 2, atlas Appendix P/Q/U: beta_4(22) = 16/39 exactly, and exact through D=26 (11/27 for 23-26). | Update edition 2.1 or stamp it "superseded, see P1" (PP-09). |
| X-2 | `seats/astra-audit-white-paper/white-paper.md` ("Three conclusions"): certified interval 2/7 <= beta_3([27]) <= 384/1321, "difference 46/9247", and a larger relaxation with optimum 25/86. | P1 Thm 5.6, README, local-density: beta_3(27) = 2/7 exactly (Astra, two maximizing period-28 orbits). | The arithmetic in the audit paper is right (46/9247 checks), but it is superseded; mark it dated 30 Nov (PP-10). |
| X-3 | `llms.txt`: 154 findings, 42 bounds, 60 portals, 12 regression tests. `MEGA_REPORT.md`: 485-row findings register, 115-row bound register. `INDEX.md`: every canonical file "v0.1.0". | Registers at c2aa10b: 553 findings, 126 bounds, 88 portals (`AGENTS.md`, `papers/suite/generated/facts.json`). The suite and the pack were built from 7ed9318 (552 findings). | Generate every count from one facts file (PP-11). |
| X-4 | P1 title page: "edition 3.2", date "30 November 2026 (US Pacific, UTC-8)". `papers/suite/ERRATA-v0.4.0.md`: corrections "apply to edition 3.0 of P1". `grok-dossier/WHITE_PAPER.md`: "(edition 3.0)". | P1 is built from 7ed9318 (2026-12-01 09:56 PT) and reports results dated 1 December. P1 section 9 lists errata to editions 2.0 and 2.1 only, although it is 3.2. P1 says its Manila-time convention started in edition 3.0; other documents use Pacific time. | One edition scheme and one clock (PP-12). |
| X-5 | `README.md` (T2 row of the "Five historical hypotheses" table): the polylog shape N/(log N)^theta is "refuted for k=3 by Raghavan's Theorem 1.4". | P1 Table A itself lists the refereed Kelley-Meka/Bloom-Sisask bound exp(-(log N)^{1/12}); that bound already excludes every N/(log N)^A lower bound. | Attribute to Kelley-Meka 2023 (refereed); keep Raghavan as the 1/6 improvement (PP-14). |
| X-6 | Four label vocabularies: `AGENTS.md` (verified, proof-checked, paper-only, computer-assisted, conjecture, speculation, reported, derived, unverified); P1 (K, C, P, N, R, X); README (proof, Lean, computer-assisted, open); local-density ("derived", "computer-assisted", "paper-only"). | The owner's own rule is "exactly" the nine of `AGENTS.md`. | Map K/C/P/N/R/X to the nine in `docs/NOTATION.md` and print both (PP-19). |
| X-7 | `suite_data.py:328`: `white-paper/` is the "Astra edition". README: "atlas academic edition". `AGENTS.md`: the GLM lane owns merge and synthesis. | Provenance of A is stated three ways. | State provenance once in `white-paper/README.md`. |
| X-8 | P1 Markdown: "Table 1 (§6)", "Theorem 5.3", "(§5.7)", "(§10)" | In the same Markdown the headings are "## 6.2 The bridge ..." (Theorem 5.3), "# 7 Computational records", "# 11 Cross-seat attribution". | Build bug, PP-03. |

Overlap by content (same claim, several places): the beta_3 ladder appears in README, P1 Tab. 1, P1 abstract, P3 summary, A Appendix K, Appendix T, Appendix U/FRONTIER-ADDENDUM, C section 3, D. The defect-window statement `1/6 <= liminf ... <= 1/2` appears in README, P1 section 2, A section 1.2, C section 1, D, MEGA_REPORT, AGENTS.md. Each is maintained by hand.

---

## 3. Build trial on this machine (Windows 11, Python 3.12.10)

Environment (checked): `pandoc` missing, `xelatex` missing, `bibtex` missing, `dot` (Graphviz) missing, `just` missing, `latexmk` missing; `tectonic 0.17.0` present with a 62 MB local cache; Chrome and Edge present; WSL Ubuntu present but has none of pandoc, xelatex, bibtex, dot, just; Python packages for the pack builder installed (markdown, pymdownx, latex2mathml, yaml, openpyxl, lxml, pypdf, matplotlib).

| Step | Result | Detail |
|---|---|---|
| Snapshot (`git archive c2aa10b`, 60 MB) | works | 3 s. A second local clone of c2aa10b for git-dependent steps (313 commits), 13 s |
| `lint_text.py --repo` | pass | "0 findings in 85 files" |
| `check_numbers.py` | pass | "34 fraction/decimal pairs, 0 wrong; 8 repository facts, 0 stale" |
| `no_sorry_gate.py` | pass in the clone | "NO_SORRY_OK: 9 Grok Lean files". **Fails in the plain export:** "Unable to enumerate tracked Grok Lean files: fatal: not a git repository" |
| `lean_coverage.py` | pass in the clone | "LEANCOV_OK Rows: 40". **In the plain export it prints a false `DANGLING` list of 48 declarations**, because it reads `git ls-files "*.lean"` (`lean_coverage.py:23`) |
| `novelty_gate.py` | pass | "0 hits in registers" |
| `verify_appendices.py --pdf` | pass in the clone | "61/61 artifact digests match source Git blobs"; fails in the plain export (`fatal: not a git repository`) |
| `verify_glyphs.py` | pass | P1 29 pp, P2 14, P3 8, P4 16, P5 12 |
| **`papers/suite/build.py p3`** | **fails** after 15 s | `RuntimeError: Graphviz dot is required to render the changed figure fig_xref` (`suite_data.py:273`). Note "changed figure": the committed figure no longer matches the registers at HEAD, so the committed suite is stale relative to `FINDINGS.tsv`. Even with `dot`, the next step needs `pandoc`, which is missing |
| `scripts/build_white_paper.py --source-ref HEAD` | **works** | 75 s. "Built 10 formats from 553 findings and 126 bounds", 98 PDF pages, 590 MathML equations, 384 external link targets, 22 chapter bookmarks, ZIP 2,854,083 bytes; the built-in verifier passes |
| `verify_academic_pack.py . --require-zip` on the committed pack | pass | at its recorded revision 7ed9318 |
| **`verify_academic_pack.py . --require-zip --strict-current` on the committed pack at c2aa10b** | **fails (exit 1)** | `"pass": false`, `"checkout_drift_paths": ["FINDINGS.tsv"]`, committed pack has 552 findings, the checkout has 553. This is exactly the command in `.github/workflows/ci.yml:44`, so that CI step is red at c2aa10b (CI is informational by rule R3, but it will be red after every register edit) |
| Pack rebuilt at c2aa10b vs committed | differs everywhere | `git diff --stat white-paper`: 13 files, 1,207 insertions, 1,165 deletions. `ERDOS_142_ATLAS.md` changed on 190 lines, almost all of them the commit hash inside source links (`blob/7ed9318.../` -> `blob/c2aa10b.../`) and the finding count |
| Local-density: `gen_erdos142.py` with a `tectonic --only-cached` wrapper | works | 14 s. 9 of 11 format files byte-identical to the committed ones (md, html, csv, json, tex, txt, xml, xsd, yaml); pdf and xlsx differ (timestamps and metadata) |
| `finalize_erdos142.py`, `validate_erdos142.py` | pass | "PASS 17 release hashes, 11 formats, 9 PDF pages, 51 source links, 11 sections, 4 tables, 23 table rows" |
| Grok `build.sh` | not run | frozen, and pandoc is missing |
| `build_report.py` | not run | needs `typst`, not installed and not in `requirements.txt` |
| Lean | not run | outside this note's scope |

My own sanity recomputations (not part of the repository): beta_3(1..4) by Karp maximum cycle mean on the history graph gave 2/3, 2/3, 1/2, 4/9, matching P1/README; the sparse-difference claim "exact maximum ceil(4n/7) for n != 5 and 4 at n = 5" for forbidden steps {1,3} matched a dynamic program for every n from 1 to 60; the README parity claim "inclusion-maximal k-AP-free sets of odd size s in an N-site interval satisfy N <= s(s-1)+1" had no counterexample by exhaustive search for k = 3, 4, 5 and N <= 18. Scripts are in the scratchpad (`scan34.py`, `sat_check.py`, `sparse13.py`, `karp.py`).

---

## 4. Quality review of the prominent documents

I read in full: P1's front matter, claims ledger, sections 2.1-2.4, 3, and the proofs of Lemma 5.1-5.2, Theorems 5.3-5.5 and Propositions 5.8-5.9; the atlas pack's abstract, contents, section 0, section 1, headings of all appendices and Appendix D's tail; the local-density paper's abstract, sections 1-3 and PDF text; the README; P3's summary; the Astra audit paper's abstract and first conclusions. I scanned every paper's Markdown for notation defects with a script that strips code, math and URLs.

### 4.1 Mathematics

**What I re-derived and found correct.**
* Theorem 5.3 (`p1/src/05_thm.md:32-34`, sandwich). Lower bound: blocks "A then D zeros" have gap at least D+1 between blocks, so a triple of step at most D lies in one block. Upper bound: a window of length at most 2D+1 holds no triple of step above D, since the largest step in it is at most (m-1)/2. Both sound. The "Status" paragraph's claim that the predicates agree up to length 2(D+1) and first differ at the triple 0, D+1, 2(D+1) is correct.
* Lemma 5.2 (strict-prefix reduction): sound, given M >= 0.
* Theorem 5.4 corollary: floor(211*10/39) = 54, 54 - 43 = 11, using r_3(n+211) <= r_3(n) + r_3(211) and r_3(211) = 43. Correct.
* Theorem 5.5: from Theorem 5.3, beta_3(D) >= r_3(D)/(2D) and <= r_3(2D+1)/(2D+1); the two-sided log bound and "no power law" follow.
* Proposition 5.8/Corollary 5.9: telescoping r_3/r_m over m = 65 ( theta = 1/6 ) or 4097 ( theta = 1/12 ) and pigeonholing over the index gives a fixed j and a set of upper density at least 1/62 (resp. 1/4094). I re-derived why one fixed j works for all epsilon (take the argmin index at each N). Correct.
* README/pack arithmetic: 123372457/260000000 = 0.47450945; 16/39 - 11/27 = 1/351; 2/7 vs 384/1321 difference 46/9247.

**Concerns.**
* PP-15 (concern, statement fidelity). The ledger of P1 mixes statements about r_k(N) (rows 1, 8) with statements about the **variants** beta_k(D), Sherali-Adams relaxations, Lean library bridges, group maxima and a game (rows 2-7, 9-19). The abstract is honest ("category (i) is entirely finite or method-level"), but the ledger has no column that says which object a row is about, and the title ("Erdős Problem #142 at the Finite Frontier") and the README results table put "beta_3(D) exact through D=51" next to the r_3(N) window. A reader skimming the tables can take a variant for progress on the formula. Fix in `p1/src/00_front.md`: add an "Object" column (`r_k(N)`, `beta_k(D)`, relaxation, formalization) and rename the paper, e.g. "What the bounded-difference frontier does and does not say about Erdős #142".
* PP-14 (error, attribution). `README.md`, row T2 of "Five historical hypotheses": "refuted for k=3 by Raghavan's Theorem 1.4". The refereed 2023 Kelley-Meka bound already rules out every polylogarithmic lower bound; resting the statement on an unrefereed 2026 preprint is an unnecessary dependency. P1 Table A has the right sources.
* Tag K on Corollary 5.9 (ledger row 8, "P + K (analytic estimates supplied)"). The Lean statement is the conditional deduction from the two analytic estimates, which are hypotheses of the theorem. The tag is accurate only if the reader opens the footnote. Suggest "K (conditional)" in the tag legend.
* The atlas pack states the K/relaxation chain correctly but leaves two priority statements as "unverified" (Burer-Vandenbussche, Dash). That is the right label; I could not confirm either in this pass (`unverified`).

### 4.2 P1 in detail (`papers/suite/E142-P1-Main-White-Paper.{md,pdf}`; source `papers/suite/p1/src/`)

* **PP-03 (error): Markdown section numbers are one too high.** `E142-P1-Main-White-Paper.md:28` is "# 1 Claims ledger", `:62` "# 2 Introduction", `:125` "# 3 State of the art", `:318` "## 6.1", `:360` "Theorem 5.3" sits under "## 6.2". The PDF is numbered 1 = Introduction ... 5 = Theorems (checked in the PDF table of contents). The text and all companion papers use the PDF numbering ("Table 1 (§6)" at `:451`, "(§5.7)" at `:75`, "(§10)" at `:109`, P3's "[P1, §§5-8]"). Cause: `p1/src/00_front.md:28` marks the ledger `{.unnumbered}`, but the GFM writer drops the attribute, and `papers/suite/build.py:78` (`number_md`) tests `"{.unnumbered}" not in l` on the pandoc output, so the ledger gets number 1. Only P1 has an unnumbered first section, so only P1 is affected. Fix in `build.py:78` and `:80`: exclude by heading text (add "Claims ledger") or read the unnumbered set from the source files before the pandoc call. Regeneration then repairs the Markdown with no source edit.
* **PP-04 (error): two citations are printed raw in the PDF.** `tex/E142-P1-Main-White-Paper.tex:821` and `:893` contain `{[}@bloomsisask2023b{]}` and `{[}@rankin1961; @obryant2011{]}`; the PDF text shows "[@bloomsisask2023b]" in the proof of Theorem 5.5 and "[@rankin1961; @obryant2011]" in the proof of Proposition 5.8. Cause: `papers/suite/common/amsthm.lua:8-10` (`latex(inls)`) and the "Proof." branch (`:43-49`) write the paragraph through a nested `pandoc.write`, which does not process `Cite` elements. Fix in `amsthm.lua`: before the nested write, replace each `Cite` by a `RawInline("latex", "\\citep{key}")` (or call `pandoc.walk_block` with a Cite handler). The Markdown is correct because the citeproc run has no Lua filter.
* **PP-22 (issue): the abstract is 748 words (5,249 characters)** in four paragraphs, the first two of which repeat each other ("In brief" and then the same sentence again), the third is 291 words, and the fourth, 266 words, describes the series rather than the paper. The longest sentence has 102 words. A journal abstract is about 150-250 words. Fix in `p1/src/00_front.md`: keep the "In brief" paragraph (about 100 words) and move the series description to `papers/suite/README.md` and P3.
* **PP-12 (conflict): date and edition.** `00_front.md:11` date "30 November 2026 (US Pacific, UTC-8)" but the research revision is 2026-12-01 09:56 PT and the paper reports the cutoff-23 to 26 result of 1 December; the errata section lists errata to editions 2.0 and 2.1 only; `p1/src/00_front.md` subtitle says 3.2 while `ERRATA-v0.4.0.md` and `grok-dossier/WHITE_PAPER.md` say 3.0 (see X-4). Time zones: PT in some text, Asia/Manila in other (P1 section "Conventions": "times added in edition 3.0 are Asia/Manila").
* **Structure (concern).** The paper has no single thesis: sections 5-8 (PDF numbering) are four papers (finite theorems; computational records; a novelty audit; an errata register of about 30 rows), section 10 is attribution, section 11 is an open-question, risk and conflict register, section 13 holds statement files. The errata, attribution, risks and open-problem registers duplicate P5 and P2. Section "6 Theorems" interleaves proofs with status lines "Evidence: `lean/CertificateGap.lean` ..." that are file lists, not mathematics.
* **English.** First-person plural ("We prove three short theorems") for a text the front matter says was drafted by an AI seat and is "not reviewed line by line"; the referent of "this paper" versus "the atlas" versus "this edition" shifts within one paragraph. Phrases such as "new as far as we can tell", "unclear" and "priority unverified" are used as a novelty column in the ledger; they are honest, but eleven different phrasings of "not known to be new" appear across rows 2-19, so the column cannot be sorted. Use a three-value enum (new, new as computation, known) plus a free-text note.
* **Notation.** Math uses `$...$` correctly and `lint_text.py` passes on the sources. The Markdown uses the GFM `` $`...`$ `` form (renders on GitHub). In the PDF table of contents, section titles that contain math lose it in text extraction ("5.2. The bridge between the D-flow and 3", "6.2. Exact values of  and counts"); this is the pdftotext view of a TeX Gyre math font and I could not render the page to confirm, so it is a `concern` to check visually.
* **Citations.** The 30 external references were verified against arXiv and Crossref (`papers/suite/tools/refs_verified.json`, fetched 30 Nov 2026) and all resolve; bibliography keys `bloomsisask2023a`/`b` print as 2023a/2023b in the opposite order (citeproc sorts by title), harmless but confusing when editing. No unresolvable or misdated citation found in P1. Claims about 2026 preprints (Raghavan arXiv 2603.27045, Ergezer arXiv 2606.04016, Morris-Ortega-Rué, Pollard-Codex, the OpenAI paper) could not be checked from here beyond the repository's own capture (`unverified` for the last three). Ergezer's identifier 2606.04016 with a published date of 2026-05-31 deserves a recheck.

### 4.3 The atlas academic edition (`white-paper/ERDOS_142_ATLAS.md`, 98 pp)

* **PP-16 (concern): no thesis, working-note structure.** After a 9-line abstract (`:12-19`) and a contents list that shows only "Part I" and 21 appendices (`:20-45`), Part I starts with **"## 0. What changed on 2026-11-29"** (`:62`), a seven-item changelog dated three days before the edition, and **"## 1. The defect exponent: the clean formulation"** (`:76`) opens with six unlabeled blocks of December results (first Sherali-Adams lift, PSD lift, second-round linear lift, four-term cutoffs 22 and 23-26, adjacent ratios) **before** its own subsection "### 1.1 Four targets, not one" (`:96`). The second block says "the same first lift" and the README says "The two first relaxations" with no antecedent in either place. Fix: these paragraphs belong to a "Results" section; the generator reads them from `ATLAS.md`, so move them there.
* **Numbering and levels.** "## Part I — The atlas" is level 2 (`:47`) while "# Appendix A" is level 1 (`:632`). Appendices reuse section numbers: Appendix D has "## 1. The upstream statement" (`:1055`) through "## 8. The P10 artifact" (`:1172`) and then three **unnumbered** later additions ("## Maximal sets on integer intervals" `:1198`, "## The four-term density at cutoff 22" `:1202`, "## December 1 formal and computational results" `:1206`). A reference to "Section 1" is ambiguous in 22 places. Fix in `scripts/build_white_paper.py` (chapter assembly): prefix appendix headings with the appendix letter (D.1, D.2).
* **Math in running text uses two conventions.** Part I writes formulas in code spans (`` `r_3(N) ≤ N exp(−c (log N/log log N)^{1/6})` ``, `:65-70`), later blocks use TeX (`$11/27$`, `:99`), and the tables contain bare ASCII (`:267` `cap_3(Z_p)`, `:526` `(log D)^{1/2}`, `:1720` `G/sqrt(log D)`, 21 lines with raw `_`, 7 with raw `^`, 2 with `sqrt(`). `ln` and `log` are mixed: `2√ln(250/73)` in the atlas section 0 and `2\sqrt{\log(250/73)}` in P1, both meaning the natural logarithm.
* **PP-06 (problem): a pack that is stale by construction.** Every source link embeds the revision (`blob/7ed93181.../`). A rebuild at any later commit rewrites about 190 lines of `ERDOS_142_ATLAS.md`, all HTML, TXT, XML and YAML, and the index. The prose of `INDEX.md` lives in `scripts/build_white_paper.py:664-671` (including claims about cutoff 27, "Earlier packs on 30 November 2026 included the initial export (cffba7a), the 280-finding/78-bound update (5c125d3) ...") so a text fix in the output is overwritten, and the text has to be edited in a Python string. `--strict-current` (CI step `ci.yml:44`) then turns every register edit into a red job (reproduced at c2aa10b, section 3).
* **Authorship (concern).** The byline lists one person; the "Contributions" paragraph says AI systems "contributed drafts, computations or reviews". P1 and P3 say "Drafted by the Grok seat (an AI system)". The three statements are different conventions for the same repository.
* **Terminology.** "Atlas" names the repository, `ATLAS.md`, this edition, P4 ("An Atlas of the Erdős #142 Atlas") and the whole series. "Cutoff", "D-flow", "local density", "bounded-difference density", "limiting density when the positive common difference is restricted" all name beta_k(D). "Seat", "lane", "team", "track" and "donor" all name a contributor. A glossary exists (`docs/glossary.md`, P3 section 5) but the papers do not use one term.

### 4.4 The local-density paper (`papers/local-density/`, edition 2.1)

* **PP-09 (conflict).** See X-1: the four-term table is stale (through D=21; "exact value undetermined" at 22).
* **PP-08 (problem): the PDF has avoidable defects.**
  - `gen_erdos142.py:362` forces Cambria, a Microsoft font. The build cannot run on the Linux CI image, and a font of unclear redistribution terms is baked into a PDF released under Apache-2.0.
  - **Ligature text mapping.** The extracted text (pypdf) reads "ϐinite certiϐicates": the "fi" ligature is mapped to U+03D0 in the ToUnicode table, so searching or copying the PDF for "finite" fails; pdftotext drops the ligature altogether ("inite", "ixed", "certi icate").
  - **Metadata block on page 1.** `gen_erdos142.py:371` typesets a YAML-like block ("Metadata / author: ... / orcid: ... / ai_assistance: ... / status: ...") as body text under the title.
  - **Raw ASCII math printed literally**: "f_{k,D}(N)", "r_3(N) ≤ N exp(-c(log N/log log N)^{1/6})", "sqrt(log N)", "{1,...,N}" (`:9-31` of the Markdown, 18 lines with raw `_`, 4 with `^`). The generator escapes them; it does not convert them. Greek letters (beta) disappear in pdftotext extraction.
  - **No PDF title or author metadata** (`/Title` absent; the Grok edition 1 PDF has the title "wp.html").
* **Concern: the "computer-assisted" and "derived" labels** appear in bold run-in headings, but the Theorem in section 2 ("Theorem (derived)") has a proof that is a sketch ("Repeating an optimal cycle and taking at least an average-weight interval gives the reverse bound in the limit"). The statement is standard and true (max cycle mean on a finite history graph), but the proof as written would not satisfy a referee; cite the standard theorem or write the two-line argument.
* **English.** Several sentences lack a referent: "Several apparent discoveries in the original atlas overlap those tables" (section 1), "The earlier edition's commentary assigns those periods to the third row" (section 3). The term "the atlas" appears 40 times with three meanings.
* **Privacy (PP-17).** The title block includes the owner's full name, home town, ORCID and handle; the YAML block repeats them.

### 4.5 README as the front door (`README.md`)

* **PP-16 (concern).** The README is both front page and result register: 198 lines, with new theorems under headings "Sparse differences ..." and "Usage" (`:46-63`), and "The one-paragraph correction" (`:91`) runs to three paragraphs, begins "The audit also determined ..." and then repeats the 1/9 correction. "Key numbers (2026-11-29)" (`:162`) is three days stale and mixes values that are in the table at the top. The badge row has six workflow badges and no link to a paper.
* **Notation.** `README.md:88` uses ASCII "->" in a reading order. Otherwise clean.

### 4.6 Cross-cutting pipeline defects

* **PP-05 (bug): P4 figures cannot be seen on GitHub.** `E142-P4-Atlas.md` has 11 `<embed src="figures/*.pdf" ...>` elements (P5 one) and six inline `<math>` MathML spans in captions (`:449-464`). GitHub does not render `<embed>` or MathML. `papers/suite/build.py:107` rewrites only the Markdown image form `](figures/x.pdf)` to `.png`, but the GFM writer emits `<figure><embed>` when the image has a `{width=...}` attribute. Fix: extend the substitution in `build.py:107` to `src="figures/(\w+).pdf"` -> `<img src="figures/\1.png">`, or drop the width attributes in `p4/src/*.md` and `p5/src/*.md`; replace MathML by `$`...`$` in captions with a Lua filter for the gfm run.
* **PP-13 (blindspot): the text lint does not cover most prose.** `papers/suite/tools/lint_text.py:99-100` globs only `papers/suite/p*/src`, `grok-dossier/*.md`, `grok-dossier/lab`, `grok-dossier/lean-*`, `papers/suite/README.md`, `docs/SYSTEM_DESIGN.md`. It never reads `README.md`, `ATLAS.md` and the 21 appendix sources, `papers/local-density/_source/*.md`, `docs/`, `seats/`. My scan found raw underscores, carets and `sqrt(` in exactly those files (atlas 21+7+2 lines, local-density 18+4+1). Fix: extend `REPO_GLOBS` to every path in `scripts/white_paper_sources.json`, `README.md`, and `papers/local-density/_source/*.md`.
* **PP-01 (gap): CI never builds the papers.** `.github/workflows/ci.yml` verifies committed PDFs against recorded digests (`verify_appendices.py --pdf`, `verify_glyphs.py`) and the pack against its recorded revision; no workflow runs `papers/suite/build.py`, `gen_erdos142.py`, or `scripts/build_white_paper.py`. On this machine the suite does not build (section 3). A broken build is therefore invisible until someone needs it. `.github/workflows/grok-papers-check.yml` runs only the text and number checks.
* **PP-02 (problem): git history is a hidden build dependency.** `build.py:46-47` (`git rev-parse`), `suite_data.py` (`git ls-files`), `lean_coverage.py:23`, `no_sorry_gate.py:21` and `verify_appendices.py` fail in a `git archive` export or a source tarball with `fatal: not a git repository`, or (lean_coverage) silently report a wrong DANGLING list.
* **PP-18 (gap): duplicated sources** (section 1.3).
* **PP-19 (conflict): label vocabularies** (X-6).
* **PP-20 (concern): `build_report.py` and `Erdos-142-research.pdf`.** The root PDF is the atlas v0.1.0-era note; its builder needs a package that is not declared; its extracted text shows "Erdo!s" in the first line (a Typst glyph mapping I could not confirm visually).
* **PP-21 (hole): no builder for the Astra audit paper** (`seats/astra-audit-white-paper/white-paper.pdf`), no declared fonts, no manifest entry that ties the PDF to the md.

---

## 5. Target shape, and how to change it without the regenerators undoing it

### 5.1 Documents that should exist, in the order a reader meets them

1. **`README.md` (one screen plus a table).** Problem statement in one sentence with the "open" status; the three headline results, each with object, label, and link; one "Read next" line; one verify command. Move results out of "Usage", delete the "one-paragraph correction" (keep the 1/9 correction in the Errata), and generate counts from `facts.json`. Today's README is the longest single document most visitors read.
2. **The White Paper (one document, 20-25 pages): the current P1, cut down.** Working title: "What the bounded-difference frontier does and does not say about Erdős Problem #142". Sections: (1) the problem and the frontier for r_k(N) (the table of bounds and the defect window); (2) the three scales, with the variants named as variants; (3) results (the beta ladders, the sandwich and the no-power-law theorem, the relaxation thresholds, the adjacent-ratio proposition), each with an "Object" column; (4) how the results were checked, in one page; (5) what is not shown; (6) open questions. Abstract of 150-250 words. Move the errata register, attribution, risk and conflict registers and statement files to P5/P2 and refer to them. Use one label vocabulary. One date and one time zone.
3. **P2 Methods, Verification and Audit** (keep). **P5 Open Problems, Errata and Risk Register** (keep, absorb P1's errata and risks). These are the "for auditors" layer.
4. **The Reference Compendium** (today's `white-paper/`): rename to what it is. Keep the machine-readable exports (csv, json, yaml, xml, xlsx) and the Markdown/HTML; stop committing the 4 MB PDF and the 2.7 MB ZIP to git history (publish them as GitHub Release assets with `SHA256SUMS`, which `ci.yml` already produces at `:275-277`); stop calling it a white paper. It is the data release of the registers plus the appendices.
5. **Specialist paper: local-density.** Either bring edition 2.1 up to the current tables (X-1) and fix the PDF defects (PP-08), or move to `archive/` with a banner "superseded by P1, tables stale". Its unique content (cutoff plateau proofs, relaxations at length scale) is now in the compendium Appendices T and U and in `lab/` READMEs.
6. **Navigator.** Fold P3's reading guide, glossary and notation into `README.md`, `docs/glossary.md` and `docs/NOTATION.md`; keep the generated contents and index only if they stay generated. P3 says of itself "no new mathematics".
7. **P4 Atlas maps.** Keep as figures in `docs/SYSTEM_DESIGN.md` and the Pages site (the diagrams are generated from the registers) rather than a 16-page paper; or keep as an appendix volume with working figures (PP-05).
8. **Archive (`archive/papers/`, with a one-line README per item):** Grok editions 1, 2.0, 2.1 and their frozen build folder (they are also tagged v0.3.7 and v0.4.0), the Astra audit paper (dated, X-2), the root research note and `build_report.py`, `MEGA_REPORT.md` (an agent hand-off, "Edition 0.3.6"). Nothing is deleted: refuted or superseded text stays, as `AGENTS.md` rule 4 requires.

Net: three things a visitor can read (README, White Paper, Compendium) and two for auditors (P2, P5), instead of eight white papers.

### 5.2 Fixes, each at the source or the generator

| Fix | Edit this | Do not edit |
|---|---|---|
| P1 Markdown numbering (PP-03) | `papers/suite/build.py:78,80` (exclude "Claims ledger", or read the unnumbered set from `p1/src/*.md`) | `E142-P1-*.md` |
| Raw citations in proofs (PP-04) | `papers/suite/common/amsthm.lua` (convert `Cite` before the nested write) | `tex/*.tex` |
| P4/P5 figures and MathML on GitHub (PP-05) | `papers/suite/build.py:107`, plus a gfm Lua filter for captions | `E142-P4-Atlas.md` |
| Pack churn from embedded hashes (PP-06) | `scripts/build_white_paper.py` link rewriting (use `blob/main/` plus one revision field), and move the INDEX prose from `:664-671` to a template under `white-paper/src/` | `white-paper/INDEX.md` |
| `--strict-current` always red (PP-06) | `.github/workflows/ci.yml:44` (check against the recorded revision; report drift as a separate informational step) | |
| Lint coverage (PP-13) | `papers/suite/tools/lint_text.py:99-100` (add the `white_paper_sources.json` list, `README.md`, local-density source) | |
| Raw ASCII math (PP-13, atlas and local-density) | the source Markdown (`ATLAS.md`, the appendix files, `_source/ERDOS_142_LOCAL_DENSITY.md`); a one-off conversion script plus the new lint rule | the generated `.md`, `.html`, `.tex` |
| Local-density PDF (PP-08) | `papers/local-density/_source/gen_erdos142.py:362,371` (TeX Gyre Pagella from the Tectonic bundle; drop the metadata block; set `\hypersetup{pdftitle, pdfauthor}`) | `ERDOS_142_WHITE_PAPER.pdf` |
| Build without git history (PP-02) | write `papers/suite/generated/tracked_files.txt` at build time and use it when `.git` is absent in `build.py`, `suite_data.py`, `lean_coverage.py`, `no_sorry_gate.py` | |
| Build is never exercised (PP-01) | add an informational workflow that runs `papers/suite/build.py` and `scripts/build_white_paper.py` in a pinned container (pandoc, Graphviz, Tectonic or TeX Live, Chrome) and uploads the PDFs as artifacts; add a `just doctor` recipe that prints which tools are missing | |
| Counts and editions (PP-11, PP-12) | one `facts.json` consumed by `README.md`, `llms.txt`, `INDEX.md`, `MEGA_REPORT.md` generators (`scripts/make_standard_docs.py`); one edition field in `VERSION`/`papers/suite/README.md` | the numbers in the output files |
| Duplicates (PP-18) | keep `papers/suite/common/refs.bib`, `papers/suite/tools/refs_verified.json`, `papers/suite/data/lc_table.json`; delete the grok-dossier copies after archiving (the archive keeps its own); symlink or reference the single `.bib` | |
| Missing builder (PP-21, PP-20) | add `seats/astra-audit-white-paper/build.sh` (or archive the PDF as-is with a note); declare `typst` or archive `build_report.py` | |
| Labels (PP-19) | `docs/NOTATION.md` (map K/C/P/N/R/X to the nine labels); `papers/suite/p1/src/00_front.md` legend | |

**Rule for every wave:** change a source or a generator, run the build in a scratch export, then commit sources and outputs together at one revision. Where an output is committed for GitHub rendering (`tex/`, `figures/`, `generated/`, the five PDFs), mark the folder with a `GENERATED.md` ("do not edit; run `just papers`") and add a CI step that fails (informationally) when the committed copy differs from a fresh build of the same sources.

### 5.3 Order of work I would suggest

1. Section 3 failures that block everything: install or containerise pandoc, Graphviz and TeX; make the suite build exit 0 on this machine. 2. The three build bugs (PP-03, PP-04, PP-05) and the lint coverage (PP-13), because they change generated output without any content decision. 3. The facts file and the stale counts (PP-11, PP-12). 4. The X-1 and X-2 conflicts. 5. The restructure of P1 and the README (needs owner approval of the rename). 6. Archive moves.

---

## 6. What I could not do

* **The five-paper suite does not build here** (no pandoc, no Graphviz `dot`, no XeLaTeX or BibTeX; none in WSL either). I did not install anything. The render-related findings (PP-03, PP-04, PP-05) were established from the committed `.md`, `.tex` and `.pdf` and from reading the generators, not by rebuilding the suite.
* **I could not see the PDF pages.** The in-app browser cannot screenshot local files and there is no PDF rasteriser (no pdftoppm, MuPDF or pdfium). Glyph findings use pypdf and pdftotext extraction: the "fi" ligature mapping to U+03D0, the lost Greek and math glyphs in extracted text, and the "Erdo!s" extraction in the root note may be extraction artefacts of fonts that render correctly. They are labelled `concern`, not `error`, for that reason.
* **Citations to 2026 preprints** (Raghavan, Ergezer, Morris-Ortega-Rué, Pollard-Codex, OpenAI paper) were checked only against `refs_verified.json` and the repository's own captures. `erdosproblems.com` was not fetched, by instruction.
* **Lean and the ladder tables beyond beta_3(1..4)** were not re-run; other notes in this dossier cover them.
* **The Pages site** was not fetched, so "no landing page at `/white-paper/`" is inferred from the folder contents and `pages.yml`.
* The owner's name, ORCID, town, e-mail and web address are in several papers (finding PP-17); I did not copy them and made no change.
* `main` moved while I worked (c2aa10b to fb4c61d, with new workflows). Line numbers refer to c2aa10b.

---

## Appendix. Findings, one row each

| ID | Class | Where | Summary | Fix |
|---|---|---|---|---|
| PP-01 | gap | `.github/workflows/*.yml` | no workflow builds any paper; suite cannot be built here | informational build workflow, `just doctor` |
| PP-02 | problem | `build.py:46`, `suite_data.py`, `lean_coverage.py:23`, `no_sorry_gate.py:21`, `verify_appendices.py` | git history required; wrong output in an export | tracked-files list fallback |
| PP-03 | error | `build.py:78,80` | P1 Markdown section numbers shifted by one | exclude "Claims ledger" |
| PP-04 | error | `common/amsthm.lua:8-10,43-49`; `tex/E142-P1-*.tex:821,893` | two raw citations in the PDF | convert `Cite` before nested write |
| PP-05 | bug | `build.py:107`; `E142-P4-Atlas.md` (11 embeds, 6 MathML spans) | P4 figures invisible on GitHub | rewrite embed to img/png |
| PP-06 | problem | `build_white_paper.py:664-671`; `ci.yml:44` | pack stale by construction; strict check red at HEAD (reproduced) | `blob/main` links, INDEX template, informational drift |
| PP-07 | concern | `white-paper/*.pdf,*.xlsx,*.zip` | not byte-reproducible (timestamps), 6.7 MB binaries in git | publish as release assets |
| PP-08 | problem | `gen_erdos142.py:362,371,412`; local-density PDF | Cambria, ligature mapping, metadata block, raw ASCII math, no PDF title | font, template, math conversion |
| PP-09 | conflict | `papers/local-density/ERDOS_142_WHITE_PAPER.md:53`, `INDEX.md` | four-term table stale (D<=21; 11/27 <= beta_4(22) <= 7/16) | update or supersede |
| PP-10 | conflict | `seats/astra-audit-white-paper/white-paper.md` | interval at D=27 superseded by exact 2/7 | banner |
| PP-11 | conflict | `llms.txt`, `MEGA_REPORT.md`, `INDEX.md` | counts 154/42/60, 485/115, v0.1.0 vs 553/126/88 | single facts file |
| PP-12 | conflict | `p1/src/00_front.md`, `ERRATA-v0.4.0.md`, `grok-dossier/WHITE_PAPER.md` | edition 3.0 vs 3.2; 30 Nov date; PT vs Manila | one scheme, one clock |
| PP-13 | blindspot | `lint_text.py:99-100` | lint skips README, ATLAS and appendices, local-density | extend globs |
| PP-14 | error | `README.md` hypotheses table, row T2 | refutation credited to the unrefereed Raghavan bound | credit Kelley-Meka 2023 |
| PP-15 | concern | `p1/src/00_front.md` ledger; README table | variants and r_k(N) in one table without an object column | Object column, retitle |
| PP-16 | concern | `ERDOS_142_ATLAS.md:62,76,112,632,1055`; `README.md:46,63,91,162` | changelog and result dumps inside sections; duplicate appendix numbers; mixed heading levels | move text in `ATLAS.md`; prefix appendix numbers |
| PP-17 | concern | `p*/src/00_front.md`, local-density title block, atlas byline, Neon paper | owner's identifiers repeated in public papers | owner decision, one identity block |
| PP-18 | gap | section 1.3 | duplicated sources | single source |
| PP-19 | conflict | `AGENTS.md`, P1, README, local-density | four label vocabularies | map in `docs/NOTATION.md` |
| PP-20 | concern | `build_report.py`, `Erdos-142-research.pdf` | undeclared `typst`; v0.1.0-era note | archive or declare |
| PP-21 | hole | `seats/astra-audit-white-paper/` | no builder for the PDF | build script or archive |
| PP-22 | issue | P1 abstract | 748 words, 102-word sentence, repeated lead | cut to 150-250 words |
