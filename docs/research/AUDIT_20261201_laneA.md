# Audit lane A, 1 December 2026: papers and white papers

Scope: `papers/` (the five-volume series E142-P1 to P5 and the local-density paper), `white-paper/`, and the papers of other seats (`neon4-dossier/paper/`, `grok-dossier/WHITE_PAPER*.md`, `grok-dossier/white-paper-build/`, `mcode-lab/WHITE_PAPER_Erdos142.md`). The other seats' papers are evidence: they received errata files and no text changes. Erdős #142 remains open. Nothing here is peer-reviewed; the papers are AI-assisted.

Findings register: [AUDIT_20261201_laneA.tsv](AUDIT_20261201_laneA.tsv), rows LA01–LA31, with the header of `FINDINGS.tsv`. Classes: 10 error, 8 issue, 6 gap, 2 concern, 2 blindspot, 1 hole, 1 conflict, 1 bug. Status: 21 fixed, 10 open.

## What was checked

- **Mathematics.** Every bound, constant and exact value in P1 §§1–2, 5, 6 and §11 against `BOUND_ZOO.csv`, the OEIS b-files in `opus-dossier/data/` and the primary sources where reachable. Checked numerically: the lower-bound constants in both logarithm bases (30-digit decimal arithmetic, `papers/suite/tools/check_constants.py`); the Rankin index thresholds 65, 513 and 4097 of Proposition 5.8; the 62- and 4,094-factor counts and $d=c/8188$ of Corollary 5.9; the rounding identity and coefficient $0.1020148$ of Proposition 5.15; the opposite-regime values $r_4(6)=5$, $r_4(7)=5$, $r_4(8)=6$, $r_5(9)=8$; $r_3(N)\ge N/2$ for $N\le16$; the margins $2/3363$, $10/513$, $1/351$, $43/3120$, $1/135$; the cutoff-22 constants 82, 178, 236, 248, 318 and the crossover claims $n=65$ and $n\ge1325$ (exhaustive to $n=2\cdot10^5$); the round-two Sherali–Adams decimals; $27^{11}$; spot values $r_3(30)=12$, $r_3(41)=16$, $r_3(100)=27$, $r_3(123)=32$, $r_3(150)=35$, $r_3(211)=43$. All agree with the sources except the rows registered as errors.
- **New literature.** Elsholtz and Roth, arXiv:2611.40206v1, submitted 30 November 2026 (the paper is dated 29 November): abstract and Theorem 1.2 read on 1 December through the Exa and Tavily extraction services. Base-2 constant $C<2.60685$; natural-log constant $C\sqrt{\ln2}<2.17035$; their $(\mathbb Z/m\mathbb Z)^n$ constant $c=0.554993$ against $\sqrt{7/24}\approx0.540062$. Raghavan v3 and Bloom–Sisask (arXiv:2309.02353) abstracts were re-read the same way.
- **Language, LaTeX and glyphs.** `papers/suite/tools/lint_text.py` (0 findings in 65 files), `check_numbers.py` (34 pairs, 0 wrong), `check_dec01_errata.py` (pass), a scan for ASCII relations, `Erdos` in prose, Unicode minus inside math, `∖`, refereed-1/9 wording and doubled words (one true hit, the Table A cell, now rewritten). A Linux preview build of P1 and P4 (XeLaTeX from TeX Live 2023, Pandoc 3.6.4) has no overfull boxes, no undefined references or citations, and passes the page-geometry and ≤/≥ glyph checks.
- **Files read in full or in the relevant parts:** `papers/suite/p1/src/00_front.md`, `01_intro.md`, `03_defs.md`, `05_thm.md`, `06_records.md` (Tables 1–3), `08_errata.md`, `11_open.md`, `12_statements.md`; `p3/src/01_summary.md`, `05_notation.md`; `p5/src/00_front.md`, `01_agenda.md`, `05_risks.md`; `p2/src/00_front.md`, `08_threats.md`; `p4/src/00_front.md`; `common/notation.md`, `common/refs.bib`; `papers/suite/README.md`, `build.py`, `tools/suite_data.py`, `tools/verify_glyphs.py`, `tools/refs.py`; `papers/local-density/_source/ERDOS_142_LOCAL_DENSITY.md` §§1–3, `gen_erdos142.py`, `validate_erdos142.py`; `white-paper/README.md`, `INDEX.md`, the constants sections of `ERDOS_142_ATLAS.md`; the frontier sections of the Neon, MCode and Grok papers. P2 §§1–7, P4 §§1–4 and P5 §§2–4 were scanned by tool, not read line by line.

## What was fixed (sources)

1. P1 abstract, Table A and a new Table B list the Elsholtz–Roth constant with status `reported`, keep 555tery, EHPS and Behrend as history and state the base conversion $C_2\mapsto C_2\sqrt{\log2}$; P2, P3 and P5 name the preprint where they list unrefereed inputs; `refs.bib` gains `elsholtzroth2026` and gives Raghavan's version (v3, Theorem 1.4).
2. P1 Theorem 5.13 proof (the $N=16$ certificate does not separate) and Theorem 5.5 proof (the Behrend hypothesis is named); erratum table "Updates in the audited printing" U-1 to U-3.
3. Graphviz ligatures: on POSIX fontconfig hosts the figure generator now uses `common/fonts.conf` (liga and clig off). main's change of the same day fixed only Windows builds.
4. Notation table: $e_3(N)$ added; $H_m$ separated from $H_3(N)$; AX prefix collision noted.
5. `papers/suite/README.md` states the Pandoc requirement (3.2 or later).
6. Errata files: `neon4-dossier/paper/ERRATA_2026-12-01.md` (LA-N1–N5), `mcode-lab/WHITE_PAPER_Erdos142.ERRATA_2026-12-01.md` (LA-M1–M6, including an invalid proof step in MCode's Theorem 1), `grok-dossier/WHITE_PAPER_ERRATA_2026-12-01.md` (LA-G1–G4), `papers/local-density/ERRATA_2026-12-01.md` (LA-L1–L3).

## What was not done, and why

- **No PDF, Markdown edition, `tex/`, `generated/`, ZIP, XLSX or manifest was regenerated or committed**, on the coordinator's instruction. The published E142-P1–P5 `.md` and `.pdf` files and `papers/suite/tex/*.tex` are therefore **stale** with respect to the sources for P1 (abstract, §2, §5, §8, §11, §12), P2 (§8), P3 (§1, notation), P5 (§5) and the shared notation table. Follow-up: after merging, run `python papers/suite/build.py` at the merged HEAD (Pandoc ≥ 3.2), then `verify_appendices.py --pdf` and `verify_glyphs.py`. A full five-volume build at this lane's first commit (before the rebase) passed `verify_appendices.py`; the publish step was then stopped.
- The canonical white paper (`white-paper/`) is generated from `ATLAS.md` and other files outside this lane. Its missing Elsholtz–Roth entry (LA08) and the truncated Behrend decimal (LA09) need source edits in `ATLAS.md` followed by `scripts/build_white_paper.py --source-ref HEAD`. No file in `white-paper/` was changed: an extra file there would be refused by the builder, and README, LICENSE and NOTICE are sealed in the pack.
- The local-density release cannot be edited without regenerating eleven sealed formats; its PDF builder needs Tectonic and Cambria (LA31). The corrections are in its errata file.
- The refereed status of Bloom–Sisask's $1/9$ (LA07) and a Crossref record for any 2026 preprint could not be checked: arXiv, Crossref and Tectonic's bundle host returned proxy 403 from this host. The Elsholtz–Roth reading used web-extraction services.
- Lean: no new Lean was written in this lane. The new statements are numeric conversions (checked by `check_constants.py`) and citations of an external preprint.

## CI publication checks

Commands of the `publication` job of `.github/workflows/ci.yml`, run with the hash-locked `requirements.lock` in a Python 3.13 virtual environment.

| check | before (a1ba9af) | after (rebased on origin/main ca28920, with this lane's commits) |
|---|---|---|
| `unittest … test_academic_pack.py` | pass (14 tests) | pass |
| `unittest … test_paper_appendices.py` | pass (2 tests) | pass |
| `verify_academic_pack.py . --require-zip --strict-current` | pass | **fail**: `current_research_inputs`, changed `ATLAS.md`, `BOUND_ZOO.csv`, `FINDINGS.tsv`, `papers/suite/FRONTIER-ADDENDUM.md` since the pack's revision c09b1a2. These come from main, not from this lane (LA10). |
| `verify_appendices.py --pdf` | pass (61/61 digests) | pass (61/61) |
| `verify_glyphs.py` | **fail** (P4 page 7, twelve out-of-page rectangles) | pass (main's P4 rebuilt on Windows; this lane's change keeps Linux builds passing) |
| `validate_erdos142.py` | pass | pass (with the added errata file) |
| `check_constants.py` (new) | — | pass (12 checks) |

## CHANGELOG lines (for the coordinator to merge)

- Papers: P1 adds the Elsholtz–Roth lower-bound constant (arXiv:2611.40206v1, 30 Nov 2026; base 2 < 2.60685, natural < 2.17035; `reported`) in the abstract, Table A and a new constants Table B; P2, P3 and P5 list it among unrefereed inputs. New `papers/suite/tools/check_constants.py` recomputes every printed constant.
- Papers: P1 Theorem 5.13 no longer counts Neon's non-separating $N=16$ certificate; Theorem 5.5 names its Behrend hypothesis. Notation table adds $e_3(N)$ and separates $H_m$ from $H_3(N)$.
- Build: Graphviz figures are rendered without ligatures on POSIX hosts as well (`papers/suite/common/fonts.conf`); the suite README records the Pandoc ≥ 3.2 requirement.
- Errata files for the Neon, MCode and archived Grok papers and for the local-density edition (lane A rows LA01–LA31 in `docs/research/AUDIT_20261201_laneA.tsv`).
- Follow-up: regenerate the five volumes and the white-paper pack after the merge; P1–P5 PDFs and `tex/` are stale until then.
