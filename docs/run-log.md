# Audit trail for the Erdős #142 atlas

An append-only record of what was run, what it produced, and what it changed. Newest
last.

| Date (PT) | What ran | Result | Changed |
|---|---|---|---|
| 2026-11-29 | finite_range.py verify | 24/24 certificates verified | - |
| 2026-11-29 | constraint_cores.py verify | 54 target-density families, 202 higher-density families | - |
| 2026-11-29 | verify_halves.py | 50/50 interval optima, histograms and witnesses | - |
| 2026-11-29 | lab/analysis.py | exact values, defect, D-flow, dedupe | lab/out/* |
| 2026-11-30 | mcode_verify.py --all (MCode seat, independent solver) | 24/24 certificates, 256/256 families, 13 + 19 frontier lists identical, 69 r_k values cross-validated, 0 conflicts | mcode-lab/results/* |
| 2026-11-30 | mcode_roth_escape.py (MCode seat) | cyclic Roth function for 59 periods; Roth-escape dichotomy | mcode-lab/results/roth_*.json, ATLAS 3.7 |
| 2026-11-30 | scripts/build_white_paper.py | pack rebuilt: 280 findings, 78 bounds, PDF ok | white-paper/* |
| 2026-11-30 | scripts/make_manifest.py | 810 tracked files hashed | MANIFEST.sha256, RELEASE_MANIFEST.sha256 |
| 2026-11-30 | Audit-Repo.ps1 (Build Standard v1.2.0) | first pass: 33 pass, 39 fail, 18 n/a | drove the document set below |
| 2026-11-30 | scripts/audit_build_standard.py | two-pass audit: declarations set from the mechanical result | repo.yaml, docs/BUILD_STANDARD_COMPLIANCE.md |
| 2026-11-30 | scripts/make_standard_docs.py | generated the standard document set | CLAIMS.md, LIMITATIONS.md, REPLICATION.md, docs/* |
| 2026-11-30 | python -m unittest discover -s lab/tests | all tests pass | - |
| 2026-12-01 | fresh SAT replay (`replay-2026-12-01/`) | 312/312 finite + 26/26 cyclic LRAT digests match (`cake_lpr` VERIFIED) | `grok-dossier/lab/verified_sat/` |
| 2026-12-02 | multi-language + 5/6-kernel Lean audits (`v0.14`–`v0.19.0`) | 126 default Lean targets (`313` proved-tier files, `5,619` theorems, `411 + 39` audited axioms, 0 sorry), 37 cert rows, 345 pure-RUP + 30 `s_4` LRAT proofs, QRNG 4-arm ablation (`73/73` Build Standard) | `lean/`, `lab/`, `FINDINGS.tsv` (667), `BOUND_ZOO.csv` (181) |
| 2026-12-02 | `v0.19.2` (Edition 7.2) 23-gate publication, AMS LaTeX, live P4 chart & dual-checklist polish | 246+ unit tests pass (`lab/tests`, `lab/sat`, `site`), `0` Overfull `\hbox` in P1/P3/P4/P5, `61/61` digests, `0` misplaced glyphs, `17/17` pack checks (`ERDOS_142_ATLAS.pdf` $\le 5\,\mathrm{MiB}$), `MANIFEST.sha256` verified | `papers/suite/`, `white-paper/`, `site/`, `llms.txt`, `docs/*` |
| 2026-12-03 | `v0.19.9` (Edition 7.9) standalone monograph Playbook v1.3 rebuild, canonical notation & zero-stale sync (`U-51`, `H25`) | `243+` core tests + domain suites pass, `0` Overfull `\hbox` across all 5 suite volumes + all recompiled standalone monographs, `61/61` digests, `0` misplaced glyphs, `18/18` pack checks (`ERDOS_142_ATLAS.pdf` $\le 5\,\mathrm{MiB}$), `37` cert rows, `667` findings, `201` `lean_lib`, `73/73` Build Standard, `MANIFEST.sha256` verified | `papers/*`, `neon4-dossier/*`, `papers/suite/`, `white-paper/`, `site/`, `docs/*` |
| 2026-12-03 | `v0.19.10`–`v0.19.11` (Editions 7.10–7.11) CI `CLAIMS.md` date-drift repair, zero raw-math 8-page site, `A381964` register cleanup & 12-test monograph guard (`U-56`–`U-57`, `H27`–`H28`) | `STAMP = "2026-12-03"` fixed point, `check_monograph_citations()` (`0` hits), `0` raw ASCII-math leaks across all 8 HTML pages (`26/26` site tests), `12/12` monograph integrity tests, `668` findings, `37` cert rows, `73/73` Build Standard | `scripts/make_standard_docs.py`, `evals/citation_integrity.py`, `lab/tests/test_monograph_integrity.py`, `site/*`, `papers/*` |
| 2026-12-03 | `v0.20.0` (Edition 8.0) 27-gate exact `411 + 39 = 450` axiom-count fix, `R6`/`check_numbers` live guards, monograph refresh & dual-checklist release (`U-58`, `AG20F1`, `H29`) | `287` core unit tests pass across 7 suites (`299+` total), `0` Overfull `\hbox` in P1–P5 & standalone monographs, `61/61` digests, `0` misplaced glyphs, `18/18` pack checks (`ERDOS_142_ATLAS.pdf` ≤ 5 MiB), `411 + 39 = 450` audited axioms (`201` `lean_lib`), `37` verified cert rows, `669` findings, `73/73` Build Standard, `MANIFEST.sha256` verified | `VERSION`, `CITATION.cff`, `formalization.yaml`, `docs/STATEMENT_FIDELITY.md`, `scripts/gen_tables.py` (`AG20F1`), `scripts/check_front_door.py` (`R6`), `papers/suite/`, `papers/{four-pillar-frontier,exact-barriers-order64-saturation}/`, `white-paper/`, `site/`, `docs/*` |

## Reading the trail

- A run absent from this table was not performed here.
- A row saying "no conflicts" means two independent implementations agreed; it is not a
  proof that either is correct.
- Timeouts are recorded as timeouts. See lab/out/beta3_D19.err and lab/out/beta3_D20.err
  for the two cutoffs that exceeded the declared budget.
