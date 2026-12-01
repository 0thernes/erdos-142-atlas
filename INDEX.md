# Index — Erdős #142 Atlas

A map of every canonical file, its status, and its role. Prior work is listed separately; it is evidence, not canonical.

## Front door

| File | Status | Role |
|---|---|---|
| `README.md` | v0.1.0 | one-line purpose, corrected frontier, quickstart, map |
| `AGENTS.md` | v0.1.0 | canonical agent entry point; identity; rules; traps |
| `ATLAS.md` | v0.1.0 | master synthesis (the long read) |
| `INDEX.md` | v0.1.0 | this file |
| `VERSION` | 0.1.0 | single version source |
| `CHANGELOG.md` | v0.1.0 | history |
| `HARDENING_LOG.md` | v0.1.0 | verification runs, issues |
| `LICENSE` | Apache-2.0 | whole repository (v0.4.0); OEIS data CC BY-SA 4.0; third-party terms in `NOTICE` |
| `NOTICE` | Apache-2.0 | copyright and third-party licences |
| `CITATION.cff` | v0.1.0 | citation metadata |
| `SECURITY.md` | v0.1.0 | private reporting |
| `CONTRIBUTING.md` | v0.1.0 | direct-to-main workflow |
| `CODE_OF_CONDUCT.md` | v0.1.0 | Contributor Covenant |
| `SUPPORT.md` | v0.1.0 | where to ask |
| `ROADMAP.md` | v0.1.0 | now/next/later |

## Research registers

| File | Rows | Role |
|---|---:|---|
| [FINDINGS.tsv](FINDINGS.tsv) | live | findings, ten classes, evidence, next, status, label |
| [BOUND_ZOO.csv](BOUND_ZOO.csv) | live | bounds, 1953–2026, with source and proof status |
| `ZONES.csv` | 80 | 20 zones × 4 lenses |
| `PORTALS.csv` | 88 | adjacent domains, distance, risk |
| `CROSS_MODEL.md` | — | sibling dossiers, dedupe status, state-space identity |
| `HYPOTHESES.md` | — | T1–T5, O-C1, D1/D2, E1, S1, N1/N2 |
| `PROGRAMS.md` | 15 | programs, first experiments, VOI |
| `FORMALIZATION.md` | — | Lean audit, vacuity, bugs, #3 |
| `MYTHS.md` | 20 | misreadings |
| [SOURCES.md](SOURCES.md) | live | source spine, tiers, dates |
| `DEDUPE.md` | — | corecursive dedupe spec + 54/202 case |
| `SELF_MODEL.md` | — | three fixed points, self-audit |

## Lab

| File | Role |
|---|---|
| `lab/analysis.py` | exact values, defect, D-flow, dedupe; writes `lab/out/` |
| `mcode-lab/` | MCode independent track: own solver, three-route cross-validation, Roth-function probe, focused white paper |
| `lab/out/results.json` | full results (exact, defect, dyadic, ratios, β, fits, dedupe) |
| `lab/out/beta3.csv` | β_3(D), D=1..18 (checked 2026-12-01) |
| `lab/out/summary.md` | human-readable summary |
| `lab/tests/` | output-based regression tests (`python -B -m unittest discover -s lab/tests`; 137 tests on 2026-12-01, 19 of them in `test_lab.py`) |
| `scripts/gen_tables.py` | regenerates the four tables |

## Seats

| File | Role |
|---|---|
| `seats/astra.md` | Astra 6.2 charter: formalisation/logic |
| `seats/fable.md` | Fable 5.2/Opus 5.5 charter: proof/analysis/literature |
| `seats/neon.md` | Neon 4 charter: computation/data/verification |
| `seats/glm.md` | GLM 5.3 Abliterated Max charter: synthesis/adversarial |
| `seats/mcode.md` | MCode (MiniMax Code) charter: independent re-implementation, certificate architecture, Roth-function cross-check |
| `seats/MERGE_PROTOCOL.md` | claim graph merge, conflicts, credit |

## Docs

| File | Role |
|---|---|
| `docs/architecture.md` | repo layout, data flow, provenance |
| `docs/methods.md` | method zoo, what each method can/cannot do |
| `docs/glossary.md` | notation and terms |
| `docs/research/laneE_consistency.py` | read-only checker: constants, log bases, stale frontier text, labels, identifiers, exact values, β ladder, quoted counts |
| `docs/research/AUDIT_20261201_laneE.md` | Lane E audit of the registers and syntheses (2026-12-01) |

## Prior work (evidence; do not overwrite)

| Path | What it is |
|---|---|
| `ERDOS_142.md` | prior long-form report (Raff–Zeilberger, local maxima, finite-range) |
| `FRONTIER.md` | prior frontier note (Raghavan 1/6, counting, sumsets) |
| `SCALE_COMPARISON.md` | bounded-difference vs unrestricted: the window theorem |
| `RESEARCH_ROUTES.md` | 6 route families and the countermodel |
| `half_extension.py`, `verify_halves.py`, `half_extension.json`, `half-extension.png` | local-maxima experiment |
| `erdos142-codex-computation/` | finite-range certificates, 54/202 lattice, 56/177 |
| `opus-dossier/` | Opus lab, Lean vacuity proof, source captures |
| `REPORT FROM ABLITERATED GLM 5.3.txt` | prior GLM atlas sweep |
| `Erdos-142-research.pdf`, `build_report.py`, `plot_halves.py` | prior PDF and figure |

## Status legend

- `v0.1.0` — the version in which the file became canonical. It is not the current edition; `VERSION` holds that (0.7.0 on 2026-12-01).
- `verified` / `proof-checked` / `computer-assisted` — see `AGENTS.md`.
- `open` - the finding is not resolved; it stays in `FINDINGS.tsv`.

## Pack and audit

- `white-paper/` — the multi-format pack: `ERDOS_142_ATLAS.{md,html,pdf,txt,csv,json,xml,xsd,yaml,xlsx}` + `INDEX.md` + `MANIFEST.sha256`. Built by `scripts/build_white_paper.py` from the live registers.
- `AUDIT_INVENTORY.csv` — every file: bytes, lines, chars, SHA-256, tracked flag, TODO/sorry counts.
- `AUDIT_DOC_MAP.md` — every Markdown/text document with its title line.
- `AUDIT_REVIEW.md` — folder statistics, duplicate-content groups, largest files, audit findings AU01–AU12.
- `AUDIT_FINDINGS.tsv` — the audit's own classified findings (separate from the research register).
