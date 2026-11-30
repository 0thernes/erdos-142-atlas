# Architecture

## Purpose

The repo is a research atlas: prior work (evidence) + canonical synthesis (atlas) + lab (recomputation) + seats (multi-model merge). It is not a single paper; it is a set of interlocking registers.

## Data flow

```
OEIS b-files ──┐
prior certificates ──┤
finite_range.py ──┼──> lab/analysis.py ──> lab/out/results.json
opus lab ──┘                              ├──> beta3.csv
                                          └──> summary.md
scripts/gen_tables.py ──> BOUND_ZOO.csv, ZONES.csv, PORTALS.csv, FINDINGS.tsv
ATLAS.md + FINDINGS.tsv + HYPOTHESES.md + PROGRAMS.md ──> the dossier
seats/*.md ──> claim graph ──> DEDUPE.md fixed point
```

## Folders

- `erdos142-codex-computation/` — the verified finite-range certificates and the 54/202 lattice. Source of the β table and the 56/177 example.
- `opus-dossier/` — the Opus lab (`lab_results.json`), the Lean vacuity proof, and source captures. Source of E1–E10.
- `half_extension.*` — the local-maxima experiment.
- `FRONTIER.md`, `SCALE_COMPARISON.md`, `RESEARCH_ROUTES.md`, `ERDOS_142.md` — the prior derivation and corrections.
- `ATLAS.md` — the canonical synthesis.
- `lab/` — the canonical recomputation.
- `seats/` — the multi-model charters.
- `docs/` — architecture, methods, glossary.

## Provenance

Every canonical claim points to a source ID (`SOURCES.md`) or a test. The prior work is cited, not overwritten. The model seats are declared in `AGENTS.md` and `seats/`. The AI-generated sources are labelled (OpenAI, Pollard–Codex, Kıral).

## Reproducibility

- `python scripts/gen_tables.py` — tables.
- `python lab/analysis.py` — lab outputs.
- `python -m unittest discover -s lab/tests -v` — tests.
- `cd erdos142-codex-computation && python -B finite_range.py verify` — prior certificates.
- `cd erdos142-codex-computation && python -B constraint_cores.py verify` — lattice.
- `python -B verify_halves.py` — local maxima.

## Design decisions

- **Prior work stays in place.** Moving it would break links (`half-extension.png` is referenced by `ERDOS_142.md`).
- **Canonical files are new.** The atlas does not rewrite the prior reports; it corrects them in `ATLAS.md` and `MYTHS.md`.
- **Tables are generated.** `FINDINGS.tsv`, `BOUND_ZOO.csv`, `ZONES.csv`, `PORTALS.csv` come from `scripts/gen_tables.py`; hand edits are overwritten.
- **Tests are output-based.** `lab/tests/test_lab.py` reads `lab/out/results.json`; it fails if the lab is stale.
- **No external dependencies.** The lab uses the Python standard library; the prior scripts use the standard library; no pip install is required.

## Known architectural limits

- The D-flow table is hard-coded to D≤13 by the subprocess calls; D=14+ needs a faster implementation.
- The `opus-dossier` lab is not re-run by the canonical lab; its results are cited, not recomputed. A future hardening pass should re-run E1–E10.
- The claim graph is specified but not yet implemented as `lab/dedupe.py`; the 54/202 case is the demo.
- The PDF pack is not generated; the Markdown is the canonical form.
