# The research process

## Seats and lanes

The atlas is a single Git repository edited by several AI research agents ("seats"), each in its own lane, under one human maintainer who chose the problem and the directions and owns every decision that changes licences, accounts or publication. The owner declares the seats and their model labels in `README.md` and `AGENTS.md`; each artifact records its own provenance. The seats active in this release are the canonical OpenCode/GLM lane and the atlas owners' scripts, Astra (Codex), Neon 4, Fable/Opus, MCode (MiniMax), a Google-AI-search lane and the Grok seat. A lane may edit only its own files; corrections to another lane's file are made as separate register rows that say `Corrects: ID`, or as handoffs listed in the open-issues register. Everything is committed directly to `main` (no branches or pull requests, by the maintainer's rule), and the history is append-only for evidence: nothing is deleted, and refuted items stay with status `refuted`.

## Registers

Claims live in registers, not in prose (ADR 0002, `docs/adr/`). The main registers at this build are:

* `FINDINGS.tsv`: {{findings_rows}} rows, each with an id, one of ten classes, a zone, the finding, evidence, next step, a status and a label. It is generated from `scripts/gen_tables.py` and the seat TSV files, and CI checks that regenerating it changes nothing (the "register fixed point").
* `BOUND_ZOO.csv` ({{bound_zoo_rows}} rows: every bound with author, type, shape, label and source), `ZONES.csv` ({{zones_rows}} lenses) and `PORTALS.csv` ({{portals_rows}} adjacent problems).
* `seats/CONFLICTS.tsv` and `seats/grok-google-ai-conflicts.tsv`: {{conflicts_unique}} distinct conflicts between claims, each with both sides kept.
* `grok-dossier/errata_status.tsv`, `open_issues_sweep.tsv`, `alex_only.tsv`, `resolutions.tsv`: the errata, the sweep items, the owner-only actions and the decisions, compiled into `grok-dossier/OPEN_ISSUES_REGISTER.md` and analysed in [P5].
* `seats/grok-results-ledger.tsv`: the Grok seat's {{ledger_rows}} result rows (ids renamed GL01–GL06 at v0.4.0 to avoid a collision with Astra's RV rows, OI16).

[P4] gives the entity model of these registers and charts of their contents.

## Merge and deduplication

`lab/dedupe.py` ingests the registers, normalises each claim into a node (stratum, quantifiers, regime, fingerprint hash), merges duplicates only when they agree on witness and validity range, and records cycles and schema violations. At this build it read {{dedupe_counts.input_claims}} claims, merged {{dedupe_counts.duplicates_merged}}, retained {{dedupe_counts.conflicts_retained}} conflict and {{dedupe_counts.cycles_detected}} corecursive cycle, and reported {{dedupe_counts.schema_violations}} schema violations (the Fable/Opus rows that put a label in the class column, register row GR83). Because merging requires agreement on witness and range, two claims with the same number but different constraint families are kept apart (the 54/202 lattice test in `PREREGISTRATION.md`).

## Pre-registration

`PREREGISTRATION.md` states, before the computations, what the computational programs may claim and what would refute them (for example "the D-flow is non-increasing in D; refuted by a computed $\beta_k(D)>\beta_k(D+1)$"). The falsification table of §6 extends this to every headline claim of [P1].

## Novelty search

Every "new as far as we can tell" in [P1, §7] is the outcome of a logged search (arXiv, OEIS, Crossref, the erdosproblems registry and forum, formal-conjectures) recorded next to the claim. A CI gate (`grok-novelty-gate.yml`, `scripts/novelty_gate.py`) fails on uncited novelty wording in the registers; `scripts/novelty_check.py` scans five files against nine prior-art rules. Six priority claims made earlier were wrong because a public table already held the data (E01–E05, E16); this base rate is why [P1] never claims priority without the search, and why MathSciNet and zbMATH, which were not searched, are named as a gap.
