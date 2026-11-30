# ADR 0002 - Claims live in registers, not in prose

- **Status:** accepted, 2026-11-29
- **Context:** with five or more model seats writing into one tree, prose merges lose
  provenance and duplicate.
- **Decision:** FINDINGS.tsv and BOUND_ZOO.csv are generated from scripts/gen_tables.py
  and are the canonical claim space. Prose documents quote the registers; they never
  become the source of truth.
- **Consequences:**
  - Every row carries a tier, evidence, next action, status and seat.
  - Refuted rows are retained with status refuted.
  - CLAIMS.md is generated from the registers and is a reading view, not an input.
  - A seat never edits another seat's file; it writes a report and raises conflicts.
- **Alternatives rejected:** editing the CSVs by hand (lost on regeneration); keeping
  claims only in prose (no dedupe, no provenance).
