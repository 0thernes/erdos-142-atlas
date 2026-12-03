# Map of the repository

The repository has {{tracked_files}} tracked files at build commit `{{commit}}`. Table 3 counts them by top-level directory; Table 4 names the files a reader is most likely to need. P4 describes how they relate.

<!-- include: generated/t_inventory.md -->

Table: Key files. All paths are relative to the repository root.

| path | what it is | owner |
|---|---|---|
| `README.md`, `INDEX.md` | entry points; index of every lane | atlas |
| `ATLAS.md`, `FINDINGS.tsv` | the consolidated atlas and the findings register | atlas owners |
| `BOUND_ZOO.csv`, `ZONES.csv`, `PORTALS.csv` | bounds, research zones, related problems | atlas owners |
| `AGENTS.md` | rules for every seat: classes, labels, no editing another seat's files | owner |
| `seats/CONFLICTS.tsv`, `seats/MERGE_LOG.md` | conflicts between seats; the merge log | shared |
| `grok-dossier/OPEN_ISSUES_REGISTER.md` | generated register of open items (sweep, errata, conflicts, findings, owner-only) | Grok |
| `grok-dossier/resolutions.tsv` | decisions taken at v0.4.0, with reasons | Grok |
| `papers/suite/` | this paper series: sources, generators, figures, PDFs | Grok |
| `docs/` | standard documents: verification, errata, data dictionary, privacy | shared |
| `lab/`, `lab/out/coverage.csv` | the shared lab and its claim de-duplication output | shared |
| `neon4-dossier/lean`, `lean/` | Lean 4 projects | Neon, atlas |
| `CHANGELOG.md`, `VERSION`, `CITATION.cff` | release history, version, citation | owner |
| `LICENSE`, `NOTICE`, `REUSE.toml` | Apache-2.0; third-party licences | owner |
