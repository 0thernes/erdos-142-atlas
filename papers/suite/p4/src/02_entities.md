# Entity–relationship model

Figure 3 is the entity–relationship model of the atlas's records. Each box is an entity with its attributes and the file that holds it; each arrow is a relation, read from tail to head. The model is descriptive: it records how the files refer to each other today, including relations that exist only by convention (for example "Corrects:" inside the text of a finding).

![Entity–relationship model of the registers. Boxes: entity, attributes, file. Generated from `papers/suite/tools/suite_data.py` (graphviz).](figures/fig_er.pdf){width=100%}

**Keys.** Ids are unique within a file but not across files: `C01`–`C08` name different rows in `FINDINGS.tsv` and `seats/CONFLICTS.tsv`, and Neon's own claim ids in `neon4-dossier/CLAIMS.md` reuse the C-prefix (register row GR202). The Grok results ledger used RV01–RV06, which collided with Astra's RV rows until v0.4.0 (now GL01–GL06, OI16). A key that is unique only per file is a design debt; [P5] lists it.

**Generated versus edited.** `FINDINGS.tsv`, `BOUND_ZOO.csv`, `ZONES.csv`, `PORTALS.csv`, `CLAIMS.md`, the data manifest, `lab/out/dedupe.json` and the open-issues register are generated; their inputs are `scripts/gen_tables.py`, the seat TSV files and the Grok register inputs. Editing a generated file by hand is undone by the next regeneration; CI's fixed-point check fails if the four main tables drift.

**Deduplicated claims.** `lab/dedupe.py` maps findings and bounds to claim nodes ({{dedupe_counts.input_claims}} at this build), stratified as {{dedupe_strata.object}} object, {{dedupe_strata.construction}} construction, {{dedupe_strata.asymptotic}} asymptotic and {{dedupe_strata.meta}} meta claims. It merged {{dedupe_counts.duplicates_merged}} and found {{dedupe_counts.subsumption_edges}} subsumption edges: the registers contain no exact duplicates by its criterion, which requires the same witness and validity range.

**Ownership.** The owner of a findings row is inferred from its id prefix (rule in `grok-dossier/tools/make_open_issues.py`). Table 6 and Figure 4 show rows by owner and status.

<!-- include: generated/t_owner_status.md -->

![Findings rows by owning lane and status. Source: `FINDINGS.tsv`.](figures/fig_owner_status.pdf){width=100%}
