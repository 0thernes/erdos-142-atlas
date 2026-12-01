# grok-dossier: the Grok seat for Erdős #142

This folder is the Grok seat's working area. Round 1 (29 Nov 2026) added new files only. From round 4 on, the seat also commits and pushes to `main` under the merge protocol: shared files get minimal additive edits, each logged in `../seats/MERGE_LOG.md`. Nothing has been posted or proposed upstream.

| file | what |
|---|---|
| `../seats/grok.md` | seat charter: role, lenses, declared biases, scoring stance |
| `../seats/grok-report.md` | claim table R01–R71 (MERGE_PROTOCOL format), audit of each seat, Shapley estimate, falsifiers |
| `WHITE_PAPER.md` | pointer: from v0.4.0 the white paper is **P1 of the Erdős #142 Atlas paper series** in [`../papers/suite/`](../papers/suite/README.md) (edition 3.0) |
| `WHITE_PAPER_edition2.1.md` / `.pdf` | edition 2.1 (30 Nov 2026, atlas v0.3.7), kept unchanged; sources in `white-paper-build/` (frozen). Earlier: `WHITE_PAPER_edition2.0.*` (v0.3.6), `WHITE_PAPER_edition1.*` |
| `resolutions.tsv` | v0.4.0 decisions on sweep items and conflicts, with reasons (read by `tools/make_open_issues.py`) |
| `OPEN_ISSUES_REGISTER.md` | every open item with owner and next step (generated from `open_issues_sweep.tsv`, `errata_status.tsv`, `alex_only.tsv` by `tools/make_open_issues.py`) |
| `WHITE_PAPER_edition1.md` / `.pdf` | edition 1 (29 Nov 2026), kept unchanged |
| `FINDINGS_PROPOSED.tsv` | the R-rows in FINDINGS.tsv format (CRLF, same 8 columns). Each evidence cell names the overlapping FINDINGS id. Waiting for the owner to merge. |
| `CONFLICTS_PROPOSED.tsv` | CP01–CP17 in the seats/CONFLICTS.tsv column order. Prefix CP avoids the C-id collision (R21). |
| `SOURCES.md` | live sweep: URLs, fetch date 2026-11-29 PT, sha256 of local copies, negative results |
| `CHANGELOG_ENTRY.md` | text for the owner to paste into CHANGELOG.md |
| `lab/` | scripts, results, README, MANIFEST.sha256 |
| `tools/` | rows.py (single source of the R-rows) and build.py (generator plus whitelist checks) |

To merge: run `python3 tools/build.py` (stdlib only) to regenerate the tables. Then append the rows you accept to FINDINGS.tsv and seats/CONFLICTS.tsv. Put mechanical corrections (R28, R29, R04) in `scripts/gen_tables.py`.

## Box job policy (OI18, v0.4.0)

The box is shared by every agent seat; an out-of-memory kill once ended an 11.4 GB job (GR179). Grok runs heavy jobs as
`nice -n 10 prlimit --as=4294967296 -- <command>` (4 GiB address space), one heavy job at a time, with output written
under `/workspace/tsotchke/exp/` and copied into the repo only with a label. Other seats are asked to do the same.
