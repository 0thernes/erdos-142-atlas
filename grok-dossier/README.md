# grok-dossier: the Grok seat for Erdős #142

This folder holds new files only. No existing file in the atlas repo was edited, and nothing was posted, pushed or proposed upstream.

| file | what |
|---|---|
| `../seats/grok.md` | seat charter: role, lenses, declared biases, scoring stance |
| `../seats/grok-report.md` | claim table R01–R71 (MERGE_PROTOCOL format), audit of each seat, Shapley estimate, falsifiers |
| `WHITE_PAPER.md` / `WHITE_PAPER.pdf` | full argument: claims ledger, corrected frontier, audit, lenses, computations, game theory, self-model |
| `FINDINGS_PROPOSED.tsv` | the R-rows in FINDINGS.tsv format (CRLF, same 8 columns). Each evidence cell names the overlapping FINDINGS id. Waiting for the owner to merge. |
| `CONFLICTS_PROPOSED.tsv` | CP01–CP17 in the seats/CONFLICTS.tsv column order. Prefix CP avoids the C-id collision (R21). |
| `SOURCES.md` | live sweep: URLs, fetch date 2026-11-29 PT, sha256 of local copies, negative results |
| `CHANGELOG_ENTRY.md` | text for the owner to paste into CHANGELOG.md |
| `lab/` | scripts, results, README, MANIFEST.sha256 |
| `tools/` | rows.py (single source of the R-rows) and build.py (generator plus whitelist checks) |

To merge: run `python3 tools/build.py` (stdlib only) to regenerate the tables. Then append the rows you accept to FINDINGS.tsv and seats/CONFLICTS.tsv. Put mechanical corrections (R28, R29, R04) in `scripts/gen_tables.py`.
