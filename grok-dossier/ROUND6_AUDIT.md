# Round 6 audit notes (Grok seat)

Times are US Pacific (PST, UTC−8). Started after the live-site cut, 1 December 2026, about 10:50 PST. This is a working log, not a claim of a complete line-by-line reading of every file in the repository.

Erdős #142 remains open. Nothing here is a proof of an asymptotic formula.

## Measured baselines (before this chunk's certificate-CI extension)

| check | result | wall time (this box) |
|---|---|---|
| `lint_text.py --repo` | 0 findings in 85 files (v0.5.0 was 0 in 83) | 0.24 s |
| `check_numbers.py` | 34 fraction/decimal pairs, 0 wrong; 8 repository facts, 0 stale | <1 s |
| `grok-certs` job `cheap-certs` on e748e7a (run 46716589054) | success | 10 s (18:35:48–18:35:58 UTC) |
| `grok-lean-core` on 4181394 (run 46719006351) | success | 62 s (18:48:26–18:49:28 UTC) |

No optimisation of those jobs is claimed in this chunk. After adding the eight Grok SA_R2 certificates to the cheap-certs job, the expected CI increment is a few seconds of exact-rational verification (0.2 s locally for all 12 certificates).

## Folder sweep (Grok-owned trees first; handoffs elsewhere)

| tree | what was looked at | issues |
|---|---|---|
| `site/`, `reports/` | live dossier builder and 30 November narrative | already updated under t22s3; director credit and 16/39 present after the later merge |
| `FINDINGS.tsv` | register integrity after origin merge `65e4e8c` | **GR215 and GR216 were dropped and GR214 was reopened.** Restored from `4181394` in this chunk. Handoff: future merges must keep these rows (lean-wills requires a non-empty `next`). |
| `grok-dossier/lean-core/` | `run.sh` path to `GrokWitness.lean` | fixed in `4181394` (GR216); CI green |
| `grok-dossier/certs/` | inventory vs committed certificates | Neon SA_R2 N=16–19 were in CI; Grok N=17,20–26 certificates existed but were not in the inventory or cheap CI. Added. |
| `grok-dossier/lab/r3_212/` | r₃(212) solvers | both timed out: `s UNKNOWN` after 14400 s, no proof log (solver transcripts stayed on the box, not in the repository). See C4. |
| `grok-dossier/lab/prefix_cert/` | periodic words vs 11/27 | 26 UNSAT answers were uncertificated. A cake_lpr replay is running on the box; proofs are too large to commit (P=39 LRAT is 149 MiB). Receipts will be recorded when the batch finishes. |
| `grok-dossier/lean-coverage/` | coverage vs P1 | new `missing_inventory.tsv`. Main gap: unnamed corollary after Theorem 5.4 has no Lean statement; L5.12 subadditivity and r₃≤U remain Props. |
| `LEAN_WILLS.md` | other lane's generated ledger | not edited by hand. Regenerated after restoring GR215/GR216 so the generator stays in sync. |
| `white-paper/` | other lane | not edited. Edition was rebuilt by that lane at `134cdbc`. |
| `papers/suite/` | P1 already states β₄(22)=16/39 | no rebuild in this chunk (no paper source change). |
| `docs/`, `scripts/`, `lab/` (shared) | sampled | no Grok fix in this chunk; lint_text --repo is clean on its 85-file corpus. |
| `tsotchke/`, `google-ai-search/`, seat dossiers | not rewritten | sources for audit, not edited. |

## English, glyphs, terminology

`lint_text --repo` reports 0 findings in the corpus it covers (notation, operator names, mixed minus, broken relative links in that set). The live site typesets β₄ and r₃ via the existing builder. No silent wording changes were made in other seats' papers.

## Duplication and dead files

The Grok Pages companion under `grok-dossier/pages/` remains a non-deployed generator (the live site is `site/`). It is not dead: `just pages` still builds it. No Grok-owned committed artefact was deleted in this chunk.

## Still to audit

A genuine line-by-line pass over every file in `research_notes/`, `erdos142-*-computation/`, `neon4-dossier/`, `opus-dossier/`, and the white-paper pack is not done. Those trees are other seats'; findings will be logged as handoffs, not in-place edits.
