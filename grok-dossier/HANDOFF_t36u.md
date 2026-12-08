# HANDOFF t36u — Erdős #142 atlas (7 Dec 2026, US Pacific)

Director: Alexander S. Donahue (0thernes). Multi-AI collaboration (Antigravity/Gemini lane, Grok Bot lanes, HumanLean).
Erdős #142 is **open**. Nothing here solves it. The papers are preprints and unrefereed. Lean results are labeled proof-checked only where the kernel checks the statement. Computer-assisted results are labeled computer-assisted.

## What landed on main

| commit | author lane | content |
|---|---|---|
| 1cff5504 … 2011171b | Antigravity (AG) v0.24.0 | sharded Tilted/MultiSpecies towers (11 + 23 shards), DS21 / Paper 21, 7 rescued Lean modules (Lasserre3CapSetPG3 + PG3 Blocks/Data/Greedy/Pullback/Pairs/Upper, CapSetSATowerExact, Lasserre2AbelianMonoidal, Lasserre3CapSetF33Exact/LinearBarrier/Cert), SOURCES S13/S70/S71, Edition 12.0 paper suite, submission package. AG pushed it itself at about 23:06 PT. **0e7f072e is a merge commit**, which breaks the no-merge rule. It was not rewritten, because a rewrite would need a force-push. |
| 43e100a7 (+ follow-up seal commit) | Grok t36u | honesty relabel and frontier sync (details below) |

The box clone moved to `/tmp/t36u/atlas` because `/workspace` hit 100% full at about 23:10 PT. `/workspace/erdos142/atlas` is still at the clean `2011171b`.

## Relabels (t36u)
- `MS23B1` / `TL26B1`: proof-checked → **derived**. `C < 2.58900`, `C' < 2.15549` are **conditional on the unformalized tower-to-r_3 transfer (H-count/H-disc, H-spec, H-asymp), unrefereed**. The enclosure `r_inf ∈ [0.559472, 0.559714]` remains the Lean-checked part. The same wording is now in the README, AGENTS, site status, synthesis, submission package, Paper 15 README, lab README and MultiSpecies* docstrings. The frozen PDFs and `.tex` are unchanged.
- New BOUND_ZOO rows:
  - `LAV4C`: LaVerdi C ≤ 2.5857265253, C' ≈ 2.152759, unverified, conditional on Elsholtz–Roth, 25 core Lean theorems.
  - `VH4C`: Van Horn 2.650989, unverified.
  - `LAV4A`: LaVerdi 2.2296357841, unverified.
  - `LIN4A`: **Linge Λ > 2.2296496059**, the value used; unverified; current best on Tao 4a; PR #525 @ 9e6632a.
  - `LU4A`: Lu 2.22920646813, arXiv 2611.30110, paper-only.
- `B002` Kıral (Zenodo 24643030) is now **retracted**. The record was withdrawn on 2 Dec 2026 and the tombstone reason is "retracted". A new `retracted` label was added to `lab/dedupe.py`, AGENTS, PRINCIPLES and DATA_DICTIONARY.
- `YAB01` now cites Tianchi Yang Thm 5.2 as a stated theorem, with Pollard's equivalent result.
- `CD23F2`: 1596/1751 → **1596/1753**, fixed in `scripts/gen_tables.py`; LEAN_WILLS was regenerated.
- "world record" / "world-first" / "shattering" were replaced in Lean docstrings, READMEs, registers and the site. The originals are kept in CHANGELOG history, frozen PDFs/.tex, receipts, `neon4-dossier/`, palomar_* challenge files (their hashes are pinned) and `Google AI Search Ideas.txt`.
- README status now links `releases/latest`. The old line pointed at a nonexistent v0.21.0 and later v0.23.0.
- README and site have a new **"Where others lead"** section. The atlas leads no track outright. It has 0 Palomar entries. Default-CI Lean tables vs OEIS are r3 49/211, r4 30/142, r5 28/115, r6 29/147.
- SOURCES:
  - added S72–S84;
  - corrected S14, S28, S58, S63, S66 (Karapetyana ≈ 2.1866, not a record), S67, S69 (six Palomar-contract theorems from four preprints, not 219/222) and S71 (AlphaEvolve has no cap-set/Behrend result);
  - every arXiv ID resolves on arxiv.org/abs;
  - S83 Palomar IDs are from Alex's note and are **unconfirmed**.

## Per-gap table (checklist: notes/alex_t38u_frontier_gaps.md, 10 tracks)

| # | track | who leads | atlas state | AG/other thread coverage | builds clean? |
|---|---|---|---|---|---|
| 1 | r_3 upper bounds | Raghavan 2603.27045; Bloom–Sisask; Kelley–Meka | none of our own | none | n/a |
| 2 | Behrend constant | LaVerdi C' ≈ 2.152759 (unverified) | C' < 2.15549, conditional, unrefereed (NEAR) | AG tower shards (landed); HumanLean transfer chain (landed, partial: H-* open) | shards 0.5–2.4 GiB each on box; assemblies OOM'd at 7.3 GB on box, CI 16 GiB result: see CI |
| 3 | r_k, k ≥ 4 | Green–Tao; Leng–Sah–Sawhney | none | none | n/a |
| 4 | counting/containers | T. Yang Thm 5.2; Pollard | finite counts to N=122 | none | n/a |
| 5 | cap sets F_3^n | Linge 2.2296496059 (unverified) | relaxation barriers only | AG PG3/CapSetSATowerExact/F33 (landed in v0.24.0) | in defaultTargets; CI |
| 6 | non-abelian r_k(G) | Sabatini | finite results + Lean lemmas | AG Lasserre2AbelianMonoidal (landed, in defaultTargets) | CI |
| 7 | exact r_k(N) | OEIS (r3 to 211) | 49/211, 30/142, 28/115, 29/147 | r3(212) cube run 0/128 | n/a |
| 8 | saturation | Csajbók–Nagy | all-m Lean formalization | ten-frontiers repo | yes (that repo's CI) |
| 9 | positional games | KRSS; Cao–Clemen–English–Li | finite M_BF(5)=32 (computer-assisted) | lab/pg3_sos_rook_chain/mb_k5_n34_finish.cpp **only on Z:, not landed** | not built |
| 10 | Lean / Palomar / review | LeanAPAP, OpenAI #3, Palomar entrants | 0 Palomar, 0 arXiv, 0 refereed | AG submission package (docs/SUBMISSION_PACKAGE_V024.md), not submitted | n/a |

## Thread inventory (read-only scan of Alex's PC)
- **AG brain conversations** that mention "Everyone Ahead of Us": 138376a8, 457b6b92, 499a1708, 70bafee0, 7bcb8723, 8e1393a9 (PG3/CapSetSATowerExact/Lasserre2AbelianMonoidal), 931a964a (DS21/SA2PrimeResonanceAllOddP/F33Exact), cbddfcbd, f3efbbc6, fd6dd48a, 514f357b (live v0.24.0 thread).
  - These did SoS/Lasserre/SA/Z4/cutoff work, not the 10 tracks above.
  - Lasserre2SharpAllK is referenced but exists nowhere.
  - 16a57077 holds LTS work (another lane).
- **Not on origin.** 19 old worktree HEADs (Nov 30–Dec 1, 1–6 commits each, likely superseded): adebb933, 4948be5c, 25e13033, 62d97463, b0818660, c7da6aa6, 199f7fc0 (temp fixture), d0ad90f7, bf2aaa0a, 7731d1f4, 7da1571d, bcca393d, 2a54d463, 2abdb587, 4e39bff5, eb2d716b, 2caea93a, 2e7c3791. The 19th, 794b2f8c (DS21), was captured by AG.
- **Z: atlas repo (HEAD 794b2f8c).** Untracked: lab/pg3_sos_rook_chain/ (not landed, never built here), _tmp_bench/_tmp_p2 (excluded), and a modified SOURCES.md (superseded by main).
- **Z:\…\ANTIGRAVITY\erdos142-formal-r2** (not C:): BlockTransfer.lean (in history at f66eba82); BlockTransferWithBoundary.lean, Check.lean and IntervalBlocks.lean (1 Dec, not in history, not built).
- **ANTIGRAVITY Erdős repos** (atlas, frontier-dossier, ten-frontiers, ed7-polish, frontier-breakthrough, v021-frontier-chain): clean, nothing unpushed.

## Other repos
- `gh repo edit` done:
  - ten-frontiers description: 6 Palomar-contract theorems from 4 preprints + 6 companion modules;
  - frontier-dossier description: v2.1.0.
- Still to fix in ten-frontiers (not done):
  - README says "five companion modules" but lists six;
  - the ExactR3Extension.lean header (in the ten-frontiers repo) (lines 11, 27) claims zero Classical.choice and r_3(52–54), but only exact_r3_50/51 exist and AXIOMS.txt shows Classical.choice.
- atlas `neon4-dossier/` has diverged from erdos-142-frontier-dossier v2.1.0 and needs a resync or a "snapshot" note.

## Left undone / risks
- Heavy assemblies (TiltedReducibleTower, MultiSpeciesReducibleTower) are in defaultTargets per AG; their 16 GiB CI peak is only known from CI (the lab job is continue-on-error, so check its own conclusion).
- The merge commit 0e7f072e stays in history.
- Box clone: /tmp/t36u/atlas (root fs). Scratch builds in /workspace/erdos142/atlas/lean/.lake are from this lane and can be cleaned.
