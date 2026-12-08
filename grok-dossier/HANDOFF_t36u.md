# HANDOFF t36u — Erdős #142 atlas (7 Dec 2026, US Pacific)

Director: Alexander S. Donahue (0thernes). Multi-AI collaboration (Antigravity/Gemini lane, Grok Bot lanes, HumanLean).
Erdős #142 is **open**. Nothing here solves it. The papers are preprints and unrefereed. Lean results are labeled proof-checked only where the kernel checks the statement. Computer-assisted results are labeled computer-assisted.

## What landed on main

| commit | author lane | content |
|---|---|---|
| 1cff5504 … 2011171b | Antigravity (AG) v0.24.0 | sharded Tilted/MultiSpecies towers (11 + 23 shards), DS21 / Paper 21, 7 rescued Lean modules (Lasserre3CapSetPG3 + PG3 Blocks/Data/Greedy/Pullback/Pairs/Upper, CapSetSATowerExact, Lasserre2AbelianMonoidal, Lasserre3CapSetF33Exact/LinearBarrier/Cert), SOURCES S13/S70/S71, Edition 12.0 paper suite, submission package. AG pushed it itself at about 23:06 PT. **0e7f072e is a merge commit**, which breaks the no-merge rule. It was not rewritten, because a rewrite would need a force-push. |
| 43e100a7, 7482ca24, a2106a95 | Grok t36u | honesty relabel and frontier sync (details below), released as v0.24.1 |
| v0.24.2 commits (see the follow-up section) | Grok t36u | housekeeping: VERSION, neon4-dossier re-sync, rescued files |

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
| 9 | positional games | KRSS; Cao–Clemen–English–Li | finite M_BF(5)=32 (computer-assisted) | lab/pg3_sos_rook_chain/mb_k5_n34_finish.cpp (landed in v0.24.2, N = 34 run unrun) | compiles; self-checks pass |
| 10 | Lean / Palomar / review | LeanAPAP, OpenAI #3, Palomar entrants | 0 Palomar, 0 arXiv, 0 refereed | AG submission package (docs/SUBMISSION_PACKAGE_V024.md), not submitted | n/a |

## Thread inventory (read-only scan of Alex's PC)
- **AG brain conversations** that mention "Everyone Ahead of Us": 138376a8, 457b6b92, 499a1708, 70bafee0, 7bcb8723, 8e1393a9 (PG3/CapSetSATowerExact/Lasserre2AbelianMonoidal), 931a964a (DS21/SA2PrimeResonanceAllOddP/F33Exact), cbddfcbd, f3efbbc6, fd6dd48a, 514f357b (live v0.24.0 thread).
  - These did SoS/Lasserre/SA/Z4/cutoff work, not the 10 tracks above.
  - Lasserre2SharpAllK is referenced but exists nowhere.
  - 16a57077 holds LTS work (another lane).
- **Not on origin.** 19 old worktree HEADs (Nov 30–Dec 1, 1–6 commits each, likely superseded): adebb933, 4948be5c, 25e13033, 62d97463, b0818660, c7da6aa6, 199f7fc0 (temp fixture), d0ad90f7, bf2aaa0a, 7731d1f4, 7da1571d, bcca393d, 2a54d463, 2abdb587, 4e39bff5, eb2d716b, 2caea93a, 2e7c3791. The 19th, 794b2f8c (DS21), was captured by AG.
- **Z: atlas repo (HEAD 794b2f8c).** Untracked: lab/pg3_sos_rook_chain/ (landed in v0.24.2), _tmp_bench/_tmp_p2 (excluded), and a modified SOURCES.md (superseded by main).
- **Z:/…/ANTIGRAVITY\erdos142-formal-r2** (not C:): BlockTransfer.lean (in history at f66eba82); BlockTransferWithBoundary.lean, Check.lean and IntervalBlocks.lean (1 Dec; handled in v0.24.2 as described below).
- **ANTIGRAVITY Erdős repos** (atlas, frontier-dossier, ten-frontiers, ed7-polish, frontier-breakthrough, v021-frontier-chain): clean, nothing unpushed.

## Other repos
- `gh repo edit` done: ten-frontiers description (6 Palomar-contract theorems from 4 preprints + 6 companion modules) and frontier-dossier description (v2.1.0).
- **ten-frontiers fixed** (commit 52917ec, docs/comments only): the README now says six companion modules. The `ExactR3Extension.lean` header now states the `Classical.choice` usage per `AXIOMS.txt` and claims only `r_3(50) = 16` and `r_3(51) = 17`. The module was rebuilt locally on Lean 4.35.0.

## Follow-up (owner approval pt46u, 8 December 2026 PT)
- **neon4-dossier/ re-synced** to frontier-dossier v2.1.0 (`000051c`). `SYNC_NOTE.md` there says what was and wasn't copied. Atlas-side `lake build --wfail`, `leanchecker`, `VerifyAxioms` and the tamper test pass locally (peak about 2.2 GiB). No pinned hash covered the old snapshot except the generated manifests, which were re-sealed.
- **Files from Alex's PC** (read via Shell only; nothing written there). The `mb_k5_n34_finish.cpp` file lives in `...\OpenCode & Abliterated Heretic Uncensored\Erdos 142\lab\pg3_sos_rook_chain\`, not under ANTIGRAVITY.
  - `lab/pg3_sos_rook_chain/mb_k5_n34_finish.cpp` compiles clean and passes its 8 self-checks. Its N = 34 search is **unrun**, and no result is claimed. The README says so.
  - erdos142-formal-r2: `BlockTransfer.lean` is byte-identical to main's. `BlockTransferWithBoundary.lean` = BlockTransfer plus one theorem, `interval_r_first_progression` (`r_k(k) = k-1`), whose original proof did not compile. It was added as `lean/BlockTransferFirstProgression.lean` with a minimal proof repair. It is a default target and uses standard axioms only. `IntervalBlocks.lean` duplicates `CertificateGap.r_subadditive` and `BlockTransfer`, and `Check.lean` is a scratch `#check` file. Neither was added. HumanLean's files were not touched.
- **PR #5 (`claude/lean-sat-coverage`)**: reviewed against main. Net change of 19 files, no `sorry` beyond the existing open-conjecture one, no `native_decide`, no custom axioms, and no email addresses. Its CI was green on the full default build. Landed on main as ordinary commits (no merge): the `Erdos142Core` / `Erdos142Patched` split, `Szekeres.lean` and the report-only `text_hygiene` scan. Left out: its generated docs, site and `llms.txt`, plus its stale counts, all regenerated; and adding `Erdos142Patched` to `defaultTargets`. The PR was closed with a comment, and the branch was kept. The hygiene scan also reports workstation paths in `AGENTS.md:117`, `HARDENING_LOG.md:346` and `REPORT FROM ABLITERATED GLM 5.3.txt`; I did not rewrite them.
- **VERSION** is now 0.24.2, matching the release. The white-paper pack was rebuilt and the manifests re-sealed.

## Left undone / risks
- Heavy assemblies (TiltedReducibleTower, MultiSpeciesReducibleTower) are in defaultTargets per AG. In the Antigravity CI run (2011171b) they took 83 s and 87 s, and free memory never fell below about 14.8 GiB.
- The merge commit 0e7f072e stays in history (no force-push).
- The v0.24.0 release notes (Antigravity lane) still say "World-Record"; v0.24.1 and v0.24.2 supersede them.
- The Z: repos still hold about 18 old, probably superseded worktree commits (listed above); nothing from them was landed.
- A PR from branch `claude/lean-sat-coverage` (another lane) is open and was left alone.
