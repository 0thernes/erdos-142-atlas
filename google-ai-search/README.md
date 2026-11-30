# Google AI Search Ideas — provenance and how to use

**Source:** `../Google AI Search Ideas.txt` — 368,978 characters, 3,643 lines, 59 answer blocks, 30 unique URLs, supplied by the owner (Alex Donahue / 0thernes) on 2026-11-30.

**What it is.** A long Google AI (AI Mode / Gemini-class) research session on Erdős #142, expanded over many follow-up prompts: the statement, the Behrend and Kelley–Meka engines, the Lean formalization loophole, higher-order obstructions, Hardy-field formula classes, integer-dimension ripples, mixed-radix grids, finite-field slice rank, reverse mathematics, statistical mechanics, non-standard ultraproducts, tropical geometry, entropic optimal transport, topos/HoTT/ZFC speculation, computed small-N values, and 25 deliberately unorthodox variants plus a "monster hybrid".

**What it is not.** It is not an authority. It mixes (a) correct core mathematics, (b) stale frontier claims, (c) arithmetic slips, and (d) speculative layers that are explicitly labelled as such in tone but not in notation. Treat every claim as a lead, never as a citation.

**How this folder is organised.**

| File | Purpose |
|---|---|
| `INDEX.md` | 59-block map: first line, section headings, numbered items, URLs per block |
| `URLS.tsv` | every URL with the block and line where it appears |
| `MARKERS.tsv` | 367 idea/approach/method/conjecture lines extracted by keyword |
| `FIDELITY.md` | claim-by-claim audit against the 2026-11-30 frontier (correct / outdated / error / speculative) |
| `IDEAS.md` | the idea mine: load-bearing leads, the 25 unorthodox variants, the monster hybrid, first experiments |
| `DIGEST.md` | one-page executive: what to use, what to distrust, what to compute next |

**Current frontier used as the audit baseline (do not use the dump's numbers without this):**
- Defect `G_k(N) = log(N/r_k(N))`; for k=3, `1/6 ≤ liminf log G/loglog N ≤ limsup ≤ 1/2` (Raghavan 1/6; construction 1/2).
- 1/9 (Bloom–Sisask 2023) and 1/12 (Kelley–Meka 2023) are historical; Raghavan (arXiv 2603.27045, March/May 2026) gives the 1/6 shape up to log-log.
- EHPS 2024 constant 2.667; 555tery 2026 kernel-checked constant 2.219010 (see `seats/astra-constant-replay.md`).
- The 1/6 vs 1/2 window; T2 (fixed log-power) refuted as a ratio-1 formula for k=3.
- Exact values: `r_3(100)=27`, `r_3(150)=35`, `r_3(211)=43` (OEIS A003002; Opus solver exact to N=152); bounded differences `β_3(D)` through D=26 (6/19 → 8/27), `β_4(7)=β_4(8)=6/11`, `β_5(6)=11/17`.

**Rule.** If the dump and the repo disagree, the repo wins unless a primary source says otherwise — and then the repo is corrected.
