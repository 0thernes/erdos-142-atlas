# Grok seat, round 6: state of the Erdős #142 atlas

Snapshot: `origin/main` = `f777dc7` (2026-11-30 23:59 Manila, UTC+8). The work started at `f735851`/`bd3e836`, and the eight commits from `0c0638d` to `f777dc7` landed during it and were re-checked. Written on 2026-12-01, Manila. **Erdős #142 is open.** No result in this repository proves an asymptotic formula, or an order of magnitude, for r_k(N) at any k ≥ 3. Labels follow AGENTS.md. Nothing below is upgraded without evidence. Each result is in `seats/grok-results-ledger.tsv`, with a status, the seat, file:line, how it was verified, the rerun outcome, a novelty class and the prior art.

## 0. What I did

- **Inventory.** I read the registers (at f777dc7: FINDINGS 390 rows, BOUND_ZOO 97 lines, CONFLICTS 53 rows; at f735851: 315 / 83 / 38) and ATLAS.md, FRONTIER.md, MYTHS.md and the seat reports. I also read the astra-* notes, the Neon4 CLAIMS (C01–C24), the MCode report and the Opus and Codex dossiers. The new commits since my round 5 are:
  - `6b5e4e8` (Grok receipt archive) and `bd3e836` (MCode replay hardening);
  - `0c0638d`, which reconciled all recovered findings: GA01–GA21, NT01–NT12, NTB01–NTB14, and **my GR97–GR118 and CP25–CP30**. gen_tables.py now reads `seats/grok-google-ai-findings.tsv`;
  - `2cfc42c`/`a3d5709`, which brought entropy to N = 60, the mixed-radix search, the r₃(212) MILP and the Salem–Spencer fix;
  - `abc9c3f`/`f777dc7` (LF regeneration, checksums).
- **Other lanes' work in progress.** While it was uncommitted, I only read it on the owner's machine: Neon 4 Wave 4 and the recovered GA rows. Both were committed by that lane in `0c0638d` during this run. I did not stash, edit or commit any of it. At f777dc7 the only dirty files are docs/BUILD_STANDARD_COMPLIANCE.md and repo.yaml, which belong to another lane and were left alone.
- **Reruns on the box** (clean clone):
  - The whole CI sequence exited 0:
    - gen_tables, analysis and dedupe ("V(3,D) == I_3(2D): 19/19 EXACT MATCH")
    - 44 unit tests
    - finite_range (24 certificates), constraint_cores, verify_halves (50 optima)
    - astra_sparse (tests, census, pair_check, k6 pairs)
    - step27_lower (2/7), step27 replay (517/1746), phase_breaks (16/55, 25/86, 2 × 19,925,242 edges)
    - multilag (8/27, 16/55, 25/86) and multilag local (384/1321)
    - check_diagonal, check_review, sa_blocks (15 exact primal/dual pairs), tile_obstruction, psd_onset ("strict PSD gap for every N ≥ 15")
    - verify_grok_encoding (312 CNF hashes)
    - `mcode_verify --all` on bd3e836 (PASSED, 330 s)
    - citation_integrity (PASS)
  - Lean:
    - `neon4-dossier/lean` rebuilt from scratch: `lake build` OK, no `sorry`, axioms ⊆ {propext, Classical.choice, Quot.sound}.
    - `lean/Erdos142Patched.lean` builds, but `erdos_142_patched` uses `sorryAx` (L128, L133), which is the open problem itself.
    - `lab/sparse_formal/LocalWindows.lean` checks.
    - The Mathlib-based files were **not** rebuilt (opus-dossier/lean, FormulaAudit.lean, the Opus lean_drafts with 3+1+10 sorries, and the Neon4 upstream proposal with 4 sorries).
  - My own independent checks:
    - an exhaustive Maker–Breaker minimax for the 3-AP game on [N], N ≤ 13
    - 27^11 recomputed
    - the Raff–Zeilberger table re-read from the arXiv v2 PDF
    - OEIS A003002, A051013, A262347 and A304884 pulled and compared

## 1. Ledger counts (53 results)

| status | n |
|---|---|
| computer-verified with certificate | 23 (+1 single implementation) |
| Lean kernel-checked (no sorry) | 9 |
| Lean with sorry | 1 |
| derived (paper-level, short) | 7 |
| derived + certificate | 1 |
| paper proof (longer) | 1 |
| reported / external | 4 |
| conjectured / open computations / drafts | 2 |
| refuted | 4 |

Novelty (my classification, after a prior-art search):

| class | n |
|---|---|
| new as far as we can tell | 6 |
| new only as a computation or formalization | 14 |
| known / rediscovered | 15 |
| unclear | 18 |

## 2. Novelty, plainly stated

### 2.1 New as far as we can tell (6)

These are the atlas's genuine frontier contributions. All are finite or relaxation-level. **None bears directly on the asymptotic.**

1. **β₃(D) = 8/27 for D = 19..26, with the certified drop from 6/19 at D = 19** (BOUND_ZOO:47, :60). Neon4 used two Rust solvers and Astra replayed it in C++. I re-ran the 19,925,242-edge replays. Raff–Zeilberger (arXiv 0907.2831 v2, 2009) stop at D = 17, and I found no later table.
2. **2/7 ≤ β₃(27) ≤ 384/1321: a strict second drop at D = 27** (BOUND_ZOO:61–63, :94). The certificates were re-run.
3. **The full first-round Sherali–Adams optimum on the 3-APs of [N] is exactly 4N/7 for N ≥ 11** (ASA1B). Dash (2001) has the N/2 Lovász–Schrijver barrier, not this closed form. The exact rational duals were re-run.
4. **The first PSD lift equals the LP through N = 14 and is strictly smaller for every N ≥ 15** (APS2B). It was re-run. Burer–Vandenbussche (2006) have only numerics.
5. **The integer-dimension "ripple" is refuted** (my GR97/GR98). The Behrend rounding loss is ≤ 0.102/√ln N → 0, so it cannot be a log-periodic correction. Neon's NT04 (uncommitted) independently agrees.
6. **OAI APFree and FormalConjectures IsAPOfLengthFree agree for k ≥ 2 and differ at k = 0, 1** (Lean, no axioms). This is a useful formal-library fact with trivial mathematics.

### 2.2 Unclear (18; the most interesting first)

- **r₃/r₆₅ → 0, hence liminf r_j/r_{j+1} = 0 for some j in 3..64** (FRONTIER.md:32–36).
  - It is a two-line combination of Raghavan (exponent 1/6, **unrefereed**) and the Rankin/O'Bryant lower bound.
  - erdosproblems.com/142 (fetched 2026-11-30) still says nobody knows whether r_k/r_{k+1} → 0 for any k.
  - The same argument with Kelley–Meka (1/12) or Bloom–Sisask (1/9) already gives m ≥ 4097 or m ≥ 513. It is therefore probably folklore in spirit, but I found it written nowhere.
  - It is partial progress on Erdős's ratio question (a liminf, for an unnamed j), not an answer to it. **This is the single atlas statement closest to #142 itself.**
- **The γ_k(2) pair formulas** ((k−1)²/(k²−k+1) for prime k, and so on). Astra itself says their priority is unverified, and I found no source.
- **The k = 4 saturation sandwich** √N ≤ s₄(N), s₄(5^t) ≤ 3^t. This is the natural base-5 analogue of Csajbók–Nagy. A short search found no source.
- **The opposite-regime theorem** r_k(N) = N−1 for k ≥ ⌈(N+1)/2⌉. It is elementary and probably folklore.
- **The Maker–Breaker thresholds.** Maker moving first wins the 3-AP game iff N ≥ 5, and Maker moving second wins iff N ≥ 10 (Neon C13). **I reproduced both by independent exhaustive minimax.**
  - The Grokipedia "Arithmetic progression game" page claims W*(2,3) = 12. That contradicts exhaustive search. Do not cite it.
- **The independence polynomial of 3-AP-free subsets of [N] fails log-concavity at N = 58, 59** (index 18; EXPERIMENTS:71). This comes from a single implementation and has not been replayed. If it holds, it is a striking finite fact. Note that the sequence n ↦ I₃(n) itself is not log-concave either: from the OEIS b-file it fails at n = 3, 7, 9, 15, 21 and onward.
- **r₃(212) ∈ {43, 44}** is a genuinely open finite value, since OEIS stops at 211. The 600 s MILP was inconclusive.
- The remaining unclear items are listed in the ledger.

### 2.3 New only as a computation or formalization (14)

- **Beyond the 2009 table:** β₃(18) = 6/19, β₄(9) = β₄(10) = 6/11 (Neon C17, not yet in a register row) and β₅(6) = 11/17.
- **Roth escape at D = 12** (the 56/177 extremizer has a step-13 3-AP).
- **The exact Behrend-vs-Salem–Spencer crossover N = 27^11 = 5,559,060,566,555,523.**
- **Lean formalizations** of the carry-free product, the quadratic saturation bound, the tautology loophole, the SA/SoS barriers and the GLM log₂ refutation.
- **The 312 regenerated Grok CNF traces.**

### 2.4 Known or rediscovered (15). These are errata where the atlas claimed novelty.

| atlas claim | prior art |
|---|---|
| β₃(13..17) = 6/19, β₃(12) = 56/177, β₄(7) = β₄(8) = 6/11, β₆(1..4) = 5/6, 4/5, 4/5, 4/5 ("first past published", "new exact certificates") | **Raff–Zeilberger arXiv 0907.2831 v2 (2009)**: the table runs k = 3 to D = 17, k = 4 to D = 8, k = 5 to D = 5 |
| cap₃(Z_n) for n ≤ 60 "no exact value existed"; my own cap₃(Z₅₃, Z₅₉, Z₆₁) = 11, 12, 13 | **OEIS A304884** (n ≤ 79; Halbeisen–Halbeisen 2005) |
| I₃(N) to 32 (B045), to 52 (Neon C20) and to 60 (a3d5709; I₃(60) = 14,052,658,778 matches) | **OEIS A051013** (to n = 80); the identity V(3,D) = I₃(2D) is an elementary bijection |
| counts of maximum sets "extend A262347 to 108" (B047); unique optima at 5, 14, 30 | **OEIS A262347** (to n = 140) |
| r₃ to N = 152 | **OEIS A003002** (to n = 211) |
| s₃(N) = Θ(√N), "Exact Θ(√N) Resolution of Opposite Erdős #142" (Neon C18) | **Csajbók–Nagy, JCTA 215 (2025) 106061 / arXiv 2401.06283**, Construction 4.12, Theorem 4.13 (base-4 digits {2,3}). Asked on MathOverflow 80085 in 2011 |
| Salem–Spencer count/N^α limit set [1, 2^{log₃2}] | a classical digital-sum fluctuation |
| the EHPS mechanism | EHPS's own paper (arXiv 2406.12290) |
| the 2.219010 constant | 555tery (external, kernel-checked); not an atlas result |

## 3. Consolidated errata (deduplicated)

Fix status is at f777dc7.

| # | where | erratum | fix |
|---|---|---|---|
| E01 | FINDINGS.tsv:54 (D01), :64 (D11), :289 (MC06); BOUND_ZOO.csv:45 (B043), :87–88 (MCB01–MCB02); Neon4 CLAIMS C17 | Priority claims for β₃(13..17), β₄(7..8) and β₆(1..4) are wrong; the RZ 2009 table already has them. D01 says the RZ table "ended at D=13 (k=3), D=6 (k=4)", but v2 has D ≤ 17 and D ≤ 8. (v1, July 2009, not checked.) | **open** |
| E02 | B045, Neon C20 | I₃ "extended to N=52" is behind OEIS A051013 (n = 80) | open |
| E03 | BOUND_ZOO.csv:91 (MCB05); FINDINGS.tsv:285 (MC02), :379 (my GR106) | cap₃(Z_n) values are known (A304884) | open (GR106 self-erratum) |
| E04 | B047 (BOUND_ZOO:50) | "counts extend A262347 to 108" is false; A262347 reaches n = 140 | open |
| E05 | Neon4 CLAIMS C18 class (B), "resolution of opposite Erdős 142" | This is Csajbók–Nagy 2024/2025. It should be class (E), formalization of a known result. | open |
| E06 | MYTHS.md:102–105 (M20), white-paper/ERDOS_142_ATLAS.md:1250, google-ai-search/FIDELITY.md:8 (row 2) | They call "order of magnitude unknown" a myth or misleading. It is the open problem Erdős asked about (erdosproblems.com/142; the atlas's own BOUND_ZOO B042). Fine and coarse readings are both unknown at the Θ level. | open |
| E07 | FIDELITY.md:24, :44; IDEAS.md:17, :135; DIGEST.md:5; ATLAS.md:134; white paper :175, :1620 | The "ripple" is carried forward as a lead, but it is refuted (GR97/98, CP25) | open (FIDELITY.md:67 now maps row 18 to NT04 "corrected", but row 18 itself is unchanged) |
| E08 | IDEAS.md:25–27; FIDELITY.md:46; DIGEST.md:26; white paper :1641 | "Gaussian tilt / annuli" is not EHPS's mechanism (GR99, CP26) | open |
| E09 | DIGEST.md:18; white paper :1633; lab/EXPERIMENTS_2026-11-30.md:89 | They cited GA01–GA10 and GA12–GA18, which existed in no register | **fixed** in 0c0638d: GA01–GA21 are now in FINDINGS.tsv and google-ai-search/FINDINGS.tsv. GA22–GA24 (named in the a3d5709 message) are still in no register |
| E10 | ATLAS.md:136 (iv); lab/EXPERIMENTS_2026-11-30.md:41, :75 | "EHPS 2.219010": 2.219010 is 555tery's constant; EHPS is 2.220039 (BOUND_ZOO B008, B050) | open |
| E11 | FIDELITY.md:28 (row 22) | "Not independently verified" is out of date: I fetched the x.com status (CP29) | open |
| E12 | BOUND_ZOO.csv:75 (NTB11; committed in 0c0638d via scripts/gen_tables.py) | It prints 27^11 as "5,562,969,916,959,121,616,496,435,146,481" (31 digits). In fact 27^11 = 5,559,060,566,555,523; Neon's own CLAIMS C14 has ≈5.56×10^15 right. | open (committed) |
| E13 | lab/EXPERIMENTS_2026-11-30.md:19–21; ATLAS.md:136 (ii) | They read twin sets as allowing A = B, but the dump (L1650) requires disjoint A, B of equal size. The asymptotic question is answered by r₃(⌊N/2⌋) ≤ m ≤ r₃(N). | open |
| E14 | FIDELITY.md row 14 | It lists 11 values for the 17 N = 26..42 | open |
| E15 | Salem–Spencer "two limits" | Wrong: the limit set is the full interval (CP02) | **partly fixed** in 2cfc42c (ATLAS.md:338, HYPOTHESES.md:31). Still stale: ATLAS.md:455 (E02 "two subsequential limits (1 and 1.2915)") and HYPOTHESES.md:110 |

Previously fixed in the registers (not re-litigated): Sanders exponent 6 (B006R), cap-set bases (B032R), R(3,k) (B035R), distinct distances (B037R), W(2,k) (B038R), DHJ attribution (B039R), Kakeya R³ (B040R), B028 wording, the (5,5) misprint (MC3), and Neon C19 (NE1/NE2). FINDINGS at f777dc7 holds 90 error/bug rows: 66 open, 16 fixed, 6 refuted and 2 accepted. **New in this round: E01–E05, E10, E12–E13. Of the 15 consolidated errata, 13 are open, 1 is fixed (E09) and 1 is partly fixed (E15).**

## 4. The overall picture

**Where #142 stands.**
- k = 3: N·exp(−2.219…√log N) ≲ r₃(N) ≲ N·exp(−c(log N)^{1/6−o(1)}).
- The exponent of log N in the gap (1/2 vs 1/6) is unresolved. So is whether any limit exists (T4).
- k ≥ 4: the gaps are wider (Leng–Sah–Sawhney).
- An asymptotic formula is "far out of reach" (erdosproblems.com). The only discussion post (jleng01, 2026-08-09) asks whether an asymptotic should be expected at all.

**What the atlas has that others do not:**
1. A certified bounded-difference ladder β₃(D) to D = 26, plus a two-sided bound at 27. These are the deepest exact values of RZ's α_{k,D} anywhere, as far as we can tell.
2. Exact SA/PSD relaxation thresholds (4N/7; PSD separation at N = 15).
3. A zero-Mathlib Lean core with no `sorry`.
4. A reproducible CI that re-verifies every certificate. I reran all of it.
5. An honest error-correcting register.

**What it is, honestly:**
- It is **mostly consolidation**: 29 of 53 ledger results are rediscoveries, re-verifications or formalizations.
- The finite β₃(D) ladder **cannot by itself say anything about the asymptotic**. β₃(D) → 0 is Szemerédi's theorem, and the rate is a different problem.
- The relaxation results show that *low-level* SA/LS/PSD methods are stuck at density ≥ 1/2. They are barriers, not progress.

### Gaps, holes and blindspots (all kept)

- **Hole:** there is no bridge from β₃(D) to r₃(N) with explicit rates. The ladder's decay rate in D is unmeasured beyond 4 plateaus.
- **Gap:** r₃/r₆₅ → 0 rests on an unrefereed paper (Raghavan 2026).
- **Blindspot:** priority checking was done after the fact. Four seats independently claimed "first" for values that sit in a 2009 table or in OEIS. Novelty language was never gated on a literature check.
- **Blindspot:** OEIS lags were missed in both directions. The atlas cites OEIS for r₃ but not for I₃, cap₃ or counts.
- **Gap:** the Mathlib Lean drafts carry 18 sorries and are not in CI.
- **Gap:** β₃(27) is not exact. The 8 GB Rust allocation failed, and the interval is [2/7, 384/1321], width ≈ 0.0050.
- **Gap:** β₄(9..10), many Neon C-claims (C07, C09–C12, C24) and GA22–GA24 are in no register row.
- **Concern:** the newly merged Neon Wave-4 rows include at least one numeric error (E12). Their integers should be rechecked.
- **Blindspot:** none of the 20 zones has a row asking whether the k = 3 problem has an asymptotic at all, beyond T4, as a precise statement (e.g. limsup vs liminf of log(N/r₃)/√log N).

### Next moves, ranked by value

1. **Exact β₃(27)** (or a tighter certificate): the frontier computation, about 16–30 GB RAM on a quiet machine.
2. **A novelty gate**: before any "new" or "first" label, require an OEIS search, a check of the RZ table, an arXiv search, and a recorded citation. Then fix E01–E05.
3. **Measure the β₃(D) decay**: fit the plateau lengths and drops (6/19 → 8/27 → ≤ 384/1321) and test them against Behrend-type heuristics. This is the only atlas route that touches the asymptotic.
4. **Write the r₃/r_m remark up properly**: state exactly the strongest separation from the current exponent and ask Bloom/Raghavan whether it is known. This is the closest item to #142.
5. **SA/PSD at the second level** (Lasserre 2) on [N]: does the 1/2 barrier persist? If it does, that rules out a whole method class, which is publishable as a barrier result.
6. **Register the remaining rows** (β₄(9..10), GA22–GA24, Neon C07/C09–C12/C24). GR97–GR118 and CP25–CP30 are already merged (0c0638d).
7. **Rebuild the Mathlib Lean in CI**, and either discharge or quarantine the 18 sorries.
8. **Apply the corrections** in `seats/grok-corrections-for-google-ai-lane.md`.

## 5. Owner-approved steering (t5u) — outcome

1. **Merge GR97–GR118 into the generator and CP25–CP30 into CONFLICTS.** This was **already done by the other lane** in `0c0638d`:
   - `scripts/gen_tables.py:695` reads `seats/grok-google-ai-findings.tsv`.
   - FINDINGS.tsv rows 370–391 are byte-identical to my seat file.
   - CP25–CP30 are at `seats/CONFLICTS.tsv:49–54`.
   - I verified the merge on a clean f777dc7 clone: gen_tables is idempotent (no diff), dedupe gives "19/19 EXACT MATCH", and 44 unit tests are OK.
   - I made no further edit, so there was nothing to stash or overwrite.
2. **Corrections for the Google-AI lane.** These are in `seats/grok-corrections-for-google-ai-lane.md`: 19 items with file:line, current text, proposed text and evidence.
   - Two (C10, C11) are already FIXED upstream.
   - None was applied directly. ATLAS.md and google-ai-search/* belong to that lane, which was committing during this run, and MERGE_PROTOCOL does not clearly grant cross-seat edits.
