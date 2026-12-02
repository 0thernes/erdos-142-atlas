AI-assisted working document, not peer-reviewed.
Prepared for the user by claude-sonnet-5-5 (delta update, reader "lab-other", prefix D2LO), 2026-12-01 PT.

# X2 · Delta reader "lab-other": shared lab, scripts and docs/research

Provenance of this delta run: the first edition of the dossier was written by claude-fable-5-2 sessions; after the Fable limit was reached the delta update runs under claude-opus-5-5 (triage, verification, merging, report, QA) with claude-sonnet-5-5 readers. This file is by a claude-sonnet-5-5 reader. Two of the programs I ran (`erdos142-opus-computation/delta_d2lo/ap4block_check.cpp`, `sat_check.cpp`) were written earlier on 2026-12-01 PT by an interrupted run of this same reader role (their headers say claude-fable-5-2); I reread their headers and design, ran them, and did not rewrite them. The dossier's public name is "Erdős #142 Research Dossier"; the other lanes' files call our lane "Opus" (see section 6).

Companion files (same folder `research_notes/Erdős 142 Opus research dossier/reconciled/`): `D2LO_map.csv` (84 rows), `D2LO_gaps.csv` (40), `D2LO_conflicts.csv` (9), `D2LO_nulls.csv` (12), `D2LO_imp.csv` (38). Own code and results: `erdos142-opus-computation/delta_d2lo/` (scripts `d2lo_*.py`, results in `results/`).

## 1. Scope and cut-off

Delta = commits BASE `d987d4dc2e` to CUT `ee93511a59` (2026-12-01 10:19 PT). Everything below was read at CUT with `git show`. Scope: `lab/` except `astra_*` and `tsotchke_fit*`, all of `scripts/`, and `docs/research/`. Work after CUT is out of scope; the working tree changed meanwhile and was not used. Never run: any other team's code. Never edited: any file outside our three folders. 130 further delta files (`lab/astra_*`, `lab/tsotchke_fit*`) belong to other readers.

## 2. Delta inventory (in scope: 198 files, 185 added, 13 modified, no deletions, 6.47 MB)

| Group | Files | Modified | Bytes | What it is |
|---|---:|---:|---:|---|
| `docs/research/` | 13 | 0 | 104,026 | Scientific review, provenance, ecosystem, replay notes, finding dispositions, one Lean file, Eshkol endpoint test |
| `lab/` top level | 14 | 2 | 117,494 | `analysis.py` and `dedupe.py` (modified), beta decay, experiments E1-E8, ratio note, MCode replay note, Lean doubling lemma, class errata |
| `lab/atlas_review_20261130/` | 28 | 0 | 165,042 | Certificates and checkers: cutoff 28, five-term cutoffs 7 and 25, cutoff-52 witnesses, SA block duals, coefficient tails, four Lean files |
| `lab/cutoff22-future/` | 10 | 0 | 3,645,450 | beta_4(22)=16/39 certificate (3.59 MB xz), generator, reader, native Lean reader, timings |
| `lab/cutoff23-26/` | 7 | 0 | 628,787 | Four certificates for beta_4=11/27, verifier, metadata |
| `lab/cutoff22-lower/` | 5 | 0 | 21,443 | Period-78 word, period search, Lean proof |
| `lab/cutoff22-23-55/` | 9 | 0 | 30,225 | Historical 23/55 bound, Lean replay, replays by Grok/Neon, gap-history lemma |
| `lab/comb042_replay/` | 7 | 0 | 39,486 | Exact quantum-walk controls for 20 extremal 3-AP-free sets (a variant) |
| `lab/witness211/`, `saturation_endpoints/`, `sparse_formal/`, `fixed_index_density/` | 4+2+2+1 | 0 | 38,641 | 43-site witness; saturation endpoint theorem; steps {1,3} formula; fixed-index density |
| `lab/out/` | 27 | 6 | 1,039,724 | Generated data and logs (dedupe.json 805 KB, results.json, experiments, entropy, MILP, three failed D=27 runs) |
| `lab/tests/` | 20 | 3 | 89,806 | Regression tests (dedupe, registry schema, manifests, papers, prefix dumps, formulas) |
| `scripts/` | 49 | 2 | 552,174 | `gen_tables.py` (225 KB, +671 lines), ~20 one-shot patch scripts, paper build and verification, audit drivers, novelty gate, Lean fence audit |

Sampling statement: every certificate, bound, exact value, ratio, formal statement and novelty or status claim in `lab/` and `docs/research/` was read and mapped. For `scripts/` I read purpose and constants of every file and the full text of the novelty gate, the errata applier, the D=27/39/51 patch scripts and the Lean fence audit; `build_white_paper.py`, `make_standard_docs.py`, `audit_inventory.py`, `Audit-Repo.ps1`, `audit-repo.sh`, `verify_academic_pack.py` and the 160 register rows added to `gen_tables.py` were read by headers, constants and grep (about 230 KB of code, not line by line). Large data (`dedupe.json`, `sa_N*.json`, `cutoff*.ap4.xz`) was read by structure, counts and, for the certificates, by running my own checker.

## 3. What the team presents as new (advances), and my test of each

Everything here concerns variants (bounded common difference D, short intervals, relaxations, formal bridges, saturation). None changes the unrestricted frontier: for k=3 the window `1/6 <= liminf log G_3 / log log N <= limsup <= 1/2` stays as in our report; k=4 and k>=5 bounds are untouched. Novelty claimed: none outright; every README says "worldwide priority unverified" and cites Raff-Zeilberger (RZ) 2009 or OEIS where relevant.

| ID | Seat (as the files show) | Statement (variant named) | Where | Kind | Evidence given | My check | Imp. |
|---|---|---|---|---|---|---|---:|
| A1 | Astra-style lane | Bounded difference, three terms: beta_3(D)=2/7 at D=27, 8/29 at 28, 10/37 at 29..36, 10/39 at 37..38, 3/13 at 39..51; D=52 in [14/65, 11/48] | `lab/BETA_DECAY.md`, `docs/research/SCIENTIFIC_REVIEW.md`, `lab/atlas_review_20261130/words-28-8-29.json` | density ladder | positive-prefix certificates, periodic words | Own enumeration reproduces D=27 (79,685 words, max score 30, first empty level 63) and D=28 (285,079 words, max 136, level counts); own merged-label closure max label 182 (D=29), 214 (D=37, 38), 136 (D=28); all periodic words pass; D=39 closure aborted for memory; necessary range checks for 39..52 pass | 5 |
| A2 | same | Four terms: beta_4(22)=16/39 (39 f<=16n+236, 236 sharp) and beta_4(23..26)=11/27 (27 f<=11n+166) | `lab/cutoff22-future`, `lab/cutoff23-26`, `lab/cutoff22-lower` | density | 1.13M-row and 4 more block certificates; period-78 and period-27 words; three readers | Own AP4BLOCK checker accepts all five certificates with identical visit and leaf counts (section 7); words verified; range checks vs OEIS A003003 pass | 4 |
| A3 | atlas-review lane | Five terms: beta_5(D)=16/25 for 7<=D<=24 (25 f<=16n+96); beta_5(25) in [5/9, 5/8] strictly below 16/25 (8 f<=5n+42) | `lab/atlas_review_20261130/k5-cutoff7.md`, `k5-cutoff25.md` | density | Python/C++ enumerations, Lean conditional theorems | Own enumeration: cutoff 25 gives exactly 1,017,956 words, max 42, empty level 103; cutoff 7 gives 6,110 histories, 6,174 edges, max label 96; r_5(94)=64 | 4 |
| A4 | Astra/Grok-style | Kernel theorem `maxCard 3 N = rothNumberNat N` for every N including 0 (translation bridge to Mathlib) | `docs/research/HistoricalFindings.lean` | formal | Lean 4.33.1 + pinned Mathlib harness | Mathematics is a one-line translation; Lean not replayed (needs another lane's harness); closes E142-G-1046 only after our replay | 3 |
| A5 | same lane | Fixed adjacent index: some j in {3..4096} has upper density >= 1/4094 for {N: r_j/r_{j+1} <= exp(-d (log N)^(1/12))}; liminf r_j/r_{j+1}=0 for that j, from Kelley-Meka and O'Bryant (refereed inputs) | `lab/fixed_index_density/README.md` | derived | pigeonhole; Lean with the analytic inputs as hypotheses | thresholds 65/513/4097 re-derived; our E142-X-212 already holds j<=4096, the density form is new to us | 3 |
| A6 | same lane | Cyclic Roth density: max density of cyclically triple-free periods p>=13 is 6/19 (period 19), conditional on two interval inequalities | `lab/atlas_review_20261130/CyclicDensity.lean` | derived | Lean + finite check | both inequalities hold in the range n<=25/27 (necessary only); Lean not replayed | 3 |
| A7 | Eshkol/Python | r_k(N) = N-1 for k<=N<2k-1, N-1 (odd k) or N-2 (even k) at N=2k-1, N for N<k | `lab/EXPERIMENTS_2026-11-30.md` E1, `docs/research/ECOSYSTEM.md` | exact | proof + 4 enumerated rows | Own brute force: 31 cases and the four ECOSYSTEM rows reproduced exactly (35,456 subsets) | 2 |
| A8 | same | Steps {1,3}: f(n)=ceil(4n/7) except f(5)=4; 7f<=4n+8 sharp | `lab/sparse_formal/` | exact | Lean + DP to 700 | Own DP agrees for all n<=700 | 2 |
| A9 | same | Saturation: for k>=4 every site is 2u-v for u,v in S; N<=s^2; odd s: N<=s(s-1)+1 | `lab/saturation_endpoints/` | exact | Lean + enumeration | Own enumerator: 8,765 maximal 4-AP-free sets (N<=20), 99 (k=5), 108 (k=6); minima and counts equal AS20; 0 violations | 2 |
| A10 | same | Pure linear round-two Sherali-Adams on 3-AP hypergraph: U(N)<N/2 iff N>=17; limit <= 0.47450945; first round 4N/7 | `docs/research/SCIENTIFIC_REVIEW.md`, `SA_BLOCKS.md` | relaxation | rational duals | arithmetic only; model not re-derived | 2 |
| A11 | same | Independence-polynomial tails; log-concavity fails at N=58, 59, 74 | `validated.json` | numerical | two C++ traversals | deficits recomputed from printed coefficients (-33,483; -90,448; 1,882); counts not recomputed | 2 |
| A12 | same | COMB-042 quantum walk step 40: Cantor set unique maximiser among 20 maximum 3-AP-free sets | `lab/comb042_replay/` | numerical | exact rationals, Lean | only A262347(40)=20, r_3(40)=15 confirmed | 1 |
| A13 | same | 43-site witness in [3,211] (Ergezer) re-verified | `lab/witness211/` | witness | Python + Lean | zero 3-APs, size 43, r_3(211)=43 | 1 |

Cheap independent checks that remain: D=39 label closure with a lean data structure (13 f_39<=3n+85); an exact LP for A10; kernel replay of A4 and A6.

## 4. Claim highlights (full list: `D2LO_map.csv`)

- Exact values of bounded-difference densities now stand as: k=3 through D=51 (3/13 on 39..51), k=4 through D=26 (16/39 at 22, 11/27 on 23..26), k=5 through D=24 (16/25 on 7..24). The abstract says "71 entries beyond Raff-Zeilberger"; arithmetic (51-17)+(26-8)+(24-5)=71 holds, but it counts cutoff indices, not independent exact values (section 6).
- The 8/27 plateau (D=19..26) has a second route to compare: Astra's 2/7 at D=27 is reproduced by my own enumeration; our E142-G-1011 and E142-G-1312 ("exact beta_3 at 27 open") are fixed.
- `lab/analysis.py` now reports the true witness length as period (was the reduced denominator): fixes E142-G-0034.
- `dedupe.json` at CUT still merges nothing (600 claims in, 600 out, 0 duplicates merged, idempotent true), so E142-G-0423 stands in the data.
- Ratio note states its dependence on the unrefereed Raghavan preprint and gives refereed-only thresholds (65, 513, 4097): half-fixes E142-G-0379/G-0399 (the register row B028 is outside this scope).

## 5. Status changes against our registers (94 gaps, 95 conflicts)

| Our ID | Our statement | Status after the delta | Evidence |
|---|---|---|---|
| E142-G-1011, E142-G-1312 | exact beta_3 at cutoff 27 open / only 2/7<=...<=517/1746 | fixed: beta_3(27)=2/7 | own enumeration 79,685 / 30 / 63; period-28 word passes 1..27 |
| E142-G-0034 | beta3.csv period column holds reduced denominators | fixed 2026-12-01 | `lab/analysis.py` diff; `beta3.csv` shows 4, 10, 12 for D=3, 9, 11; new test |
| E142-G-0628 | beta extension beyond D=18 needs more memory | fixed in substance (different method reaches D=51; raw method still fails at 27) | `lab/out/beta3_D27_attempts.md`; certificate ladder |
| E142-G-1046 | no bridge rothNumberNat N = maxCard 3 N | claimed fixed by `HistoricalFindings.lean`; not replayed by us | section 3, A4 |
| E142-G-1591, E142-G-1588 | no regression test for table consistency; vacuous verification | partly fixed: tests for period, doubling intervals, schema, empty/non-binary inputs rejected | `lab/tests/test_lab.py`, `test_grok_ladder_replay.py`, `test_registry_schema.py` |
| E142-G-0007 | dedupe misattributes seats | partly: toy-case tests; data still says seat Neon 4 for an engine AGENTS.md assigns to GLM | `lab/out/dedupe.json` meta |
| E142-G-0423 | dedupe fixed point without merging anything | open: duplicates_merged 0 at CUT | `dedupe.json` counts |
| E142-G-0037 | Salem-Spencer limit set misdescribed | partly: ATLAS text corrected by script, lab script/summary/test keep "two limits" | `lab/analysis.py`, `lab/tests/test_lab.py` 158-162 |
| E142-G-0422, E142-G-0748, E142-G-0739 | tables from literals; canonical lab depends on other folders; outputs overwritten | open and worse: +671 lines of literals, 20 patch scripts, apply_errata rewrites any text file | `scripts/gen_tables.py`, `scripts/apply_errata_2026-12-01.py` |
| E142-G-0033, E142-G-0384, E142-G-0376 | R-Z table extent misstated; published values shown as new | partly fixed: novelty gate encodes the right extents (k=3 D<=17, k=4 D<=8, k=5 D<=5, matches our E142-C-1183) and a "prior-art correction" convention; the gate's citation test is weak | `scripts/novelty_gate.py` |
| E142-G-0006 | run log says done for crashed runs | open: `beta_extension.log` still says done; FIELD_AUDIT accepts it | `lab/out/beta_extension.log` |
| E142-G-0756 | correlated verification | partly: more implementations, mostly one lane and one algorithm; my own checker is the lane-independent one | section 7 |
| E142-G-0379, E142-G-0399 | B028 hides the preprint dependence | lab note fixed, register row not in scope | `lab/RATIO_NOTE.md` |
| E142-G-0439 | saturation labelled new though Larsson's | partly: Csajbók-Nagy cited; Larsson (CANT 2009) not | `docs/research/RESEARCH_PROVENANCE.md`, `lab/saturation_endpoints/README.md` |
| E142-G-0086 | module headers claim zero Classical.choice | not addressed here | - |
| E142-G-1753, E142-G-1515 | state identity; D=14..16 | stay fixed (D=19 state count 14,273,328 reused) | `HISTORICAL_REPLAY.md` |
| E142-X-212 | refereed-only ratio threshold j<=4096 | confirmed and extended to a density statement | `lab/fixed_index_density/README.md` |

Findings about our own files, raised by the delta and checked by me: tag `hexagon:2610.00151v1` in note 06 and ledger row E142-C-0309 collides with an unrelated arXiv id (confirmed: that abstract is a cs.CR paper); `old.renyi.hu/~szemered/pub.html` returns HTTP 404 (confirmed); GR72 (our dossier was untracked) is no longer true (committed by other agents).

## 6. Errors, overclaims and process findings (my findings; one gap row each in `D2LO_gaps.csv`)

1. **Two Claude lanes conflated** (error). `docs/research/RESEARCH_PROVENANCE.md` credits the computation bundle `erdos142-opus-computation` (r_3 to 152, r_4 to 109, r_5 to 107) to the "FO-prefixed seat via Antigravity". Its own README says it was produced by the Opus computational-experiments agent of our lane. `coverage.csv` and `build_white_paper.py` use "Fable/Opus" for both.
2. **No-op erratum** (bug). `scripts/apply_errata_2026-12-01.py`: `WRONG_27_11 == RIGHT_27_11 == "5,559,060,566,555,523"`. Python: `27**11 = 5559060566555523`, so the number is right but the script cannot correct anything; it also rewrites every text file under the root.
3. **Self-contradicting log** (error). `lab/out/beta3_D27_attempts.md` says the 2/7..384/1321 interval "stands" and then that 2/7 was proved. EXPERIMENTS E5 and `summary.md` are stale in the same way.
4. **Stale upper bound at 52** (issue). `cutoff52-witness.json` and register row RVB01 give the upper bound 3/13 and width 1/65; the certified bound is 11/48 (width 43/3120; checked arithmetic).
5. **"71 entries"** (issue): counts indices; k=5 D=6 and D=7.. pre-exist in MCode and Neon files; D=25 is a bound.
6. **Dispositions table** (concern): 34 of 34 "fixed" although 379 open rows were read.
7. **Novelty gate hole**: one token such as "raff" clears any claim; baseline hides old violations.
8. **Twin sets** (issue): three different objects (ILP with cross-midpoint rule; equal sizes; balanced packing, 11 vs 14 at N=16) share a name.
9. **Dedupe data** (hole): merges nothing; engine attributed to Neon 4 in `meta`.
10. **Privacy and licence** (concern): the repository owner's full name and handle in copyright headers, an AUTHOR constant and an Owner line (not copied here); an absolute local path in `lab/out/beta3_D19.err`; the licence table lists OEIS-derived files only for `cross_model_audit/oeis_downloads` although OEIS b-files also sit in `erdos142-opus-computation/data/oeis`, `opus-dossier/data` and `delta_d2*/oeis`; the repository is declared Apache-2.0 while our files were committed by other agents under the owner's account.
11. **Label inflation**: HISTORICAL_REPLAY labels "14 tests passed" as `verified`; replays that the same lane writes and runs are counted as three-fold independence; Lean theorems for cutoffs 28, 5-term and 22 are conditional on finite hypotheses that native programs discharge.
12. **Time stamps**: commit author dates are in mixed zones (12-01 18:18 for CUT which is 10:19 PT); RESEARCH_PROVENANCE uses a "Manila briefing".
13. **Date-order and Lean toolchains**: `HistoricalFindings.lean` (Lean 4.33.1, other lane's harness) versus the other new Lean files (4.35.0).

## 7. Own checks (all exact; code in `erdos142-opus-computation/delta_d2lo/`; results in `results/`)

| ID | What | Result |
|---|---|---|
| C-AP4 | `ap4block_check` (own state formulation, strict-positive-prefix induction on the AP4BLOCK format) on the team's five decompressed certificates | ACCEPTED: D=22 `1,130,075` rows, `811,806,470` visits, `1,654,840` leaves, max 236, max label 190 (33 s); D=23 154,591 / 1,072,566,147 / 187,904; D=24 12,079 / 783,566,363 / 14,428; D=25 1,986 / 702,973,950 / 2,123; D=26 291 / 687,207,046 / 384; max 166. Raw sha256 of all five equals the README and `certificates.json` |
| C-PFX | own unmerged strict-prefix enumeration | k=3 D=27: 79,685 words, max 30, empty level 63; D=28: 285,079, max 136, empty level 69; k=5 D=25: 1,017,956, max 42, empty level 103 |
| C-PFX2 | own merged-history label closure | k=5 D=7: 6,110 histories, 6,174 edges, max 96; k=3 D=27 max 30; D=28 max 136; D=29 max 182; D=37 and 38 max 214 (all closed) |
| C-WIT | cyclic witnesses | nine words pass all steps below the stated limit and fail at the stated step (52, 65, 29, 28, 27 for k=3; 25 and 27 for k=5; 27 and 23 for k=4 incl. the 78-bit word with 32 ones) |
| C-RANGE | necessary finite-range checks against OEIS A003002/3/4 (f_{k,D}(n)=r_k(n) for n<=(k-1)D+1) | all 17 stated inequalities pass; equality cases n=14, 41, 34, 19, 94 |
| C-SAT | own maximal-set enumerator | 8,765 / 99 / 108 sets, minima and counts equal AS20, 0 violations |
| C-OPP, C-ECO | brute force of r_k(N) near N=2k-1 | 31 cases match the theorem; four ECOSYSTEM rows reproduced |
| C-13 | DP for steps {1,3} | formula holds for n<=700 |
| C-FIT, C-DBL, C-LADDER | regressions, doubling intervals, drops | all numbers in `BETA_DECAY.md` reproduced; 13 strict drops |
| C-RATX, C-CONST | ratio crossover; constants | log N = 2.0995e9; 2.219010, 2.220039, 2.665303 |
| C-SORRY | sorry tokens, comments stripped | our `FV142BridgeA` 1, `FV142Variants` 7, `FV142BridgeB` 0, `lean/Erdos142Patched.lean` 1 |
| failed | D=39 merged closure | aborted above 5 GB; no result. `ap4block_check --selftest` stopped after 212 CPU s |

Limit of these checks: C-AP4 relies on the correctness of my own checker (I reread its design header; matching every count of the team's separate generator, reader and Lean reader is strong but not a proof of its logic), and the Lean files, the Eshkol programs, the LP duals and the quantum-walk numbers were not run.

## 8. The team's own open issues (kept; see `D2LO_gaps.csv` rows 1-14)

D=52 exact value; beta_5(25); beta_4 at 27; r_3(212) in {43, 44} (MILP: dual bound 44, incumbent 37); no proof term from certificate bytes to the Lean hypotheses (cutoff 22); conditional Lean theorems (28, five-term); three undecided periods at k=4 D=22 (88, 93, 95); priority of every finite cutoff result; recurrence of log-concavity failures; the exact fixed index j; SA second-round limit; saturation exponent gap at k=4; H_5 bounds; the invisibility of the asymptotic constant at N<=1e15.

## 9. Process and meta notes

- Nothing in this scope names DeepSeek, Qwen, Kimi or another open-weight model; the only open-weight lane named is GLM 5.3 Abliterated Max (OpenCode Go), in the AI disclosure of `scripts/finalize_white_paper.py` and in the provenance text. Null row recorded.
- The delta reads as a continuing live repository: files cite later revisions (`7282a08`, `104dee4`) and status words change within a day; counts such as 66 versus 69 passing standard items depend on the revision.
- A stray duplicate of my five CSVs was created by a path mistake in a folder named `z` on the scratch drive (outside the project); the shell blocked its removal. It holds nothing that is not in this folder and can be deleted by the user.
- Time spent on checks stayed within the limits: no check exceeded 2 GB except the aborted D=39 run (stopped by me).
