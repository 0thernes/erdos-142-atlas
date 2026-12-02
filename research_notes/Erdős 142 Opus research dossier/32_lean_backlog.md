AI-assisted working document, not peer-reviewed.

Prepared for the user by claude-sonnet-5-5 (repo campaign, Lean backlog builder), 2026-12-01 PT.

# 32 · The Lean backlog: everything in this repository that can and should have a Lean statement, proof, test or challenge

Companion files in this folder: `reconciled/LB_backlog.csv` (159 rows) and `reconciled/LB_backlog_map.csv` (1461 source rows mapped to backlog rows). Scratch Lean files are `LBSketches.lean`, `LBSketches2.lean` and `LBTamper.lean` (Section 3.4). Nothing outside the notes folder and the scratchpad was changed.

## 0. Scope, provenance and what was actually run

- **Commit worked from:** `c2aa10bf7735549c4288f9a298005f264be1a764` (`git rev-parse HEAD` at the start of this pass). Other teams commit every few minutes; the working tree already had uncommitted changes under `white-paper/` and `erdos142-opus-computation/delta_d2*`, which this pass did not read.
- **Sources read:** the claims ledger `93_claims_ledger.csv` (1,719 rows, read with the `csv` module; the six types VALUE, DENSITY, BOUND, FORMAL, COMPUTE, CONSTRUCT hold 782 rows; every one of the 782 was read: VALUE, DENSITY and FORMAL statements at 230 characters, COMPUTE and CONSTRUCT at 260, BOUND at 95 characters plus the dedup key), `FINDINGS.tsv` (553 rows, all read at 150 characters per row), `BOUND_ZOO.csv` (126 rows, all read) and the declaration names of the tracked `.lean` files (76 files, 623 `theorem`/`lemma` declarations by line count). Notes 22 (D1-D7), 23 (inferences D1-D8) and 25 (sections 3 and 4) were read in the cited sections; notes 24, 26a, 26b, 27, C1 and 97 were read by section headings and through the ledger rows imported from them, not line by line.
- **Delta-update files:** `X2_*.md`, `28_delta_verification.md`, `reconciled/D2*` and `DV*` did not exist when this pass started; some have appeared since, and none was read or edited.
- **Lean receipts relied on (Mathlib-dependent files):** toolchain `leanprover/lean4:v4.33.1`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, formal-conjectures `72c0a4648ab62d881b1d133312509813a348d6fd`; the 17 compiled receipts of the trusted-environment replay (`results.txt`, `expect.txt`, `ENV.txt`, `SOURCES.sha256` in the scratchpad replay folder) (16 files with `rc=0`; `opus-dossier/lean/TamperMustFail.lean` with `rc=1` as intended). Receipts cover 17 of the 19 files listed in the current `grok-dossier/lean-ci/run_all.sh`; `GrokU.lean` and `GrokChallenges.lean` have no receipt and were not elaborated.
- **Core-only builds I ran myself, in an exported snapshot** (`git archive c2aa10b` of `lean/`, `neon4-dossier/lean/`, `grok-dossier/lean-core/` and `lab/`, Lean 4.35.0, no Mathlib): `lake build` in `lean/` finished successfully (29 jobs, covering `Erdos142Patched`, `IntervalMaximum`, `CutoffDensity`, `CutoffWindow`, `SaturationEndpoints`, `CertificateGap`, `GapHistory`, `Cutoff22Induction`, `BlockInduction`, `Compression`, `Cutoff23Plateau`, `Witness211`, `Period78`, `FiniteFrontier`, `VerifyFiniteAxioms`); `lake build` in `neon4-dossier/lean/` finished successfully (13 jobs); the results of the remaining core-only files are in Section 3.3.
- **New elaboration for this pass:** `LBSketches.lean`, `LBSketches2.lean`, `LBTamper.lean` were compiled once each through `lean_elab.ps1` under the machine-wide Mathlib lock (same toolchain and Mathlib as above). Results: Section 3.4.

## 1. Method

**Row.** One backlog row is one Lean target (a statement, a family of statements proved by one method, or one piece of infrastructure), not one ledger row. Every source row maps to at least one backlog row (`LB_backlog_map.csv`); rows with no mathematical statement of their own go to documentary buckets (`LB-X1xx`, `LB-X301`) and are counted separately.

**Levels.**

| level | meaning | typical method |
|---|---|---|
| L0 | already in Lean somewhere in this repository or upstream; the row says where and whether it elaborates | cite; re-state as a challenge |
| L1 | decidable by kernel computation (a tiny finite fact) | `decide`, `decide +kernel`, `norm_num` |
| L2 | certificate-checkable: a checker proved correct once, then data | reflection-style checker, witness plus LRAT/DRAT, closed-history certificates |
| L3 | Mathlib-level lemma: short or medium proof from library results | `simp`, `Real.log_lt_log`, `Finset` splitting, Fekete |
| L4 | research-level: state it precisely; prove only a conditional version with the deep input as an explicit hypothesis | `def KMBound : Prop` as hypothesis |
| L5 | not a mathematical statement (documentary, provenance, tooling) | no Lean |

**Value (1-5).** 5 = a headline fact of the dossier or an erratum that prevents a real error; 4 = a load-bearing lemma, a named exact value, or an erratum with a concrete finite witness; 3 = a supporting fact or a cheap guard against a known slip; 2 = background or analogue; 1 = peripheral. **Effort:** S = days or less, M = a week or two of focused work, L = a project (new infrastructure or a certificate that does not fit the kernel).

**Definition of the object used in all sketches** (so that every statement is about the same `r_k`): `HasAP A k := exists a d, 0 < d and forall i < k, a + i*d in A`; `rO k N` is the maximum cardinality of a subset of `Icc 1 N` with no `HasAP`; `rd` is a decidable twin used only for `decide`; `BDFreeS k T S` forbids k-term progressions with step in the finset `T`; `cycFreeK k D p R` is the cyclic-word version used by every periodic witness. The one-line convention check against formal-conjectures is LB-E004 and LB-F003. The sketches deliberately avoid an `answer := sorry` slot (LB-E003).

## 2. Counts

**Backlog rows: 159** (155 curated rows plus 4 residual buckets).

| level | all rows | curated rows | share of curated |
|---|---|---|---|
| L0 | 38 | 38 | 25% |
| L1 | 16 | 16 | 10% |
| L2 | 38 | 38 | 25% |
| L3 | 27 | 27 | 17% |
| L4 | 25 | 25 | 16% |
| L5 | 15 | 11 | 7% |

| value | rows | | effort | rows |
|---|---|---|---|---|
| 5 | 22 | | S | 69 |
| 4 | 37 | | M | 61 |
| 3 | 54 | | L | 25 |
| 2 | 32 | |  |  |
| 1 | 10 | |  |  |

| group | prefix | rows | what it holds |
|---|---|---|---|
| E | LB-E | 34 | errata, traps, counterexamples, negative results |
| V | LB-V | 24 | exact values and tables |
| D | LB-D | 22 | bounded-difference densities and the window-graph machinery |
| L | LB-L | 17 | derived lemmas and exclusion theorems |
| F | LB-F | 16 | formal statements, bridges, Mathlib and upstream Lean |
| C | LB-C | 13 | constructions and constants |
| B | LB-B | 9 | upper-bound landscape (hypotheses) |
| A | LB-A | 12 | analogues and side results |
| T | LB-T | 8 | infrastructure, tests, challenges |
| X | LB-X | 4 | residual buckets |

### 2.1 How many rows each source gave

`mapped` = rows that reached a curated backlog row; `bucket` = rows with no statement of their own (documentary).

| source | rows | mapped | bucket |
|---|---|---|---|
| ledger type VALUE | 83 | 79 | 4 |
| ledger type DENSITY | 31 | 31 | 0 |
| ledger type BOUND | 372 | 365 | 7 |
| ledger type FORMAL | 93 | 90 | 3 |
| ledger type COMPUTE | 123 | 121 | 2 |
| ledger type CONSTRUCT | 80 | 79 | 1 |
| **ledger, six types** | **782** | **765** | **17** |
| `FINDINGS.tsv` | 553 | 414 | 139 |
| `BOUND_ZOO.csv` | 126 | 126 | 0 |

Notes 22, 23, 24, 25, 26a, 26b, 27, C1 and 97 gave derived lemmas, errata and walls that are cited by the rows in `source_refs` as `N:<note>` tokens (number of citing rows: 22: 1, 23: 7, 24: 5, 25: 10, 26a: 5, 26b: 6, 27: 2, C1: 6, 97: 6). Their content is also reached through the ledger rows that were imported from them.

Existing Lean in the repository: 76 tracked `.lean` files (623 `theorem`/`lemma` declarations by line count); 38 backlog rows are level L0 because a file already states and proves their content. The remaining 117 curated rows are not in Lean, or only in part (the `already_formalized_where` column says which parts).

Best level reached by the source rows themselves (a source row counts at the lowest-numbered level among the backlog rows it maps to, so "L0" means its group has formal content, not that the row text is itself formalized): ledger six types: L0 132, L1 37, L2 173, L3 122, L4 279, L5 39.

## 3. What already exists in Lean, and whether it elaborates

### 3.1 Mathlib-dependent files (receipts, Lean 4.33.1, Mathlib 0df444a)

| file | receipt | note |
|---|---|---|
| `opus-dossier/lean/Opus142Vacuity.lean` | rc=0, 0 sorry | LB-E003 |
| `opus-dossier/lean/Opus142Bridge.lean` | rc=0, 0 sorry | LB-F002 |
| `opus-dossier/lean/Opus142Variants.lean` | rc=0, 0 sorry | LB-F009 |
| `opus-dossier/lean/TamperMustFail.lean` | rc=1, one error (type mismatch), as intended | LB-T004 |
| `erdos142-opus-computation/lean_drafts/FV142BridgeB.lean` | rc=0, 0 sorry | LB-E004, LB-F002, LB-F003 |
| `erdos142-opus-computation/lean_drafts/FV142BridgeA.lean` | rc=0, 1 sorry warning, 2 theorems use sorryAx | LB-F001 (conflict with Grok A3) |
| `erdos142-opus-computation/lean_drafts/FV142Variants.lean` | rc=0, 7 sorry warnings, 1 theorem uses sorryAx | LB-F009, LB-L010 |
| `lab/sparse_formal/FormulaAudit.lean` | rc=0, 0 sorry | LB-E013, LB-E025 |
| `neon4-dossier/upstream-proposal/FormalConjectures142Patch.lean` | rc=0, 0 sorry | LB-E025 |
| `grok-dossier/lean-ci/proofs/GrokStatements.lean` | rc=0, 0 sorry | LB-D001, LB-D021 |
| `grok-dossier/lean-ci/proofs/GrokFV142A3.lean` | rc=0, 0 sorry | LB-F001, LB-L003 |
| `grok-dossier/lean-ci/proofs/GrokFV142Variants.lean` | rc=0, 0 sorry | LB-L010 |
| `grok-dossier/lean-ci/proofs/GrokSandwichLower.lean` | rc=0, 0 sorry | LB-D021 |
| `grok-dossier/lean-ci/proofs/GrokCor59.lean` | rc=0, 0 sorry | LB-L004 |
| `grok-dossier/lean-ci/proofs/GrokThm55.lean` | rc=0, 0 sorry | LB-D021 |
| `grok-dossier/lean-ci/proofs/GrokFixedIndex.lean` | rc=0, 0 sorry | LB-L004 |
| `docs/research/HistoricalFindings.lean` | rc=0, 0 sorry | LB-E013, LB-F004 |

Not elaborated (no receipt): `grok-dossier/lean-ci/proofs/GrokU.lean`, `GrokChallenges.lean`, `lab/astra_heisenberg/OddCoordinates.lean` (imports `Mathlib.Tactic.Ring`), the three `opus-dossier/sources/openai_*.lean` captures and `lean__ComparatorChallenges__ErdosReciprocal.lean` (different toolchain, Lean 4.34.1 and Mathlib `d13f23b`).

### 3.2 Core-only projects built in the snapshot (Lean 4.35.0)

`lean/` (`lake build`, 29 jobs, success), `neon4-dossier/lean/` (`lake build`, 13 jobs, success). Axioms printed by `VerifyAxioms`-style blocks inside `lean/` list at most `[propext, Classical.choice, Quot.sound]`; the finite files print `[propext, Quot.sound]` or no axioms.

### 3.3 Remaining core-only files (compiled one by one in the snapshot)

| file (snapshot of the commit, Lean 4.35.0, core only) | result |
|---|---|
| `lab/atlas_review_20261130/StrictPrefix28.lean`, `FiveTermCutoffs.lean`, `CyclicDensity.lean` | `rc=0`, 0 errors, 0 sorry |
| `lab/astra_heisenberg/FiveTerm.lean`, `CosetRelaxation.lean`, `FiveTermIncrements.lean`, `CosetCounterexample.lean` | `rc=0`, 0 errors, 0 sorry |
| `lab/sparse_formal/LocalWindows.lean`, `OneThreeDensity.lean` | `rc=0`, 0 errors, 0 sorry |
| `lab/comb042_replay/ReturnCone.lean` | `rc=0` |
| `lab/comb042_replay/WalkRankings.lean` | `rc=0` only when run from the repository root with `-DwarningAsError=true` (as `README.md` and CI do); run from its own folder it fails with "cannot compute parent directory" because `include_str` resolves the TSV relative to the working directory: a documentation trap (not a Lean defect) |
| `grok-dossier/tsotchke-lab/moonlab/RosenbergAP3.lean` | `rc=0`; axioms `[propext]` / `[propext, Quot.sound]` |
| `grok-dossier/lean-core/GrokFinite.lean` | `rc=0`, 0 errors, 0 sorry (70 theorem lines, takes about two minutes) |
| `grok-dossier/lean-core/TamperMustFail.lean` | `rc=1`, one error, as intended |

Not rebuilt: `lab/astra_heisenberg/OddCoordinates.lean` (needs Mathlib), `lab/cutoff22-23-55/Cutoff22Replay.lean` and `lab/cutoff22-future/ReplayBlocks.lean` (executables with no theorems), `lean/Debug.lean`, `lean/VerifyAxioms.lean`, `neon4-dossier/lean/VerifyAxioms.lean` (axiom printers).

### 3.4 The sketch files of this pass (Mathlib 0df444a)

| file | outcome (Lean 4.33.1, Mathlib 0df444a) | meaning |
|---|---|---|
| `LBSketches.lean` | `rc=0`, 0 errors, 40 `sorry` warnings, 56 s | every statement type-checks; the `sorry`-free theorems (E001, E002, E003, E005, E006, E007, V003 small cases, D002, D004, D005, D006 lower halves, L006, E013 (declared as `LB_L011_equiv_pos`, earlier numbering), C001 chain and one-cell identity) are proved by `decide +kernel`, `norm_num`, `linear_combination` or a one-line Mathlib lemma |
| `LBTamper.lean` | `rc=1`, exactly 4 errors at lines 10-13 | the four deliberately false examples are rejected, as intended |
| `LBSketches2.lean` | `rc=1`, 1 error, 5 `sorry` warnings, 27 s | the one error is the probe `Std.Tactic.BVDecide.LRAT.Formula`, which does not exist; the same file shows that `Std.Tactic.BVDecide.Reflect.verifyCert : Std.Sat.CNF Nat -> String -> Bool`, `Std.Sat.CNF` and `Std.Tactic.BVDecide.LRAT.parseLRATProof : ByteArray -> Except String (Array ...)` do exist (the in-core LRAT route of LB-T001); the sorry-free theorems F016 (`0 < log (log N)` for `N >= 3`), the Lemma G off-by-one instance, E011, E016 (two), E019 (27^11), V016 (534 S-units) and D012 (6/19 - 8/27 = 10/513) elaborate |

Names confirmed to exist by `#check` or by use in an elaborated proof: `rothNumberNat`, `Behrend.roth_lower_bound` (`N * exp (-4 * sqrt (log N)) <= rothNumberNat N`), `ThreeAPFree`, `addRothNumber_Ico`, `IsEquivalent.eventually_pos` (statement: `u ~[l] v -> (forall^f 0 < v) -> forall^f 0 < u`), `Nat.clog` (and `decide` evaluates `Nat.clog 2 k` for the twelve threshold values), `Real.sqrt_lt_sqrt`, `ZMod.natCast_self`, `Real.log_lt_log`, `Real.log_pow`, `Real.log_nonneg`, `Real.log_pos`, `Real.lt_log_iff_exp_lt`, `Real.exp_one_lt_d9`, `Asymptotics.IsEquivalent.refl`, `Std.Sat.CNF`, `Std.Tactic.BVDecide.Reflect.verifyCert`. **Could not confirm (not tried or failed):** `Std.Tactic.BVDecide.LRAT.Formula` (does not exist), `isEquivalent_iff_tendsto_div_nhds_one`, `Subadditive.tendsto_lim` (the GrokStatements proof uses a Fekete-style `Subadditive` lemma; exact name not rechecked), the Mathlib status of a cap-set theorem and of a sum-free-set maximum (not searched in this pass).

The status of each top-40 row below is read from these logs. The failed probe is a `#check` line that belongs to no sketch row; it is the finding for LB-T001.

## 4. The 40 highest-value rows with Lean statement sketches

Selection rule: all 22 rows of value 5, then 18 rows of value 4 chosen for leverage (an erratum with a finite witness, a lemma that other rows depend on, or a bridge). Each sketch is the text of `LBSketches.lean` / `LBSketches2.lean` for that row where one exists; rows that are external or purely infrastructural carry a sketch in prose. The "Elab" field is read from the compiler log of this pass, never assumed.

| # | id | title | level | val | eff | Elab |
|---|---|---|---|---|---|---|
| 1 | LB-E001 | Submultiplicativity r_3(ab) <= r_3(a) r_3(b) fails at N = 9 | L1 | 5 | S | elaborates, sorry-free |
| 2 | LB-E002 | GGK Theorem 4.18 as stated is false (4, 5, 6 in base 5) | L1 | 5 | S | definitions only; elaborates, sorry-free |
| 3 | LB-E003 | erdos_142 is closed by answer := r (vacuity) and lacks 3 <= k | L0 | 5 | S | elaborates, sorry-free |
| 4 | LB-E004 | Conventions for degenerate k clash: maxCard 1 N = N versus extremalNumber 1 N = 0 | L0 | 5 | S | sketch (sorry) |
| 5 | LB-V001 | r_3(N) for N <= 211: upper-bound certificates and lower-bound witnesses | L2 | 5 | L | sketch (sorry) |
| 6 | LB-V003 | Szekeres equality r_3((3^t+1)/2) = 2^t for t <= 5 and the general lower bound | L2 | 5 | M | elaborates, sorry-free; sketch (sorry) |
| 7 | LB-D001 | Bounded-difference framework: BDFree, f_{k,D}, beta_{k,D}, subadditivity and the window-graph invariants | L0 | 5 | M | sketch (sorry) |
| 8 | LB-D002 | beta_3(D) = 6/19 for D = 13..18 (period-19 word 0000000101001100101) | L2 | 5 | M | elaborates, sorry-free; sketch (sorry) |
| 9 | LB-D004 | beta_3(D) = 8/27 for D = 19..26 | L2 | 5 | L | elaborates, sorry-free; sketch (sorry) |
| 10 | LB-D005 | The exact cutoff ladder beyond the plateau: beta_3(27) = 2/7, beta_3(28) = 8/29, 10/37 on 29..36, 10/39 on 37. | L0 | 5 | M | elaborates, sorry-free; sketch (sorry) |
| 11 | LB-D006 | beta_3(D) = 3/13 for D = 39..51 and the strict drop at 52 | L2 | 5 | L | elaborates, sorry-free; sketch (sorry) |
| 12 | LB-D007 | beta_4(22) = 16/39 (period-78 word, 39 f(n) <= 16n + 236, intercept 236 sharp) | L0 | 5 | M | sketch (sorry) |
| 13 | LB-L001 | Structure of r_k: monotone, increments in {0,1}, subadditive, 1-Lipschitz, covering bound | L3 | 5 | S | sketch (sorry) |
| 14 | LB-L003 | Dyadic criterion for #3: Erdos #3(k) iff sum_m r_k(2^m)/2^m < infinity; hence #3 => r_k = o(N/log N) | L0 | 5 | M | definitions only; sketch (sorry) |
| 15 | LB-L004 | Weak ratio theorem: some fixed j <= J has liminf r_j/r_{j+1} = 0; pointwise and density forms | L0 | 5 | M | definitions only; sketch (sorry) |
| 16 | LB-F001 | Bridge A: formal-conjectures erdos_3 statement implies erdos_142.variants.lower for every k > 1 (block gluing) | L0 | 5 | S | sketch (sorry) |
| 17 | LB-F002 | Bridge B: OpenAI QuantitativeDensityTheorem implies erdos_142.variants.lower for every k > 1 | L0 | 5 | S | sketch (sorry) |
| 18 | LB-F006 | OpenAI Lean library: QuantitativeDensityTheorem (exp(-c(log log N)^(1+eta)) for all k >= 3) and Erdos #3 are k | L0 | 5 | L | no Lean text (external or prose) |
| 19 | LB-F007 | OpenAI Theorem 1.1 (paper-only): r_k(N) <= C_k N exp(-c_k (log N)^(eps_k)) for each fixed k >= 3 | L4 | 5 | M | definitions only; sketch (sorry) |
| 20 | LB-F013 | Strjker and 555tery Lean artefacts: the constant improvement 2 sqrt(ln(250/73)) = 2.219010 (Lean) and 2.219927 | L0 | 5 | L | sketch (sorry) |
| 21 | LB-T001 | UNSAT-certificate checker in Lean (enabling infrastructure for every upper-bound exact value) | L2 | 5 | L | definitions only; sketch (sorry) |
| 22 | LB-T003 | Certificate checker for affine density bounds p f(n) <= q n + C (closed history sets, potentials) | L0 | 5 | L | definitions only; sketch (sorry) |
| 23 | LB-E005 | Opposite regime: r_k(N) = N - 1 is false at N = 2k - 1 for even k | L1 | 4 | S | elaborates, sorry-free; sketch (sorry) |
| 24 | LB-E007 | The interval maximum is not bounded by N times the limiting density (AAR1) | L1 | 4 | S | elaborates, sorry-free |
| 25 | LB-E008 | Table errata: r_3(100) = 27 (not 30), r_3(150) = 35, "no one knows r_3(150)" | L2 | 4 | M | sketch (sorry) |
| 26 | LB-E013 | Equivalence ~ permits eventual zeros: a candidate asymptotic to r_k is eventually positive | L0 | 4 | S | elaborates, sorry-free |
| 27 | LB-V002 | r_3(212) is 43 or 44 (the unit-gap open case) | L4 | 4 | L | sketch (sorry) |
| 28 | LB-V004 | Frontier exact values r_4(142) = 58, r_5(115) = 67, r_6(147) = 95 and r_5(116) = 68 (draft) | L2 | 4 | L | sketch (sorry) |
| 29 | LB-V005 | Pegg's conjecture a(2^k) = (3^k+1)/2 is false: a 128-element 3-AP-free set in [1,1093] | L2 | 4 | S | sketch (sorry) |
| 30 | LB-D003 | Roth escape at D = 12: the 56/177 maximiser contains a step-13 triple | L2 | 4 | M | sketch (sorry) |
| 31 | LB-D011 | Steps {1,3}: maximum ceil(4n/7) for every n except n = 5, sharp constant 8, limit 4/7 | L0 | 4 | S | sketch (sorry) |
| 32 | LB-L002 | Lemma G: r_{k+1}(N) >= r_k(M) + r_{k+1}(L) for M + 2L <= N + 1; additive gap and the dichotomy | L3 | 4 | M | elaborates, sorry-free; sketch (sorry) |
| 33 | LB-L005 | Threshold rule and table: r_3 = o(r_k) once ceil(log2 k) > 1/theta; least k for each upper-bound exponent | L3 | 4 | M | sketch (sorry) |
| 34 | LB-L006 | Exact threshold arithmetic: clog 2 k at k = 64, 65, 128, 129, 256, 257, 512, 513, 2048, 2049, 4096, 4097 | L1 | 4 | S | elaborates, sorry-free |
| 35 | LB-L010 | Exclusion theorems: no power law, no polylog, no stretched exponential outside [1/12,1/2], no log-power for k  | L0 | 4 | M | sketch (sorry) |
| 36 | LB-F003 | maxCard k N = extremalNumber k N for k >= 2 (formal-conjectures vs OpenAI definitions) | L0 | 4 | S | sketch (sorry) |
| 37 | LB-F004 | FC three-term maximum equals Mathlib rothNumberNat for every natural N (including 0) | L0 | 4 | S | sketch (sorry) |
| 38 | LB-F005 | Sharpen Mathlib Behrend.roth_lower_bound from constant 4 to 2 sqrt(2 ln 2) (and then EHPS 2 sqrt(ln(24/7))) | L3 | 4 | L | sketch (sorry) |
| 39 | LB-C001 | Ordering of the k = 3 lower-bound constants: 555tery < Strjker < EHPS < Behrend (natural logs) | L3 | 4 | S | elaborates, sorry-free |
| 40 | LB-B001 | Raghavan hypothesis and the G_3 window: 1/6 <= liminf log G_3/loglog N <= limsup <= 1/2 | L4 | 4 | M | definitions only; sketch (sorry) |

### 1. LB-E001  Submultiplicativity r_3(ab) <= r_3(a) r_3(b) fails at N = 9

*Level L1, value 5, effort S.* r_3(9) = 5 > 4 = r_3(3)^2; the "obvious" multiplicative upper bound is false and small-N inductions need a minimum-sample policy.

```lean
theorem LB_E001_submult_fails : rd 3 3 = 2 ∧ rd 3 9 = 5 ∧ rd 3 3 * rd 3 3 < rd 3 9 := by
  decide +kernel

```

*Elab (this pass):* elaborates, sorry-free.

*Proof method:* decide +kernel on 2^9 subsets (kernel only).

*Already in Lean:* none (GrokFinite has r3_1..r3_12 but not this comparison).

*Note:* LBSketches (Lean 4.33.1, Mathlib 0df444a): elaborates, sorry-free.

### 2. LB-E002  GGK Theorem 4.18 as stated is false (4, 5, 6 in base 5)

*Level L1, value 5, effort S.* A_(d,s,k) u A_(d,s+1,k,C) with the non-zero-digit condition C on the OUTER level is not 3-AP-free: d=1,k=2, base 5, 5=(0,1) level 1, 4=(-1,1) and 6=(1,1) level 2 non-zero digits. The proof and p.42 use C on the inner level.

```lean
def val5 (v : ℤ × ℤ) : ℤ := v.1 + 5 * v.2

def sqnorm (v : ℤ × ℤ) : ℤ := v.1 ^ 2 + v.2 ^ 2

def allNonzero (v : ℤ × ℤ) : Prop := v.1 ≠ 0 ∧ v.2 ≠ 0

theorem LB_E002_ggk418_counterexample :
    val5 (-1, 1) = 4 ∧ val5 (0, 1) = 5 ∧ val5 (1, 1) = 6 ∧
    sqnorm (0, 1) = 1 ∧ sqnorm (-1, 1) = 2 ∧ sqnorm (1, 1) = 2 ∧
    allNonzero (-1, 1) ∧ allNonzero (1, 1) ∧ (4 : ℤ) + 6 = 2 * 5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | decide | norm_num [val5, sqnorm, allNonzero]

```

*Elab (this pass):* definitions only; elaborates, sorry-free.

*Proof method:* decide / norm_num; later a Finset-level definition of A_(d,s,k) with the inner-C version proved 3-AP-free (L3).

*Depends on:* LB-L008.

*Note:* The GGK sets themselves are not defined in any Lean file; this row is the concrete refutation only. LBSketches (Lean 4.33.1, Mathlib 0df444a): definitions only; elaborates, sorry-free.

### 3. LB-E003  erdos_142 is closed by answer := r (vacuity) and lacks 3 <= k

*Level L0, value 5, effort S.* formal-conjectures erdos_142 states r_k ~ answer_k with answer := sorry; answer := r closes it by IsEquivalent.refl; no 3 <= k, so k = 0,1,2 are degenerate; the ~ template is satisfiable by every sequence.

```lean
theorem LB_E003_vacuity (r : ℕ → ℕ → ℕ) (k : ℕ) :
    (fun N : ℕ => (r k N : ℝ)) ~[atTop] (fun N : ℕ => (r k N : ℝ)) := IsEquivalent.refl

```

*Elab (this pass):* elaborates, sorry-free.

*Proof method:* Asymptotics.IsEquivalent.refl; a human ruling on the answer class is still needed (not a Lean task).

*Already in Lean:* opus-dossier/lean/Opus142Vacuity.lean (erdos_142_with_tautological_answer, receipt rc=0); erdos142-opus-computation/lean_drafts/FV142Variants.lean (erdos_142_tautological); neon4-dossier/lean/Neon4Erdos142/FormalAudit.lean (tautology_exploit_unconstrained_asymptotic).

*Note:* Three independent files prove the same one-liner; consolidate into one challenge file. LBSketches (Lean 4.33.1, Mathlib 0df444a): elaborates, sorry-free.

### 4. LB-E004  Conventions for degenerate k clash: maxCard 1 N = N versus extremalNumber 1 N = 0

*Level L0, value 5, effort S.* formal-conjectures gives r_0 = r_1 = N, r_2 = 1; OpenAI gives r_0 = r_1 = 0; they agree for k >= 2. Issue #8176 asserts r_1 = 0, contradicting maxCard_one. Bridges must assume 1 < k.

```lean
theorem LB_E004_maxCard_one (N : ℕ) : maxCard 1 N = N := by sorry

theorem LB_E004_extremalNumber_one (N : ℕ) : rO 1 N = 0 := by sorry

theorem LB_E004_disagree (N : ℕ) (hN : 1 ≤ N) : maxCard 1 N ≠ rO 1 N := by sorry

```

*Elab (this pass):* sketch (sorry).

*Proof method:* unfold the two definitions; both directions of the bridge for k >= 2 are LB-F003.

*Already in Lean:* erdos142-opus-computation/lean_drafts/FV142BridgeB.lean (maxCard_one, extremalNumber_one, conventions_disagree_at_one; receipt rc=0, no sorry); neon4-dossier/lean/Neon4Erdos142/FormalAudit.lean (oai_vs_fc_diverge_k0, oai_vs_fc_diverge_k1).

*Depends on:* LB-F003.

*Note:* Correct the dossier wording: ledger row E142-C-0628 (r_1 = 0 in formal-conjectures) is refuted. LBSketches (Lean 4.33.1, Mathlib 0df444a): sketch (sorry).

### 5. LB-V001  r_3(N) for N <= 211: upper-bound certificates and lower-bound witnesses

*Level L2, value 5, effort L.* OEIS A003002 b-file gives r_3 exactly for 0 <= N <= 211 (r_3(211) = 43; Dybizbanski to 123; GGK to 186; Opus solver to 152). 312 nontrivial UNSAT certificates exist outside Lean (k=3 to N<=77, k=4 to 67, k=5 to 102, k=6 to 80), accepted by drat-trim and cake_lpr (HOL4); the CNF encoding is their unverified base.

```lean
theorem LB_V001_r3_211 : rd 3 211 = 43 := by sorry   -- lower: Witness211.lean (L0); upper: LRAT (L2)

```

*Elab (this pass):* sketch (sorry).

*Proof method:* two halves: (a) witness Finset checked by decide (L1), (b) UNSAT of the (r+1)-subset CNF checked by a Lean LRAT checker proved correct once (Std.Tactic.BVDecide.Reflect.verifyCert, confirmed by #check, or a hand-written checker).

*Already in Lean:* lab/witness211/Witness211.lean (lower211: 43-element witness, core-only); grok-dossier/lean-core/GrokFinite.lean (r3_1..r3_12 exact).

*Depends on:* LB-T001.

*Note:* Upper side is the real work; none of the 312 DRAT proofs has a Lean-side checker yet. LBSketches (Lean 4.33.1, Mathlib 0df444a): sketch (sorry).

### 6. LB-V003  Szekeres equality r_3((3^t+1)/2) = 2^t for t <= 5 and the general lower bound

*Level L2, value 5, effort M.* r_3(2)=2, r_3(5)=4, r_3(14)=8, r_3(41)=16, r_3(122)=32; for each T_t the ternary set is the unique optimum and a double jump; the lower bound 2^t holds for every t (Erdos-Turan base-3 set).

```lean
theorem LB_V003_szekeres_small : rd 3 2 = 2 ∧ rd 3 5 = 4 := by decide +kernel

theorem LB_V003_szekeres_lower (t : ℕ) : 2 ^ t ≤ rO 3 ((3 ^ t + 1) / 2) := by sorry

theorem LB_V003_szekeres_122 : rd 3 122 = 32 := by sorry

```

*Elab (this pass):* elaborates, sorry-free; sketch (sorry).

*Proof method:* lower bound: induction on t with the {0,1}-digit map (Core.carryFree_product_valid pattern); equality t<=4 by decide, t=5 by certificate.

*Already in Lean:* neon4-dossier/lean/Neon4Erdos142/ExactWitnesses.lean (cantorCrystal14_valid, carryFree_cantor_squared); core Neon4 Core.carryFree_product_valid.

*Depends on:* LB-V001.

*Note:* Equality at T_6 = 365 is open (b-file stops at 211). LBSketches (Lean 4.33.1, Mathlib 0df444a): elaborates, sorry-free; sketch (sorry).

### 7. LB-D001  Bounded-difference framework: BDFree, f_{k,D}, beta_{k,D}, subadditivity and the window-graph invariants

*Level L0, value 5, effort M.* f_{k,D}(n) is the largest S in {0..n-1} with no k-AP of step in [1,D]; beta = lim f(n)/n = inf f(n)/n exists by Fekete; R_{k,D}(n) = r_k(n) for n <= (k-1)D+1; the window graph has I_k((k-1)D) vertices; windows are strongly connected.

```lean
theorem LB_D001_fb_subadditive (k : ℕ) (T : Finset ℕ) (m n : ℕ) :
    fb k T (m + n) ≤ fb k T m + fb k T n := by sorry

```

*Elab (this pass):* sketch (sorry).

*Proof method:* Fekete (Mathlib: Subadditive.tendsto_lim); existing proofs.

*Already in Lean:* grok-dossier/lean-ci/proofs/GrokStatements.lean (BDFree.mono, f_subadditive, f_le, tendsto_beta, beta_le_div, f_three_le_maxCard, sandwich_upper; receipt rc=0, no sorry); lean/CutoffWindow.lean (window_threshold, density_sandwich).

*Depends on:* LB-L001.

*Note:* The state-space identity V = I_3(2D) (LB-V008) and strong connectivity are NOT formalized. LBSketches (Lean 4.33.1, Mathlib 0df444a): sketch (sorry).

### 8. LB-D002  beta_3(D) = 6/19 for D = 13..18 (period-19 word 0000000101001100101)

*Level L2, value 5, effort M.* Three optimal period-19 words at D=13; the optimal word avoids every step not divisible by 19, so 6/19 holds through D=18; the D=18 window graph has 7,207,773 = I_3(36) states.

```lean
theorem LB_D002_word19_free : cycFree 18 19 ({7, 9, 12, 13, 16, 18} : Finset ℕ) := by decide +kernel

theorem LB_D002_upper : ∀ n : ℕ, ∀ S : Finset ℕ, S ⊆ Finset.range n →
    BDFreeS 3 (Finset.Icc 1 13) S → 19 * S.card ≤ 6 * n + 68 := by sorry

```

*Elab (this pass):* elaborates, sorry-free; sketch (sorry).

*Proof method:* lower: decide; upper: closed history set checker (Cutoff22Induction pattern: Closed, checkRows, density_of_closed) with a once-proved Bellman-Ford style potential certificate.

*Already in Lean:* lab/atlas_review_20261130/CyclicDensity.lean (word19_free, word19_count, sharp_over_all_periods: the cyclic-support optimum 6/19 over all periods p >= 13).

*Depends on:* LB-D001.

*Note:* Upper half (C* = 68) is L2. LBSketches (Lean 4.33.1, Mathlib 0df444a): elaborates, sorry-free; sketch (sorry).

### 9. LB-D004  beta_3(D) = 8/27 for D = 19..26

*Level L2, value 5, effort L.* Ternary Cantor residues {0,1,3,4,9,10,12,13} mod 27 avoid every step not divisible by 27; upper 27 f(n) <= 8n+104 by 14,273,328 vertices, 19,925,242 edges, 129 rounds; 81 maximising orbits all of period 27; drop 10/513 from 6/19.

```lean
theorem LB_D004_cantor27 : cycFree 26 27 ({0, 1, 3, 4, 9, 10, 12, 13} : Finset ℕ) := by decide +kernel

theorem LB_D004_upper : ∀ n : ℕ, ∀ S : Finset ℕ, S ⊆ Finset.range n →
    BDFreeS 3 (Finset.Icc 1 19) S → 27 * S.card ≤ 8 * n + 104 := by sorry

```

*Elab (this pass):* elaborates, sorry-free; sketch (sorry).

*Proof method:* lower by decide; upper needs a verified potential-certificate checker over 14M states (cannot be kernel-decided: use the compressed-history technique of Compression.lean or a verified native checker with an explicit trust note).

*Already in Lean:* none (the 6/19 -> 8/27 drop and the 8/27 plateau are register-only).

*Depends on:* LB-D001;LB-T003.

*Note:* This is the heaviest density certificate in the atlas; effort L. LBSketches (Lean 4.33.1, Mathlib 0df444a): elaborates, sorry-free; sketch (sorry).

### 10. LB-D005  The exact cutoff ladder beyond the plateau: beta_3(27) = 2/7, beta_3(28) = 8/29, 10/37 on 29..36, 10/39 on 37..38

*Level L0, value 5, effort M.* Strict-prefix theorem: every legal word on steps 1..27 has 7|w|_1 - 2|w| <= 30; period-28 word {0,1,3,4,9,10,12,13} fails exactly at step 28; cutoff 28 interval 29 f_28(n) <= 8n+136 (attained at 41 sites).

```lean
theorem LB_D005_period28 : cycFree 27 28 ({0, 1, 3, 4, 9, 10, 12, 13} : Finset ℕ) ∧
    ¬ cycFree 28 28 ({0, 1, 3, 4, 9, 10, 12, 13} : Finset ℕ) := by decide +kernel

theorem LB_D005_upper : ∀ n : ℕ, ∀ S : Finset ℕ, S ⊆ Finset.range n →
    BDFreeS 3 (Finset.Icc 1 27) S → 7 * S.card ≤ 2 * n + 30 := by sorry

```

*Elab (this pass):* elaborates, sorry-free; sketch (sorry).

*Proof method:* existing: cutoff28_interval, strict_prefix, strict-prefix inequality; period28_free_27/period28_fails_28 by decide.

*Already in Lean:* lab/atlas_review_20261130/StrictPrefix28.lean (strict_prefix, cutoff28_interval_from_finite, periodic_upper_from_finite); lean/FiniteFrontier.lean (period28_free_27, period28_fails_28, period28_density); lab/atlas_review_20261130/FiveTermCutoffs.lean.

*Depends on:* LB-D001.

*Note:* Cutoffs 29..38 are register-only (two independent replays GR124, no Lean). LBSketches (Lean 4.33.1, Mathlib 0df444a): elaborates, sorry-free; sketch (sorry).

### 11. LB-D006  beta_3(D) = 3/13 for D = 39..51 and the strict drop at 52

*Level L2, value 5, effort L.* Cutoff-39 positive-prefix certificate 13 f_39(n) <= 3n+85 (11,481,450 histories, max label 85); period-52 word {0,1,3,7,8,10,18,32,37,38,41,43} fails at step 52; 48 f_52(n) <= 11n+317 certifies the drop; 14/65 <= beta_3(52) <= 11/48.

```lean
theorem LB_D006_period52 : cycFree 51 52 ({0, 1, 3, 7, 8, 10, 18, 32, 37, 38, 41, 43} : Finset ℕ) := by
  decide +kernel

theorem LB_D006_upper : ∀ n : ℕ, ∀ S : Finset ℕ, S ⊆ Finset.range n →
    BDFreeS 3 (Finset.Icc 1 39) S → 13 * S.card ≤ 3 * n + 85 := by sorry

```

*Elab (this pass):* elaborates, sorry-free; sketch (sorry).

*Proof method:* lower: decide (L0 in lean/FiniteFrontier.lean); upper: certificate checker for 11.5M histories (LB-T003).

*Already in Lean:* lean/FiniteFrontier.lean (period52_free_51, period52_fails_52, period52_ones, period52_density).

*Depends on:* LB-D004;LB-T003.

*Note:* Upper half is not in Lean; certificate in lab/astra_prefix_crosscheck/cutoff39.md. LBSketches (Lean 4.33.1, Mathlib 0df444a): elaborates, sorry-free; sketch (sorry).

### 12. LB-D007  beta_4(22) = 16/39 (period-78 word, 39 f(n) <= 16n + 236, intercept 236 sharp)

*Level L0, value 5, effort M.* Period-78 construction with 32 ones; checkpoint certificate over 94,724,059 histories and 95,095,130 edges of the 23/55 bound; compressed to 44 recent-site bits and 22 forbidden-endpoint bits; four certified affine bounds cross at length 34.

```lean
theorem LB_D007_beta4_22 :
    (∃ R : Finset ℕ, R.card = 32 ∧ cycFreeK 4 22 78 R ∧ ¬ cycFreeK 4 23 78 R) ∧
    (∀ n : ℕ, ∀ S : Finset ℕ, S ⊆ Finset.range n → BDFreeS 4 (Finset.Icc 1 22) S →
      39 * S.card ≤ 16 * n + 236) := by sorry

```

*Elab (this pass):* sketch (sorry).

*Proof method:* existing proof chain: Cutoff22Induction.density_of_closed -> Compression.affine_of_compressed_blocks -> Period78.exact_of_upper.

*Already in Lean:* lean/Cutoff22Induction.lean; lab/cutoff22-future/BlockInduction.lean, Compression.lean; lab/cutoff22-lower/Period78.lean (lower, bracket, exact_of_upper, intercept_sharp); lean/CertificateGap.lean (four22_density_bracket); lake build of lean/ succeeded in the snapshot (29 jobs, Lean 4.35.0, core only).

*Depends on:* LB-D001.

*Note:* Compression.lean is stated against a block checker; the replay in lab/cutoff22-future/ReplayBlocks.lean is an executable, not a theorem. LBSketches (Lean 4.33.1, Mathlib 0df444a): sketch (sorry).

### 13. LB-L001  Structure of r_k: monotone, increments in {0,1}, subadditive, 1-Lipschitz, covering bound

*Level L3, value 5, effort S.* r(N) <= r(N+1) <= r(N)+1; r(M+N) <= r(M)+r(N); r(mn) <= n r(m); quasi-monotone density r(N)/N <= 2 r(M)/M for M<=N; tight pairs and slack data.

```lean
theorem LB_L001_mono (k : ℕ) {M N : ℕ} (h : M ≤ N) : rd k M ≤ rd k N := by sorry

theorem LB_L001_succ (k N : ℕ) : rd k (N + 1) ≤ rd k N + 1 := by sorry

theorem LB_L001_subadd (k M N : ℕ) : rd k (M + N) ≤ rd k M + rd k N := by sorry

```

*Elab (this pass):* sketch (sorry).

*Proof method:* Finset split at M and translation; existing proof pattern in GrokStatements.f_subadditive and Neon Core.validSubset_split_subadditive / validSubset_lipschitz_one.

*Already in Lean:* grok-dossier/lean-ci/proofs/GrokStatements.lean (f_subadditive for the bounded-difference f); neon4-dossier/lean/Neon4Erdos142/Core.lean (validSubset_split_subadditive, validSubset_lipschitz_one, apFree_mono); erdos142-opus-computation/lean_drafts/FV142BridgeA.lean (maxCard_mono).

*Note:* The three statements for the plain r_k are available in Neon Core for its own validSubset definition; port to the challenge definition. LBSketches (Lean 4.33.1, Mathlib 0df444a): sketch (sorry).

### 14. LB-L003  Dyadic criterion for #3: Erdos #3(k) iff sum_m r_k(2^m)/2^m < infinity; hence #3 => r_k = o(N/log N)

*Level L0, value 5, effort M.* Truncation (A0), monotonicity (A1), doubling r(2N) <= 2r(N) (A2), block gluing (A3, 150-250 lines), Olivier m a_m -> 0 for monotone summable (A4), interpolation (A5); converse (<=) by translating an extremal set into each dyadic block.

```lean
def Erdos3At (k : ℕ) : Prop :=
  ∀ A : Set ℕ, ¬ Summable (fun a : A => (1 : ℝ) / (a : ℝ)) → HasAP A k

theorem LB_L003_dyadic_criterion (k : ℕ) (hk : 3 ≤ k) :
    Erdos3At k ↔ Summable (fun m : ℕ => (rO k (2 ^ m) : ℝ) / 2 ^ m) := by sorry

```

*Elab (this pass):* definitions only; sketch (sorry).

*Proof method:* => via Grok exists_free_not_summable (A3); <= by translation of blocks (not formalized; OpenAI hasAP_of_not_summable_reciprocal does it in their library).

*Already in Lean:* grok-dossier/lean-ci/proofs/GrokFV142A3.lean (exists_free_not_summable, summable_dyadic_of_erdos3At, variants_lower_of_erdos3; receipt rc=0, no sorry); erdos142-opus-computation/lean_drafts/FV142BridgeA.lean (dyadic_antitone, tendsto_nat_mul_of_antitone_summable, isLittleO_of_tendsto_nat_mul_dyadic; the draft still has one sorry in A3).

*Depends on:* LB-L001.

*Note:* The converse direction (sum finite => #3(k)) is only a paper proof; FV142BridgeA should import Grok A3 to drop its sorry (conflict to record). LBSketches (Lean 4.33.1, Mathlib 0df444a): definitions only; sketch (sorry).

### 15. LB-L004  Weak ratio theorem: some fixed j <= J has liminf r_j/r_{j+1} = 0; pointwise and density forms

*Level L0, value 5, effort M.* If r_3(N) <= N exp(-c(log N)^theta) and ceil(log2 J) > 1/theta then telescoping gives j in [3,J-1] with liminf r_j/r_{j+1} = 0; pointwise min_{3<=j<=64} r_j/r_{j+1} <= (r_3/r_65)^(1/62); upper density >= 1/62 (Raghavan), 1/510 (BS preprint), 1/4094 (KM refereed). OpenAI Thm 1.1 would give infinitely many j.

```lean
def ExpBound3 (θ : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, (rO 3 N : ℝ) ≤ N * Real.exp (-c * (Real.log N) ^ θ)

def RankinLower : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
    (N : ℝ) * Real.exp (-C * (Real.log N) ^ (1 / (Nat.clog 2 k : ℝ))) ≤ rO k N

theorem LB_L004_weak_ratio (θ : ℝ) (hθ : 0 < θ) (J : ℕ) (hJ : 1 / θ < (Nat.clog 2 J : ℝ))
    (hU : ExpBound3 θ) (hL : RankinLower) :
    ∃ j : ℕ, 3 ≤ j ∧ j < J ∧ ∀ ε : ℝ, 0 < ε → ∃ᶠ N : ℕ in atTop, (rO j N : ℝ) < ε * rO (j + 1) N := by
  sorry

```

*Elab (this pass):* definitions only; sketch (sorry).

*Proof method:* existing: fixed_index_of_exponential_bounds, fixed_index_4096_from_estimates, cor5_9_pointwise (exponential estimates taken as hypotheses).

*Already in Lean:* grok-dossier/lean-ci/proofs/GrokFixedIndex.lean (endpoint_of_exponential_bounds, eventually_some_adjacent, frequently_many_in_one_class, upper_density_of_good_counts, fixed_index_of_exponential_bounds, fixed_index_4096_from_estimates, alternating_product_counterexample); GrokCor59.lean (cor5_9_pointwise, adjacent_minimum); lab/fixed_index_density.

*Depends on:* LB-L005;LB-L006.

*Note:* Hypotheses are the Rankin lower bound and the KM/BS/Raghavan upper bound; both are L4 inputs. Refereed-only answer is 4096 (not 2048): see LB-L006. LBSketches (Lean 4.33.1, Mathlib 0df444a): definitions only; sketch (sorry).

### 16. LB-F001  Bridge A: formal-conjectures erdos_3 statement implies erdos_142.variants.lower for every k > 1 (block gluing)

*Level L0, value 5, effort S.* FC erdos_3 (research solved) implies variants.lower (research open): #3(k) iff sum r_k(2^m)/2^m < infinity, which is strictly stronger than o(N/log N). One lemma (A3, block gluing) carried the only sorry; Grok closed it.

```lean
theorem LB_F001_bridgeA (h : ∀ k : ℕ, 3 ≤ k → Erdos3At k) (k : ℕ) (hk : 1 < k) :
    (fun N : ℕ => (maxCard k N : ℝ)) =o[atTop] (fun N : ℕ => (N : ℝ) / Real.log N) := by sorry

```

*Elab (this pass):* sketch (sorry).

*Proof method:* FV142A chain: A0 truncation, A1 mono, A2 doubling, A3 gluing (Grok), A4 Olivier, A5 interpolation.

*Already in Lean:* grok-dossier/lean-ci/proofs/GrokFV142A3.lean (variants_lower_of_erdos3; receipt rc=0, 0 sorry); erdos142-opus-computation/lean_drafts/FV142BridgeA.lean (receipt rc=0 but 1 sorry warning, 2 theorems depend on sorryAx).

*Depends on:* LB-L003.

*Note:* Conflict to record: the Opus draft still carries sorryAx while the Grok file proves the missing lemma; merge by importing Grok A3 into BridgeA. Upstream status (open vs solved) is a user decision (FV-G-022). LBSketches (Lean 4.33.1, Mathlib 0df444a): sketch (sorry).

### 17. LB-F002  Bridge B: OpenAI QuantitativeDensityTheorem implies erdos_142.variants.lower for every k > 1

*Level L0, value 5, effort S.* QDT as a hypothesis, through LogarithmicBound at B=2 and maxCard = extremalNumber for k >= 2; k=2 by r_2 <= 1. The composition with OpenAI actual proof is not one kernel object (toolchains differ).

```lean
theorem LB_F002_bridgeB (h : QuantitativeDensityTheorem) (k : ℕ) (hk : 1 < k) :
    (fun N : ℕ => (maxCard k N : ℝ)) =o[atTop] (fun N : ℕ => (N : ℝ) / Real.log N) := by sorry

```

*Elab (this pass):* sketch (sorry).

*Proof method:* existing; no sorry.

*Already in Lean:* erdos142-opus-computation/lean_drafts/FV142BridgeB.lean (variants_lower_of_quantitativeDensityTheorem, logarithmicBound_of_quantitativeDensityBound, isLittleO_of_logarithmicBound_two; receipt rc=0, 0 sorry); opus-dossier/lean/Opus142Bridge.lean (bridge_variants_lower; receipt rc=0, 0 sorry).

*Depends on:* LB-F003.

*Note:* Two independent files by the same model family: correlated evidence (FV-G-004). LBSketches (Lean 4.33.1, Mathlib 0df444a): sketch (sorry).

### 18. LB-F006  OpenAI Lean library: QuantitativeDensityTheorem (exp(-c(log log N)^(1+eta)) for all k >= 3) and Erdos #3 are kernel-checked upstream

*Level L0, value 5, effort L.* Library at adc7f12 / 3344da5 (Lean 4.34.1, Mathlib d13f23b): ReciprocalProgressionTheorem accepted by comparator; 4,774 Progressions files, zero sorry/axiom/native_decide; the checked bound is weaker than the paper Theorem 1.1.

Sketch (prose, not elaborated): theorem : QuantitativeDensityTheorem  -- proved in openai/math, not re-proved here

*Proof method:* cite; replay is a kernel-trust task (LB-T007).

*Already in Lean:* opus-dossier/sources/openai_Results_Basic.lean, openai_Results_Conclusions.lean, openai_Results_Reciprocal.lean, openai_Progressions_Main.lean, lean__ComparatorChallenges__ErdosReciprocal.lean (captured sources, not elaborated here: toolchain differs); third-party replays reported by erdosproblemaday, oai-math-revised, Plectis (C:0650-0652).

*Note:* Not elaborated by us: we have no build of the 4,774-file library. The paper-only exponent (log N)^(eps_k) is NOT kernel-checked (LB-F007).

### 19. LB-F007  OpenAI Theorem 1.1 (paper-only): r_k(N) <= C_k N exp(-c_k (log N)^(eps_k)) for each fixed k >= 3

*Level L4, value 5, effort M.* The 198-page paper claims a quasi-polynomial bound for all fixed k and the all-k reciprocal consequence; the Lean proves only the (log log N)^(1+eta) form; no formal statement of Theorem 1.1 exists among the 4,774 files; k=3 exponent not improved.

```lean
def OpenAIThm11 (k : ℕ) : Prop :=
  ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧
    ∀ N : ℕ, 3 ≤ N → (rO k N : ℝ) ≤ C * N * Real.exp (-c * (Real.log N) ^ ε)

/-- The Lean-checked bound is implied by the paper bound (so the paper is the stronger statement). -/
theorem LB_F007_paper_implies_lean (k : ℕ) (h : OpenAIThm11 k) : QuantitativeDensityBound k := by sorry

/-- A conditional consequence: the weak ratio theorem at every index would need Theorem 1.1. -/
theorem LB_F007_infinitely_many_j (h : ∀ k, 3 ≤ k → OpenAIThm11 k) (k : ℕ) :
    ∃ j : ℕ, k ≤ j ∧ ∀ ε : ℝ, 0 < ε → ∃ᶠ N : ℕ in atTop, (rO j N : ℝ) < ε * rO (j + 1) N := by sorry

```

*Elab (this pass):* definitions only; sketch (sorry).

*Proof method:* state, then derive consequences conditionally; never mark proved.

*Depends on:* LB-F006;LB-L004.

*Note:* Label paper-only. The Lean bound is weaker than the paper, stronger than every power of log N (B014N). LBSketches (Lean 4.33.1, Mathlib 0df444a): definitions only; sketch (sorry).

### 20. LB-F013  Strjker and 555tery Lean artefacts: the constant improvement 2 sqrt(ln(250/73)) = 2.219010 (Lean) and 2.219927 (Strjker, 18-cell certificate)

*Level L0, value 5, effort L.* 555tery (b5741cbf): r_3(N) >= N exp(-C sqrt(ln N)) eventually for every C > 2 sqrt(ln(250/73)); axioms propext, Classical.choice, Quot.sound; locally replayed by the Astra seat with Lean 4.33.1 / Mathlib 0df444a; Strjker v2 ee2f77f4 (roth_lower_bound_d4; 24 modules); Strjker mu = 44111015246018168349116613089/518400000000000000000000000000.

```lean
theorem LB_F013_555tery (C : ℝ) (hC : 2 * Real.sqrt (Real.log (250 / 73)) < C) :
    ∀ᶠ N : ℕ in atTop, (N : ℝ) * Real.exp (-C * Real.sqrt (Real.log N)) ≤ rothNumberNat N := by sorry

```

*Elab (this pass):* sketch (sorry).

*Proof method:* cite the external repository; local statement-level audit via LB-C003.

*Already in Lean:* external (555tery/quandle-orbit-series, Strjker repository), replay report seats/astra-constant-replay.md; not elaborated by this seat.

*Depends on:* LB-C001;LB-C003;LB-C004.

*Note:* Fidelity grade "Partly" in note 26a: the checked theorem has the stated constant but the block-area discussion was not independently proved. LBSketches (Lean 4.33.1, Mathlib 0df444a): sketch (sorry).

### 21. LB-T001  UNSAT-certificate checker in Lean (enabling infrastructure for every upper-bound exact value)

*Level L2, value 5, effort L.* 312 nontrivial UNSAT certificates for r_k(N) upper bounds (k=3, N<=77; k=4, N<=67; k=5, N<=102; k=6, N<=80) were regenerated, accepted by drat-trim and re-checked through LRAT by cake_lpr (CakeML, verified in HOL4); the CNF encoding and the Python witnesses are the unverified base (GR206). Lean core ships a reflective LRAT route: Std.Tactic.BVDecide.Reflect.verifyCert : Std.Sat.CNF Nat -> String -> Bool and Std.Tactic.BVDecide.LRAT.parseLRATProof (confirmed by #check in this pass; the probe name LRAT.Formula does not exist).

```lean
/-- Encoding statement (sketch): "there is a k-AP-free subset of [1,N] with at least m elements". -/
def FreeSubsetOfSize (k N m : ℕ) : Prop :=
  ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ m ≤ S.card ∧ ¬ HasAPd S k

/-- Soundness shape of the intended checker: an UNSAT certificate for the CNF encoding gives an upper bound. -/
theorem LB_T001_upper_of_unsat (k N m : ℕ) (hunsat : ¬ FreeSubsetOfSize k N (m + 1)) : rd k N ≤ m := by sorry

```

*Elab (this pass):* definitions only; sketch (sorry).

*Proof method:* encode "exists an (r+1)-subset of [1,N] without a k-AP" as CNF; check each certificate with verifyCert in the kernel (or with cake_lpr plus an explicit trust note); prove the encoding correct once (this is the base GR206 names as unverified).

*Already in Lean:* none (the in-core LRAT route exists; no file in the repository uses it).

*Note:* Budget: M for the k=3 certificates, L for the encoding-correctness theorem. 2^100-subset statements (LB-E008) are impossible without it. LBSketches (Lean 4.33.1, Mathlib 0df444a): definitions only; sketch (sorry).

### 22. LB-T003  Certificate checker for affine density bounds p f(n) <= q n + C (closed history sets, potentials)

*Level L0, value 5, effort L.* Cutoff22Induction defines History, Legal, Closed, checkRows and proves density_of_closed; Compression.lean reduces the state to 44+22 bits; the larger certificates (D=19: 14M states; D=39: 11.5M histories) do not fit kernel decide.

```lean
def AffineBound (k D p q C : ℕ) : Prop :=
  ∀ n : ℕ, ∀ S : Finset ℕ, S ⊆ Finset.range n → BDFreeS k (Finset.Icc 1 D) S → p * S.card ≤ q * n + C

theorem LB_T003_density_of_affine (k D p q C : ℕ) (hp : 0 < p)
    (h : AffineBound k D p q C) (R : Finset ℕ) (m : ℕ) (hm : 0 < m)
    (hfree : cycFreeK k D m R) :
    (R.card : ℚ) / m ≤ (q : ℚ) / p := by sorry

```

*Elab (this pass):* definitions only; sketch (sorry).

*Proof method:* existing for D=22 (k=4); extend with a verified compressed-state reader and a native checker only with an explicit trust note.

*Already in Lean:* lean/Cutoff22Induction.lean (Closed, closed_of_check, calibrated_upper, density_of_closed); lab/cutoff22-future/Compression.lean; lab/cutoff22-future/ReplayBlocks.lean (executable replay); lake build succeeded in the snapshot.

*Note:* Kernel `decide` cannot reach millions of states; the existing route is a reflected checker over blocks. LBSketches (Lean 4.33.1, Mathlib 0df444a): definitions only; sketch (sorry).

### 23. LB-E005  Opposite regime: r_k(N) = N - 1 is false at N = 2k - 1 for even k

*Level L1, value 4, effort S.* For k <= N <= 2k-2, r_k(N) = N - 1 and for N < k, r_k(N) = N; at N = 2k-1 with k even the step-one intervals share a site and the AP 1,3,5,7 forces r_4(7) = 5, not 6. lab/EXPERIMENTS line 9 still says k >= ceil((N+1)/2).

```lean
theorem LB_E005_r4_7 : rd 4 7 = 5 ∧ rd 4 6 = 5 ∧ rd 4 7 ≠ 7 - 1 := by decide +kernel

theorem LB_E005_opposite_regime (k N : ℕ) (hk : 3 ≤ k) (h1 : k ≤ N) (h2 : N + 2 ≤ 2 * k) :
    rd k N = N - 1 := by sorry

```

*Elab (this pass):* elaborates, sorry-free; sketch (sorry).

*Proof method:* decide for the instance; general statement is L3 by a one-deletion argument with explicit interval overlap.

*Already in Lean:* lean/FiniteFrontier.lean (r_4_6, r_4_7, r_4_8, r_5_9: selected opposite-regime values).

*Note:* General theorem not formalized; r_4_7 is. LBSketches (Lean 4.33.1, Mathlib 0df444a): elaborates, sorry-free; sketch (sorry).

### 24. LB-E007  The interval maximum is not bounded by N times the limiting density (AAR1)

*Level L1, value 4, effort S.* Historical claim f(N) <= N beta is false: k=3, D=1, N=2 gives f = 2 > 2*(2/3). The correct statements are the affine bounds p f(n) <= q n + C and the cutoff sandwich.

```lean
theorem LB_E007_AAR1 : fb 3 (Finset.Icc 1 1) 2 = 2 ∧ (2 : ℚ) * (2 / 3) < fb 3 (Finset.Icc 1 1) 2 := by
  have h : fb 3 (Finset.Icc 1 1) 2 = 2 := by decide +kernel
  rw [h]; norm_num

```

*Elab (this pass):* elaborates, sorry-free.

*Proof method:* decide.

*Already in Lean:* lean/CutoffWindow.lean (density_sandwich) states the correct form.

*Depends on:* LB-D001.

*Note:* LBSketches (Lean 4.33.1, Mathlib 0df444a): elaborates, sorry-free.

### 25. LB-E008  Table errata: r_3(100) = 27 (not 30), r_3(150) = 35, "no one knows r_3(150)"

*Level L2, value 4, effort M.* The Google-AI dump states r_3(100)=30 and that r_3(150) is unknown; OEIS A003002 gives 27 and 35 and the Opus solver certifies to N=152.

```lean
theorem LB_E008_r3_100 : rd 3 100 = 27 := by sorry   -- certificate: DRAT/LRAT + witness

theorem LB_E008_r3_150 : rd 3 150 = 35 := by sorry

```

*Elab (this pass):* sketch (sorry).

*Proof method:* LRAT or DRAT-to-LRAT certificate checker proved correct once (Std.Tactic.BVDecide.Reflect.verifyCert exists in core), plus explicit 27- and 35-element witnesses by decide.

*Depends on:* LB-V001.

*Note:* 2^100 subsets are impossible for decide; this is exactly what the checker row LB-T001 is for. LBSketches (Lean 4.33.1, Mathlib 0df444a): sketch (sorry).

### 26. LB-E013  Equivalence ~ permits eventual zeros: a candidate asymptotic to r_k is eventually positive

*Level L0, value 4, effort S.* AS11/GR30: IsEquivalent r f forces f eventually positive because r_k(N) >= 1; so adding "eventually nonzero" to the formal statement is redundant.

```lean
theorem LB_L011_equiv_pos {u v : ℕ → ℝ} (h : u ~[atTop] v) (hu : ∀ᶠ n in atTop, 0 < u n) :
    ∀ᶠ n in atTop, 0 < v n := h.symm.eventually_pos hu

```

*Elab (this pass):* elaborates, sorry-free.

*Proof method:* IsEquivalent.eventually_pos.

*Already in Lean:* docs/research/HistoricalFindings.lean (equivalent_candidate_eventually_positive; receipt rc=0); lab/sparse_formal/FormulaAudit.lean (candidate_nonzero, maxCard_pos).

*Note:* LBSketches (Lean 4.33.1, Mathlib 0df444a): elaborates, sorry-free.

### 27. LB-V002  r_3(212) is 43 or 44 (the unit-gap open case)

*Level L4, value 4, effort L.* No 44-element 3-AP-free subset of [212] found; 45 resistant chunks; no formal proof of 43; hard pocket 20/45.

```lean
theorem LB_V002_r3_212 : 43 ≤ rd 3 212 ∧ rd 3 212 ≤ 44 := by sorry  -- the unit-gap open case

```

*Elab (this pass):* sketch (sorry).

*Proof method:* lower bound by monotonicity from LB-V001; upper bound 44 from subadditivity (L3).

*Already in Lean:* none (Ergezer ships R3Base.lean, R3_212_Witness.lean, R3_T1c_*.lean outside this repo).

*Depends on:* LB-V001;LB-L001.

*Note:* Do not claim 43. The chunk-funnel statistics (12,582,912 chunks) are L5 documentary. LBSketches (Lean 4.33.1, Mathlib 0df444a): sketch (sorry).

### 28. LB-V004  Frontier exact values r_4(142) = 58, r_5(115) = 67, r_6(147) = 95 and r_5(116) = 68 (draft)

*Level L2, value 4, effort L.* OEIS A003003/4/5 b-files; Opus recomputed k=4 to 109, k=5 to 107; r_5(108..115) rest on the b-file alone; a pending OEIS draft adds r_5(116)=68 with a 68-element witness (not approved).

```lean
theorem LB_V004_frontier : rd 4 142 = 58 ∧ rd 5 115 = 67 ∧ rd 6 147 = 95 := by sorry

```

*Elab (this pass):* sketch (sorry).

*Proof method:* same two-part certificate as LB-V001; the k=5, N=116 witness is a decide-level lower bound only.

*Already in Lean:* grok-dossier/lean-core/GrokFinite.lean (r4_1..r4_11, r5_1..r5_11); lean/FiniteFrontier.lean (r_4_6..8, r_5_9).

*Depends on:* LB-T001.

*Note:* LBSketches (Lean 4.33.1, Mathlib 0df444a): sketch (sorry).

### 29. LB-V005  Pegg's conjecture a(2^k) = (3^k+1)/2 is false: a 128-element 3-AP-free set in [1,1093]

*Level L2, value 4, effort S.* Wroblewski DATABASE holds a valid 128-element 3-AP-free set of span 1092 < 1094 (k=7, 2004); a(1024) <= 29236 < 29525 (k=10); Wroblewski records 48/245, a(512) <= 9785 verified; unwitnessed BEST.TXT entries stay unverified.

```lean
theorem LB_V005_pegg_false :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 1092 ∧ S.card = 128 ∧ ¬ HasAPd S 3 := by sorry  -- witness data

```

*Elab (this pass):* sketch (sorry).

*Proof method:* witness data embedded; decide (128 elements, span 1092: cubic check 128^2 triples is cheap).

*Note:* Cheap and high value: a pure data-plus-decide row. LBSketches (Lean 4.33.1, Mathlib 0df444a): sketch (sorry).

### 30. LB-D003  Roth escape at D = 12: the 56/177 maximiser contains a step-13 triple

*Level L2, value 4, effort M.* beta_3(12) = 56/177 with a unique period-177 optimum (2/3363 above 6/19); for every other cutoff 1<=D<=16 some maximiser is a genuine 3-AP-free set; among cyclic supports avoiding all nonzero steps the best is 6/19.

```lean
theorem LB_D003_roth_escape :
    ∃ R : Finset ℕ, R.card = 56 ∧ cycFree 12 177 R ∧ ¬ cycFree 13 177 R := by sorry

```

*Elab (this pass):* sketch (sorry).

*Proof method:* witness data + decide; the "all periods" bound is already a theorem (CyclicDensity.sharp_over_all_periods).

*Already in Lean:* lab/atlas_review_20261130/CyclicDensity.lean (sharp_over_all_periods); grok-dossier/lean-core/GrokFinite.lean (roth_escape_margin).

*Depends on:* LB-D002.

*Note:* LBSketches (Lean 4.33.1, Mathlib 0df444a): sketch (sorry).

### 31. LB-D011  Steps {1,3}: maximum ceil(4n/7) for every n except n = 5, sharp constant 8, limit 4/7

*Level L0, value 4, effort S.* Exact all-length formula; least uniform constant C in 7 f(n) <= 4n + C is 8.

```lean
theorem LB_D011_steps13 (n : ℕ) (hn : n ≠ 5) : fb 3 {1, 3} n = (4 * n + 6) / 7 := by sorry

theorem LB_D011_n5 : fb 3 {1, 3} 5 = 4 := by sorry

```

*Elab (this pass):* sketch (sorry).

*Proof method:* existing.

*Already in Lean:* lab/sparse_formal/OneThreeDensity.lean (maximum_formula, maximum_sandwich, density_four_sevenths, sharp_boundary, boundary_constant_iff).

*Note:* LBSketches (Lean 4.33.1, Mathlib 0df444a): sketch (sorry).

### 32. LB-L002  Lemma G: r_{k+1}(N) >= r_k(M) + r_{k+1}(L) for M + 2L <= N + 1; additive gap and the dichotomy

*Level L3, value 4, effort M.* Put an extremal k-AP-free A in [1,M] and a (k+1)-AP-free B in the top L; the union is (k+1)-AP-free. Consequences: r_{k+1}(N) >= r_k(N-1)+1, r_{k+1}(2kN) >= k r_k(N), r_{k+1}(2^m N) >= r_k(N)+m; r_{k+1}(3N) >= 2 r_k(N); r_{k+1}(N)-r_k(N) -> infinity on a density-one set (Prop D).

```lean
theorem LB_L002_lemmaG (k M L N : ℕ) (hk : 3 ≤ k) (h : M + 2 * L ≤ N + 1) :
    rd k M + rd (k + 1) L ≤ rd (k + 1) N := by sorry

theorem LB_L002_offbyone : rd 4 2 < rd 3 2 + rd 4 1 := by decide +kernel

```

*Elab (this pass):* elaborates, sorry-free; sketch (sorry).

*Proof method:* translate B by N-L; a crossing (k+1)-AP has d >= L... ; Finset.card_union_of_disjoint.

*Already in Lean:* none for Lemma G; Prop D (density-one gain) is not formalized.

*Depends on:* LB-L001.

*Note:* Corrected in the ledger: valid under M+2L<=N+1, weaker than the original hypothesis. Data recheck: 0 violations. LBSketches (Lean 4.33.1, Mathlib 0df444a): elaborates, sorry-free; sketch (sorry).

### 33. LB-L005  Threshold rule and table: r_3 = o(r_k) once ceil(log2 k) > 1/theta; least k for each upper-bound exponent

*Level L3, value 4, effort M.* a=1/12 -> k >= 4097; 1/11 -> 2049; 1/9 -> 513; 5/41 -> 257; 1/7 -> 129; 1/6-o(1) -> 65; clean 1/6 stays 65 (33 only if c > a_6 ~ 33.9); borderline a=1/n needs c >= K_n; the loglog loss kills the borderline.

```lean
theorem LB_L005_threshold (θ : ℝ) (hθ : 0 < θ) (k : ℕ) (hk : 1 / θ < (Nat.clog 2 k : ℝ))
    (hU : ExpBound3 θ) (hL : RankinLower) :
    Tendsto (fun N : ℕ => (rO 3 N : ℝ) / rO k N) atTop (𝓝 0) := by sorry

```

*Elab (this pass):* sketch (sorry).

*Proof method:* r_3/r_k <= exp(-c(log N)^theta + O((log N)^(1/n(k)))) -> 0: Real.tendsto_exp_atBot, exponent comparison with rpow.

*Already in Lean:* none (only the telescoping step is in GrokFixedIndex).

*Depends on:* LB-L004.

*Note:* The numerical table is LB-L006. LBSketches (Lean 4.33.1, Mathlib 0df444a): sketch (sorry).

### 34. LB-L006  Exact threshold arithmetic: clog 2 k at k = 64, 65, 128, 129, 256, 257, 512, 513, 2048, 2049, 4096, 4097

*Level L1, value 4, effort S.* Nat.clog 2 k: 6,7,7,8,8,9,9,10,11,12,12,13. The refereed-only index is 4096, not 2048 (the published Essential Number Theory version states 1/12).

```lean
theorem LB_L006_thresholds :
    Nat.clog 2 64 = 6 ∧ Nat.clog 2 65 = 7 ∧ Nat.clog 2 128 = 7 ∧ Nat.clog 2 129 = 8 ∧
    Nat.clog 2 256 = 8 ∧ Nat.clog 2 257 = 9 ∧ Nat.clog 2 512 = 9 ∧ Nat.clog 2 513 = 10 ∧
    Nat.clog 2 2048 = 11 ∧ Nat.clog 2 2049 = 12 ∧ Nat.clog 2 4096 = 12 ∧ Nat.clog 2 4097 = 13 := by
  first | decide | norm_num [Nat.clog] | simp [Nat.clog]

```

*Elab (this pass):* elaborates, sorry-free.

*Proof method:* decide; if Nat.clog is irreducible use Nat.clog_pow / Nat.clog_le_iff_le_pow (names unconfirmed).

*Note:* See LBSketches.lean elaboration result in the md. LBSketches (Lean 4.33.1, Mathlib 0df444a): elaborates, sorry-free.

### 35. LB-L010  Exclusion theorems: no power law, no polylog, no stretched exponential outside [1/12,1/2], no log-power for k = 3

*Level L0, value 4, effort M.* r_3 is not asymptotic to c N^alpha (Behrend + Roth), not to c N/(log N)^A (Kelley-Meka), not to a N exp(-c (log N)^theta) for theta < 1/12 or theta > 1/2; the historical log-power hypothesis T2 is refuted; candidate F = N exp(-(a L^theta + b log L)) is refuted unless theta >= 1/6 (if Raghavan holds).

```lean
theorem LB_L010_no_power_law :
    ¬ ∃ c α : ℝ, 0 < c ∧ (fun N : ℕ => (rO 3 N : ℝ)) ~[atTop] (fun N : ℕ => c * (N : ℝ) ^ α) := by sorry

theorem LB_L010_no_polylog :
    ¬ ∃ c A : ℝ, 0 < c ∧ (fun N : ℕ => (rO 3 N : ℝ)) ~[atTop] (fun N : ℕ => c * N / (Real.log N) ^ A) := by
  sorry

```

*Elab (this pass):* sketch (sorry).

*Proof method:* power law: Mathlib rothNumberNat_isLittleO_id + Behrend.roth_lower_bound; polylog and stretched-exp are L4 (need KM / EHPS as hypotheses).

*Already in Lean:* grok-dossier/lean-ci/proofs/GrokFV142Variants.lean (maxCard_three_isLittleO, behrend_maxCard_three, three_noPowerLaw; rc=0, no sorry); erdos142-opus-computation/lean_drafts/FV142Variants.lean (three_noPolylog, three_noStretchedExp_outside: sorry); opus-dossier/lean/Opus142Variants.lean.

*Depends on:* LB-F005;LB-B001.

*Note:* Polylog and stretched-exp exclusions need Kelley-Meka as a hypothesis (state as conditional). LBSketches (Lean 4.33.1, Mathlib 0df444a): sketch (sorry).

### 36. LB-F003  maxCard k N = extremalNumber k N for k >= 2 (formal-conjectures vs OpenAI definitions)

*Level L0, value 4, effort S.* FC IsAPOfLengthFree and OpenAI APFree agree on subsets of Icc 1 N for k>=2; they differ at k = 0, 1.

```lean
theorem LB_F003_maxCard_eq_rO (k N : ℕ) (hk : 2 ≤ k) : maxCard k N = rO k N := by sorry

```

*Elab (this pass):* sketch (sorry).

*Proof method:* existing proof.

*Already in Lean:* erdos142-opus-computation/lean_drafts/FV142BridgeB.lean (maxCard_eq_extremalNumber, fc_isAPOfLength_of_pos; rc=0); neon4-dossier/lean/Neon4Erdos142/FormalAudit.lean (oai_eq_fc_of_ge_two).

*Note:* FC itself contains no such bridge and no open PR touches it (C:0660). LBSketches (Lean 4.33.1, Mathlib 0df444a): sketch (sorry).

### 37. LB-F004  FC three-term maximum equals Mathlib rothNumberNat for every natural N (including 0)

*Level L0, value 4, effort S.* maxCard 3 N = addRothNumber (Icc 1 N) = rothNumberNat N, so level (i) log r_k ~ log N is formally reachable.

```lean
theorem LB_F004_roth_bridge (N : ℕ) : rd 3 N = rothNumberNat N := by sorry

```

*Elab (this pass):* sketch (sorry).

*Proof method:* addRothNumber_Ico + translation invariance of ThreeAPFree.

*Already in Lean:* docs/research/HistoricalFindings.lean (maxCard_three_eq_rothNumberNat; receipt rc=0).

*Depends on:* LB-F003.

*Note:* In LBSketches.lean the statement is for the decidable rd; names rothNumberNat and ThreeAPFree confirmed. LBSketches (Lean 4.33.1, Mathlib 0df444a): sketch (sorry).

### 38. LB-F005  Sharpen Mathlib Behrend.roth_lower_bound from constant 4 to 2 sqrt(2 ln 2) (and then EHPS 2 sqrt(ln(24/7)))

*Level L3, value 4, effort L.* Mathlib proves N exp(-4 sqrt(log N)) <= rothNumberNat N; Behrend gives constant 2 sqrt(2 ln 2) = 2.35482; EHPS 2.220039; 555tery 2.219010.

```lean
theorem LB_F005_behrend_sharp (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (N : ℝ) * Real.exp (-(2 * Real.sqrt (2 * Real.log 2) + ε) * Real.sqrt (Real.log N))
        ≤ rothNumberNat N := by sorry

```

*Elab (this pass):* sketch (sorry).

*Proof method:* optimise the digit dimension in Mathlib Behrend.sphere/roth_lower_bound_explicit; Real.add_pow_le_pow_mul_pow_of_add_eq_one not needed.

*Already in Lean:* none (Mathlib: Behrend.roth_lower_bound with constant 4, rothNumberNat_isLittleO_id; names confirmed).

*Depends on:* LB-F004.

*Note:* Elkin gain of sqrt(log N) and the EHPS/555tery blocks are L4 (LB-C002..C004). LBSketches (Lean 4.33.1, Mathlib 0df444a): sketch (sorry).

### 39. LB-C001  Ordering of the k = 3 lower-bound constants: 555tery < Strjker < EHPS < Behrend (natural logs)

*Level L3, value 4, effort S.* 2 sqrt(ln(250/73)) = 2.219010 < Strjker 2.219927 < EHPS 2 sqrt(ln(24/7)) = 2.220039 < Behrend 2 sqrt(2 ln 2) = 2.354820; every record constant has the form 2 sqrt((2/d) ln(1/mu)) with rational mu.

```lean
theorem LB_C001_555_lt_EHPS : Real.log (250 / 73) < Real.log (24 / 7) :=
  Real.log_lt_log (by norm_num) (by norm_num)

theorem LB_C001_EHPS_lt_Behrend : Real.log (24 / 7) < 2 * Real.log 2 := by
  have h4 : (2 : ℝ) * Real.log 2 = Real.log 4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  rw [h4]
  exact Real.log_lt_log (by norm_num) (by norm_num)

theorem LB_C001_sqrt_order :
    2 * Real.sqrt (Real.log (250 / 73)) < 2 * Real.sqrt (Real.log (24 / 7)) := by
  have h : 0 ≤ Real.log (250 / 73) := Real.log_nonneg (by norm_num)
  have := Real.sqrt_lt_sqrt h LB_C001_555_lt_EHPS
  linarith

theorem LB_C001_strjker_one_cell : (49 : ℚ) / 576 + 1 / 41472 = 3529 / 41472 := by norm_num

```

*Elab (this pass):* elaborates, sorry-free.

*Proof method:* Real.log_lt_log (proved in LBSketches.lean), Real.sqrt_lt_sqrt; decimals need log bounds (Real.log_two_gt_d9 etc.).

*Note:* Strjker < EHPS needs the exact certificate mu (LB-C004). LBSketches (Lean 4.33.1, Mathlib 0df444a): elaborates, sorry-free.

### 40. LB-B001  Raghavan hypothesis and the G_3 window: 1/6 <= liminf log G_3/loglog N <= limsup <= 1/2

*Level L4, value 4, effort M.* With G_3(N) = log(N/r_3(N)) and lambda = log G_3/loglog N: Raghavan Theorem 1.4 (r_3 <= N exp(-c (log N/loglog N)^(1/6)); unrefereed, v3 15 May 2026) gives liminf >= 1/6; EHPS/Behrend gives limsup <= 1/2; refereed window is [1/12, 1/2]; the "shape pinned down" wording is too strong.

```lean
def RaghavanBound : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
    (rO 3 N : ℝ) ≤ N * Real.exp (-c * (Real.log N / Real.log (Real.log N)) ^ (1 / 6 : ℝ))

noncomputable def lam3 (N : ℕ) : ℝ :=
  Real.log (Real.log ((N : ℝ) / rO 3 N)) / Real.log (Real.log N)

theorem LB_B001_window_lower (h : RaghavanBound) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, 1 / 6 - ε ≤ lam3 N := by sorry

```

*Elab (this pass):* definitions only; sketch (sorry).

*Proof method:* derive from the hypothesis: log log (N/r) >= log (c (log N/loglog N)^(1/6)) = (1/6) loglog N - (1/6) logloglog N + log c.

*Already in Lean:* erdos142-opus-computation/lean_drafts/FV142Variants.lean (LamWindow, window_three_of_raghavan: sorry).

*Depends on:* LB-L005.

*Note:* The hypothesis is an arXiv preprint with alleged statement-level defects (Kiral E1-E3): never promote to a theorem. LBSketches (Lean 4.33.1, Mathlib 0df444a): definitions only; sketch (sorry).

## 5. Tests and challenges, per group

Three kinds of artefact, one per group where the group has statements: **negative tests** (statements that must fail), **tamper tests** (a correct certificate with one byte changed must be rejected), and **comparator-style challenges** (a short trusted statement file `ChallengeX.lean` that imports only Mathlib and the shared definitions, and a separate `SolutionX.lean`; the replay checks that the solution proves exactly the challenge statement with axioms limited to `propext`, `Classical.choice`, `Quot.sound`). The OpenAI `ErdosReciprocal` challenge is the template (imports only Mathlib, solution in a separate module, permitted axioms listed).

| group | negative tests (must fail) | tamper tests | challenge statements |
|---|---|---|---|
| E errata | `rd 3 9 = 4`; `rd 3 9 <= rd 3 3 * rd 3 3`; `rd 4 7 = 6`; `maxCard 1 N = 0`; `fb 3 (Icc 1 1) 2 = 1`; the GGK set with the non-zero-digit condition on the OUTER level proved 3-AP-free; Lemma G with `M + 2L = N + 2` (concrete failure: `rd 4 2 < rd 3 2 + rd 4 1`, instance k=3, M=2, L=1, N=2, found by brute force and kept in `LBSketches2.lean`) | change `5` to `6` in the E001 table row; swap the base-5 digit order in E002; flip the sign of one digit | `ChallengeErrata.lean` containing LB-E001, E002, E005, E006, E007, E010, E011 as `theorem ... := by sorry` plus `ChallengeErrataNeg.lean` containing the false statements as `example ... : False := by sorry` shaped so a solution must refute them |
| V values | every frontier value off by one (`rd 3 211 = 42`, `= 44`); `r_3(212) = 43` must NOT be provable until a certificate exists (policy test: no declaration named `*_212_eq_43` may exist outside a file marked open); the dump values `r_3(100) = 30`, `r_3(150)` unknown | corrupt one literal of an LRAT proof; drop one element of the 43-element witness; shift the table by one index | `ChallengeValues.lean`: `r3_211`, `r4_142`, `r5_115`, `r6_147`; solution = witness plus checked certificate; statement file is 10 lines |
| D densities | `cycFree 19 19 R19`, `cycFree 28 28 R28`, `cycFree 52 52 R52` (the first step that breaks each word); claiming `beta_3(18) = 8/27`; claiming the intercept 103 for `27 f(n) <= 8n + C`, 235 for `39 f_{4,22}(n) <= 16n + C` (sharp constants) | flip one residue of a word; change `C` by one; reduce the number of rounds in a checkpoint | `ChallengeDensity.lean`: `AffineBound 3 19 27 8 104`, `cycFree 26 27 Cantor27`, `AffineBound 3 27 7 2 30`, `AffineBound 3 39 13 3 85`; each with its sharpness companion `not AffineBound ... (C-1)` |
| L lemmas | submultiplicativity; `r(2N) = 2 r(N)` for all N; `r_{k+1}(N) = r_k(N) + 1`; `r_3(N)/r_4(N)` in `[0.57, 0.75]` for all `N <= 142` (false below 17); threshold index 2048 instead of 4096 for the refereed-only weak ratio | remove the hypothesis `3 <= k` or `M + 2L <= N + 1` and require the proof to break | `ChallengeLemmas.lean`: LB-L001 (three statements), LB-L002, LB-L003 (iff), LB-L006 |
| F formal | `maxCard 1 N = 0`; erdos_142 with `answer := fun _ _ => 0` (must fail: `zero_answer_fails`); the bridge with hypothesis `1 <= k` instead of `1 < k` (false at k = 1: `not_maxCard_one_isLittleO`); `variants_lower_of_erdos3` with `Erdos3At 2` | replace `IsEquivalent.refl` by a non-reflexive witness (`opus-dossier/lean/TamperMustFail.lean` already does) | `ChallengeBridge.lean`: LB-F001, LB-F002, LB-F003, LB-F004 with the OpenAI definitions copied verbatim and pinned to a commit |
| C constants | `log(24/7) < log(250/73)` (wrong direction); `2*sqrt(2*log 2) < 2*sqrt(log(24/7))`; base-2 constant 2.667 used as natural-log | swap two constants in the ordering chain | `ChallengeConstants.lean`: LB-C001 chain and the rational identities LB-C004 |
| B hypotheses | audit test, not a statement: every conditional theorem takes its deep input as an explicit argument and `#print axioms` lists no declaration named after a paper | add an `axiom KMBound : ...` to a copy and require the audit script to flag it | `Hypotheses.lean` registry with `def` only, no `axiom`, and a script that fails on any `axiom` in the proved tier |
| T infrastructure | the LRAT checker rejects a proof with a deleted lemma; the counting DP disagrees with brute force on a mutated recurrence for `n <= 14`; the affine-certificate checker rejects `C-1` | mutate each of the 312 existing DRAT proofs once and require rejection | `ChallengeChecker.lean`: checker soundness statements only |

**Fitting this to the repository.** `opus-dossier/lean/TamperMustFail.lean`, `grok-dossier/lean-core/TamperMustFail.lean` and `neon4-dossier/lean/NegativeTamperTest.lean` already follow the first two patterns for single statements; the plan is to move all of them under one `tests/must_fail/` directory with a runner that asserts the exact error count (the receipt convention `tamper=type-mismatch` of `run_all.sh`), and to add the `ChallengeX/SolutionX` pairs under `challenges/`. `LBTamper.lean` of this pass is the prototype: four false examples, expected error count four.

## 6. Recommended order for the improvement waves

1. **Wave 1 (no new infrastructure; S and M rows).** Consolidate the errata and conventions (LB-E001..E007, E013) into one `Erratum.lean` with the challenge/solution split; replace `FV142BridgeA`'s sorried block-gluing lemma by an import of `GrokFV142A3` (conflict, Section 7); add `Nat.clog` thresholds (LB-L006), `rd_mono/succ/subadd` (LB-L001), Lemma G (LB-L002), the Roth bridge (LB-F004), level (i) (LB-L018), the constant order (LB-C001), and the guards LB-F016, LB-E019.
2. **Wave 2 (witness data, `decide`).** Generate `cycFreeK` lower-bound statements for every periodic word in the registers (`lab/` JSON) with a script; embed the Pegg 128-element set (LB-V005), the 43-element witness (already L0) and the frontier witnesses for k=4,5,6. All L1.
3. **Wave 3 (infrastructure, L).** LB-T002 counting DP; LB-T003 affine-certificate checker generalising `Cutoff22Induction` from 22 to arbitrary cutoffs; LB-T001 LRAT checker. These three unlock LB-V001, V004, D002..D013, V008 and are the critical path.
4. **Wave 4 (certificates).** In order of cost: D002 (period 19), D010, D009, D005, D004 (needs the compressed route), D006; then V001/V004.
5. **Wave 5 (Mathlib analysis).** LB-L005 threshold rule, LB-L007 regular variation ladder, LB-F005 Behrend constant, LB-L010 exclusions with Kelley-Meka as hypothesis.
6. **Wave 6 (hypothesis registry).** One `Hypotheses.lean` with `def KMBound`, `RaghavanBound`, `OpenAIThm11`, `GreenTao2017`, `LSS2024`, `EG`, ... and the conditional theorems that consume them; never an `axiom`.

Dependencies, as a short list: T003 -> D001..D021; T001 -> V001, V004, E008; T002 -> V007, V008, C006; L001 -> L002..L009, V023; F003 -> F001, F002; L006 -> L005 -> L004; F004 -> L018, F005, B001.

## 7. Findings of this pass (one class each)

| id | class | finding | fix |
|---|---|---|---|
| LBF-1 | conflict | `erdos142-opus-computation/lean_drafts/FV142BridgeA.lean` still carries `sorry` in the block-gluing lemma A3 (receipt: 1 sorry warning, 2 theorems depend on `sorryAx`) while `grok-dossier/lean-ci/proofs/GrokFV142A3.lean` proves `exists_free_not_summable` and `variants_lower_of_erdos3` with 0 sorry. | Import the Grok lemma into the Opus draft or retire the draft; one bridge file in the proved tier. |
| LBF-2 | gap | No Lean-side UNSAT-certificate checking exists in any repository file. The 312 certificates (`GR39`, `GR206`: k=3 to N<=77, k=4 to 67, k=5 to 102, k=6 to 80) are checked by drat-trim and by cake_lpr (verified in HOL4) outside Lean, and their trusted base is the unverified CNF encoding. Every upper-bound exact value in the registers depends on this. Lean core does expose `Std.Tactic.BVDecide.Reflect.verifyCert` (confirmed by `#check` in this pass). | LB-T001: use verifyCert on the existing certificates and prove the encoding once; start with k=3, N<=77. |
| LBF-3 | gap | The three-term upper-bound certificates for D = 13..26 (6/19 and 8/27 plateaus, up to 14,273,328 vertices) and D = 39..51 (3/13, 11,481,450 histories) have no Lean proof; Lean has the lower-bound words, the strict-prefix argument at cutoffs 27 and 28, the four-term cutoffs 22 (through compression) and 23..26, and the five-term ladder. | LB-T003 and a compressed state for k=3. |
| LBF-4 | hole | The converse half of the dyadic criterion (finite sum implies #3(k)) is a paper proof in this repository; the formal proof lives only in OpenAI's library (`hasAP_of_not_summable_reciprocal`). | LB-L003: prove it locally (translate an extremal set into each dyadic block). |
| LBF-5 | concern | A raw grep for the word `sorry` over-counts: for example `GrokSandwichLower.lean` and `GrokThm55.lean` contain the word but their receipts show 0 sorry warnings. A fence audit must read compiler output, not text. | Use `declaration uses sorry` from the build log (as `run_all.sh` does). |
| LBF-6 | issue | Receipts cover 17 of the 19 files in `run_all.sh` at HEAD; `GrokU.lean` and `GrokChallenges.lean` are in the manifest without a receipt. | Re-run the replay with the current manifest. |
| LBF-7 | blindspot | No table-backed theorem embeds the hash of the data file it depends on (A003002..A003005 b-files, `certificates.json`). | LB-T008: put the SHA-256 in a docstring and in the CI check. |
| LBF-8 | error | Ledger row `E142-C-0628` states that formal-conjectures has `r_1 = 0`; it is refuted by `maxCard_one` (r_1 = N) and corrected in rows 0591 and 0664. Rows citing it must not be formalized as written. | Use LB-E004. |
| LBF-9 | problem | Several ledger rows carry the label `numerical` for exact integer or rational facts that are one `norm_num` away (for example the 534 S-units, `E142-C-0451`, and 6/19 - 8/27 = 10/513, `E142-C-0469`). They are better stated as L1 theorems than as floating-point tables. | Re-label when the Lean statement lands. |
| LBF-10 | dilemma | Level L2 rows can be closed either with a kernel-checked checker (slow, small states) or with a native checker plus an explicit trust note (fast, large states). The D=19 and D=39 certificates force the second choice unless the state is compressed. | Decide per row; record the trust base next to the theorem. |
| LBF-11 | issue | The decimal `lim SA_R2(N)/N <= 0.47588195` is superseded by `109452849/230000000` (`AGRD1`); `white-paper/ERDOS_142_ATLAS.json` still prints the old decimal (`GR196`). | State the rational in Lean (LB-D017) and generate the decimal from it. |
| LBF-12 | concern | Statement defects found while mapping: `F:GR93` (the comment in `lean/Erdos142Patched.lean` says "single sorry" but there are two); `LEAN_WILLS.md` carries 126 BOUND rows all "still open" although the L0 rows of this backlog (for example the finite frontier and the cutoff ladder) are already in Lean. | Regenerate the wills from this backlog (`already_formalized_where`). |

## 8. Gaps in this backlog itself

- Rows are grouped by Lean target; per-D and per-N atomic rows are in the `source_refs` of the group rows and in `LB_backlog_map.csv`, not one CSV row each. A per-D expansion (52 values of `beta_3(D)`, 26 of `beta_4(D)`) is generated mechanically in Wave 2.
- The 139 FINDINGS rows in the documentary bucket `LB-X301` were assigned by exclusion (no row cited them) after a keyword scan of the rest; a reader should expect a handful (for example `GR122`, `GR181`, prior-art corrections) to deserve their own L5 row.
- The sketch statements use my own `rd`/`rO`/`cycFreeK`/`BDFreeS` definitions; the equivalence `rd = rO` for `k >= 1` and the match with the formal-conjectures `maxCard` are stated (LB-F003) but not proved in this pass.
- The OpenAI library, LeanAPAP and the 555tery/Strjker repositories were not elaborated; all statements about them are from the ledger.
- Mathlib names not confirmed: see Section 3.4 for the names that failed under `#check` in this pass; names used in the CSV method column with "(unconfirmed)" were not tried.

## 9. Files written

- `research_notes/Erdős 142 Opus research dossier/32_lean_backlog.md` (this file)
- `research_notes/Erdős 142 Opus research dossier/reconciled/LB_backlog.csv`
- `research_notes/Erdős 142 Opus research dossier/reconciled/LB_backlog_map.csv`
- `research_notes/Erdős 142 Opus research dossier/reconciled/LBSketches.lean`, `LBSketches2.lean`, `LBTamper.lean` (scratch copies of the elaborated sketch files)

The two CSV files carry no banner line, so that they stay machine-readable, as the other CSV files in `reconciled/` do; the banner and author line are in this file and in the three `.lean` files.
