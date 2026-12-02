AI-assisted working document, not peer-reviewed.
Prepared for the user by claude-sonnet-5-5 (repo campaign, Lean/Mathlib auditor), 2026-12-01 PT.

# 31. Lean audit: the Mathlib-dependent Lean in the repository

Scouting and design pass. Nothing outside the notes folder was changed. Every claim below carries a label from the repository vocabulary (`verified`, `computer-assisted`, `derived`, `unverified`, `reported`, `conjecture`, `speculation`, `paper-only`, `proof-checked`) and every finding exactly one class (bug, error, issue, problem, concern, dilemma, conflict, gap, hole, blindspot). No file below solves, or claims to solve, Erdős #142.

## 0. Provenance and method

| Item | Value |
|---|---|
| Repository commit audited (HEAD at start) | `c2aa10bf7735549c4288f9a298005f264be1a764` |
| Main moved during the run | to `fb4c61df10fec974eada50f6298da4b9dd494da7`; the only `.lean` changes are three NEW files (`grok-dossier/lean-ci/proofs/GrokChallenges.lean`, `grok-dossier/lean-ci/proofs/GrokU.lean`, `grok-dossier/lean-core/GrokWitness.lean`) that are not part of the audited commit (finding LM15; the two Mathlib-dependent ones were added to `run_all.sh`, now 19 files, and I elaborated them separately in section 4.6) |
| Trusted environment (receipts) | Lean v4.33.1 (commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`), Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` (official cache, 8,689 files), formal-conjectures `72c0a4648ab62d881b1d133312509813a348d6fd` |
| Receipts relied on | the Windows replay of `grok-dossier/lean-ci/run_all.sh` (17 `RESULT` lines, `expect.sh`: "Verified 17 Lean compilation receipts.", per-file logs, `SOURCES.sha256`); also copied into `erdos142-opus-computation/lean_ci_windows/receipts_2026-12-01.txt` |
| Receipt/source match | all 17 hashes in the receipts' `SOURCES.sha256` equal the SHA-256 of the corresponding blob at `c2aa10b` (checked by me), so the receipts describe exactly the files audited here (`verified`) |
| My own elaborations | the same toolchain, Mathlib and formal-conjectures, run one file at a time under the machine-wide Mathlib lock, in a scratch folder outside the repository, on an exported snapshot (`git archive c2aa10b`) |
| Core-only files | compiled with the repository's own pin, Lean v4.35.0 (commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`), no Mathlib |
| Not done | no `lake build`, `lake update`, cache command, download or git clone; the OpenAI package (Lean v4.34.1, Mathlib `d13f23b`) was NOT available, so the four `openai_*.lean` snapshots are "not elaborated" |

Conventions in this note: "FC" is google-deepmind/formal-conjectures; "OAI" is openai/math; `r_k(N)` is the largest size of a subset of `{1,…,N}` with no non-trivial `k`-term arithmetic progression (`maxCard k N` in Lean).

## 1. Headlines for the planner

1. All 17 manifest files elaborate with no error at the pinned toolchain. Sorry-bearing files are exactly the two drafts (`FV142BridgeA.lean`: 1 `sorry`; `FV142Variants.lean`: 7 `sorry`). I re-ran the headline files with extra `#print axioms` lines (section 4).
2. **The one `sorry` in `FV142BridgeA.lean` (A3, `exists_free_not_summable`) can be dropped.** The Grok proof has an identical statement and is sorry-free; I elaborated a copy of `FV142BridgeA.lean` with the Grok body pasted in (section 5). `FV142V.three_noPowerLaw` can likewise be replaced by `GrokFV.three_noPowerLaw`, so `FV142Variants.lean` drops from 7 to 6 sorries.
3. **`neon4-dossier/upstream-proposal/FormalConjectures142Patch.lean` checks nothing**: everything after the header is one block comment (lines 18-93); the module is empty and its manifest receipt (`rc=0`) is vacuous. Un-commented, it still fails to parse (a dangling docstring before `end Erdos142`); with that one fix the three open statements type-check (finding LM01, section 4.4).
4. The receipts' "sorryAx_theorems=0" is vacuous for files that print no axioms (`GrokSandwichLower`, `GrokThm55`, most of `GrokCor59`, most of `GrokStatements`); the headline theorems `thm5_3`, `thm5_5`, `cor5_9_of_prop5_8` are never axiom-checked in the receipts (LM02). My re-run adds the prints (section 4).
5. Four verbatim copies of the FC definitions (`Opus142.*`, `Opus142B.*`, `Opus142R.*`, `FV142B.*`) at two older FC commits, instead of `import FormalConjecturesForMathlib.Combinatorics.AP.Basic`, which the trusted environment already builds (LM04).
6. Mathlib already contains the 3-term endpoints: `rothNumberNat_isLittleO_id` (Roth) and `Behrend.roth_lower_bound` (Behrend); the `FV142Variants` docstrings say the bridge `rothNumberNat = maxCard 3` is "not written", but it is written (`HistoricalFindings.maxCard_three_eq_rothNumberNat`, an equality, and the Grok sandwich). The whole `k = 3` Roth/Behrend layer is therefore available; several `sorry` in `FV142Variants.lean` are statements that can be proved today (LM08). Kelley-Meka, Bloom-Sisask, Szemerédi for `k ≥ 4`, Green-Tao, Leng-Sah-Sawhney and O'Bryant are NOT in Mathlib.
7. The Mathlib-dependent Lean is not a Lake package: modules are found only because `run_all.sh` flattens everything into one folder (LM06). Three Lean toolchains (4.33.1 for Mathlib, 4.34.1 for the OAI package, 4.35.0 for the core-only files) and three FC revisions (`b33be91`, `d0fda09`, `72c0a46`) coexist.

## 2. Inventory of the 73 `.lean` files at `c2aa10b`

Classified by their `import` lines (`git ls-tree` at the commit, then read).

| Class | Count | Files |
|---|---|---|
| A. In the Mathlib manifest (`run_all.sh`) | 17 | wave 1: `opus-dossier/lean/{Opus142Vacuity,Opus142Bridge,Opus142Variants,TamperMustFail}.lean`, `erdos142-opus-computation/lean_drafts/FV142BridgeB.lean`, `lab/sparse_formal/FormulaAudit.lean`, `neon4-dossier/upstream-proposal/FormalConjectures142Patch.lean`; wave 2: `lean_drafts/FV142BridgeA.lean`, `lean_drafts/FV142Variants.lean`, `grok-dossier/lean-ci/proofs/GrokStatements.lean`; wave 3: `GrokFV142A3`, `GrokFV142Variants`, `GrokSandwichLower`, `GrokCor59`; wave 4: `GrokThm55`, `GrokFixedIndex`, `docs/research/HistoricalFindings.lean` |
| B. Mathlib-dependent, NOT in the manifest | 9 | `lab/astra_heisenberg/OddCoordinates.lean` (imports `Mathlib.Tactic.Ring`, `Mathlib.Tactic.LinearCombination` only); `erdos142-opus-computation/lean_drafts/scratch_elab/{FV142BridgeA,FV142BridgeB,FV142Variants}.lean` (byte-identical mirrors of the `lean_drafts` files, checked by SHA-256); `opus-dossier/sources/lean__ComparatorChallenges__ErdosReciprocal.lean` (`import Mathlib`, one `sorry` by design); `opus-dossier/sources/openai_{Progressions_Main,Results_Basic,Results_Conclusions,Results_Reciprocal}.lean` (need the `OAI.*` package; not elaborable here) |
| C. Core-only (`import Std`, `import Lean`, or no import) | 47 | `lean/*.lean` (12), `neon4-dossier/lean/**` (13), `lab/**` (19: `CutoffDoubling`, `astra_heisenberg/{CosetCounterexample,CosetRelaxation,FiveTerm,FiveTermIncrements}`, `atlas_review_20261130/{CutoffDensity,CyclicDensity,FiveTermCutoffs,StrictPrefix28}`, `comb042_replay/*`, `cutoff22-23-55/*`, `cutoff22-future/*`, `cutoff22-lower/*`, `sparse_formal/{LocalWindows,OneThreeDensity}`, `witness211/*`), `grok-dossier/lean-core/{GrokFinite,TamperMustFail}.lean`, `grok-dossier/tsotchke-lab/moonlab/RosenbergAP3.lean` |

Correction to the brief: `lab/sparse_formal/LocalWindows.lean`, `lab/CutoffDoubling.lean` and `lab/atlas_review_20261130/{StrictPrefix28,FiveTermCutoffs}.lean` import only `Std` (or nothing). They are core-only, not Mathlib-dependent, and are covered by the core CI job (`.github/workflows/ci.yml`, `lean-neon4`; `scripts/verify_frontier_lean.py`). I still elaborated them (section 4.3).

Custom `axiom`, `admit`, `implemented_by`, `unsafe`, `opaque`, `extern`: none in any `.lean` file at `c2aa10b` (`git grep` over all 73 files; the only textual hits are English prose or negations inside comments, e.g. "external", "admit a limiting exponent", "No `sorry`, `admit`"). `native_decide` occurs 9 times, every time inside a comment that says it is NOT used (`FV142BridgeB.lean` and its mirror, `GrokCor59`, `GrokSandwichLower`, `GrokThm55`, `GrokFinite`, `lean/FiniteFrontier`, `Neon4Erdos142/ExactWitnesses`, `Opus142Bridge`); `verified` by grep, consistent with `scripts/lean_sorry_fence_audit.py` (which masks comments).


## 3. File-by-file audit (manifest files first)

Exact statements of every `theorem`, `lemma`, `def`, `abbrev`, `inductive` and `structure` are reproduced mechanically in Appendix A (proof bodies elided as `...`). Here: imports and pins, plain-mathematics meaning of each headline statement, proof status. "Receipt" = the replay `RESULT` line; "my re-run" = section 4.

### 3.0 Imports and revisions needed, per file

All Mathlib-dependent files were checked at ONE environment: Lean v4.33.1, Mathlib `0df444a`, FC `72c0a46` (nothing else was available; whether they compile at other revisions is `unverified`). "copy" means the definitions are pasted into the file at the stated upstream commit.

| File | Local imports | Library imports | Upstream definitions it copies |
|---|---|---|---|
| `opus-dossier/lean/Opus142Vacuity.lean` | none | `Mathlib` | FC AP `b33be91` |
| `opus-dossier/lean/Opus142Bridge.lean` | none | `Mathlib` | FC AP `b33be91`; OAI `Model.lean` `3344da5` |
| `opus-dossier/lean/Opus142Variants.lean` | none | `Mathlib` | FC AP `b33be91` |
| `opus-dossier/lean/TamperMustFail.lean` | none | `Mathlib` | none |
| `lean_drafts/FV142BridgeB.lean` | none | `Mathlib` | FC AP `d0fda09`; OAI `3344da5` |
| `lean_drafts/FV142BridgeA.lean` | `FV142BridgeB` | `Mathlib` | via B |
| `lean_drafts/FV142Variants.lean` | `FV142BridgeB` | `Mathlib` | via B |
| `lab/sparse_formal/FormulaAudit.lean` | none | `FormalConjecturesForMathlib.Combinatorics.AP.Basic`, `Mathlib.Analysis.Asymptotics.AsymptoticEquivalent`, `Mathlib.Analysis.SpecialFunctions.Log.Basic`, `Mathlib.Tactic.{DeriveCountable,Linarith,NormNum}` | none (imports upstream: the only file that does) |
| `neon4-dossier/upstream-proposal/FormalConjectures142Patch.lean` | none | (inside a comment) `module`, `public import FormalConjecturesUtil` | none |
| `grok-dossier/lean-ci/proofs/GrokStatements.lean` | `FV142BridgeB` | `Mathlib` | via B |
| `.../GrokFV142A3.lean` | `FV142BridgeB`, `FV142BridgeA` | `Mathlib` | via B |
| `.../GrokFV142Variants.lean` | `FV142BridgeB`, `FV142Variants` | `Mathlib` | via B |
| `.../GrokSandwichLower.lean`, `GrokCor59.lean` | `GrokStatements` | (transitive) | via B |
| `.../GrokThm55.lean` | `GrokSandwichLower`, `GrokFV142Variants` | (transitive) | via B |
| `.../GrokFixedIndex.lean` | `GrokCor59` | (transitive) | via B |
| `docs/research/HistoricalFindings.lean` | `FormulaAudit`, `GrokFV142Variants` | (transitive: FC AP, Mathlib) | via B; also uses upstream `Set.IsAPOfLengthFree.maxCard` directly |
| `lab/astra_heisenberg/OddCoordinates.lean` | none | `Mathlib.Tactic.Ring`, `Mathlib.Tactic.LinearCombination` | none |
| `opus-dossier/sources/lean__ComparatorChallenges__ErdosReciprocal.lean` | none | `Mathlib` | OAI `HasAP`, `reciprocalTerm` (own namespace `OAI.Erdos3`) |
| `opus-dossier/sources/openai_*.lean` (4 files) | `OAI.Combinatorics.Progressions.*` (not vendored) | `Mathlib` | they ARE the OAI sources; Lean v4.34.1, Mathlib `d13f23b` per `FV142BridgeB.lean` header |

The local imports are bare module names (`import FV142BridgeB`): they resolve only in the flat folder that `run_all.sh` builds (LM06).

### 3.1 `erdos142-opus-computation/lean_drafts/FV142BridgeB.lean` (377 lines; Opus lane, "FV")

* Imports: `Mathlib`. Pins: FC `d0fda0934a9d758a213534fe0c14936c4386f777` (definitions copied verbatim into namespace `FV142B`), OAI `3344da59991ed94f9ba711217b29c1d760badfa6` (`Model.lean` definitions copied into `FV142B.OAI`). Header says the OAI lemma lives in Lean v4.34.1 / Mathlib `d13f23b` and is therefore re-derived, not imported.
* Receipt: `rc=0 errors=0 sorry_warnings=0 sorryAx_theorems=0`. Axioms of all 11 printed declarations: `propext, Classical.choice, Quot.sound`. Status: `proof-checked` (kernel, standard axioms).
* Meaning of the statements:

| Declaration | Plain mathematics |
|---|---|
| `maxCard k N` (copy of FC) | `r_k(N)`: supremum of `#S` over `S ⊆ {1..N}` such that no subset of `S` is an AP of length `k` in the FC sense (exactly `k` elements, `a + n•d`, `n < k`). |
| `OAI.extremalNumber k N` | max `#S`, `S ⊆ {1..N}`, with no `a, a+d, …, a+(k-1)d ∈ S`, `d > 0`. |
| `OAI.QuantitativeDensityBound k` | there are `C, c, η > 0` with `r_k^{OAI}(N) ≤ C·N·exp(-c (log log N)^{1+η})` for all `N ≥ 3`. |
| `OAI.QuantitativeDensityTheorem` | the previous for every `k ≥ 3` (a Prop; OpenAI's Lean file proves it, here it is only a hypothesis). |
| `LogarithmicBound k B` | `∃ C > 0, ∀ N ≥ 3, r_k^{OAI}(N) ≤ C N / (log N)^B`. |
| `maxCard_eq_extremalNumber (hk : 2 ≤ k) (N)` | for `k ≥ 2` the FC and OAI extremal functions are equal. |
| `extremalNumber_two_le_one` | `r_2 ≤ 1`. |
| `logarithmicBound_two_two` | `LogarithmicBound 2 2` outright (`r_2 ≤ 1` and `(log N)^2 ≤ 4N`). |
| `isLittleO_of_logarithmicBound_two` | `LogarithmicBound k 2 ⇒ r_k^{OAI} = o(N / log N)`. |
| `variants_lower_of_logarithmic (hlog : ∀ k ≥ 3, LogarithmicBound k 2) (k) (1 < k)` | the FC statement `erdos_142.variants.lower`: `r_k(N) = o(N / log N)` for every `k > 1`, from the logarithmic bound at every `k ≥ 3`. |
| `logarithmicBound_of_quantitativeDensityBound (h) (hB : 0 < B)` | `QDB k ⇒ LogarithmicBound k B` for every `B > 0` (the `(log log N)^{1+η}` saving beats every power of `log N`). Re-derived, not imported from OAI (`UniformRelativePatchSource.lean`, line 53 per the header). |
| `variants_lower_of_quantitativeDensityTheorem` | `QDT ⇒ variants.lower`. Conditional; `QDT` is a hypothesis. |
| `maxCard_one`, `extremalNumber_one`, `conventions_disagree_at_one` | FC convention `r_1(N) = N`; OAI convention `r_1 = 0`; they differ for `N ≥ 1`. |

* Concern LM05 (pins): the OAI revision `3344da5` here differs from the revision `adc7f1241b42e322a6451854ab7e4b4c146bf78a` cited in the FC docstring of `erdos_3` (read in the trusted worktree). No file in the repository checks that `Model.lean` is unchanged between the two.

### 3.2 `erdos142-opus-computation/lean_drafts/FV142BridgeA.lean` (300 lines)

* Imports: `Mathlib`, `FV142BridgeB` (flat-folder import, see LM06). Pin: FC `d0fda09` (through B).
* Receipt: `rc=0 errors=0 sorry_warnings=1 sorryAx_theorems=2` (the sorry is line 174; the two `sorryAx` declarations are `summable_dyadic_of_erdos3At` and `variants_lower_of_erdos3`). Status: `proof-checked` for 6 of 8 printed declarations; the headline is conditional on one unproved lemma.
* Meaning:

| Declaration | Plain mathematics |
|---|---|
| `Erdos3Statement` | FC `erdos_3`: every `A ⊆ ℕ` with `Σ_{a∈A} 1/a = ∞` contains FC progressions of arbitrarily large length (`∃ᶠ k in atTop`). Taken as a hypothesis. |
| `Erdos3At k` | the same for one length `k`. |
| `dyadic k m` | `a_m = r_k(2^m) / 2^m`. |
| `erdos3At_of_statement` | (A0) `Erdos3Statement ⇒ Erdos3At k` for every `k` (truncate a long progression). |
| `maxCard_mono`, `extremalNumber_two_mul_le`, `dyadic_antitone` | (A1)(A2) `r_k` is monotone, `r_k(2N) ≤ 2 r_k(N)` for `k ≥ 2`, so `a_m` is non-increasing. |
| `exists_free_not_summable (k) (3 ≤ k) (¬ Summable (dyadic k))` | (A3) if `Σ a_m` diverges there is a `k`-AP-free `A ⊆ ℕ` with `Σ_{a∈A} 1/a = ∞`. **`sorry`.** |
| `summable_dyadic_of_erdos3At` | `Erdos3At k ⇒ Σ_m r_k(2^m)/2^m < ∞` (uses A3). |
| `tendsto_nat_mul_of_antitone_summable` | (A4) Olivier/Pringsheim: non-increasing, non-negative, summable `a_m` gives `m·a_m → 0`. Proved. |
| `isLittleO_of_tendsto_nat_mul_dyadic` | (A5) `m·a_m → 0 ⇒ r_k(N) = o(N / log N)` (interpolation between dyadic scales). Proved. |
| `variants_lower_of_erdos3 (h : Erdos3Statement) (k) (1 < k)` | the FC statement of Erdős #3 implies `r_k(N) = o(N/log N)` for every `k > 1`, with no quantitative input. |

* Mathematical check of the 0-in-`A` subtlety: `Erdos3Statement` quantifies over all `A : Set ℕ`, including sets containing `0` (where `1/(0:ℝ) = 0`), so for such `A` it is a different statement from the paper's. The proof only ever applies it to the set built in A3, whose elements are all `> 2·8^n ≥ 2`, so the bridge is unaffected (`derived`).

### 3.3 `erdos142-opus-computation/lean_drafts/FV142Variants.lean` (340 lines)

* Imports: `Mathlib`, `FV142BridgeB`. Pin FC `d0fda09`.
* Receipt: `rc=0 errors=0 sorry_warnings=7 sorryAx_theorems=1` (only `window_three_refereed` is printed with `#print axioms`; the other six sorry'd theorems print nothing, so the `1` undercounts; my re-run prints all seven).
* Design (from the header): no `answer := sorry` slot; open questions are `def … : Prop`; known literature results are `theorem … := by sorry` ("a sorry never means open").
* Seven `sorry`: `window_three_refereed`, `window_three_of_raghavan`, `limsup_rankin`, `weakRatio_4096`, `three_noPowerLaw`, `three_noPolylog`, `three_noStretchedExp_outside`.
* Meaning of the definitions (all `Prop` or data, none proved or disproved here):

| Declaration | Plain mathematics |
|---|---|
| `G k N := log (N / r k N)` | defect, `r = N e^{-G}`. |
| `lamOf f N := log log (N / f N) / log log N`, `lam k N` | exponent of saving `λ(N)`; `λ_k(N)` for `f = r_k`. |
| `ThetaExists k` | `lim_N λ_k(N)` exists (open; shown refutable in principle by `oscillatingModel_not_thetaExists`). |
| `LiminfLamGe`, `LimsupLamLe`, `LamWindow k a b` | ε-form of `a ≤ liminf λ_k ≤ limsup λ_k ≤ b`. |
| `RaghavanBound` | `∃ c > 0, eventually r_3(N) ≤ N exp(-c (log N / log log N)^{1/6})` (hypothesis only; arXiv:2603.27045v3 is unrefereed). |
| `RatioToZero k`, `Er80Some`, `Er80All` | `r_k/r_{k+1} → 0`; for some / every `k ≥ 3` (Erdős [Er80] question; open). |
| `LiminfRatioZero j`, `WeakRatioUpTo J`, `WeakRatioInfinitelyOften` | `liminf r_j/r_{j+1} = 0` as `∀ ε>0, ∃ᶠ N, r_j(N) ≤ ε r_{j+1}(N)`; some `j ∈ [3,J]`; infinitely many `j`. |
| `RegVarDoubling`, `RegVarFull`, `BadDoubling`, `RegVarLogDensity`, `RegVarNatDensity` | `r_k(2N)/r_k(N) → 2`; `r_k(⌊tN⌋)/r_k(N) → t`; density-zero forms (partial densities use `Real.log X`, `X`). |
| `NoPowerLaw k`, `NoPolylog k`, `NoStretchedExp k θ` | `r_k` is not `~ c N^α`; not `~ c N/(log N)^A`; not `~ a N exp(-c (log N)^θ)`. |
| `ParamClass`, `AsymptoticInClass`, `Erdos142Param`, `Erdos142ParamNeg` | `~`-equivalence to some `a N exp(-c (log N)^θ (log log N)^b)`, `a > 0`; its negation. |
| `LadderConstant`, `LadderBoundedFactor`, `LadderRelative` | precision ladder inside the stretched-exponential family. |

* Proved: `erdos_142_tautological` (vacuity), `paramClass_witness_true/false`, `behrendModel_thetaExists`, `lamOf_congr`, `lamOf_rpowModel`, `oscillatingModel_not_thetaExists` (non-vacuity witnesses for the `ThetaExists` and `ParamClass` shapes). All with the three standard axioms.
* Fidelity checks I did by hand (`derived`): `weakRatio_4096` is right (`r_3/r_{4097} = ∏_{j=3}^{4096} r_j/r_{j+1}` has 4094 factors; the `k = 4097` exponent is `1/⌈log₂ 4097⌉ = 1/13 < 1/12`); `NoPowerLaw 3` is right (Roth for `α ≥ 1`, Behrend for `α < 1`); `window_three_refereed` matches the Kelley-Meka `1/12` (refereed) and Behrend `1/2` ends.

### 3.4 `opus-dossier/lean/*.lean` (Opus dossier lane; drafted per its header by an "Antigravity subagent")

Imports `Mathlib` only. FC pin `b33be91e8e889f85f7de0506442871927212ab35` (copied definitions), OAI pin `3344da5` (Bridge). No `sorry`, all axioms standard.

| File | Headline statements and meaning | Receipt |
|---|---|---|
| `Opus142Vacuity.lean` | `erdos_142_with_tautological_answer (k) : (fun N => (r k N : ℝ)) ~[atTop] (fun N => (r k N : ℝ)) := IsEquivalent.refl` (and the `∃ f` and `=Θ` versions): the literal FC statement is closed by `answer := r`. `maxCard_add_le`: `r_k(M+N) ≤ r_k(M) + r_k(N)` (subadditivity). `maxCard_two_mul_le`, `maxCard_le : r_k(N) ≤ N`. `sparse_defect (k a b) : ∀ J, b ^ badCount k a b J * maxCard k (2 ^ J) ≤ a ^ badCount k a b J * 2 ^ J`: at most `C J^{1/n}/log(b/a)` dyadic doublings can be `(a/b)`-defective when `r(2^J) ≥ 2^J e^{-C J^{1/n}}`. | `rc=0`, 0 sorry, 7 axiom lines all standard |
| `Opus142Bridge.lean` | `bridge_variants_lower (h : OAI.QuantitativeDensityTheorem) (k) (1 < k) : (fun N => (maxCard k N : ℝ)) =o[Filter.atTop] (fun N : ℕ => (N : ℝ) / Real.log N)`; `maxCard_le_extremalNumber (hk : 2 ≤ k)` (one direction only); `maxCard_two_le_one`; `maxCard_one : maxCard 1 N = N`; `not_maxCard_one_isLittleO` (the bridge is false at `k = 1`). Same result as `FV142B.variants_lower_of_quantitativeDensityTheorem` (duplicate). | `rc=0`, 0 sorry, 9 axiom lines all standard |
| `Opus142Variants.lean` | statements only: `RatioQuestion`, `SomeAdjacentLiminfZero` (some `j ∈ [3,64]` with `r_j/r_{j+1} < ε` frequently), `ExponentExists k`, `LogAsymptotic k` (`log(N/r_k) ~ c (log N)^β`, `0<β<1`), `behrendType C c β a N := C * N * exp (-c * (log N)^β) * (log N)^a`, `OrderOfMagnitudeBehrendType`, `ParametricAsymptotic`, `RegularVariation`; proved sanity lemmas `ParametricAsymptotic.exists_answer`, `.orderOfMagnitude`. Overlaps `FV142Variants.lean` (section 6). | `rc=0`, 0 sorry |
| `TamperMustFail.lean` | negative control: claims `(fun N : ℕ => (N : ℝ)) ~[atTop] (fun N : ℕ => (2 * N : ℝ))` by `IsEquivalent.refl`; must fail. | `rc=1 errors=1 tamper=type-mismatch` (as required) |

### 3.5 `lab/sparse_formal/FormulaAudit.lean` (Astra lane; 142 lines)

Imports `FormalConjecturesForMathlib.Combinatorics.AP.Basic` (the real upstream, at the trusted `72c0a46`, good) plus Mathlib pieces. Receipt `rc=0`, 0 sorry, 9 axiom lines all standard.

| Declaration | Plain mathematics |
|---|---|
| `maxCard_pos (hN : 1 ≤ N) (k)` | `r_k(N) > 0` for `N ≥ 1`, every `k` (a singleton is progression-free). |
| `candidate_nonzero`, `maxCard_candidate_nonzero` | anything asymptotic to a positive sequence is eventually non-zero (and `r_k`-equivalents are eventually non-zero). |
| `zero_equivalent_zero` | `0 ~ 0`, the degenerate case of `~`. |
| `exclude_littleO_scale` | `r = o(f)` and `f ≠ 0` eventually exclude `r ~ f`. |
| `Formula` (inductive), `Formula.eval` | grammar over `ℕ` with `ℚ` literals, `+`, `×`, `⁻¹`, `log`, `exp`; countable (`deriving Countable`). |
| `positive_diagonal (g : ℕ → ℕ → ℝ)` | for any countable family `g j` there is `f` with values in `{1,2}` and `f ≁ g j` for all `j`. |
| `grammar_nonvacuity` | the grammar represents `N` and misses a bounded positive sequence: the formula class is a non-trivial restriction. |
| `equivalent_exp_iff_defect` | `exp(-D) ~ exp(-E) ⇔ D - E → 0` (additive error `o(1)` is exactly the precision needed). |
| `bounded_gap_example` | `exp(-1) ≁ exp(0)`, a bounded additive gap changes the multiplicative asymptotic. |

Scope note (LM07e): `positive_diagonal` uses countability; a grammar with real-valued constants (such as `HardyLETerm` in 3.6) is uncountable, so `grammar_nonvacuity` does not cover it.

### 3.6 `neon4-dossier/upstream-proposal/FormalConjectures142Patch.lean` (93 lines; Neon lane)

* Imports: none at top level; the `module` / `public import FormalConjecturesUtil` header is **inside a block comment** that opens at line 18 and closes at line 93. The file contains one header comment and one huge comment; Lean elaborates an empty module.
* Receipt: `rc=0 errors=0 sorry_warnings=0 sorryAx_theorems=0`, 2.1 s (the 1288-byte olean and the empty log confirm it). The `lean_sorry_fence_audit.py` cap "3 open conjecture templates" counts nothing (comments are masked).
* What the commented code says (statements quoted in Appendix A from the replay copy `FormalConjectures142PatchUncommented.lean`, namespace renamed to `Erdos142Patch`, `module` header and `@[category …]` attributes removed because `FormalConjecturesUtil` is not built in the trusted environment): `inductive HardyLETerm` (constants `ℝ`, `varN`, `+ - × /`, `exp`, `log`, `rpow … (α : ℝ)`), `HardyLETerm.eval`, and three `sorry` statements `erdos_142_nonvacuous_F1`, `erdos_142_isTheta_nonvacuous_F1`, `erdos_142_defect_exponent_exists_three` (`∃ β, 1/6 ≤ β ∧ β ≤ 1/2 ∧ Tendsto (fun N => log (log (N / r 3 N)) / log (log N)) atTop (𝓝 β)`).
* My replay of the un-commented copy (section 4.4): the three `sorry` statements type-check, but the replay has **one syntax error**: the final docstring (original lines 85-91, "Audit note on existing `erdos_142.variants.lower`") is a `/--` doc comment with no declaration after it, directly before `end Erdos142` (`unexpected token 'end'; expected 'lemma'`). So the patch could never have compiled as written; the fix is to make that comment a plain `/-`.

### 3.7 Grok proofs (`grok-dossier/lean-ci/proofs/`) and `docs/research/HistoricalFindings.lean`

All eight files import `Mathlib` and (flat-folder) `FV142BridgeB` or a sibling; FC pin through `FV142B` is `d0fda09`. All receipts `rc=0`, `sorry_warnings=0`.

| File | Proved results (statement meaning) | Statement-only `Prop`s |
|---|---|---|
| `GrokStatements.lean` | `BDFree k D S` (no `k`-term AP with difference in `[1,D]` inside `S`), `f k D n` (largest such `S ⊆ {0..n-1}`), `beta k D := (f_subadditive k D).lim`; `f_subadditive`, `tendsto_beta : f(n)/n → β_k(D)`, `beta_le_div`, `f_three_le_maxCard (m ≤ 2D+1) : f 3 D m ≤ maxCard 3 m`, `sandwich_upper : β_3(D) ≤ r_3(m)/m` for `1 ≤ m ≤ 2D+1`. | `Stmt_Thm5_3`, `Stmt_Cert k D p q M` (`∀ n, q·f k D n ≤ p·n + M`), `Stmt_Thm5_5` (`log β_3(D)/log D → 0`), `Stmt_Prop5_8` (`r_3/r_m → 0` for `m ≥ 65`), `Stmt_Cor5_9`, `Stmt_Prop5_16` (exact `r_k(N)` for `N ≤ 2k`). |
| `GrokFV142A3.lean` | `exists_extremal`, `eight_pow_lt`, **`exists_free_not_summable` (A3, same statement as FV142BridgeA)**, `summable_dyadic_of_erdos3At`, `variants_lower_of_erdos3` (bridge (a) end to end, no `sorryAx`). | none |
| `GrokFV142Variants.lean` | `threeAPFree_of_apFree`, `extremalNumber_three_le : r_3^{OAI}(N) ≤ rothNumberNat (N+1)`, `le_extremalNumber_three : rothNumberNat N ≤ r_3^{OAI}(N)`, `maxCard_three_isLittleO : r_3 = o(N)` (Roth), `behrend_maxCard_three : N exp(-4√log N) ≤ maxCard 3 N`, **`three_noPowerLaw : FV142V.NoPowerLaw 3`**. | none |
| `GrokSandwichLower.lean` | `blocks`, `blocks_free`, `sandwich_lower : r_3(n)/(n+D) ≤ β_3(D)` (periodic block construction), `thm5_3 : Stmt_Thm5_3` (the full sandwich `r_3(n)/(n+D) ≤ β_3(D) ≤ r_3(m)/m`). | none |
| `GrokCor59.lean` | `one_le_maxCard`, `cor5_9_of_prop5_8 : Stmt_Prop5_8 → Stmt_Cor5_9` (telescoping `r_3/r_65 = ∏ r_j/r_{j+1}`), `adjacent_minimum`, `cor5_9_pointwise` (a minimiser `j ∈ [3,64]` has ratio at most the 62nd root of `r_3(N)/r_65(N)`). | none |
| `GrokThm55.lean` | `beta_three_le_one`, `beta_three_lower : exp(-4√log D)/2 ≤ β_3(D)`, `thm5_5 : Stmt_Thm5_5` (so `β_3(D) = D^{-o(1)}`; uses Behrend through `GrokFV.behrend_maxCard_three`). | none |
| `GrokFixedIndex.lean` | `endpoint_of_exponential_bounds`, `eventually_some_adjacent`, `frequently_many_in_one_class`, `upper_density_of_good_counts`, `fixed_index_of_exponential_bounds`, `fixed_index_4096_from_estimates` (conditional on two eventual-bound hypotheses `kelleyMeka`, `rankin`: some `j ∈ [3,4096]` has `liminf r_j/r_{j+1} = 0` and the good lengths have upper density `≥ 1/4094`), `alternating_product_counterexample` (positive factors in `(0,1]` with product `→ 0` but neither factor `→ 0`). | none |
| `docs/research/HistoricalFindings.lean` | `equivalent_candidate_eventually_positive` (anything `~ r_k` is eventually positive), `natural_step_positive` (a natural-number FC progression with `≥ 2` members has `d > 0`), `integer_step_reversal` (reversal of an integer AP negates the step; axioms `propext, Quot.sound` only), **`maxCard_three_eq_rothNumberNat (N) : Set.IsAPOfLengthFree.maxCard 3 N = rothNumberNat N`** (exact identification including `N = 0`). | none |

Status label for all of the above: `proof-checked` (kernel, standard axioms) except where noted in 4.2. The `Stmt_*` definitions are statements, not facts: `Stmt_Prop5_8` and `Stmt_Cor5_9` are `Prop`s whose docstrings say "conditional on Raghavan / Prop 5.8" while the definitions themselves contain no such hypothesis (LM07a).

### 3.8 Mathlib-dependent files outside the manifest

* **`lab/astra_heisenberg/OddCoordinates.lean`** (68 lines, imports `Mathlib.Tactic.Ring`, `Mathlib.Tactic.LinearCombination`). Namespace `AtlasHeisenberg`, over a commutative ring `R` with `2*h = 1`. Defines `mul` (Heisenberg product `(a.1+g.1, a.2.1+g.2.1, a.2.2+g.2.2+a.1*g.2.1)`), `atTime`, `rectify`, `walk`. Theorems `advance`, `line`, `undo`, `walk_eq_atTime`, `right_progression_is_line`: the `n`-fold right translate of `(x,y,z)` by `(u,v,w)`, after the change of coordinates `rectify`, is the affine line `(x+nu, y+nv, z-hxy+n(w-huv+h(xv-yu)))`. Meaning: for odd modulus (where `2` is invertible) right-power progressions in the Heisenberg group are affine progressions in new coordinates. In no CI job (LM10). My re-run: 4.3.
* **`erdos142-opus-computation/lean_drafts/scratch_elab/*`**: identical to `lean_drafts/*` (same SHA-256), 3 duplicate files, counted separately by `scripts/lean_sorry_fence_audit.py` (caps 1 and 7).
* **`opus-dossier/sources/lean__ComparatorChallenges__ErdosReciprocal.lean`**: pinned external template. `OAI.Erdos3.ReciprocalProgressionTheorem : Prop := ∀ A : Set ℕ, ¬ Summable (reciprocalTerm A) → ∀ k : ℕ, HasAP A k`, and `manuscriptReciprocalProgressionTheorem := by sorry` (the challenge). Not proved here by design.
* **`opus-dossier/sources/openai_{Progressions_Main,Results_Basic,Results_Conclusions,Results_Reciprocal}.lean`**: read-only copies; they `import OAI.Combinatorics.Progressions.*`, which is not vendored. Not elaborated. Context: `Results/Conclusions.lean` contains `theorem manuscript_main_theorems : QuantitativeDensityTheorem ∧ ReciprocalProgressionTheorem` and `manuscriptQuantitativeDensityTheorem`, i.e. OpenAI's own Lean proves the `(log log N)^{1+η}` bound and the reciprocal-sum theorem; whether those Lean files compile is a claim about that repository (`reported`; not re-checked here).

### 3.9 Core-only files named in the brief (compiled with Lean v4.35.0)

| File | Headline statements | Result |
|---|---|---|
| `lab/CutoffDoubling.lean` | `dyadicChain (b : Nat → Nat) (p q D h) (step : ∀ j < h, p * b (2^j * D) ≤ q * b (2^(j+1) * D)) : p^h * b D ≤ q^h * b (2^h * D)`; `withinWindow` (adds monotonicity of `b`). | 0 errors; axioms `propext, Quot.sound` |
| `lab/sparse_formal/LocalWindows.lean` | `sevenWindow` (admissible 7-site windows for steps `{1,3}` have weight `≤ 4`), `sevenPeriodic`, `rejectedMask` (`cyclicFree 51 7 [1,3] = false`), `ninePeriodic`; all by `decide`. | 0 errors; axiom `propext` only |
| `lab/sparse_formal/OneThreeDensity.lean` | `finite_upper`, `maximum_sandwich : 4n ≤ 7·maximum n ∧ 7·maximum n ≤ 4n+8`, `maximum_formula : maximum n = if n = 5 then 4 else (4n+6)/7`, `sharp_boundary`, `boundary_constant_iff`, `density_four_sevenths`. | 0 errors |
| `lab/atlas_review_20261130/StrictPrefix28.lean` | `strictBound_to_all`, `cutoff28_interval (enumeration : ∀ w, Legal 28 w → Strict score w → score w ≤ 136) (w) (admissible : Legal 28 w) : 29 * w.count true ≤ 8 * w.length + 136`, `cutoff28_interval_from_finite (upTo68) (empty69)`, `periodic_upper_from_finite`. **Conditional on finite-search hypotheses that are discharged outside Lean** (C++/Python); label `computer-assisted`, not `proof-checked`. | 0 errors |
| `lab/atlas_review_20261130/FiveTermCutoffs.lean` | `sharp19_certificate`, `sharp94_certificate`, `word25_certificate`, `word27_certificate`, `repetition_free` (proved); `cutoff7_interval (label) (cert : Potential label) … : 25 * w.count true ≤ 16 * w.length + 96` and `cutoff25_interval (upTo102) (empty103) … : 8 * w.count true ≤ 5 * w.length + 42` (conditional on certificates). | 0 errors |


## 4. Receipts and my re-runs

### 4.1 The receipts, quoted

Source: the Windows replay of `grok-dossier/lean-ci/run_all.sh` (Lean v4.33.1, Mathlib `0df444a`, FC `72c0a46`), `results.txt` and `expect.txt`; the same lines are in `erdos142-opus-computation/lean_ci_windows/receipts_2026-12-01.txt`.

```
RESULT opus-dossier/lean/Opus142Vacuity.lean rc=0 errors=0 sorry_warnings=0 sorryAx_theorems=0
RESULT opus-dossier/lean/Opus142Bridge.lean rc=0 errors=0 sorry_warnings=0 sorryAx_theorems=0
RESULT opus-dossier/lean/Opus142Variants.lean rc=0 errors=0 sorry_warnings=0 sorryAx_theorems=0
RESULT erdos142-opus-computation/lean_drafts/FV142BridgeB.lean rc=0 errors=0 sorry_warnings=0 sorryAx_theorems=0
RESULT lab/sparse_formal/FormulaAudit.lean rc=0 errors=0 sorry_warnings=0 sorryAx_theorems=0
RESULT neon4-dossier/upstream-proposal/FormalConjectures142Patch.lean rc=0 errors=0 sorry_warnings=0 sorryAx_theorems=0
RESULT opus-dossier/lean/TamperMustFail.lean rc=1 errors=1 sorry_warnings=0 sorryAx_theorems=0 tamper=type-mismatch
RESULT erdos142-opus-computation/lean_drafts/FV142BridgeA.lean rc=0 errors=0 sorry_warnings=1 sorryAx_theorems=2
RESULT erdos142-opus-computation/lean_drafts/FV142Variants.lean rc=0 errors=0 sorry_warnings=7 sorryAx_theorems=1
RESULT grok-dossier/lean-ci/proofs/GrokStatements.lean rc=0 errors=0 sorry_warnings=0 sorryAx_theorems=0
RESULT grok-dossier/lean-ci/proofs/GrokFV142A3.lean rc=0 errors=0 sorry_warnings=0 sorryAx_theorems=0
RESULT grok-dossier/lean-ci/proofs/GrokFV142Variants.lean rc=0 errors=0 sorry_warnings=0 sorryAx_theorems=0
RESULT grok-dossier/lean-ci/proofs/GrokSandwichLower.lean rc=0 errors=0 sorry_warnings=0 sorryAx_theorems=0
RESULT grok-dossier/lean-ci/proofs/GrokCor59.lean rc=0 errors=0 sorry_warnings=0 sorryAx_theorems=0
RESULT grok-dossier/lean-ci/proofs/GrokThm55.lean rc=0 errors=0 sorry_warnings=0 sorryAx_theorems=0
RESULT grok-dossier/lean-ci/proofs/GrokFixedIndex.lean rc=0 errors=0 sorry_warnings=0 sorryAx_theorems=0
RESULT docs/research/HistoricalFindings.lean rc=0 errors=0 sorry_warnings=0 sorryAx_theorems=0
Verified 17 Lean compilation receipts.
```

Reading: 15 files `rc=0 errors=0`; `TamperMustFail.lean` `rc=1 errors=1 tamper=type-mismatch` (required); `FV142BridgeA.lean` `sorry_warnings=1 sorryAx_theorems=2` and `FV142Variants.lean` `sorry_warnings=7 sorryAx_theorems=1` are the only non-zero sorry counts, and `expect.sh` accepts them because it only rejects sorries in the Grok proof files and `HistoricalFindings`. Two blind spots (LM01, LM02): `FormalConjectures142Patch.lean` compiled in 2.1 s because it is empty; the `sorryAx_theorems` column counts the text `sorryAx` in the log, which is 0 by construction for logs without axiom lines. The full per-file logs of the receipts (the "relevant log lines": the `#print axioms` output and sorry warnings) are Appendix B.

### 4.2 My re-run of the manifest (same environment, `#print axioms` added where missing)

One file at a time under the machine-wide lock. "sorryAx lines" counts log lines mentioning `sorryAx`. The first file took 545 s (the machine was memory-starved by other agents and the Mathlib files were not in the OS file cache; cause `unverified`, no effect on results); all others 10-38 s. Full logs: Appendix C.

| File (elaborated copy) | rc | errors | `declaration uses sorry` warnings | sorryAx lines | seconds |
|---|---|---|---|---|---|
| `FV142BridgeB` (original) | 0 | 0 | 0 | 0 | 545 |
| `FV142BridgeA` (original) | 0 | 0 | 1 | 2 | 32.7 |
| `FV142BridgeA` with the Grok A3 body (section 5.3) | 0 | 0 | 0 | 0 | 35.7 |
| `GrokFV142A3` | 0 | 0 | 0 | 0 | 38.2 |
| `FV142Variants` (+ prints for all 7 sorry theorems) | 0 | 0 | 7 | 7 | 31.7 |
| `FV142Variants` with Grok `three_noPowerLaw` (section 5.4) | 0 | 0 | 6 | 1 | 34.4 |
| `GrokFV142Variants` | 0 | 0 | 0 | 0 | 33.4 |
| `GrokProbe` (statement identity, section 5.1) | 0 | 0 | 0 | 1 | 29.7 |
| `GrokStatements` (+ prints) | 0 | 0 | 0 | 0 | 28.8 |
| `GrokSandwichLower` (+ prints) | 0 | 0 | 0 | 0 | 29.4 |
| `GrokCor59` (+ prints) | 0 | 0 | 0 | 0 | 32.4 |
| `GrokThm55` (+ prints) | 0 | 0 | 0 | 0 | 35.9 |
| `GrokFixedIndex` | 0 | 0 | 0 | 0 | 32.4 |
| `FormulaAudit` | 0 | 0 | 0 | 0 | 16 |
| `HistoricalFindings` | 0 | 0 | 0 | 0 | 29.9 |
| `Opus142Vacuity` | 0 | 0 | 0 | 0 | 28.7 |
| `Opus142Bridge` | 0 | 0 | 0 | 0 | 30.4 |
| `Opus142Variants` | 0 | 0 | 0 | 0 | 29.8 |
| `OddCoordinates` (not in the manifest) | 0 | 0 | 0 | 0 | 10.1 |
| `FormalConjectures142Patch`, un-commented replay copy (section 4.4) | 1 | 1 | 3 | 2 | 26.2 |
| `ComparatorChallenges` (pinned external template, not in the manifest) | 0 | 0 | 1 | 0 | 26 |

Notes on the table: `GrokProbe` shows `sorryAx lines = 1` because it prints the axioms of the ORIGINAL `FV142A.exists_free_not_summable` next to the Grok proof (on purpose). The patched `FV142Variants` file carries only the original six `#print axioms` lines; its `three_noPowerLaw` axioms come from the probe below. The un-commented patch replay has `rc=1` for the syntax error described in section 4.4.

`TamperMustFail.lean` was not re-run (the receipt already shows the required failure; its log is in Appendix B).

Axiom summary of every `#print axioms` line produced by my re-run of the manifest files (all files above except the probes and the patch replay):

| Elaborated file | declarations printed | with `sorryAx` | with `Lean.ofReduceBool` | declarations with `sorryAx` |
|---|---|---|---|---|
| `FV142BridgeB` | 11 | 0 | 0 |  |
| `FV142BridgeA` | 8 | 2 | 0 | `FV142A.summable_dyadic_of_erdos3At`, `FV142A.variants_lower_of_erdos3` |
| `FV142BridgeAPatched` | 9 | 0 | 0 |  |
| `GrokFV142A3` | 3 | 0 | 0 |  |
| `FV142Variants` | 14 | 7 | 0 | `FV142V.window_three_refereed`, `FV142V.three_noPowerLaw`, `FV142V.three_noPolylog`, `FV142V.three_noStretchedExp_outside`, `FV142V.window_three_of_raghavan`, `FV142V.limsup_rankin`, `FV142V.weakRatio_4096` |
| `FV142VariantsPatched` | 7 | 1 | 0 | `FV142V.window_three_refereed` |
| `GrokFV142Variants` | 3 | 0 | 0 |  |
| `GrokStatements` | 8 | 0 | 0 |  |
| `GrokSandwichLower` | 4 | 0 | 0 |  |
| `GrokCor59` | 3 | 0 | 0 |  |
| `GrokThm55` | 3 | 0 | 0 |  |
| `GrokFixedIndex` | 7 | 0 | 0 |  |
| `FormulaAudit` | 9 | 0 | 0 |  |
| `HistoricalFindings` | 4 | 0 | 0 |  |
| `Opus142Vacuity` | 7 | 0 | 0 |  |
| `Opus142Bridge` | 9 | 0 | 0 |  |
| `Opus142Variants` | 2 | 0 | 0 |  |
| `OddCoordinates` | 7 | 0 | 0 |  |

Every printed declaration outside the two sorry-bearing originals (and the patched files, which are clean) depends on `[propext, Classical.choice, Quot.sound]`, except `HistoricalFindings.integer_step_reversal` and the `OddCoordinates` ring identities, which use a subset. No `Lean.ofReduceBool` anywhere (no `native_decide`). The three Grok headline theorems that the receipts never axiom-checked now are:

```
'GrokStmt.sandwich_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'GrokStmt.thm5_3' depends on axioms: [propext, Classical.choice, Quot.sound]
'GrokStmt.beta_three_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'GrokStmt.thm5_5' depends on axioms: [propext, Classical.choice, Quot.sound]
'GrokStmt.cor5_9_of_prop5_8' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Patched `FV142BridgeA` (section 5.3), all nine declarations clean:

```
'FV142A.exists_free_not_summable' depends on axioms: [propext, Classical.choice, Quot.sound]
'FV142A.erdos3At_of_statement' depends on axioms: [propext, Classical.choice, Quot.sound]
'FV142A.maxCard_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'FV142A.extremalNumber_two_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'FV142A.dyadic_antitone' depends on axioms: [propext, Classical.choice, Quot.sound]
'FV142A.summable_dyadic_of_erdos3At' depends on axioms: [propext, Classical.choice, Quot.sound]
'FV142A.tendsto_nat_mul_of_antitone_summable' depends on axioms: [propext, Classical.choice, Quot.sound]
'FV142A.isLittleO_of_tendsto_nat_mul_dyadic' depends on axioms: [propext, Classical.choice, Quot.sound]
'FV142A.variants_lower_of_erdos3' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The seven sorry'd theorems of `FV142Variants` (receipts printed only the first):

```
'FV142V.window_three_refereed' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'FV142V.three_noPowerLaw' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'FV142V.three_noPolylog' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'FV142V.three_noStretchedExp_outside' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'FV142V.window_three_of_raghavan' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'FV142V.limsup_rankin' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'FV142V.weakRatio_4096' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
```

`FV142Variants` with the Grok `three_noPowerLaw` and its five helpers (section 5.4): rc=0, errors=0, `declaration uses sorry` warnings = 6 (7 in the original; the remaining six are `window_three_refereed`, `window_three_of_raghavan`, `limsup_rankin`, `weakRatio_4096`, `three_noPolylog`, `three_noStretchedExp_outside`). A probe file importing it (`VariantsPatchedProbe.lean`, rc=0) prints:

```
'FV142V.three_noPowerLaw' depends on axioms: [propext, Classical.choice, Quot.sound]
'FV142V.behrend_maxCard_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'FV142V.maxCard_three_isLittleO' depends on axioms: [propext, Classical.choice, Quot.sound]
'FV142V.window_three_refereed' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
```

### 4.3 Files outside the manifest

**`lab/astra_heisenberg/OddCoordinates.lean`** (Mathlib tactics only), my output, seven lines:

```
'AtlasHeisenberg.walk_eq_atTime' depends on axioms: [propext, Quot.sound]
'AtlasHeisenberg.right_progression_is_line' depends on axioms: [propext, Quot.sound]
'AtlasHeisenberg.start' depends on axioms: [propext]
'AtlasHeisenberg.advance' depends on axioms: [propext, Quot.sound]
'AtlasHeisenberg.line' depends on axioms: [propext, Quot.sound]
'AtlasHeisenberg.undo' depends on axioms: [propext, Quot.sound]
'AtlasHeisenberg.choose_vertical_step' depends on axioms: [propext, Quot.sound]
```

This is byte-identical to the checked-in receipt `lab/astra_heisenberg/odd-axioms.txt`, and the LF blob SHA-256 of the source (`fd14e8fb65d0…a408fe`) equals the hash stated in `lab/astra_heisenberg/README.md`. So the file has a manual receipt, but no CI job (LM10).

**Core-only files named in the brief**, compiled with Lean v4.35.0 (the repository pin), `--root` a scratch folder, no Mathlib. They are core-only, not Mathlib-dependent:

| File | rc | errors | sorry warnings |
|---|---|---|---|
| `lab/CutoffDoubling.lean` | 0 | 0 | 0 |
| `lab/sparse_formal/LocalWindows.lean` | 0 | 0 | 0 |
| `lab/sparse_formal/OneThreeDensity.lean` | 0 | 0 | 0 |
| `lab/atlas_review_20261130/StrictPrefix28.lean` | 0 | 0 | 0 |
| `lab/atlas_review_20261130/FiveTermCutoffs.lean` | 0 | 0 | 0 |

All axiom lines are subsets of `[propext, Classical.choice, Quot.sound]` (`LocalWindows`: `propext` only; full logs in Appendix C). `StrictPrefix28` and `FiveTermCutoffs` conclusions about cutoffs 28, 25 and 7 are conditional on finite-search hypotheses (`upTo68`/`empty69`, `upTo102`/`empty103`, `Potential`) that Lean does not discharge: the Lean content is the reduction, the finite searches are `computer-assisted` outside Lean.

### 4.4 The Neon patch file, replayed

Replay copy: the block comment removed, `namespace Erdos142` renamed `Erdos142Patch` (so it cannot clash with upstream), `module` / `public import FormalConjecturesUtil` replaced by `import Mathlib` + `import FormalConjecturesForMathlib.Combinatorics.AP.Basic`, `@[category …]` attributes removed (FC's `FormalConjecturesUtil` is not built here), three `#print axioms` lines added. Result: rc=1, errors=1, `declaration uses sorry` warnings=3. Log:

```
FormalConjectures142PatchUncommented.lean:39:8: warning: declaration uses `sorry`
FormalConjectures142PatchUncommented.lean:46:8: warning: declaration uses `sorry`
FormalConjectures142PatchUncommented.lean:55:8: warning: declaration uses `sorry`
FormalConjectures142PatchUncommented.lean:67:71: error: unexpected token 'end'; expected 'lemma'
'Erdos142Patch.erdos_142_nonvacuous_F1' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Erdos142Patch.erdos_142_defect_exponent_exists_three' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
'Erdos142Patch.HardyLETerm.eval' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Reading: `HardyLETerm`, `HardyLETerm.eval` and the three open statements elaborate (`erdos_142_nonvacuous_F1`, `erdos_142_isTheta_nonvacuous_F1`, `erdos_142_defect_exponent_exists_three`, each with a `sorry` as designed); `HardyLETerm.eval` is axiom-clean. The one error is the dangling docstring before `end Erdos142Patch` (LM01).

### 4.5 Probes

* `GrokProbe.lean`: statement identity of the Grok proofs with the targets (section 5.1). Log in Appendix C.

* `AuditProbe.lean`: Lean-printed signatures of the Mathlib declarations of section 7. Log in Appendix C. All three axiom prints (`Behrend.roth_lower_bound`, `rothNumberNat_isLittleO_id`, `rothNumberNat_spec`) are `[propext, Classical.choice, Quot.sound]`.

* `CopyProbe.lean` (are the verbatim copies definitionally equal to upstream?): rc=0 errors=0. Log:

```
Set.IsAPOfLengthFree.maxCard_one : ∀ (N : ℕ), Set.IsAPOfLengthFree.maxCard 1 N = N
Set.IsAPOfLengthFree.maxCard_zero : ∀ (N : ℕ), Set.IsAPOfLengthFree.maxCard 0 N = N
FV142B.maxCard_one : ∀ (N : ℕ), FV142B.maxCard 1 N = N
Opus142B.maxCard_one : ∀ (N : ℕ), Opus142B.maxCard 1 N = N
```

Reading: all six `example ... := rfl` lines compile (they print nothing), so at the trusted revision `FV142B.maxCard`, `Opus142.maxCard`, `Opus142B.maxCard`, `Opus142R.maxCard` ARE definitionally the upstream `Set.IsAPOfLengthFree.maxCard`, the `IsAPOfLengthFree` copies of `FV142B` and `Opus142` equal `Set.IsAPOfLengthFree`, and `FV142B.OAI.extremalNumber`, `FV142B.OAI.QuantitativeDensityTheorem` equal their `Opus142B.OAI` twins. So the copies are not wrong today; the risk (LM04) is drift, not error. The `#check` lines show that upstream already has `maxCard_zero` and `maxCard_one`.

### 4.6 Files that appeared after `c2aa10b` (from `fb4c61d`, outside the audited commit)

| File | rc | errors | sorry warnings | notes |
|---|---|---|---|---|
| `grok-dossier/lean-ci/proofs/GrokU.lean` | 0 | 0 | 0 | axioms: [propext, Classical.choice, Quot.sound]; [propext, Classical.choice, Quot.sound] |
| `grok-dossier/lean-ci/proofs/GrokChallenges.lean` | 0 | 0 | 0 | axioms: no axiom lines |

Reading: `GrokU.U_one` and `GrokU.U_three` are axiom-clean (one harmless linter warning: an unused `simp` argument at line 117); the supremum `U N := sSup {t | exists y, feasible N y and obj y N = t}` is over a non-empty set (`U_nonempty`) that is bounded (`U_bdd`), so the junk value `sSup empty = 0` does not make the two bounds vacuous. `GrokChallenges.lean` has no theorem and no `#print axioms`; it elaborates, but see LM16: `Erdos142_regularly_varying` as written asserts `f (2 * t) / f t -> 1`, i.e. slow variation, whereas index-one regular variation is `-> 2` (`FV142V.RegVarDoubling`).

## 5. The Grok proofs: identical statements? sorry-free? Can `FV142BridgeA` drop its `sorry`?

Brief claim (`grok-dossier/lean-ci/proofs/HANDOFF.md`): `GrokFV.exists_free_not_summable` proves the `sorry` of `FV142A.exists_free_not_summable`; `GrokFV.three_noPowerLaw` proves `FV142V.three_noPowerLaw`.

### 5.1 Same statement, same definitions, same hypotheses: yes (`verified`)

* `GrokFV142A3.lean` imports `FV142BridgeB` and `FV142BridgeA` and works in the same namespaces (`open FV142B FV142A`), so `dyadic`, `IsAPOfLengthFree`, `maxCard`, `OAI.APFree`, `OAI.extremalNumber` are the very same constants, not parallel copies.
* I compiled `GrokProbe.lean` (imports the original, sorry-bearing `FV142BridgeA` and `GrokFV142A3`):

```lean
example : @FV142A.exists_free_not_summable = @GrokFV.exists_free_not_summable := rfl
example : @FV142A.variants_lower_of_erdos3 = @GrokFV.variants_lower_of_erdos3 := rfl
example : @FV142A.summable_dyadic_of_erdos3At = @GrokFV.summable_dyadic_of_erdos3At := rfl
```

All three elaborate (an `Eq` of two constants typechecks only if their types are definitionally equal; the proofs are equal by proof irrelevance). `#check` printed the identical type for both:
`∀ (k : ℕ), 3 ≤ k → ¬Summable (FV142A.dyadic k) → ∃ A, FV142B.IsAPOfLengthFree A ↑k ∧ ¬Summable fun a => 1 / ↑↑a`.
* `GrokFV.three_noPowerLaw : FV142V.NoPowerLaw 3` states the target by name (`#print FV142V.NoPowerLaw` in my run: `fun k => ∀ (c α : ℝ), 0 < c → ¬ IsEquivalent atTop (fun N => ↑(FV142V.r k N)) fun N => c * ↑N ^ α`); identity with the sorry in `FV142Variants.lean` is therefore by construction.

### 5.2 Sorry-free: yes (`verified`)

* Receipts: `GrokFV142A3`, `GrokFV142Variants` `rc=0 errors=0 sorry_warnings=0 sorryAx_theorems=0`.
* My `#print axioms`: `GrokFV.exists_free_not_summable`, `GrokFV.summable_dyadic_of_erdos3At`, `GrokFV.variants_lower_of_erdos3`, `GrokFV.three_noPowerLaw`: `[propext, Classical.choice, Quot.sound]`. In the same run `FV142A.exists_free_not_summable` is `[propext, sorryAx, Classical.choice, Quot.sound]` (the original).
* Mathematical spot check of the construction (`derived`; the kernel has the last word): `S_m` extremal for `[1,2^m]`; `A = ⋃_n (S_{3n} + 2·8^n)`, block `n ⊆ (2·8^n, 3·8^n]`; a `k`-AP (`k ≥ 3`) with top term in block `n` has `d < 8^n` (second-to-last term forces it, the third-to-last term rules out the other case, which is where `k ≥ 3` is used), hence stays in block `n`, so it is a progression of `S_{3n}`, a contradiction; block `n` contributes `≥ dyadic(3n)/4` to `Σ_{a ∈ A} 1/a` since every element is `≤ 4·8^n`; `dyadic` antitone gives `Σ_m dyadic(m) ≤ 3 Σ_n dyadic(3n)`.

### 5.3 Exact change to `FV142BridgeA.lean` (design; I did not edit the repository)

1. Delete lines 169-176: the section header `/-! ## (A3) Block gluing — UNPROVED -/`, the docstring `/-- (A3) Necessity half of the dyadic criterion …`, and `theorem exists_free_not_summable … := by sorry`.
2. In their place insert lines 29-197 of `grok-dossier/lean-ci/proofs/GrokFV142A3.lean` unchanged: `theorem exists_extremal`, `theorem eight_pow_lt`, and `theorem exists_free_not_summable (k : ℕ) (hk : 3 ≤ k) (h : ¬ Summable (dyadic k)) : ∃ A : Set ℕ, IsAPOfLengthFree A (k : ℕ∞) ∧ ¬ Summable fun a : A ↦ 1 / (a : ℝ)`. The identifiers resolve unchanged in `FV142BridgeA.lean` because it is already in `namespace FV142A` with `open FV142B`, and `dyadic`, `dyadic_nonneg`, `dyadic_antitone`, `maxCard_eq_extremalNumber`, `isAPOfLengthFree_of_apFree` are all defined above line 169. (`summable_dyadic_of_erdos3At` and `variants_lower_of_erdos3` already in the file are word-for-word what the Grok file re-derives.)
3. Add `#print axioms FV142A.exists_free_not_summable` to the end; edit the header (lines 14-17: "One remains: (A3)…") and the docstring of `variants_lower_of_erdos3` ("Kernel-checked here MODULO the single `sorry` step (A3)").
4. Bookkeeping: `scripts/lean_sorry_fence_audit.py` `FENCED_SORRY_CAPS` entry for `lean_drafts/FV142BridgeA.lean` 1 → 0 (move to the proved tier; same for the `scratch_elab` mirror, or delete the mirror); `research_notes/Erdős 142 Opus research dossier/25_formal_variants_fidelity_bridge.md` row F29 ("Match (gluing lemma A3 not formalized)") and §4a text; `grok-dossier/lean-ci/proofs/HANDOFF.md` table; the receipts (`sorry_warnings=1 sorryAx_theorems=2` → `0 0`). `GrokFV142A3.lean` then becomes a duplicate of the pasted body; either delete it or reduce it to `theorem exists_free_not_summable := FV142A.exists_free_not_summable`.

**Verification of exactly this edit**: I built `FV142BridgeAPatched.lean` by the edit above (script on the exported snapshot, repository untouched) and elaborated it at the trusted environment: `rc=0 errors=0 sorry_warnings=0 sorryAx_lines=0`, 36 s; all nine printed declarations, including `FV142A.exists_free_not_summable` and the headline `FV142A.variants_lower_of_erdos3`, depend only on `[propext, Classical.choice, Quot.sound]` (full log in Appendix C). Conclusion: the chain "FC `Erdos3.erdos_3` statement ⇒ `erdos_142.variants.lower` for every `k > 1`" is fully kernel-checked once `Erdos3Statement` is supplied as a hypothesis; `variants.lower` itself is not the open asymptotic problem.

### 5.4 Exact change to `FV142Variants.lean` for `three_noPowerLaw`

Insert, inside `namespace FV142V` before the docstring of `three_noPowerLaw` (line 179), lines 24-105 of `GrokFV142Variants.lean` (`threeAPFree_of_apFree`, `extremalNumber_three_le`, `le_extremalNumber_three`, `maxCard_three_isLittleO`, `behrend_maxCard_three`) and replace the `sorry` body of `three_noPowerLaw` (lines 182-183) by lines 108-160 of that file. The `sorry` count drops from 7 to 6. My patched copy `FV142VariantsPatched.lean`: result in section 4.2. Once `HistoricalFindings.maxCard_three_eq_rothNumberNat` is available the two sandwich lemmas (`extremalNumber_three_le`, `le_extremalNumber_three`) can be replaced by that equality; `HistoricalFindings` currently imports `GrokFV142Variants` for exactly `le_extremalNumber_three` and `threeAPFree_of_apFree`, so the dependency order must be kept (or the three lemmas moved into a shared `Roth.lean`).


## 6. Statement fidelity, overlap, and the canonical version

### 6.1 Mismatches between Lean statements and prose claims

| ID | Where | Lean says | Prose says | Verdict |
|---|---|---|---|---|
| F1 | `GrokStatements.lean`: `Stmt_Prop5_8`, `Stmt_Cor5_9` | unconditional `Prop`s (`∀ m ≥ 65, r_3/r_m → 0`; `∃ j ∈ [3,64] …`) | docstrings: "under the hypothesis `FV142V.RaghavanBound`", "conditional on Prop 5.8" | The hypothesis is absent from the definitions. The implication `Stmt_Prop5_8 → Stmt_Cor5_9` is the proved theorem `cor5_9_of_prop5_8`; neither `Prop` is proved. Fix: define `Stmt_Prop5_8_of_Raghavan : RaghavanBound → …` or rename to `Open_…`. `derived`. |
| F2 | `neon4-dossier/upstream-proposal/FormalConjectures142Patch.lean`, `erdos_142_defect_exponent_exists_three` | `∃ β, 1/6 ≤ β ∧ β ≤ 1/2 ∧ log log (N / r 3 N) / log log N → β` | "open; allows non-existence" | The lower window end `1/6` is Raghavan 2026 (unrefereed, `RaghavanBound`). If Raghavan fails and the true `β` is, say, `1/9`, the statement becomes false although the question "does `β` exist" is unaffected. Fix: drop the window from the existence statement and state the window separately (`FV142V.LamWindow 3 (1/12) (1/2)` is refereed). `derived`. |
| F3 | `FormalConjectures142Patch.lean` header | "(2) Replaces `answer := sorry` with an inductive Hardy grammar … syntactically blocking `answer := r`" | the grammar is `HardyLETerm` with real constants | `answer := r` is indeed unexpressible, but non-vacuity (that the class is a proper restriction) is not proved; `FormulaAudit.grammar_nonvacuity` covers the countable `ℚ`-literal grammar only (an uncountable real-constant grammar needs another argument). Also `div`/`log`/`rpow` take junk values (`x/0 = 0`, `log` of non-positives, `rpow` of negative bases). `concern`, `unverified`. |
| F4 | `lean/Erdos142Patched.lean` (core-only, outside this audit's receipts) | `Formula` over `Nat` with `Nat` division, `Nat.log2`, integer exponents; `RelOne` by integer inequalities | "an explicit formula `g` in the grammar with `r k N / g.eval N → 1`" | Nat-valued floor arithmetic with integer exponents cannot express `N exp(-c√log N)` or any Behrend-shaped answer; if the truth is of that shape, `erdos_142_patched` is unprovable by design. Its own docstring already warns that rounding inside an exponent matters; `neon4-dossier/lean/Neon4Erdos142/PatchedGrammarRefutation.lean` formalises that warning. `concern`, `unverified`. |
| F5 | `FV142Variants.lean` docstring of `three_noPolylog` | "For `k ≥ 4` it follows from OpenAI's Lean bound" | `OAI.QuantitativeDensityTheorem` quantifies `3 ≤ k`, so it also covers `k = 3` | Minor: `FV142B.logarithmicBound_of_quantitativeDensityBound` gives `r_3 ≤ C N/(log N)^B` for every `B` from `QDB 3`. `three_noPolylog` can be stated conditional on `OAI.QuantitativeDensityBound 3` and proved. `derived`. |
| F6 | `FV142BridgeB.lean` / `Opus142Bridge.lean` header | "kernel-checked: `OAI.QuantitativeDensityTheorem → variants.lower`" | AGENTS.md: "OpenAI #3 is not #142; the Lean proves a weaker bound" | Consistent; both files say `variants.lower` is NOT the open `#142` asymptotic. No mismatch (`verified`). |
| F7 | `GrokStatements.lean` header | "`def Stmt_… : Prop` = the statement, formalized but NOT proved" | `thm5_3`, `thm5_5` are later PROVED in `GrokSandwichLower.lean`, `GrokThm55.lean` | Not a mismatch, but the header of `GrokStatements.lean` is now stale for `Stmt_Thm5_3` and `Stmt_Thm5_5` (they are theorems elsewhere). `issue`. |
| F8 | `FV142Variants.lean`: `window_three_refereed`, `three_noStretchedExp_outside` | `sorry` | "KNOWN; UNPROVED HERE (Mathlib lacks …)" | Half of each is provable today (see LM08). |
| F9 | `FV142V.Er80Some`, `Opus142R.RatioQuestion` | the same proposition written twice (`∃ k ≥ 3, Tendsto (r k N / r (k+1) N) atTop (𝓝 0)`) | one question | duplicates (6.2), not a mismatch. |

Convention differences worth a note, none a bug: FC `Set.IsAPOfLengthFree` has `r_0 = r_1 = N`, `r_2 = 1` (for `N ≥ 1`), while OAI `extremalNumber k` is `0` for `k ≤ 1`; they agree for `k ≥ 2` (`FV142B.maxCard_eq_extremalNumber`) and are separated by `FV142B.conventions_disagree_at_one` and, for the core-only mirror, `Neon4Erdos142.oai_vs_fc_diverge_k0/k1` and `cyclic_defA_vs_defB_diverge_mod2`. Ground sets: FC uses `{1..N}`, Mathlib `rothNumberNat N` uses `{0..N-1}`, `Erdos142Patched` and `GrokStmt.f` use `{0..N-1}`; `maxCard_three_eq_rothNumberNat` is the translation (`proof-checked`, section 4.2).

### 6.2 Duplicates across teams

| Topic | Versions | Differences that matter | Proposed canonical |
|---|---|---|---|
| Vacuity of FC `erdos_142` | (a) `Opus142Vacuity.erdos_142_with_tautological_answer` (+ `exists_answer`, `isTheta`), (b) `FV142V.erdos_142_tautological`, (c) core-only `Neon4Erdos142.tautology_exploit_unconstrained_asymptotic` over `Nat → Nat → Nat` with its own `AsympEquiv` | (a),(b) use Mathlib `~[atTop]` on `ℝ`; (c) uses an ad hoc `ℕ`-valued relation. Only (a) has a tamper control. | One Mathlib file `Vacuity.lean`: the three theorems of (a), stated against upstream `Set.IsAPOfLengthFree.maxCard`, plus the tamper control; (c) stays as the core-only mirror, cited. |
| FC ⇔ OAI progression-freeness (`k ≥ 2`) | `Opus142Bridge.apFree_of_free` (one direction) + `maxCard_le_extremalNumber`; `FV142B.maxCard_eq_extremalNumber` (equality, both directions); core-only `Neon4Erdos142.oai_eq_fc_of_ge_two` on `Nat → Prop` | FV142B is strictly stronger than Opus142Bridge. | `FV142B` version. |
| Bridge to `erdos_142.variants.lower` | (a) `Opus142B.bridge_variants_lower`, (b) `FV142B.variants_lower_of_quantitativeDensityTheorem`, (c) `FV142A.variants_lower_of_erdos3` (needs only the FC statement of `erdos_3`; sorry-free after LM03) | (a) ≡ (b) (same hypothesis, same conclusion). (c) is strictly different and stronger in provenance (no quantitative input). | (b) and (c), both in one `Bridge.lean`; delete (a) (keep as historical pointer). |
| `k = 0, 1` conventions | `Opus142B.maxCard_one`, `FV142B.maxCard_one`, `FV142B.extremalNumber_one`; upstream `Set.IsAPOfLengthFree.maxCard_zero`, `maxCard_one` | upstream (72c0a46) now proves both | upstream lemmas; keep `conventions_disagree_at_one`. |
| Formula-grammar audits | `FormulaAudit.Formula` (`ℚ` literals, Mathlib `~`, countable, diagonal argument), `Erdos142Patched.Formula` (`Nat`), `HardyLETerm` (commented), `PatchedGrammarRefutation` (rounding) | different expressiveness: see F3, F4 | `FormulaAudit` as the Mathlib audit; add a lemma that any real-parameter grammar needs a separate non-vacuity argument. |
| `Er80` / ratio question statements | `FV142V.Er80Some/Er80All/WeakRatioUpTo/LiminfRatioZero`, `Opus142R.RatioQuestion/SomeAdjacentLiminfZero`, `GrokStmt.Stmt_Cor5_9`, `GrokStmt` fixed-index theorems | same propositions up to `r j N / r (j+1) N < ε` versus `r j N ≤ ε * r (j+1) N` (equivalent as `r (j+1) N ≥ 1` for `N ≥ 1`); `Stmt_Cor5_9` fixes `J = 64` (Raghavan) | `FV142V` names; `Opus142R`/`Stmt_Cor5_9` become `abbrev`s. |
| Exponent `θ` / regular variation / parametric class | `FV142V.ThetaExists/LamWindow/RegVarFull/Erdos142Param` vs `Opus142R.ExponentExists/LogAsymptotic/RegularVariation/ParametricAsymptotic` | `ParamClass` has `a N exp(-c (log N)^θ (log log N)^b)` with arbitrary real `θ, b`; `behrendType` has `C N exp(-c (log N)^β) (log N)^a` with `0<β<1`, i.e. a polylogarithmic PREFACTOR. The two classes are incomparable (neither contains the other: `(log N)^a` is not of the form `exp(-c (log N)^θ (log log N)^b)` for `a ≠ 0`, and `θ ∉ (0,1)` is not in `behrendType`). Two "non-vacuous #142" questions with different classes is a source of future confusion. | keep both as named classes in one `Variants.lean` with a lemma stating the relation (`derived`); `FV142V` carries the witness pairs. |
| `FV142*` mirrors | `lean_drafts/*` and `lean_drafts/scratch_elab/*` byte-identical | audit tool counts both | delete `scratch_elab` (keep `elab_output.txt` as a receipt). |

### 6.3 Proposed single canonical layout (design only; nothing is changed here)

One Lake package `lean-mathlib/` (or promote `grok-dossier/lean-ci/`), toolchain Lean v4.33.1, Mathlib `0df444a`, FC `72c0a46` (the only environment in which the receipts exist), real module names:

```
Erdos142/Defs.lean             import FormalConjecturesForMathlib.Combinatorics.AP.Basic
                                 abbrev r := Set.IsAPOfLengthFree.maxCard   (no copies)
Erdos142/OpenAI.lean           HasAP, APFree, extremalNumber, QuantitativeDensityBound/Theorem
                                 (one copy, pinned commit, text-diff check in CI)
Erdos142/Bridge.lean           FV142BridgeB: FC <-> OAI, k=2, LogarithmicBound, QDT => variants.lower
Erdos142/Dyadic.lean           FV142BridgeA with the Grok A3 body; Erdos3 statement => variants.lower
Erdos142/Roth.lean             maxCard 3 N = rothNumberNat N (HistoricalFindings) + Roth + Behrend
                                 + three_noPowerLaw; deletes GrokFV.{le,}extremalNumber_three_{le}
Erdos142/Variants.lean         FV142Variants (+ Opus142Variants as abbreviations); known results either
                                 proved (k=3 endpoints) or stated with explicit hypotheses
Erdos142/Vacuity.lean          Opus142Vacuity + tamper control
Erdos142/FormulaAudit.lean     FormulaAudit
Erdos142/BoundedDifference.lean GrokStatements, SandwichLower, Thm55, Cor59, FixedIndex
Erdos142/Patch.lean            the FormalConjectures142Patch content, actually compiled
Tests/Tamper*.lean             must-fail controls; run by a script that checks the exact error kind
```

Rules for the package: every public theorem has a `#print axioms` line in `Erdos142/Axioms.lean` (one file, imported by the receipt script); `expect.sh` fails if a proved-tier module lacks a "depends on axioms" line, contains `sorryAx` or `Lean.ofReduceBool`, or if the number of `declaration uses sorry` warnings differs from the fence table; the `OpenAI.lean` definitions are diffed against the pinned raw `Model.lean`.

## 7. Mathlib and FC declarations the repository should build on

Checked in the Mathlib source of the trusted worktree (revision `0df444a360eaa60ab8c11dca51a86af692955474`, `Mathlib/…`), and printed by Lean in `AuditProbe` (section 4.5) where marked. Statements are quoted from source.

| Declaration | File | Statement (source text) | Use here |
|---|---|---|---|
| `ThreeAPFree` | `Combinatorics/Additive/AP/Three/Defs.lean` (via `to_additive` from `ThreeGPFree`) | `def ThreeAPFree [AddMonoid α] (s : Set α) : Prop := ∀ ⦃a⦄, a ∈ s → ∀ ⦃b⦄, b ∈ s → ∀ ⦃c⦄, c ∈ s → a + c = b + b → a = b` (the `to_additive` image of `ThreeGPFree`'s `a * c = b * b → a = b`) | the Mathlib notion of "no non-trivial 3-AP"; `GrokFV.threeAPFree_of_apFree` links it to `OAI.APFree S 3` (one direction only: add the converse so `r_3` equals `rothNumberNat` without the sandwich). Decidable for `Finset`. |
| `addRothNumber` | same | `def addRothNumber : Finset α →o ℕ := ⟨fun s ↦ Nat.findGreatest (fun m ↦ ∃ t ⊆ s, #t = m ∧ ThreeAPFree (t : Set α)) #s, …⟩`; lemmas `addRothNumber_le`, `addRothNumber_spec`, `ThreeAPFree.le_addRothNumber`, `ThreeAPFree.addRothNumber_eq`, `addRothNumber_empty`, `addRothNumber_singleton` | the Roth number of an arbitrary finset: the right object for translation-invariant statements (`ℤ/N`, `Ico a b`). |
| `rothNumberNat` | same | `def rothNumberNat : ℕ →o ℕ := ⟨fun n => addRothNumber (range n), …⟩`; `rothNumberNat_def`, `rothNumberNat_le (N) : rothNumberNat N ≤ N`, `rothNumberNat_spec (n) : ∃ t ⊆ range n, #t = rothNumberNat n ∧ ThreeAPFree (t : Set ℕ)`, `ThreeAPFree.le_rothNumberNat (s) (hs) (hsn : ∀ x ∈ s, x < n) (hsk : #s = k) : k ≤ rothNumberNat n`, `rothNumberNat_add_le (M N) : rothNumberNat (M + N) ≤ rothNumberNat M + rothNumberNat N`, `rothNumberNat_zero` | `r_3` on `[0,N)`; `rothNumberNat_add_le` is the subadditivity Mathlib already has (the repo re-proves it for `maxCard`: `Opus142.maxCard_add_le`). |
| `addRothNumber_Ico` | same | `theorem addRothNumber_Ico (a b : ℕ) : addRothNumber (Ico a b) = rothNumberNat (b - a)` | used by `HistoricalFindings.maxCard_three_eq_rothNumberNat` to transport `{1..N}` to `{0..N-1}`. |
| `Behrend.roth_lower_bound` | `Combinatorics/Additive/AP/Three/Behrend.lean` | `theorem roth_lower_bound : (N : ℝ) * exp (-4 * √(log N)) ≤ rothNumberNat N` (all `N : ℕ`); `roth_lower_bound_explicit (hN : 4096 ≤ N) : (N : ℝ) * exp (-4 * √(log N)) < rothNumberNat N` | Behrend end of the `k = 3` window; the constant `4` is Mathlib's (EHPS-type improvements are not in Mathlib). |
| `rothNumberNat_isLittleO_id` | `Combinatorics/Additive/Corner/Roth.lean` | `theorem rothNumberNat_isLittleO_id : IsLittleO atTop (fun N ↦ (rothNumberNat N : ℝ)) (fun N ↦ (N : ℝ))` | Roth's theorem (qualitative); with the Behrend bound gives `NoPowerLaw 3`. |
| `roth_3ap_theorem`, `roth_3ap_theorem_nat`, `corners_theorem`, `corners_theorem_nat`, `cornersTheoremBound` | same | `theorem roth_3ap_theorem (ε : ℝ) (hε : 0 < ε) (hG : cornersTheoremBound ε ≤ card G) (A : Finset G) (hAε : ε * card G ≤ #A) : ¬ ThreeAPFree (A : Set G)`; `cornersTheoremBound ε := ⌊(triangleRemovalBound (ε / 9) * 27)⁻¹⌋₊ + 1` | Roth for finite abelian groups; the bound is tower-type (via Szemerédi regularity), useless quantitatively. No Kelley-Meka/Bloom-Sisask. |
| `Asymptotics.IsEquivalent` (`u ~[l] v`) | `Analysis/Asymptotics/AsymptoticEquivalent.lean` | printed: `def IsEquivalent {α} {E'} [SeminormedAddCommGroup E'] (l : Filter α) (u v : α → E') : Prop := (u - v) =o[l] v`; `IsEquivalent.isLittleO`, `IsEquivalent.refl`, `IsEquivalent.symm`, `IsEquivalent.eventually_pos`-style lemmas, `isEquivalent_iff_tendsto_one (hz : ∀ᶠ x in l, v x ≠ 0) : u ~[l] v ↔ Tendsto (u / v) l (𝓝 1)` | the relation in FC `erdos_142`; `~` with a vanishing `v` is junk (`zero_equivalent_zero`). Always use the `hz` form. |
| `Asymptotics.IsLittleO` (`@[irreducible] def`, as printed in my `AuditProbe`), `IsBigO`, `IsTheta` (`f =O[l] g ∧ g =O[l] f`), `Filter.Tendsto`, `atTop`, `Eventually (∀ᶠ)`, `Frequently (∃ᶠ)`, `limsup`, `liminf` | `Analysis/Asymptotics/*`, `Order/Filter/*` | standard | all asymptotic statements. `liminf`/`limsup` on unbounded real sequences carry junk values: the repo's ε-forms (`LiminfLamGe`, `LimsupLamLe`) are the right choice; `fixed_index_4096_from_estimates` uses `liminf`/`limsup` of `[0,1]`-valued sequences, which is safe. |
| `Subadditive`, `Subadditive.lim`, `Subadditive.tendsto_lim`, `Subadditive.lim_le_div` | `Analysis/Subadditive.lean` | `def Subadditive (u : ℕ → ℝ) : Prop := ∀ m n, u (m + n) ≤ u m + u n`; `lim_le_div (hbdd : BddBelow (range fun n => u n / n)) {n} (hn : n ≠ 0) : h.lim ≤ u n / n` | Fekete's lemma, already used by `GrokStmt.beta`; also gives `lim r_k(N)/N` exists (`Opus142.maxCard_add_le`). |
| `Combinatorics.Line.exists_mono_in_high_dimension`, `Combinatorics.exists_mono_homothetic_copy` | `Combinatorics/HalesJewett.lean` | Hales-Jewett; van der Waerden-type: `∃ a > 0, ∃ b c, ∀ s ∈ S, C (a • s + b) = c` | van der Waerden only. **Szemerédi's theorem for `k ≥ 4` is not in Mathlib** (`rothNumberNat` aside, `r_k = o(N)` for `k ≥ 4` is not available). |
| FC `Set.IsAPOfLengthWith`, `Set.IsAPOfLength`, `Set.IsAPOfLengthFree`, `Set.IsAPOfLengthFree.maxCard`, `maxCard_zero`, `maxCard_one`, `Set.isAPOfLengthFree_one/zero`, `Set.IsAPOfLength.not_isAPOfLengthFree`, `Finset.maxAPFreeCard (k) (s : Finset α)`, `Set.ContainsAP` | `FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean` at `72c0a46` | `def Set.IsAPOfLengthFree.maxCard (k N : ℕ) : ℕ := sSup {Finset.card S | (S) (_ : S ⊆ Finset.Icc 1 N) (_ : (S : Set ℕ).IsAPOfLengthFree k)}` | import, do not copy (LM04). `Finset.maxAPFreeCard` is the finset-level `r_k`, unused by the repo. |
| FC `Erdos142.r`, `erdos_142`, `erdos_142.variants.lower/isTheta/three`; `Erdos3.erdos_3`, `Erdos3.erdos_3.variants.kelley_meka` | `FormalConjectures/ErdosProblems/142.lean`, `3.lean` (module files; `FormalConjecturesUtil` is NOT built in the trusted environment) | see the files | statements to bridge to; `erdos_3` (tagged solved, `sorry` in FC) enters only as a hypothesis. |
| Not in Mathlib (revision above): Kelley-Meka, Bloom-Sisask, Raghavan; Szemerédi `k ≥ 4`; Green-Tao `r_4`; Leng-Sah-Sawhney; O'Bryant/Rankin lower bound; Elsholtz-Hunter-Proske-Sauermann | — | — | must stay hypotheses (`RaghavanBound`, `kelleyMeka`, `rankin` style) or `sorry` fenced as literature facts. |


## 8. Findings register (one class each)

Labels: `verified` = observed in the files or in a run of mine; `derived` = follows from the files by an argument given here; `unverified` = plausible, not checked.

| ID | Class | Where | What is wrong | Fix | Label |
|---|---|---|---|---|---|
| LM01 | error | `neon4-dossier/upstream-proposal/FormalConjectures142Patch.lean` lines 18-93 | The whole patch is inside one block comment; the file elaborates to an empty module (olean 1,288 bytes, empty log, 2.1 s). The manifest receipt `rc=0 errors=0` therefore certifies nothing; `scripts/lean_sorry_fence_audit.py` fences "3 open conjecture templates" that Lean never sees. | Un-comment, drop `module`/`@[category …]` or build `FormalConjecturesUtil` (a local build of the already-downloaded package); add a manifest rule "every manifest file contains at least one non-comment declaration and one `#print axioms` or `declaration uses sorry` line". **Even un-commented it does not parse**: the last docstring (lines 85-91, "Audit note on existing `erdos_142.variants.lower`") is not followed by a declaration, so `end Erdos142` is a syntax error (`error: unexpected token 'end'; expected 'lemma'` in my replay). Change that `/--` to `/-`. With that one error aside, `HardyLETerm`, `HardyLETerm.eval` and the three `sorry` statements type-check (`sorry_warnings=3`). Replay: section 4.4. | `verified` |
| LM02 | gap | `grok-dossier/lean-ci/expect.sh`, `run_all.sh` | Receipts count the string `sorryAx` in each log; a file that prints no axioms gets `sorryAx_theorems=0` trivially. `GrokSandwichLower.lean` (headlines `sandwich_lower`, `thm5_3`), `GrokThm55.lean` (`thm5_5`, `beta_three_lower`), `GrokCor59.lean` (`cor5_9_of_prop5_8`; only `cor5_9_pointwise` is printed), `GrokStatements.lean` (only 4 of its 8 theorems printed) and `FV142Variants.lean` (1 of 7 sorry'd theorems printed; my run prints all seven: `sorryAx_lines=7`) are the cases. `expect.sh` never greps `ofReduceBool`. | Add `#print axioms` for every public declaration in one `Axioms.lean`; make `expect.sh` fail on a missing "depends on axioms" line in the proved tier and on `Lean.ofReduceBool`. My re-run with the prints added: section 4.2 (all standard). | `verified` |
| LM03 | gap | `erdos142-opus-computation/lean_drafts/FV142BridgeA.lean` line 174 | One `sorry` (A3) whose sorry-free proof already exists in `grok-dossier/lean-ci/proofs/GrokFV142A3.lean` with an identical statement (`rfl`-checked, section 5). Notes 25 still call A3 "not formalized". | Paste the Grok body (exact edit in section 5.3), update the fence cap 1 → 0, notes 25 (F29), the receipts. | `verified` |
| LM04 | issue | `Opus142Vacuity/Bridge/Variants.lean`, `FV142BridgeB.lean` | The FC definitions (`IsAPOfLengthWith/…/maxCard`) are copied verbatim into four namespaces at FC `b33be91` and `d0fda09`, while the trusted environment is FC `72c0a46`, whose `AP/Basic.lean` also contains `maxCard_zero`/`maxCard_one` that the copies re-prove. `HistoricalFindings.lean` crosses between copy and upstream with `change FV142B.maxCard 3 N = _`. The upstream is already imported by `FormulaAudit.lean`, so the environment supports it. | `import FormalConjecturesForMathlib.Combinatorics.AP.Basic`, use `Set.IsAPOfLengthFree.maxCard`; keep one `rfl` tripwire file (my `CopyProbe`, section 4.5, which shows the four copies ARE definitionally equal to upstream at `72c0a46`, so today this is drift risk, not an error). | `verified` |
| LM05 | concern | `FV142BridgeB.lean`, `Opus142Bridge.lean`, `opus-dossier/sources/openai_*.lean` | OAI definitions copied at `3344da5`; FC `3.lean` and `FRONTIER.md` cite `adc7f1241…`. No check that `Model.lean` is identical across the two. The `openai_*` files are incomplete snapshots (4 of the OAI modules) and cannot be elaborated without the OAI package (Lean v4.34.1, Mathlib `d13f23b`, not the trusted Mathlib). `QuantitativeDensityTheorem` is only ever a hypothesis. | Vendor the one needed file (`Progressions/Model.lean`) at the revision FC cites, diff it textually against the copy in CI; decide with the owner whether to build the OAI package in a second pinned environment to discharge the hypothesis (`reported`: OpenAI's `manuscript_main_theorems`). | `verified` (revisions), `unverified` (equality) |
| LM06 | problem | `grok-dossier/lean-ci/{lakefile.toml,run_all.sh}`, all Mathlib files | The Mathlib files are not part of any Lake library: `import FV142BridgeB`, `import FV142Variants`, `import GrokStatements`, `import FormulaAudit`, `import GrokFV142Variants` resolve only because `run_all.sh` copies every file into one flat folder. `lakefile.toml` has `defaultTargets = []` and no `lean_lib`. Pins: Lean v4.33.1 (Mathlib files), v4.35.0 (`lean/`, `neon4-dossier/lean`, `grok-dossier/lean-core`, CI), v4.34.1 (OAI). | One Lake package with real module names (section 6.3). Core files could join the Mathlib package only after a Mathlib bump to a Lean v4.35-compatible revision (needs the owner's download approval). | `verified` |
| LM07 | concern | `GrokStatements.lean`, `FormalConjectures142Patch.lean`, `Erdos142Patched.lean`, `FV142Variants.lean` | Statement/prose mismatches F1-F7 of section 6.1 (unconditional `Stmt_Prop5_8`/`Stmt_Cor5_9` described as conditional; Raghavan's `1/6` baked into an existence statement; `HardyLETerm` non-vacuity unproved; `Nat`-valued grammar cannot express Behrend-shaped answers; `k ≥ 4` vs `k ≥ 3`; stale `GrokStatements` header). | See 6.1. | `derived` |
| LM08 | gap | `FV142Variants.lean`: `window_three_refereed`, `three_noStretchedExp_outside`, `limsup_rankin`, `three_noPolylog`, `weakRatio_4096`, `window_three_of_raghavan`, `three_noPowerLaw` | Statements are `sorry` although part of each is provable today with Mathlib + the repository: (i) `three_noPowerLaw`: done by `GrokFV.three_noPowerLaw` (patched file elaborated, section 4.2). (ii) `LimsupLamLe 3 (1/2)` (upper half of `window_three_refereed`, also `limsup_rankin` at `k = 3`) follows from `GrokFV.behrend_maxCard_three` by `log G ≤ log 4 + (1/2) log log N`. (iii) `NoStretchedExp 3 θ` for `θ > 1/2` follows from Behrend and `r ≤ N` and Roth (cases `c > 0`, `c < 0`, `c = 0`); only `θ < 1/12` needs Kelley-Meka. (iv) `weakRatio_4096` is exactly `GrokFixedIndex.fixed_index_4096_from_estimates`'s first conclusion; state it with the hypotheses `kelleyMeka`, `rankin` instead of `sorry`. (v) `three_noPolylog` follows from `FV142B.logarithmicBound_of_quantitativeDensityBound` given `OAI.QuantitativeDensityBound 3`. (vi) `window_three_of_raghavan` is elementary given `RaghavanBound` and (ii). | Split each into a proved Mathlib-only half and a hypothesis-parametrised half; the remaining `sorry` become only pure literature facts (Kelley-Meka, O'Bryant for `k > 4`). | `derived` (arguments sketched, not elaborated except (i)) |
| LM09 | issue | six topics in section 6.2 | Duplicate statements/proofs across teams (three vacuity theorems, two FC⇔OAI bridges, two QDT⇒variants.lower bridges, four grammar audits, two "non-vacuous #142" classes, byte-identical `scratch_elab` mirrors). | Canonical layout in 6.3; keep core-only mirrors as cited cross-checks. | `verified` |
| LM10 | hole | `.github/workflows/grok-lean-mathlib.yml`, `grok-dossier/lean-ci/run_all.sh` | (a) `lab/astra_heisenberg/OddCoordinates.lean` is in no CI job and no manifest (it needs only `Mathlib.Tactic.Ring`/`LinearCombination`; my run: section 4.3); (b) `opus-dossier/sources/lean__ComparatorChallenges__ErdosReciprocal.lean` is never elaborated; (c) the `paths:` filter omits `docs/research/**` (`HistoricalFindings.lean` is a manifest member) and `lab/astra_heisenberg/**`; (d) the job is `continue-on-error: true` and "optional" (consistent with AGENTS rule 5: CI informs); (e) the manifest was extended after `c2aa10b` (commit `e748e7a`: `run_all.sh` now lists 19 files, adding `GrokU.lean` to wave 2 and `GrokChallenges.lean` to wave 3), but `expect.sh` derives its list from `run_all.sh --list`, so the receipts in `lean_ci_windows/receipts_2026-12-01.txt` (17 lines) no longer match the manifest at `fb4c61d`; any consumer must re-run. | Extend `run_all.sh` and `paths:`; a script that fails when a Mathlib-importing `.lean` file is in no manifest. | `verified` |
| LM11 | issue | working tree (Windows) | 8 `.lean` files are CRLF in the working tree and 2 mixed (index is LF; `.gitattributes` says `* text=auto eol=lf`): `lean_drafts/{FV142BridgeA,FV142BridgeB,FV142Variants}.lean` and the 3 `scratch_elab` mirrors, `GrokCor59.lean`, `lean/FiniteFrontier.lean`. A hash of the working file (e.g. `FV142BridgeA.lean`) differs from `SOURCES.sha256`, which hashes the LF blob. Lean accepts both. | Verify against `git hash-object --path` or normalise line endings before hashing; document in the receipts script. | `verified` |
| LM12 | concern | `grok-dossier/lean-ci/expect.sh`, `opus-dossier/lean/TamperMustFail.lean` | The tamper control passes only if the log contains the English text `: error: Type mismatch` and a line equal to `IsEquivalent.refl`; a wording change in a Lean release turns a valid failure into "unexpected". The control also only tests `~` on a false pair, not that the real vacuity theorem would reject a wrong `answer`. | Use `#guard_msgs` / a `¬` statement (`example : ¬ ((fun N : ℕ => (N : ℝ)) ~[atTop] fun N => 2 * N)`) proved by `isEquivalent_iff_tendsto_one`, which cannot silently change meaning. | `derived` |
| LM13 | blindspot | `GrokStatements.lean`: `Stmt_Prop5_16`, `Stmt_Prop5_8`, `Stmt_Cert` | Statement-only `Prop`s have no falsification check. `Stmt_Prop5_16` (`r_k(N)` for `N ≤ 2k`) can be anchored for `k = 3` through `maxCard_three_eq_rothNumberNat` and `decide` on `rothNumberNat N`, `N ≤ 6`; I verified `k = 3` (`N = 2..6`) and `k = 4` (`N = 7, 8`) by hand (`derived`). | Add small instances (as `example`s) to catch a typo in the formula. | `derived` |
| LM14 | concern | `neon4-dossier/upstream-proposal/FormalConjectures142Patch.lean` lines 1-5 | Copyright/author line names an individual and a handle; FC files use "The Formal Conjectures Authors". If the patch is meant for upstream the header must follow upstream conventions (and the repository's privacy rule). Not reproduced here. | Align with FC `CONTRIBUTING.md` headers. | `verified` |
| LM15 | gap | post-start files | `grok-dossier/lean-ci/proofs/GrokU.lean` (round 6: the second-round Sherali-Adams LP value `U(N)`, `U(1) ≤ 1`, `U(3) ≤ 2`; its header says "no `sorry`"), `GrokChallenges.lean` (statements only) and the core-only `grok-dossier/lean-core/GrokWitness.lean` postdate `c2aa10b`. I elaborated the two Mathlib ones from `fb4c61d` as a courtesy (section 4.6); they are not part of the audited commit. | Add to the manifest. | `verified` |
| LM16 | error | `grok-dossier/lean-ci/proofs/GrokChallenges.lean` (post-start, `fb4c61d`), `Erdos142_regularly_varying` | The statement `exists f : R -> R, (eventually N, (maxCard k N : R) = f N) and Tendsto (fun t => f (2 * t) / f t) atTop (nhds 1)` is slow variation (ratio tends to 1), not regular variation of index one (ratio tends to 2, cf. `FV142V.RegVarDoubling`). It is false for `k = 3`: along `N = 2^m` ratios tending to 1 force `r_3(2^m) = 2^{o(m)}`, contradicting Behrend (`GrokFV.behrend_maxCard_three`: `r_3(N) >= N exp(-4 sqrt(log N))`). The docstring calls it a placeholder that is "not a theorem", but a false challenge statement misleads anyone trying to prove it. | Change `1` to `2`, or reuse `FV142V.RegVarDoubling`. | `derived` |

## 9. Work packages for the improvement waves (design; ordered by value per effort)

| WP | Task | Files | Size | Needs owner? | Check |
|---|---|---|---|---|---|
| W1 | Apply section 5.3 and 5.4: drop A3's `sorry`, replace `three_noPowerLaw`; update fence caps, note 25, receipts | `lean_drafts/FV142BridgeA.lean`, `lean_drafts/FV142Variants.lean`, `scripts/lean_sorry_fence_audit.py`, `25_formal_variants_fidelity_bridge.md` | small (paste) | no (Opus-lane file; coordinate with the Grok seat) | `FV142BridgeAPatched`, `FV142VariantsPatched` elaborate (section 4.2) |
| W2 | Un-comment the patch and make it compile; add the manifest rules of LM01/LM02 (non-empty module, axiom line per proved declaration, `ofReduceBool`/`sorryAx` ban in the proved tier, log-text-independent tamper control); extend `run_all.sh` and the workflow `paths:` (LM10); add `OddCoordinates.lean`, `ComparatorChallenges` | `neon4-dossier/upstream-proposal/FormalConjectures142Patch.lean`, `grok-dossier/lean-ci/*`, `.github/workflows/grok-lean-mathlib.yml` | small-medium | to build `FormalConjecturesUtil` locally (no download) | my un-commented replay (section 4.4) |
| W3 | Delete the verbatim FC copies; import upstream; add the `rfl` tripwire; one `OpenAI.lean` with a text diff against the pinned `Model.lean` | `Opus142*.lean`, `FV142BridgeB.lean` | medium | no | `CopyProbe` (section 4.5) |
| W4 | Prove-now variants of LM08 (`LimsupLamLe 3 (1/2)`, `NoStretchedExp 3 θ` for `θ > 1/2`, conditional `weakRatio_4096`, `three_noPolylog`, `window_three_of_raghavan`) | `FV142Variants.lean` | medium (each 30-80 lines) | no | `#print axioms` standard only |
| W5 | One Lake package with real module names (section 6.3); `Erdos142/Axioms.lean`; consolidated vacuity/bridge/variants files; delete `scratch_elab` mirrors | new `lean-mathlib/` | medium-large | no (reuses the pinned environment) | receipts re-run |
| W6 | Anchor the statement-only `Prop`s: small `example`s for `Stmt_Prop5_16` at `k = 3`; `Stmt_Cert` instances; non-vacuity pairs for `Stmt_*` (as in `FV142V` witnesses) | `GrokStatements.lean` | small | no | `decide` |
| W7 | Decide the Raghavan question in statements: separate refereed windows from `RaghavanBound`-conditional ones everywhere (F1, F2) | `GrokStatements.lean`, patch file | small | no | grep for `1/6` in Lean |
| W8 | (Needs download approval) Build the OAI package in a second pinned environment (Lean v4.34.1, Mathlib `d13f23b`) and either discharge `QuantitativeDensityTheorem` in a bridge there, or migrate the whole Mathlib layer to one Mathlib revision compatible with Lean v4.35.0 so core and Mathlib files share one toolchain | `lean-mathlib/lakefile`, CI | large | **yes** | `reported` status of OpenAI's Lean stays `reported` until reproduced |

Not in this scope (other auditors): the core-only Lean (`lean/`, `neon4-dossier/lean`, `lab/**`, `grok-dossier/lean-core`), the SAT certificates, and the register of "Lean wills" (`LEAN_WILLS.md`).

## 10. What I could not do, and why

* The four `opus-dossier/sources/openai_*.lean` snapshots: **not elaborated**: they import `OAI.Combinatorics.Progressions.*`, which is not vendored and belongs to Lean v4.34.1 / Mathlib `d13f23b`; no download was allowed.
* The real `FormalConjectures/ErdosProblems/142.lean` and `3.lean`: **not elaborated**: they are Lean `module` files that `public import FormalConjecturesUtil`, which is not built in the trusted environment (only `FormalConjecturesForMathlib.Combinatorics.AP.Basic` is). I read their text in the worktree. Consequence: the `@[category …]` attributes of `FormalConjectures142Patch` were removed in my replay.
* The new files after `c2aa10b` are covered only as stated (section 4.6).
* I did not re-derive OpenAI's, Kelley-Meka's, Raghavan's or O'Bryant's results; all "known" statements are labelled `reported` or `derived` from the repository's own notes. I did not fetch any web source (the Firecrawl quota was exhausted; the claims I needed were already captured with primary references in `02_k3_upper_bounds.md`).
* LM08 (i)-(vi): only (i) was elaborated; (ii)-(vi) are proof sketches (`derived`).
* Lean line numbers refer to the files at `c2aa10b` with LF endings (the git blobs); on Windows checkouts with CRLF the numbers are the same.


## Appendix A. Statements, quoted mechanically from the sources

Extracted by a script from the files at `c2aa10b` (Appendix lines are verbatim source text; `...` replaces proof bodies; a definition shows its body). Definitions copied from FC/OAI are listed once per file, so duplicates are visible.


### `erdos142-opus-computation/lean_drafts/FV142BridgeB.lean`

```lean
def IsAPOfLengthWith (s : Set α) (l : ℕ∞) (a d : α) : Prop :=
  ENat.card s = l ∧ s = {a + n • d | (n : ℕ) (_ : n < l)}
def IsAPOfLength (s : Set α) (l : ℕ∞) : Prop :=
  ∃ a d : α, IsAPOfLengthWith s l a d
def IsAPOfLengthFree (s : Set α) (l : ℕ∞) : Prop :=
  ∀ t ⊆ s, IsAPOfLength t l → l ≤ 1
noncomputable def maxCard (k : ℕ) (N : ℕ) : ℕ :=
  sSup {Finset.card S | (S) (_ : S ⊆ Finset.Icc 1 N) (_ : IsAPOfLengthFree (S : Set ℕ) k)}
def HasAP (A : Set ℕ) (k : ℕ) : Prop :=
  ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A
def APFree (A : Set ℕ) (k : ℕ) : Prop := ¬ HasAP A k
noncomputable def extremalNumber (k N : ℕ) : ℕ := by
  classical
  exact (((Finset.Icc 1 N).powerset).filter fun S : Finset ℕ ↦ APFree (S : Set ℕ) k).sup
    Finset.card
def QuantitativeDensityBound (k : ℕ) : Prop :=
  ∃ C c η : ℝ, 0 < C ∧ 0 < c ∧ 0 < η ∧
    ∀ N : ℕ, 3 ≤ N →
      (extremalNumber k N : ℝ) ≤
        C * N * Real.exp (-c * (Real.log (Real.log N)) ^ (1 + η))
def QuantitativeDensityTheorem : Prop :=
  ∀ k : ℕ, 3 ≤ k → QuantitativeDensityBound k
def LogarithmicBound (k : ℕ) (B : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 3 ≤ N → (OAI.extremalNumber k N : ℝ) ≤ C * N / (Real.log N) ^ B
theorem fc_isAPOfLength_of_pos {a d k : ℕ} (hd : 0 < d) :
    IsAPOfLength ({a + n • d | (n : ℕ) (_ : (n : ℕ∞) < (k : ℕ∞))} : Set ℕ) (k : ℕ∞) := by ...
theorem apFree_of_isAPOfLengthFree {k : ℕ} (hk : 2 ≤ k) {S : Set ℕ}
    (hS : IsAPOfLengthFree S k) : OAI.APFree S k := by ...
theorem isAPOfLengthFree_of_apFree {k : ℕ} (hk : 2 ≤ k) {S : Set ℕ}
    (hS : OAI.APFree S k) : IsAPOfLengthFree S k := by ...
theorem maxCard_bddAbove (k N : ℕ) :
    BddAbove {x | ∃ S : Finset ℕ, ∃ (_ : S ⊆ Finset.Icc 1 N),
      ∃ (_ : IsAPOfLengthFree (S : Set ℕ) (k : ℕ∞)), S.card = x} := ...
theorem maxCard_eq_extremalNumber {k : ℕ} (hk : 2 ≤ k) (N : ℕ) :
    maxCard k N = OAI.extremalNumber k N := by ...
theorem extremalNumber_two_le_one (N : ℕ) : OAI.extremalNumber 2 N ≤ 1 := by ...
theorem logarithmicBound_two_two : LogarithmicBound 2 2 := by ...
theorem isLittleO_of_logarithmicBound_two {k : ℕ} (h : LogarithmicBound k 2) :
    (fun N => (OAI.extremalNumber k N : ℝ)) =o[atTop] (fun N : ℕ => (N : ℝ) / Real.log N) := by ...
theorem variants_lower_of_logarithmic (hlog : ∀ k : ℕ, 3 ≤ k → LogarithmicBound k 2)
    (k : ℕ) (hk : 1 < k) :
    (fun N => (maxCard k N : ℝ)) =o[atTop] (fun N : ℕ => (N : ℝ) / Real.log N) := by ...
theorem extremalNumber_le (k N : ℕ) : OAI.extremalNumber k N ≤ N := by ...
theorem logarithmicBound_of_quantitativeDensityBound {k : ℕ}
    (h : OAI.QuantitativeDensityBound k) {B : ℝ} (hB : 0 < B) : LogarithmicBound k B := by ...
theorem variants_lower_of_quantitativeDensityTheorem (h : OAI.QuantitativeDensityTheorem)
    (k : ℕ) (hk : 1 < k) :
    (fun N => (maxCard k N : ℝ)) =o[atTop] (fun N : ℕ => (N : ℝ) / Real.log N) := ...
theorem maxCard_le (k N : ℕ) : maxCard k N ≤ N := ...
theorem maxCard_one (N : ℕ) : maxCard 1 N = N := by ...
theorem extremalNumber_one (N : ℕ) : OAI.extremalNumber 1 N = 0 := by ...
theorem conventions_disagree_at_one (N : ℕ) (hN : 1 ≤ N) :
    maxCard 1 N ≠ OAI.extremalNumber 1 N := by ...
```

### `erdos142-opus-computation/lean_drafts/FV142BridgeA.lean`

```lean
def Erdos3Statement : Prop :=
  ∀ A : Set ℕ, (¬ Summable fun a : A ↦ 1 / (a : ℝ)) →
    ∃ᶠ (k : ℕ) in Filter.atTop, ∃ S ⊆ A, IsAPOfLength S (k : ℕ∞)
def Erdos3At (k : ℕ) : Prop :=
  ∀ A : Set ℕ, (¬ Summable fun a : A ↦ 1 / (a : ℝ)) → ∃ S ⊆ A, IsAPOfLength S (k : ℕ∞)
noncomputable def dyadic (k m : ℕ) : ℝ := (maxCard k (2 ^ m) : ℝ) / 2 ^ m
theorem dyadic_nonneg (k m : ℕ) : 0 ≤ dyadic k m := by ...
theorem erdos3At_of_statement (h : Erdos3Statement) (k : ℕ) : Erdos3At k := by ...
theorem maxCard_mono (k : ℕ) {N M : ℕ} (h : N ≤ M) : maxCard k N ≤ maxCard k M := by ...
theorem hasAP_of_shift {S : Finset ℕ} {N k : ℕ} (hS : ∀ x ∈ S, N < x)
    (h : OAI.HasAP ((S.image (· - N) : Finset ℕ) : Set ℕ) k) : OAI.HasAP (S : Set ℕ) k := by ...
theorem extremalNumber_two_mul_le (k N : ℕ) :
    OAI.extremalNumber k (2 * N) ≤ 2 * OAI.extremalNumber k N := by ...
theorem maxCard_two_mul_le {k : ℕ} (hk : 2 ≤ k) (N : ℕ) :
    maxCard k (2 * N) ≤ 2 * maxCard k N := by ...
theorem dyadic_antitone {k : ℕ} (hk : 2 ≤ k) : Antitone (dyadic k) := by ...
theorem exists_free_not_summable (k : ℕ) (hk : 3 ≤ k) (h : ¬ Summable (dyadic k)) :
    ∃ A : Set ℕ, IsAPOfLengthFree A (k : ℕ∞) ∧ ¬ Summable fun a : A ↦ 1 / (a : ℝ) := by ...
theorem summable_dyadic_of_erdos3At {k : ℕ} (hk : 3 ≤ k) (h : Erdos3At k) :
    Summable (dyadic k) := by ...
theorem tendsto_nat_mul_of_antitone_summable {a : ℕ → ℝ} (ha : Antitone a)
    (h0 : ∀ m, 0 ≤ a m) (hs : Summable a) :
    Tendsto (fun m : ℕ => (m : ℝ) * a m) atTop (𝓝 0) := by ...
theorem isLittleO_of_tendsto_nat_mul_dyadic (k : ℕ)
    (h : Tendsto (fun m : ℕ => (m : ℝ) * dyadic k m) atTop (𝓝 0)) :
    (fun N => (maxCard k N : ℝ)) =o[atTop] (fun N : ℕ => (N : ℝ) / Real.log N) := by ...
theorem variants_lower_of_erdos3 (h : Erdos3Statement) (k : ℕ) (hk : 1 < k) :
    (fun N => (maxCard k N : ℝ)) =o[atTop] (fun N : ℕ => (N : ℝ) / Real.log N) := by ...
```

### `erdos142-opus-computation/lean_drafts/FV142Variants.lean`

```lean
noncomputable abbrev r (k N : ℕ) : ℕ := maxCard k N
theorem erdos_142_tautological (k : ℕ) :
    ∃ f : ℕ → ℝ, (fun N => (r k N : ℝ)) ~[atTop] f := ...
noncomputable def G (k N : ℕ) : ℝ := Real.log ((N : ℝ) / r k N)
noncomputable def lamOf (f : ℕ → ℝ) (N : ℕ) : ℝ :=
  Real.log (Real.log ((N : ℝ) / f N)) / Real.log (Real.log N)
noncomputable def lam (k N : ℕ) : ℝ := lamOf (fun M => (r k M : ℝ)) N
def ThetaExistsFor (f : ℕ → ℝ) : Prop := ∃ θ : ℝ, Tendsto (lamOf f) atTop (𝓝 θ)
def ThetaExists (k : ℕ) : Prop := ThetaExistsFor (fun M => (r k M : ℝ))
def LiminfLamGe (k : ℕ) (a : ℝ) : Prop := ∀ ε > 0, ∀ᶠ N in atTop, a - ε ≤ lam k N
def LimsupLamLe (k : ℕ) (b : ℝ) : Prop := ∀ ε > 0, ∀ᶠ N in atTop, lam k N ≤ b + ε
def LamWindow (k : ℕ) (a b : ℝ) : Prop := LiminfLamGe k a ∧ LimsupLamLe k b
theorem window_three_refereed : LamWindow 3 (1 / 12) (1 / 2) := by ...
def RaghavanBound : Prop :=
  ∃ c > (0 : ℝ), ∀ᶠ N in atTop,
    (r 3 N : ℝ) ≤ N * Real.exp (-c * (Real.log N / Real.log (Real.log N)) ^ ((1 : ℝ) / 6))
theorem window_three_of_raghavan (h : RaghavanBound) : LamWindow 3 (1 / 6) (1 / 2) := by ...
theorem limsup_rankin (k : ℕ) (hk : 3 ≤ k) :
    LimsupLamLe k (1 / (Nat.clog 2 k : ℝ)) := by ...
def RatioToZero (k : ℕ) : Prop :=
  Tendsto (fun N => (r k N : ℝ) / r (k + 1) N) atTop (𝓝 0)
def Er80Some : Prop := ∃ k ≥ 3, RatioToZero k
def Er80All : Prop := ∀ k ≥ 3, RatioToZero k
def LiminfRatioZero (j : ℕ) : Prop := ∀ ε > 0, ∃ᶠ N in atTop, (r j N : ℝ) ≤ ε * r (j + 1) N
def WeakRatioUpTo (J : ℕ) : Prop := ∃ j, 3 ≤ j ∧ j ≤ J ∧ LiminfRatioZero j
def WeakRatioInfinitelyOften : Prop := ∀ K, ∃ j ≥ K, LiminfRatioZero j
theorem weakRatio_4096 : WeakRatioUpTo 4096 := by ...
def RegVarDoubling (k : ℕ) : Prop :=
  Tendsto (fun N => (r k (2 * N) : ℝ) / r k N) atTop (𝓝 2)
def RegVarFull (k : ℕ) : Prop :=
  ∀ t : ℝ, 0 < t → Tendsto (fun N : ℕ => (r k ⌊t * N⌋₊ : ℝ) / r k N) atTop (𝓝 t)
def BadDoubling (k : ℕ) (ε : ℝ) (N : ℕ) : Prop := (r k (2 * N) : ℝ) < (2 - ε) * r k N
noncomputable def logDensityPartial (P : ℕ → Prop) (X : ℕ) : ℝ := by
  classical
  exact (∑ N ∈ (Finset.Icc 1 X).filter P, (1 : ℝ) / N) / Real.log X
noncomputable def natDensityPartial (P : ℕ → Prop) (X : ℕ) : ℝ := by
  classical
  exact (((Finset.Icc 1 X).filter P).card : ℝ) / X
def RegVarLogDensity (k : ℕ) : Prop :=
  ∀ ε > 0, Tendsto (logDensityPartial (BadDoubling k ε)) atTop (𝓝 0)
def RegVarNatDensity (k : ℕ) : Prop :=
  ∀ ε > 0, Tendsto (natDensityPartial (BadDoubling k ε)) atTop (𝓝 0)
def NoPowerLaw (k : ℕ) : Prop :=
  ∀ c α : ℝ, 0 < c → ¬ (fun N => (r k N : ℝ)) ~[atTop] (fun N : ℕ => c * (N : ℝ) ^ α)
def NoPolylog (k : ℕ) : Prop :=
  ∀ c A : ℝ, 0 < c → ¬ (fun N => (r k N : ℝ)) ~[atTop] (fun N : ℕ => c * N / Real.log N ^ A)
def NoStretchedExp (k : ℕ) (θ : ℝ) : Prop :=
  ∀ a c : ℝ, 0 < a →
    ¬ (fun N => (r k N : ℝ)) ~[atTop] (fun N : ℕ => a * N * Real.exp (-c * Real.log N ^ θ))
theorem three_noPowerLaw : NoPowerLaw 3 := by ...
theorem three_noPolylog : NoPolylog 3 := by ...
theorem three_noStretchedExp_outside (θ : ℝ) (hθ : θ < 1 / 12 ∨ 1 / 2 < θ) :
    NoStretchedExp 3 θ := by ...
def ParamClass : Set (ℕ → ℝ) :=
  {f | ∃ a c θ b : ℝ, 0 < a ∧
    f = fun N : ℕ => a * N * Real.exp (-c * Real.log N ^ θ * Real.log (Real.log N) ^ b)}
def AsymptoticInClass (F : Set (ℕ → ℝ)) (k : ℕ) : Prop :=
  ∃ f ∈ F, (fun N => (r k N : ℝ)) ~[atTop] f
def Erdos142Param (k : ℕ) : Prop := AsymptoticInClass ParamClass k
def Erdos142ParamNeg (k : ℕ) : Prop := ¬ AsymptoticInClass ParamClass k
def LadderConstant (k : ℕ) : Prop :=
  ∃ c θ : ℝ, 0 < c ∧ Tendsto (fun N => G k N / Real.log N ^ θ) atTop (𝓝 c)
def LadderBoundedFactor (k : ℕ) : Prop :=
  ∃ c θ : ℝ, 0 < c ∧ (fun N => G k N - c * Real.log N ^ θ) =O[atTop] (fun _ => (1 : ℝ))
def LadderRelative (k : ℕ) : Prop :=
  ∃ c θ : ℝ, 0 < c ∧ Tendsto (fun N => G k N - c * Real.log N ^ θ) atTop (𝓝 0)
theorem paramClass_witness_true : ∃ f ∈ ParamClass, (fun N : ℕ => (N : ℝ)) ~[atTop] f := by ...
theorem paramClass_witness_false : ¬ ∃ f ∈ ParamClass, (fun _ : ℕ => (0 : ℝ)) ~[atTop] f := by ...
theorem behrendModel_thetaExists :
    ThetaExistsFor (fun N : ℕ => (N : ℝ) / Real.exp (Real.sqrt (Real.log N))) := by ...
theorem lamOf_congr {f g : ℕ → ℝ} {N : ℕ} (h : f N = g N) : lamOf f N = lamOf g N := by ...
theorem lamOf_rpowModel (θ : ℝ) (hθ : 0 < θ) (N : ℕ) (hN : 3 ≤ N) :
    lamOf (fun M : ℕ => (M : ℝ) / Real.exp (Real.log M ^ θ)) N = θ := by ...
noncomputable def oscModel (N : ℕ) : ℝ :=
  if Even N then (N : ℝ) / Real.exp (Real.log N ^ ((1 : ℝ) / 2))
  else (N : ℝ) / Real.exp (Real.log N ^ ((1 : ℝ) / 3))
theorem oscillatingModel_not_thetaExists : ¬ ThetaExistsFor oscModel := by ...
```

### `opus-dossier/lean/Opus142Vacuity.lean`

```lean
def IsAPOfLengthWith (s : Set α) (l : ℕ∞) (a d : α) : Prop :=
  ENat.card s = l ∧ s = {a + n • d | (n : ℕ) (_ : n < l)}
def IsAPOfLength (s : Set α) (l : ℕ∞) : Prop :=
  ∃ a d : α, IsAPOfLengthWith s l a d
def IsAPOfLengthFree (s : Set α) (l : ℕ∞) : Prop :=
  ∀ t ⊆ s, IsAPOfLength t l → l ≤ 1
noncomputable def maxCard (k : ℕ) (N : ℕ) : ℕ :=
  sSup {Finset.card S | (S) (_ : S ⊆ Finset.Icc 1 N) (_ : IsAPOfLengthFree (S : Set ℕ) k)}
noncomputable abbrev r := maxCard
theorem erdos_142_with_tautological_answer (k : ℕ) :
    (fun N => (r k N : ℝ)) ~[atTop] (fun N => (r k N : ℝ)) := ...
theorem erdos_142_exists_answer (k : ℕ) :
    ∃ f : ℕ → ℝ, (fun N => (r k N : ℝ)) ~[atTop] f := ...
theorem erdos_142_isTheta_with_tautological_answer (k : ℕ) :
    (fun N => (r k N : ℝ)) =Θ[atTop] (fun N => (r k N : ℝ)) := ...
theorem isAPOfLengthFree_zero (s : Set α) : IsAPOfLengthFree s 0 := by ...
theorem free_mono {s t : Set α} {l : ℕ∞} (h : IsAPOfLengthFree s l) (hts : t ⊆ s) :
    IsAPOfLengthFree t l := ...
theorem maxCard_bdd (k N : ℕ) :
    BddAbove {x | ∃ S : Finset ℕ, ∃ (_ : S ⊆ Finset.Icc 1 N),
      ∃ (_ : IsAPOfLengthFree (S : Set ℕ) k), S.card = x} := ...
theorem card_le_maxCard {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hf : IsAPOfLengthFree (S : Set ℕ) k) : S.card ≤ maxCard k N := ...
theorem free_shift {S : Finset ℕ} {l : ℕ∞} {M : ℕ} (hS : IsAPOfLengthFree (S : Set ℕ) l)
    (hM : ∀ x ∈ S, M < x) :
    IsAPOfLengthFree ((S.image (· - M) : Finset ℕ) : Set ℕ) l := by ...
theorem maxCard_add_le (k M N : ℕ) : maxCard k (M + N) ≤ maxCard k M + maxCard k N := by ...
theorem maxCard_two_mul_le (k M : ℕ) : maxCard k (2 * M) ≤ 2 * maxCard k M := by ...
theorem maxCard_le (k N : ℕ) : maxCard k N ≤ N := ...
noncomputable def badCount (k a b J : ℕ) : ℕ :=
  ((Finset.range J).filter
    (fun j => b * maxCard k (2 ^ (j + 1)) ≤ a * (2 * maxCard k (2 ^ j)))).card
theorem sparse_defect (k a b : ℕ) : ∀ J : ℕ,
    b ^ badCount k a b J * maxCard k (2 ^ J) ≤ a ^ badCount k a b J * 2 ^ J := by ...
```

### `opus-dossier/lean/Opus142Bridge.lean`

```lean
def IsAPOfLengthWith (s : Set α) (l : ℕ∞) (a d : α) : Prop :=
  ENat.card s = l ∧ s = {a + n • d | (n : ℕ) (_ : n < l)}
def IsAPOfLength (s : Set α) (l : ℕ∞) : Prop :=
  ∃ a d : α, IsAPOfLengthWith s l a d
def IsAPOfLengthFree (s : Set α) (l : ℕ∞) : Prop :=
  ∀ t ⊆ s, IsAPOfLength t l → l ≤ 1
noncomputable def maxCard (k : ℕ) (N : ℕ) : ℕ :=
  sSup {Finset.card S | (S) (_ : S ⊆ Finset.Icc 1 N) (_ : IsAPOfLengthFree (S : Set ℕ) k)}
def HasAP (A : Set ℕ) (k : ℕ) : Prop := ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A
noncomputable def extremalNumber (k N : ℕ) : ℕ := by
  classical
  exact (((Finset.Icc 1 N).powerset).filter fun S : Finset ℕ ↦ APFree (S : Set ℕ) k).sup Finset.card
def QuantitativeDensityTheorem : Prop := ∀ k : ℕ, 3 ≤ k → QuantitativeDensityBound k
theorem isAPOfLength_range (a d k : ℕ) (hd : 0 < d) :
    IsAPOfLength ({a + n • d | (n : ℕ) (_ : (n : ℕ∞) < (k : ℕ∞))} : Set ℕ) (k : ℕ∞) := by ...
theorem apFree_of_free {k : ℕ} (hk : 2 ≤ k) {S : Set ℕ} (hS : IsAPOfLengthFree S k) :
    OAI.APFree S k := by ...
theorem maxCard_le_extremalNumber {k : ℕ} (hk : 2 ≤ k) (N : ℕ) :
    maxCard k N ≤ OAI.extremalNumber k N := by ...
theorem maxCard_two_le_one (N : ℕ) : maxCard 2 N ≤ 1 := by ...
theorem tendsto_sub_mul_rpow_atBot {c η : ℝ} (hc : 0 < c) (hη : 0 < η) :
    Tendsto (fun x : ℝ => x - c * x ^ (1 + η)) atTop atBot := by ...
theorem tendsto_loglog : Tendsto (fun N : ℕ => Real.log (Real.log N)) atTop atTop := ...
theorem tendsto_log_mul_exp (C c η : ℝ) (hc : 0 < c) (hη : 0 < η) :
    Tendsto (fun N : ℕ => C * Real.log N * Real.exp (-c * (Real.log (Real.log N)) ^ (1 + η)))
      atTop (𝓝 0) := by ...
theorem openai_bound_isLittleO (C c η : ℝ) (hc : 0 < c) (hη : 0 < η) :
    (fun N : ℕ => C * N * Real.exp (-c * (Real.log (Real.log N)) ^ (1 + η))) =o[atTop]
      (fun N : ℕ => (N : ℝ) / Real.log N) := by ...
theorem one_isLittleO : (fun _ : ℕ => (1 : ℝ)) =o[atTop] (fun N : ℕ => (N : ℝ) / Real.log N) := by ...
theorem maxCard_two_isLittleO :
    (fun N => (maxCard 2 N : ℝ)) =o[atTop] (fun N : ℕ => (N : ℝ) / Real.log N) := by ...
theorem bridge_variants_lower (h : OAI.QuantitativeDensityTheorem) (k : ℕ) (hk : 1 < k) :
    (fun N => (maxCard k N : ℝ)) =o[Filter.atTop] (fun N : ℕ => (N : ℝ) / Real.log N) := by ...
theorem maxCard_le (k N : ℕ) : maxCard k N ≤ N := ...
theorem maxCard_bdd (k N : ℕ) :
    BddAbove {x | ∃ S : Finset ℕ, ∃ (_ : S ⊆ Finset.Icc 1 N),
      ∃ (_ : IsAPOfLengthFree (S : Set ℕ) k), S.card = x} := ...
theorem card_le_maxCard {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hf : IsAPOfLengthFree (S : Set ℕ) k) : S.card ≤ maxCard k N := ...
theorem maxCard_one (N : ℕ) : maxCard 1 N = N := by ...
theorem not_maxCard_one_isLittleO :
    ¬ (fun N => (maxCard 1 N : ℝ)) =o[atTop] (fun N : ℕ => (N : ℝ) / Real.log N) := by ...
```

### `opus-dossier/lean/Opus142Variants.lean`

```lean
def IsAPOfLengthWith (s : Set α) (l : ℕ∞) (a d : α) : Prop :=
  ENat.card s = l ∧ s = {a + n • d | (n : ℕ) (_ : n < l)}
def IsAPOfLength (s : Set α) (l : ℕ∞) : Prop :=
  ∃ a d : α, IsAPOfLengthWith s l a d
def IsAPOfLengthFree (s : Set α) (l : ℕ∞) : Prop :=
  ∀ t ⊆ s, IsAPOfLength t l → l ≤ 1
noncomputable def maxCard (k : ℕ) (N : ℕ) : ℕ :=
  sSup {Finset.card S | (S) (_ : S ⊆ Finset.Icc 1 N) (_ : IsAPOfLengthFree (S : Set ℕ) k)}
noncomputable abbrev r (k N : ℕ) : ℝ := (maxCard k N : ℝ)
def RatioQuestion : Prop :=
  ∃ k ≥ 3, Tendsto (fun N => r k N / r (k + 1) N) atTop (𝓝 0)
def SomeAdjacentLiminfZero : Prop :=
  ∃ j ∈ Finset.Icc 3 64, ∀ ε > (0 : ℝ), ∃ᶠ N in atTop, r j N / r (j + 1) N < ε
def ExponentExists (k : ℕ) : Prop :=
  ∃ β : ℝ, Tendsto (fun N : ℕ => Real.log (Real.log (N / r k N)) / Real.log (Real.log N))
    atTop (𝓝 β)
def LogAsymptotic (k : ℕ) : Prop :=
  ∃ c β : ℝ, 0 < c ∧ 0 < β ∧ β < 1 ∧
    (fun N : ℕ => Real.log (N / r k N)) ~[atTop] (fun N : ℕ => c * Real.log N ^ β)
noncomputable def behrendType (C c β a : ℝ) (N : ℕ) : ℝ :=
  C * N * Real.exp (-c * Real.log N ^ β) * Real.log N ^ a
def OrderOfMagnitudeBehrendType (k : ℕ) : Prop :=
  ∃ C c β a : ℝ, 0 < C ∧ 0 < c ∧ 0 < β ∧ β < 1 ∧
    (fun N => r k N) =Θ[atTop] behrendType C c β a
def ParametricAsymptotic (k : ℕ) : Prop :=
  ∃ C c β a : ℝ, 0 < C ∧ 0 < c ∧ 0 < β ∧ β < 1 ∧
    (fun N => r k N) ~[atTop] behrendType C c β a
def RegularVariation (k : ℕ) : Prop :=
  ∀ t : ℝ, 0 < t → Tendsto (fun N : ℕ => r k ⌊t * N⌋₊ / r k N) atTop (𝓝 t)
theorem ParametricAsymptotic.exists_answer {k : ℕ} (h : ParametricAsymptotic k) :
    ∃ f : ℕ → ℝ, (fun N => r k N) ~[atTop] f := by ...
theorem ParametricAsymptotic.orderOfMagnitude {k : ℕ} (h : ParametricAsymptotic k) :
    OrderOfMagnitudeBehrendType k := by ...
```

### `opus-dossier/lean/TamperMustFail.lean`

```lean
theorem tampered_false_equivalence :
    (fun N : ℕ => (N : ℝ)) ~[atTop] (fun N : ℕ => (2 * N : ℝ)) := ...
```

### `lab/sparse_formal/FormulaAudit.lean`

```lean
theorem maxCard_pos {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    0 < Set.IsAPOfLengthFree.maxCard k N := by ...
theorem candidate_nonzero {r f : ℕ → ℝ} (hr : ∀ᶠ n in atTop, 0 < r n)
    (h : r ~[atTop] f) : ∀ᶠ n in atTop, f n ≠ 0 := ...
theorem maxCard_candidate_nonzero (k : ℕ) (f : ℕ → ℝ)
    (h : (fun n => (Set.IsAPOfLengthFree.maxCard k n : ℝ)) ~[atTop] f) :
    ∀ᶠ n in atTop, f n ≠ 0 := by ...
theorem zero_equivalent_zero : (0 : ℕ → ℝ) ~[atTop] 0 := IsEquivalent.refl
theorem exclude_littleO_scale {r f : ℕ → ℝ} (hsmall : r =o[atTop] f)
    (hf : ∀ᶠ n in atTop, f n ≠ 0) : ¬ (r ~[atTop] f) := by ...
inductive Formula where
  | argument
  | lit (value : ℚ)
  | add (lhs rhs : Formula)
  | mul (lhs rhs : Formula)
  | inv (value : Formula)
  | log (value : Formula)
  | exp (value : Formula)
  deriving Inhabited, Countable
noncomputable def Formula.eval : Formula → ℕ → ℝ
  | .argument, n => n
  | .lit q, _ => q
  | .add a b, n => a.eval n + b.eval n
  | .mul a b, n => a.eval n * b.eval n
  | .inv a, n => (a.eval n)⁻¹
  | .log a, n => Real.log (a.eval n)
  | .exp a, n => Real.exp (a.eval n)
def HasFormula (f : ℕ → ℝ) : Prop := ∃ e : Formula, f ~[atTop] e.eval
private noncomputable def spike (g : ℕ → ℕ → ℝ) (n : ℕ) : ℝ := by
  classical
  exact if g n.unpair.1 n < 3 / 2 then 2 else 1
theorem positive_diagonal (g : ℕ → ℕ → ℝ) :
    ∃ f : ℕ → ℝ, (∀ n, f n = 1 ∨ f n = 2) ∧ ∀ j, ¬ (f ~[atTop] g j) := by ...
theorem grammar_nonvacuity :
    HasFormula (fun n => (n : ℝ)) ∧
      ∃ f : ℕ → ℝ, (∀ n, f n = 1 ∨ f n = 2) ∧ ¬ HasFormula f := by ...
theorem equivalent_exp_iff_defect (D E : ℕ → ℝ) :
    (fun n => Real.exp (-D n)) ~[atTop] (fun n => Real.exp (-E n)) ↔
      Tendsto (fun n => D n - E n) atTop (𝓝 0) := by ...
theorem bounded_gap_example :
    ¬ ((fun _ : ℕ => Real.exp (-(1 : ℝ))) ~[atTop] (fun _ : ℕ => Real.exp (-(0 : ℝ)))) := by ...
```

### `neon4-dossier/upstream-proposal/FormalConjectures142Patch.lean (the block comment, namespace renamed in the replay copy only)`

```lean
noncomputable abbrev r := Set.IsAPOfLengthFree.maxCard
inductive HardyLETerm : Type
  | const (c : ℝ) : HardyLETerm
  | varN : HardyLETerm
  | add (e₁ e₂ : HardyLETerm) : HardyLETerm
  | sub (e₁ e₂ : HardyLETerm) : HardyLETerm
  | mul (e₁ e₂ : HardyLETerm) : HardyLETerm
  | div (e₁ e₂ : HardyLETerm) : HardyLETerm
  | exp (e : HardyLETerm) : HardyLETerm
  | log (e : HardyLETerm) : HardyLETerm
  | rpow (e : HardyLETerm) (α : ℝ) : HardyLETerm
noncomputable def HardyLETerm.eval : HardyLETerm → ℕ → ℝ
  | .const c, _ => c
  | .varN, N => (N : ℝ)
  | .add e₁ e₂, N => e₁.eval N + e₂.eval N
  | .sub e₁ e₂, N => e₁.eval N - e₂.eval N
  | .mul e₁ e₂, N => e₁.eval N * e₂.eval N
  | .div e₁ e₂, N => e₁.eval N / e₂.eval N
  | .exp e, N => Real.exp (e.eval N)
  | .log e, N => Real.log (e.eval N)
  | .rpow e α, N => (e.eval N) ^ α
theorem erdos_142_nonvacuous_F1 (k : ℕ) (hk : 3 ≤ k) :
    ∃ e : HardyLETerm,
      (∀ᶠ N in atTop, 0 < e.eval N) ∧
      (fun N => (r k N : ℝ)) ~[atTop] e.eval := by ...
theorem erdos_142_isTheta_nonvacuous_F1 (k : ℕ) (hk : 3 ≤ k) :
    ∃ e : HardyLETerm,
      (∀ᶠ N in atTop, 0 < e.eval N) ∧
      (fun N => (r k N : ℝ)) =Θ[atTop] e.eval := by ...
theorem erdos_142_defect_exponent_exists_three :
    ∃ β : ℝ, (1 / 6 : ℝ) ≤ β ∧ β ≤ (1 / 2 : ℝ) ∧
      Tendsto (fun N : ℕ => Real.log (Real.log ((N : ℝ) / (r 3 N : ℝ))) / Real.log (Real.log N))
        atTop (nhds β) := by ...
```

### `grok-dossier/lean-ci/proofs/GrokStatements.lean`

```lean
def BDFree (k D : ℕ) (S : Finset ℕ) : Prop :=
  ∀ a d : ℕ, 1 ≤ d → d ≤ D → ¬ ∀ i < k, a + i * d ∈ S
noncomputable def f (k D n : ℕ) : ℕ :=
  sSup {c | ∃ S : Finset ℕ, S ⊆ Finset.range n ∧ BDFree k D S ∧ S.card = c}
theorem f_bdd (k D n : ℕ) :
    BddAbove {c | ∃ S : Finset ℕ, S ⊆ Finset.range n ∧ BDFree k D S ∧ S.card = c} := ...
theorem BDFree.mono {k D : ℕ} {S T : Finset ℕ} (h : BDFree k D S) (hT : T ⊆ S) : BDFree k D T := ...
theorem f_subadditive (k D : ℕ) : Subadditive (fun n => (f k D n : ℝ)) := by ...
theorem f_le (k D n : ℕ) : f k D n ≤ n := ...
noncomputable def beta (k D : ℕ) : ℝ := (f_subadditive k D).lim
theorem tendsto_beta (k D : ℕ) :
    Tendsto (fun n => (f k D n : ℝ) / n) atTop (𝓝 (beta k D)) := ...
theorem beta_le_div (k D : ℕ) {n : ℕ} (hn : n ≠ 0) : beta k D ≤ (f k D n : ℝ) / n := ...
theorem f_three_le_maxCard {D m : ℕ} (hm : m ≤ 2 * D + 1) : f 3 D m ≤ maxCard 3 m := by ...
theorem sandwich_upper {D m : ℕ} (hm1 : 1 ≤ m) (hm : m ≤ 2 * D + 1) :
    beta 3 D ≤ (maxCard 3 m : ℝ) / m := by ...
def Stmt_Thm5_3 : Prop :=
  ∀ D : ℕ, 1 ≤ D → (∀ n : ℕ, (maxCard 3 n : ℝ) / (n + D) ≤ beta 3 D) ∧
    (∀ m : ℕ, 1 ≤ m → m ≤ 2 * D + 1 → beta 3 D ≤ (maxCard 3 m : ℝ) / m)
def Stmt_Cert (k D p q M : ℕ) : Prop := ∀ n : ℕ, q * f k D n ≤ p * n + M
def Stmt_Thm5_5 : Prop :=
  Tendsto (fun D : ℕ => Real.log (beta 3 D) / Real.log D) atTop (𝓝 0)
def Stmt_Prop5_8 : Prop :=
  ∀ m : ℕ, 65 ≤ m → Tendsto (fun N => (maxCard 3 N : ℝ) / maxCard m N) atTop (𝓝 0)
def Stmt_Cor5_9 : Prop :=
  ∃ j, 3 ≤ j ∧ j ≤ 64 ∧ ∀ ε > (0 : ℝ), ∃ᶠ N in atTop, (maxCard j N : ℝ) ≤ ε * maxCard (j + 1) N
def Stmt_Prop5_16 : Prop :=
  ∀ k N : ℕ, 3 ≤ k → 1 ≤ N → N ≤ 2 * k →
    maxCard k N = if N < k then N
      else if N ≤ 2 * k - 2 ∨ (N = 2 * k - 1 ∧ k % 2 = 1) then N - 1 else N - 2
```

### `grok-dossier/lean-ci/proofs/GrokFV142A3.lean`

```lean
theorem exists_extremal (k N : ℕ) (hk : 1 ≤ k) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ OAI.APFree (S : Set ℕ) k ∧
      S.card = OAI.extremalNumber k N := by ...
theorem eight_pow_lt {n n' : ℕ} (h : n' < n) : 8 * 8 ^ n' ≤ 8 ^ n := by ...
theorem exists_free_not_summable (k : ℕ) (hk : 3 ≤ k) (h : ¬ Summable (dyadic k)) :
    ∃ A : Set ℕ, IsAPOfLengthFree A (k : ℕ∞) ∧ ¬ Summable fun a : A ↦ 1 / (a : ℝ) := by ...
theorem summable_dyadic_of_erdos3At {k : ℕ} (hk : 3 ≤ k) (h : Erdos3At k) :
    Summable (dyadic k) := by ...
theorem variants_lower_of_erdos3 (h : Erdos3Statement) (k : ℕ) (hk : 1 < k) :
    (fun N => (maxCard k N : ℝ)) =o[atTop] (fun N : ℕ => (N : ℝ) / Real.log N) := by ...
```

### `grok-dossier/lean-ci/proofs/GrokFV142Variants.lean`

```lean
theorem threeAPFree_of_apFree {S : Finset ℕ} (h : OAI.APFree (S : Set ℕ) 3) :
    ThreeAPFree (S : Set ℕ) := by ...
theorem extremalNumber_three_le (N : ℕ) : OAI.extremalNumber 3 N ≤ rothNumberNat (N + 1) := by ...
theorem le_extremalNumber_three (N : ℕ) : rothNumberNat N ≤ OAI.extremalNumber 3 N := by ...
theorem maxCard_three_isLittleO :
    (fun N => (maxCard 3 N : ℝ)) =o[atTop] (fun N : ℕ => (N : ℝ)) := by ...
theorem behrend_maxCard_three (N : ℕ) :
    (N : ℝ) * Real.exp (-4 * √(Real.log N)) ≤ maxCard 3 N := by ...
theorem three_noPowerLaw : FV142V.NoPowerLaw 3 := by ...
```

### `grok-dossier/lean-ci/proofs/GrokSandwichLower.lean`

```lean
theorem exists_extremal (n : ℕ) : ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 n ∧
    OAI.APFree (A : Set ℕ) 3 ∧ A.card = OAI.extremalNumber 3 n := by ...
def blocks (S0 : Finset ℕ) (L t : ℕ) : Finset ℕ :=
  (Finset.range t ×ˢ S0).image (fun p => L * p.1 + p.2)
theorem mem_blocks {S0 : Finset ℕ} {L t x : ℕ} :
    x ∈ blocks S0 L t ↔ ∃ j < t, ∃ s ∈ S0, x = L * j + s := by ...
theorem card_blocks {S0 : Finset ℕ} {n L t : ℕ} (hS : S0 ⊆ Finset.range n) (hnL : n ≤ L) :
    (blocks S0 L t).card = t * S0.card := by ...
theorem blocks_subset {S0 : Finset ℕ} {n L t : ℕ} (hS : S0 ⊆ Finset.range n) (hnL : n ≤ L) :
    blocks S0 L t ⊆ Finset.range (L * t) := by ...
theorem same_block {n D j j' s s' d : ℕ} (hs : s < n) (hs' : s' < n)
    (hd : d ≤ D) (h : (n + D) * j + s + d = (n + D) * j' + s') : j = j' := by ...
theorem blocks_free {S0 : Finset ℕ} {n D t : ℕ} (hS : S0 ⊆ Finset.range n)
    (hfree : ∀ a d : ℕ, 0 < d → ¬ ∀ i < 3, a + i * d ∈ S0) : BDFree 3 D (blocks S0 (n + D) t) := by ...
theorem sandwich_lower {D : ℕ} (hD : 1 ≤ D) (n : ℕ) :
    (maxCard 3 n : ℝ) / (n + D) ≤ beta 3 D := by ...
theorem thm5_3 : Stmt_Thm5_3 := fun _ hD =>
```

### `grok-dossier/lean-ci/proofs/GrokCor59.lean`

```lean
theorem one_le_maxCard {m N : ℕ} (hm : 2 ≤ m) (hN : 1 ≤ N) : 1 ≤ maxCard m N := by ...
theorem cor5_9_of_prop5_8 (h : Stmt_Prop5_8) : Stmt_Cor5_9 := by ...
theorem adjacent_minimum {N t : ℕ} (hN : 1 ≤ N) (ht : 0 < t) :
    ∃ j : ℕ, 3 ≤ j ∧ j < 3+t ∧
      (∀ k : ℕ, 3 ≤ k → k < 3+t →
        (maxCard j N : ℝ) / maxCard (j+1) N ≤
          (maxCard k N : ℝ) / maxCard (k+1) N) ∧
      (maxCard j N : ℝ) / maxCard (j+1) N ≤
        ((maxCard 3 N : ℝ) / maxCard (3+t) N) ^ (1 / t : ℝ) := by ...
theorem cor5_9_pointwise {N : ℕ} (hN : 1 ≤ N) :
    ∃ j : ℕ, 3 ≤ j ∧ j ≤ 64 ∧
      (∀ k : ℕ, 3 ≤ k → k ≤ 64 →
        (maxCard j N : ℝ) / maxCard (j+1) N ≤
          (maxCard k N : ℝ) / maxCard (k+1) N) ∧
      (maxCard j N : ℝ) / maxCard (j+1) N ≤
        ((maxCard 3 N : ℝ) / maxCard 65 N) ^ (1 / 62 : ℝ) := by ...
```

### `grok-dossier/lean-ci/proofs/GrokThm55.lean`

```lean
theorem beta_three_le_one (D : ℕ) : beta 3 D ≤ 1 := by ...
theorem beta_three_lower {D : ℕ} (hD : 1 ≤ D) :
    Real.exp (-4 * √(Real.log D)) / 2 ≤ beta 3 D := by ...
theorem thm5_5 : Stmt_Thm5_5 := by ...
```

### `grok-dossier/lean-ci/proofs/GrokFixedIndex.lean`

```lean
theorem endpoint_of_exponential_bounds {m : ℕ} {a b c C : ℝ}
    (hab : b < a) (hc : 0 < c)
    (upper : ∀ᶠ N : ℕ in atTop, (maxCard 3 N : ℝ) ≤
      (N : ℝ) * Real.exp (-c * (Real.log N) ^ a))
    (lower : ∀ᶠ N : ℕ in atTop, (N : ℝ) * Real.exp (-C * (Real.log N) ^ b) ≤
      (maxCard m N : ℝ)) :
    ∀ᶠ N : ℕ in atTop, (maxCard 3 N : ℝ) / maxCard m N ≤
      Real.exp (-(c / 2) * (Real.log N) ^ a) := by ...
theorem eventually_some_adjacent {t : ℕ} (ht : 0 < t) {a b c C : ℝ}
    (hab : b < a) (hc : 0 < c)
    (upper : ∀ᶠ N : ℕ in atTop, (maxCard 3 N : ℝ) ≤
      (N : ℝ) * Real.exp (-c * (Real.log N) ^ a))
    (lower : ∀ᶠ N : ℕ in atTop, (N : ℝ) * Real.exp (-C * (Real.log N) ^ b) ≤
      (maxCard (3+t) N : ℝ)) :
    ∀ᶠ N : ℕ in atTop, ∃ j ∈ Finset.Ico 3 (3+t),
      (maxCard j N : ℝ) / maxCard (j+1) N ≤
        Real.exp (-(c / (2*t)) * (Real.log N) ^ a) := by ...
noncomputable def goodLengthCount (p : ℕ → ℕ → Prop) (j M : ℕ) : ℕ := by
  classical
  exact ((Finset.range M).filter (p j)).card
theorem frequently_many_in_one_class (J : Finset ℕ) (hJ : J.Nonempty)
    (p : ℕ → ℕ → Prop) (cover : ∀ᶠ N : ℕ in atTop, ∃ j ∈ J, p j N) :
    ∃ B j, j ∈ J ∧ (∃ᶠ N : ℕ in atTop, p j N) ∧
      ∃ᶠ M : ℕ in atTop, M-B ≤ J.card * goodLengthCount p j M := by ...
theorem upper_density_of_good_counts {p : ℕ → ℕ → Prop} {B j t : ℕ} (ht : 0 < t)
    (often : ∃ᶠ M : ℕ in atTop, M-B ≤ t * goodLengthCount p j M) :
    1/(t:ℝ) ≤ Filter.limsup (fun M : ℕ => (goodLengthCount p j M : ℝ) / M) atTop := by ...
theorem fixed_index_of_exponential_bounds {t : ℕ} (ht : 0 < t) {a b c C : ℝ}
    (hab : b < a) (hc : 0 < c)
    (upper : ∀ᶠ N : ℕ in atTop, (maxCard 3 N : ℝ) ≤
      (N : ℝ) * Real.exp (-c * (Real.log N) ^ a))
    (lower : ∀ᶠ N : ℕ in atTop, (N : ℝ) * Real.exp (-C * (Real.log N) ^ b) ≤
      (maxCard (3+t) N : ℝ)) :
    let p := fun (j N : ℕ) => (maxCard j N : ℝ) / maxCard (j+1) N ≤
theorem fixed_index_4096_from_estimates {c C : ℝ} (hc : 0 < c)
    (kelleyMeka : ∀ᶠ N : ℕ in atTop, (maxCard 3 N : ℝ) ≤
      (N : ℝ) * Real.exp (-c * (Real.log N) ^ (1/12 : ℝ)))
    (rankin : ∀ᶠ N : ℕ in atTop, (N : ℝ) * Real.exp (-C * (Real.log N) ^ (1/13 : ℝ)) ≤
      (maxCard 4097 N : ℝ)) :
    ∃ j, 3 ≤ j ∧ j ≤ 4096 ∧
      Filter.liminf (fun N : ℕ => (maxCard j N : ℝ) / maxCard (j+1) N) atTop = 0 ∧
      (1:ℝ)/4094 ≤ Filter.limsup (fun M : ℕ =>
        (goodLengthCount (fun i N => (maxCard i N : ℝ) / maxCard (i+1) N ≤
          Real.exp (-(c / (2*(4094:ℝ))) * (Real.log N) ^ (1/12 : ℝ))) j M : ℝ) / M) atTop := by ...
theorem alternating_product_counterexample :
    ∃ u v : ℕ → ℝ, (∀ n, 0 < u n ∧ u n ≤ 1 ∧ 0 < v n ∧ v n ≤ 1) ∧
      Tendsto (fun n => u n * v n) atTop (𝓝 0) ∧
      ¬Tendsto u atTop (𝓝 0) ∧ ¬Tendsto v atTop (𝓝 0) := by ...
```

### `docs/research/HistoricalFindings.lean`

```lean
theorem equivalent_candidate_eventually_positive (k : ℕ) (f : ℕ → ℝ)
    (h : (fun n => (Set.IsAPOfLengthFree.maxCard k n : ℝ)) ~[atTop] f) :
    ∀ᶠ n in atTop, 0 < f n := by ...
theorem natural_step_positive {s : Set ℕ} {k a d : ℕ} (hk : 2 ≤ k)
    (h : s.IsAPOfLengthWith k a d) : 0 < d := by ...
theorem integer_step_reversal (a d : ℤ) (k : ℕ) :
    Set.range (fun i : Fin (k+1) => a+(i.val : ℤ)*d) =
    Set.range (fun i : Fin (k+1) => a+(k : ℤ)*d+(i.val : ℤ)*(-d)) := by ...
theorem maxCard_three_eq_rothNumberNat (N : ℕ) :
    Set.IsAPOfLengthFree.maxCard 3 N = rothNumberNat N := by ...
```

### `lab/astra_heisenberg/OddCoordinates.lean`

```lean
def mul (a g : R × R × R) : R × R × R :=
  (a.1 + g.1, a.2.1 + g.2.1, a.2.2 + g.2.2 + a.1 * g.2.1)
def atTime (x y z u v w h t : R) : R × R × R :=
  (x + t*u, y + t*v, z + t*(w + x*v) + h*t*(t-1)*u*v)
def rectify (h : R) (a : R × R × R) : R × R × R :=
  (a.1, a.2.1, a.2.2 - h*a.1*a.2.1)
theorem start (x y z u v w h : R) : atTime x y z u v w h 0 = (x,y,z) := by ...
theorem advance (x y z u v w h t : R) (hh : 2*h = 1) :
    atTime x y z u v w h (t+1) = mul (atTime x y z u v w h t) (u,v,w) := by ...
theorem line (x y z u v w h t : R) (hh : 2*h = 1) :
    rectify h (atTime x y z u v w h t) =
    (x+t*u,y+t*v,z-h*x*y+t*(w-h*u*v+h*(x*v-y*u))) := by ...
theorem undo (h x y z : R) : rectify (-h) (rectify h (x,y,z)) = (x,y,z) := by ...
theorem choose_vertical_step (h x y u v s : R) :
    (s + h*u*v - h*(x*v-y*u)) - h*u*v + h*(x*v-y*u) = s := by ...
def walk (a g : R × R × R) : Nat → R × R × R
  | 0 => a
  | n+1 => mul (walk a g n) g
theorem walk_eq_atTime (x y z u v w h : R) (hh : 2*h = 1) (n : Nat) :
    walk (x,y,z) (u,v,w) n = atTime x y z u v w h (n : R) := by ...
theorem right_progression_is_line (x y z u v w h : R) (hh : 2*h = 1) (n : Nat) :
    rectify h (walk (x,y,z) (u,v,w) n) =
    (x+(n:R)*u,y+(n:R)*v,z-h*x*y+(n:R)*(w-h*u*v+h*(x*v-y*u))) := by ...
```

### `lab/sparse_formal/LocalWindows.lean`

```lean
def weight (mask width : Nat) : Nat :=
  ((List.range width).filter fun i => mask.testBit i).length
def hasTriple (mask start step : Nat) : Bool :=
  mask.testBit start && mask.testBit (start + step) && mask.testBit (start + 2 * step)
def freeInWindow (mask width : Nat) (steps : List Nat) : Bool :=
  steps.all fun d => (List.range (width - 2 * d)).all fun a => !(hasTriple mask a d)
def cyclicFree (mask period : Nat) (steps : List Nat) : Bool :=
  steps.all fun d => (List.range period).all fun a =>
    !(mask.testBit a && mask.testBit ((a + d) % period) && mask.testBit ((a + 2*d) % period))
theorem sevenWindow :
    ∀ m : Fin 128, freeInWindow m.val 7 [1, 3] = true → weight m.val 7 ≤ 4 := by ...
theorem sevenPeriodic :
    cyclicFree 45 7 [1, 3] = true ∧ weight 45 7 = 4 := by ...
theorem rejectedMask : cyclicFree 51 7 [1, 3] = false := by ...
theorem ninePeriodic :
    cyclicFree 27 9 [1, 2, 3, 4, 5, 6, 7, 8] = true ∧ weight 27 9 = 4 := by ...
```

### `lab/sparse_formal/OneThreeDensity.lean`

```lean
def count (a : Nat → Bool) (start : Nat) : Nat → Nat
  | 0 => 0
  | len + 1 => count a start len + (a (start + len)).toNat
def Legal (a : Nat → Bool) (n : Nat) : Prop :=
  ∀ x d, (d = 1 ∨ d = 3) → x + 2*d < n →
    (!(a x && a (x+d) && a (x+2*d))) = true
private theorem count_split (a : Nat → Bool) (s m n : Nat) :
    count a s (m+n) = count a s m + count a (s+m) n := by ...
private theorem count_le (a : Nat → Bool) (s n : Nat) : count a s n ≤ n := by ...
private theorem restrict {a : Nat → Bool} {m n : Nat} (h : Legal a n) (hm : m ≤ n) :
    Legal a m := fun x d hd hx => h x d hd (by omega)
private def pack (a b c d e f g : Bool) :=
  a.toNat + 2*b.toNat + 4*c.toNat + 8*d.toNat + 16*e.toNat + 32*f.toNat + 64*g.toNat
private theorem pack_spec : ∀ a b c d e f g : Bool,
    let m := pack a b c d e f g
theorem count_seven {a : Nat → Bool} {n s : Nat} (h : Legal a n) (hs : s+7 ≤ n) :
    count a s 7 ≤ 4 := by ...
theorem finite_upper {a : Nat → Bool} (n : Nat) (h : Legal a n) :
    7 * count a 0 n ≤ 4*n+8 := by ...
def witness (i : Nat) := (45 : Nat).testBit ((i + 2) % 7)
theorem witness_legal (n : Nat) : Legal witness n := by ...
private theorem witness_block (q : Nat) : count witness (7*q) 7 = 4 := by ...
theorem witness_multiples (q : Nat) : count witness 0 (7*q) = 4*q := by ...
private def feasible (n c : Nat) := ∃ a : Nat → Bool, Legal a n ∧ count a 0 n = c
private noncomputable def sizes (n : Nat) : List Nat := by
  classical
  exact 0 :: (List.range (n+1)).filter fun c => decide (feasible n c)
private theorem sizes_ne_nil (n : Nat) : sizes n ≠ [] := by ...
noncomputable def maximum (n : Nat) := (sizes n).max (sizes_ne_nil n)
theorem le_maximum {a : Nat → Bool} {n : Nat} (h : Legal a n) : count a 0 n ≤ maximum n := by ...
theorem maximum_attained (n : Nat) :
    ∃ a : Nat → Bool, Legal a n ∧ count a 0 n = maximum n := by ...
theorem maximum_upper (n : Nat) : 7*maximum n ≤ 4*n+8 := by ...
private theorem maximum_step (n : Nat) : maximum (n+7) ≤ maximum n + 4 := by ...
theorem maximum_at_multiples (q : Nat) : maximum (7*q) = 4*q := by ...
private theorem witness_tail (q r : Nat) (hr : r < 7) : 4*r ≤ 7*count witness (7*q) r := by ...
theorem maximum_sandwich (n : Nat) : 4*n ≤ 7*maximum n ∧ 7*maximum n ≤ 4*n+8 := by ...
theorem density_four_sevenths (q : Nat) (_hq : 0 < q) :
    ∃ n₀, ∀ n ≥ n₀,
      q*(7*maximum n) ≤ q*(4*n)+n ∧ q*(4*n) ≤ q*(7*maximum n)+n := by ...
theorem sharp_boundary :
    ∃ a : Nat → Bool, Legal a 5 ∧ 7*count a 0 5 = 4*5+8 := by ...
theorem boundary_constant_iff (c : Nat) :
    (∀ n, 7*maximum n ≤ 4*n+c) ↔ 8 ≤ c := by ...
private theorem five_rigid {a : Nat → Bool} {n s : Nat} (h : Legal a n)
    (hs : s+5 ≤ n) (hw : 4 ≤ count a s 5) :
    a s = true ∧ a (s+1) = true ∧ a (s+2) = false ∧ a (s+3) = true ∧ a (s+4) = true := by ...
private theorem maximum_twelve : maximum 12 ≤ 7 := by ...
theorem maximum_formula (n : Nat) :
    maximum n = if n = 5 then 4 else (4*n+6)/7 := by ...
theorem rejected_word_fails : ¬ Legal (fun x => (51 : Nat).testBit (x%7)) 8 := by ...
```

### `lab/CutoffDoubling.lean`

```lean
theorem dyadicChain (b : Nat → Nat) (p q D h : Nat)
    (step : ∀ j < h, p * b (2^j * D) ≤ q * b (2^(j+1) * D)) :
    p^h * b D ≤ q^h * b (2^h * D) := by ...
theorem withinWindow (b : Nat → Nat) (p q D h n : Nat)
    (decreasing : ∀ i j, i ≤ j → b j ≤ b i) (inWindow : n ≤ 2^h * D)
    (step : ∀ j < h, p * b (2^j * D) ≤ q * b (2^(j+1) * D)) :
    p^h * b D ≤ q^h * b n := by ...
```

### `lab/atlas_review_20261130/StrictPrefix28.lean`

```lean
def Strict {α : Type} (score : List α → Int) (word : List α) : Prop :=
  ∀ (p q : List α), word = p ++ q → p ≠ [] → 0 < score p
theorem strictBound_to_all {α : Type} (legal : List α → Prop) (score : List α → Int)
    (C : Int) (addScore : ∀ p q, score (p ++ q) = score p + score q)
    (suffixClosed : ∀ p q, legal (p ++ q) → legal q)
    (strictBound : ∀ w, legal w → Strict score w → score w ≤ C) :
    ∀ w, legal w → score w ≤ C := by ...
def Legal (D : Nat) (w : List Bool) : Prop :=
  ∀ i d : Nat, 0 < d → d ≤ D →
    ¬ (w[i]? = some true ∧ w[i+d]? = some true ∧ w[i+2*d]? = some true)
theorem legal_suffix (D : Nat) (p q : List Bool) (h : Legal D (p ++ q)) : Legal D q := by ...
def score (w : List Bool) : Int := 29 * (w.count true : Int) - 8 * (w.length : Int)
theorem score_append (p q : List Bool) : score (p ++ q) = score p + score q := by ...
theorem cutoff28_interval
    (enumeration : ∀ w, Legal 28 w → Strict score w → score w ≤ 136)
    (w : List Bool) (admissible : Legal 28 w) :
    29 * (w.count true : Int) ≤ 8 * (w.length : Int) + 136 := by ...
theorem strict_prefix {α : Type} {f : List α → Int} {p q : List α}
    (hs : Strict f (p ++ q)) : Strict f p := by ...
theorem legal_prefix (D : Nat) (p q : List Bool) (h : Legal D (p ++ q)) : Legal D p := by ...
theorem cutoff28_interval_from_finite
    (upTo68 : ∀ w, w.length < 69 → Legal 28 w → Strict score w → score w ≤ 136)
    (empty69 : ∀ w, w.length = 69 → Legal 28 w → ¬ Strict score w)
    (w : List Bool) (admissible : Legal 28 w) :
    29 * (w.count true : Int) ≤ 8 * (w.length : Int) + 136 := by ...
def copies (w : List Bool) : Nat → List Bool
  | 0 => []
  | n+1 => w ++ copies w n
theorem score_copies (w : List Bool) (n : Nat) :
    score (copies w n) = (n : Int) * score w := by ...
theorem periodic_upper_from_finite
    (upTo68 : ∀ w, w.length < 69 → Legal 28 w → Strict score w → score w ≤ 136)
    (empty69 : ∀ w, w.length = 69 → Legal 28 w → ¬ Strict score w)
    (w : List Bool) (admissible : Legal 28 (copies w 137)) :
    29 * (w.count true : Int) ≤ 8 * (w.length : Int) := by ...
```

### `lab/atlas_review_20261130/FiveTermCutoffs.lean`

```lean
def Legal (D : Nat) (w : List Bool) : Prop :=
  ∀ i d : Nat, 0 < d → d ≤ D →
    ¬ (∀ t : Fin 5, w[i + t.val * d]? = some true)
theorem legal_suffix (D : Nat) (p q : List Bool) (hw : Legal D (p ++ q)) : Legal D q := by ...
theorem legal_prefix (D : Nat) (p q : List Bool) (hw : Legal D (p ++ q)) : Legal D p := by ...
def surplus (q p : Nat) (w : List Bool) : Int :=
  (q : Int) * (w.count true : Int) - (p : Int) * (w.length : Int)
theorem surplus_append (q p : Nat) (a b : List Bool) :
    surplus q p (a ++ b) = surplus q p a + surplus q p b := by ...
def history (w : List Bool) : List Bool := w.drop (w.length - 28)
theorem history_length (w : List Bool) : (history w).length ≤ 28 := by ...
theorem history_snoc (w : List Bool) (b : Bool) :
    history (history w ++ [b]) = history (w ++ [b]) := by ...
structure Potential (label : List Bool → Int) : Prop where
  initial : 0 ≤ label []
  bounded : ∀ h : List Bool, h.length ≤ 28 → label h ≤ 96
  step : ∀ (h : List Bool) (b : Bool), h.length ≤ 28 → Legal 7 (h ++ [b]) →
    0 < label h + surplus 25 16 [b] →
    label h + surplus 25 16 [b] ≤ label (history (h ++ [b]))
private theorem strict_le_label (label : List Bool → Int) (cert : Potential label) :
    ∀ w, Legal 7 w → Cutoff28.Strict (surplus 25 16) w →
      surplus 25 16 w ≤ label (history w) := by ...
theorem cutoff7_interval (label : List Bool → Int) (cert : Potential label)
    (D : Nat) (hD : 7 ≤ D) (w : List Bool) (hw : Legal D w) :
    25 * (w.count true : Int) ≤ 16 * (w.length : Int) + 96 := by ...
theorem cutoff25_interval
    (upTo102 : ∀ u, u.length < 103 → Legal 25 u →
      Cutoff28.Strict (surplus 8 5) u → surplus 8 5 u ≤ 42)
    (empty103 : ∀ u, u.length = 103 → Legal 25 u → ¬ Cutoff28.Strict (surplus 8 5) u)
    (D : Nat) (hD : 25 ≤ D) (w : List Bool) (hw : Legal D w) :
    8 * (w.count true : Int) ≤ 5 * (w.length : Int) + 42 := by ...
def word25 : List Bool := "1110110101111011110001001".toList.map (· == '1')
def cyclicFree (word : List Bool) (D : Nat) : Prop :=
  ∀ a : Fin word.length, ∀ j : Fin D,
    ¬ (∀ t : Fin 5, word[(a.val + t.val * (j.val+1)) % word.length]? = some true)
theorem word25_certificate :
    word25.length = 25 ∧ word25.count true = 16 ∧ cyclicFree word25 24 := by ...
theorem word27_certificate :
    word27.length = 27 ∧ word27.count true = 15 ∧ cyclicFree word27 26 := by ...
theorem repetition_free (word : List Bool) (nonempty : 0 < word.length) (D : Nat)
    (cert : cyclicFree word D) (i d : Nat) (hd : 0 < d) (leD : d ≤ D) :
    ¬ (∀ t : Fin 5, word[(i + t.val * d) % word.length]? = some true) := by ...
def finiteFree (word : List Bool) : Prop :=
  ∀ a : Fin word.length, ∀ j : Fin ((word.length - 1)/4),
    ¬ (∀ t : Fin 5, word[a.val + t.val * (j.val+1)]? = some true)
theorem finiteFree_legal (word : List Bool) (cert : finiteFree word) (D : Nat) :
    Legal D word := by ...
def sharp19 : List Bool := "1111011110111101111".toList.map (· == '1')
theorem sharp19_certificate : sharp19.length = 19 ∧ surplus 25 16 sharp19 = 96 ∧
    ∀ D, Legal D sharp19 := by ...
theorem sharp94_certificate : sharp94.length = 94 ∧ surplus 8 5 sharp94 = 42 ∧
    ∀ D, Legal D sharp94 := by ...
```

## Appendix B. Receipt logs (the `Lean CI` replay), per file

### `Opus142Vacuity.log`

```
'Opus142.erdos_142_with_tautological_answer' depends on axioms: [propext, Classical.choice, Quot.sound]
'Opus142.erdos_142_exists_answer' depends on axioms: [propext, Classical.choice, Quot.sound]
'Opus142.erdos_142_isTheta_with_tautological_answer' depends on axioms: [propext, Classical.choice, Quot.sound]
'Opus142.maxCard_add_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Opus142.maxCard_two_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Opus142.maxCard_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Opus142.sparse_defect' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `Opus142Bridge.log`

```
'Opus142B.isAPOfLength_range' depends on axioms: [propext, Classical.choice, Quot.sound]
'Opus142B.apFree_of_free' depends on axioms: [propext, Classical.choice, Quot.sound]
'Opus142B.maxCard_le_extremalNumber' depends on axioms: [propext, Classical.choice, Quot.sound]
'Opus142B.maxCard_two_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'Opus142B.openai_bound_isLittleO' depends on axioms: [propext, Classical.choice, Quot.sound]
'Opus142B.maxCard_two_isLittleO' depends on axioms: [propext, Classical.choice, Quot.sound]
'Opus142B.bridge_variants_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'Opus142B.maxCard_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'Opus142B.not_maxCard_one_isLittleO' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `Opus142Variants.log`

```
'Opus142R.ParametricAsymptotic.exists_answer' depends on axioms: [propext, Classical.choice, Quot.sound]
'Opus142R.ParametricAsymptotic.orderOfMagnitude' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `FV142BridgeB.log`

```
'FV142B.fc_isAPOfLength_of_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'FV142B.maxCard_eq_extremalNumber' depends on axioms: [propext, Classical.choice, Quot.sound]
'FV142B.extremalNumber_two_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'FV142B.logarithmicBound_two_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'FV142B.isLittleO_of_logarithmicBound_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'FV142B.variants_lower_of_logarithmic' depends on axioms: [propext, Classical.choice, Quot.sound]
'FV142B.logarithmicBound_of_quantitativeDensityBound' depends on axioms: [propext, Classical.choice, Quot.sound]
'FV142B.variants_lower_of_quantitativeDensityTheorem' depends on axioms: [propext, Classical.choice, Quot.sound]
'FV142B.maxCard_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'FV142B.extremalNumber_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'FV142B.conventions_disagree_at_one' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `FormulaAudit.log`

```
'Erdos142FormulaAudit.maxCard_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos142FormulaAudit.candidate_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos142FormulaAudit.maxCard_candidate_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos142FormulaAudit.zero_equivalent_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos142FormulaAudit.exclude_littleO_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos142FormulaAudit.positive_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos142FormulaAudit.grammar_nonvacuity' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos142FormulaAudit.equivalent_exp_iff_defect' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos142FormulaAudit.bounded_gap_example' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `FormalConjectures142Patch.log`

```
(empty log)
```

### `TamperMustFail.log`

```
TamperMustFail.lean:12:2: error: Type mismatch
  IsEquivalent.refl
has type
  ?m.16 ~[?m.17] ?m.16
but is expected to have type
  (fun N => ↑N) ~[atTop] fun N => 2 * ↑N
```

### `FV142BridgeA.log`

```
FV142BridgeA.lean:174:8: warning: declaration uses `sorry`
'FV142A.erdos3At_of_statement' depends on axioms: [propext, Classical.choice, Quot.sound]
'FV142A.maxCard_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'FV142A.extremalNumber_two_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'FV142A.dyadic_antitone' depends on axioms: [propext, Classical.choice, Quot.sound]
'FV142A.summable_dyadic_of_erdos3At' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'FV142A.tendsto_nat_mul_of_antitone_summable' depends on axioms: [propext, Classical.choice, Quot.sound]
'FV142A.isLittleO_of_tendsto_nat_mul_dyadic' depends on axioms: [propext, Classical.choice, Quot.sound]
'FV142A.variants_lower_of_erdos3' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
```

### `FV142Variants.log`

```
FV142Variants.lean:81:8: warning: declaration uses `sorry`
FV142Variants.lean:92:8: warning: declaration uses `sorry`
FV142Variants.lean:97:8: warning: declaration uses `sorry`
FV142Variants.lean:127:8: warning: declaration uses `sorry`
FV142Variants.lean:182:8: warning: declaration uses `sorry`
FV142Variants.lean:187:8: warning: declaration uses `sorry`
FV142Variants.lean:192:8: warning: declaration uses `sorry`
'FV142V.erdos_142_tautological' depends on axioms: [propext, Classical.choice, Quot.sound]
'FV142V.paramClass_witness_true' depends on axioms: [propext, Classical.choice, Quot.sound]
'FV142V.paramClass_witness_false' depends on axioms: [propext, Classical.choice, Quot.sound]
'FV142V.behrendModel_thetaExists' depends on axioms: [propext, Classical.choice, Quot.sound]
'FV142V.lamOf_rpowModel' depends on axioms: [propext, Classical.choice, Quot.sound]
'FV142V.oscillatingModel_not_thetaExists' depends on axioms: [propext, Classical.choice, Quot.sound]
'FV142V.window_three_refereed' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
```

### `GrokStatements.log`

```
'GrokStmt.f_subadditive' depends on axioms: [propext, Classical.choice, Quot.sound]
'GrokStmt.tendsto_beta' depends on axioms: [propext, Classical.choice, Quot.sound]
'GrokStmt.beta_le_div' depends on axioms: [propext, Classical.choice, Quot.sound]
'GrokStmt.sandwich_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `GrokFV142A3.log`

```
'GrokFV.exists_free_not_summable' depends on axioms: [propext, Classical.choice, Quot.sound]
'GrokFV.summable_dyadic_of_erdos3At' depends on axioms: [propext, Classical.choice, Quot.sound]
'GrokFV.variants_lower_of_erdos3' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `GrokFV142Variants.log`

```
'GrokFV.maxCard_three_isLittleO' depends on axioms: [propext, Classical.choice, Quot.sound]
'GrokFV.behrend_maxCard_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'GrokFV.three_noPowerLaw' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `GrokSandwichLower.log`

```
(empty log)
```

### `GrokCor59.log`

```
'GrokStmt.cor5_9_pointwise' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `GrokThm55.log`

```
(empty log)
```

### `GrokFixedIndex.log`

```
'GrokStmt.alternating_product_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
'GrokStmt.adjacent_minimum' depends on axioms: [propext, Classical.choice, Quot.sound]
'GrokStmt.endpoint_of_exponential_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'GrokStmt.frequently_many_in_one_class' depends on axioms: [propext, Classical.choice, Quot.sound]
'GrokStmt.fixed_index_of_exponential_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'GrokStmt.upper_density_of_good_counts' depends on axioms: [propext, Classical.choice, Quot.sound]
'GrokStmt.fixed_index_4096_from_estimates' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `HistoricalFindings.log`

```
'HistoricalFindings.equivalent_candidate_eventually_positive' depends on axioms: [propext, Classical.choice, Quot.sound]
'HistoricalFindings.natural_step_positive' depends on axioms: [propext, Classical.choice, Quot.sound]
'HistoricalFindings.integer_step_reversal' depends on axioms: [propext, Quot.sound]
'HistoricalFindings.maxCard_three_eq_rothNumberNat' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Appendix C. My re-run logs (same environment)

### `FV142BridgeB.log`

```
'FV142B.fc_isAPOfLength_of_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'FV142B.maxCard_eq_extremalNumber' depends on axioms: [propext, Classical.choice, Quot.sound]
'FV142B.extremalNumber_two_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'FV142B.logarithmicBound_two_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'FV142B.isLittleO_of_logarithmicBound_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'FV142B.variants_lower_of_logarithmic' depends on axioms: [propext, Classical.choice, Quot.sound]
'FV142B.logarithmicBound_of_quantitativeDensityBound' depends on axioms: [propext, Classical.choice, Quot.sound]
'FV142B.variants_lower_of_quantitativeDensityTheorem' depends on axioms: [propext, Classical.choice, Quot.sound]
'FV142B.maxCard_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'FV142B.extremalNumber_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'FV142B.conventions_disagree_at_one' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `FV142BridgeA.log`

```
FV142BridgeA.lean:174:8: warning: declaration uses `sorry`
'FV142A.erdos3At_of_statement' depends on axioms: [propext, Classical.choice, Quot.sound]
'FV142A.maxCard_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'FV142A.extremalNumber_two_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'FV142A.dyadic_antitone' depends on axioms: [propext, Classical.choice, Quot.sound]
'FV142A.summable_dyadic_of_erdos3At' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'FV142A.tendsto_nat_mul_of_antitone_summable' depends on axioms: [propext, Classical.choice, Quot.sound]
'FV142A.isLittleO_of_tendsto_nat_mul_dyadic' depends on axioms: [propext, Classical.choice, Quot.sound]
'FV142A.variants_lower_of_erdos3' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
```

### `FV142BridgeAPatched.log`

```
'FV142A.exists_free_not_summable' depends on axioms: [propext, Classical.choice, Quot.sound]
'FV142A.erdos3At_of_statement' depends on axioms: [propext, Classical.choice, Quot.sound]
'FV142A.maxCard_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'FV142A.extremalNumber_two_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'FV142A.dyadic_antitone' depends on axioms: [propext, Classical.choice, Quot.sound]
'FV142A.summable_dyadic_of_erdos3At' depends on axioms: [propext, Classical.choice, Quot.sound]
'FV142A.tendsto_nat_mul_of_antitone_summable' depends on axioms: [propext, Classical.choice, Quot.sound]
'FV142A.isLittleO_of_tendsto_nat_mul_dyadic' depends on axioms: [propext, Classical.choice, Quot.sound]
'FV142A.variants_lower_of_erdos3' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `GrokFV142A3.log`

```
'GrokFV.exists_free_not_summable' depends on axioms: [propext, Classical.choice, Quot.sound]
'GrokFV.summable_dyadic_of_erdos3At' depends on axioms: [propext, Classical.choice, Quot.sound]
'GrokFV.variants_lower_of_erdos3' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `FV142Variants.log`

```
FV142Variants.lean:81:8: warning: declaration uses `sorry`
FV142Variants.lean:92:8: warning: declaration uses `sorry`
FV142Variants.lean:97:8: warning: declaration uses `sorry`
FV142Variants.lean:127:8: warning: declaration uses `sorry`
FV142Variants.lean:182:8: warning: declaration uses `sorry`
FV142Variants.lean:187:8: warning: declaration uses `sorry`
FV142Variants.lean:192:8: warning: declaration uses `sorry`
'FV142V.erdos_142_tautological' depends on axioms: [propext, Classical.choice, Quot.sound]
'FV142V.paramClass_witness_true' depends on axioms: [propext, Classical.choice, Quot.sound]
'FV142V.paramClass_witness_false' depends on axioms: [propext, Classical.choice, Quot.sound]
'FV142V.behrendModel_thetaExists' depends on axioms: [propext, Classical.choice, Quot.sound]
'FV142V.lamOf_rpowModel' depends on axioms: [propext, Classical.choice, Quot.sound]
'FV142V.oscillatingModel_not_thetaExists' depends on axioms: [propext, Classical.choice, Quot.sound]
'FV142V.window_three_refereed' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'FV142V.three_noPowerLaw' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'FV142V.three_noPolylog' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'FV142V.three_noStretchedExp_outside' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'FV142V.window_three_of_raghavan' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'FV142V.limsup_rankin' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'FV142V.weakRatio_4096' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'FV142V.lamOf_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `FV142VariantsPatched.log`

```
FV142VariantsPatched.lean:81:8: warning: declaration uses `sorry`
FV142VariantsPatched.lean:92:8: warning: declaration uses `sorry`
FV142VariantsPatched.lean:97:8: warning: declaration uses `sorry`
FV142VariantsPatched.lean:127:8: warning: declaration uses `sorry`
FV142VariantsPatched.lean:325:8: warning: declaration uses `sorry`
FV142VariantsPatched.lean:330:8: warning: declaration uses `sorry`
'FV142V.erdos_142_tautological' depends on axioms: [propext, Classical.choice, Quot.sound]
'FV142V.paramClass_witness_true' depends on axioms: [propext, Classical.choice, Quot.sound]
'FV142V.paramClass_witness_false' depends on axioms: [propext, Classical.choice, Quot.sound]
'FV142V.behrendModel_thetaExists' depends on axioms: [propext, Classical.choice, Quot.sound]
'FV142V.lamOf_rpowModel' depends on axioms: [propext, Classical.choice, Quot.sound]
'FV142V.oscillatingModel_not_thetaExists' depends on axioms: [propext, Classical.choice, Quot.sound]
'FV142V.window_three_refereed' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
```

### `VariantsPatchedProbe.log`

```
'FV142V.three_noPowerLaw' depends on axioms: [propext, Classical.choice, Quot.sound]
'FV142V.behrend_maxCard_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'FV142V.maxCard_three_isLittleO' depends on axioms: [propext, Classical.choice, Quot.sound]
'FV142V.window_three_refereed' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
```

### `GrokFV142Variants.log`

```
'GrokFV.maxCard_three_isLittleO' depends on axioms: [propext, Classical.choice, Quot.sound]
'GrokFV.behrend_maxCard_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'GrokFV.three_noPowerLaw' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `GrokProbe.log`

```
FV142A.exists_free_not_summable : ∀ (k : ℕ), 3 ≤ k → ¬Summable (FV142A.dyadic k) → ∃ A, FV142B.IsAPOfLengthFree A ↑k ∧ ¬Summable fun a => 1 / ↑↑a
GrokFV.exists_free_not_summable : ∀ (k : ℕ), 3 ≤ k → ¬Summable (FV142A.dyadic k) → ∃ A, FV142B.IsAPOfLengthFree A ↑k ∧ ¬Summable fun a => 1 / ↑↑a
GrokFV.three_noPowerLaw : FV142V.NoPowerLaw 3
def FV142V.NoPowerLaw : ℕ → Prop :=
fun k => ∀ (c α : ℝ), 0 < c → ¬Asymptotics.IsEquivalent Filter.atTop (fun N => ↑(FV142V.r k N)) fun N => c * ↑N ^ α
'GrokFV.three_noPowerLaw' depends on axioms: [propext, Classical.choice, Quot.sound]
'GrokFV.exists_free_not_summable' depends on axioms: [propext, Classical.choice, Quot.sound]
'FV142A.exists_free_not_summable' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
```

### `GrokStatements.log`

```
'GrokStmt.f_subadditive' depends on axioms: [propext, Classical.choice, Quot.sound]
'GrokStmt.tendsto_beta' depends on axioms: [propext, Classical.choice, Quot.sound]
'GrokStmt.beta_le_div' depends on axioms: [propext, Classical.choice, Quot.sound]
'GrokStmt.sandwich_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'GrokStmt.f_three_le_maxCard' depends on axioms: [propext, Classical.choice, Quot.sound]
'GrokStmt.f_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'GrokStmt.f_bdd' depends on axioms: [propext, Classical.choice, Quot.sound]
'GrokStmt.BDFree.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `GrokSandwichLower.log`

```
'GrokStmt.exists_extremal' depends on axioms: [propext, Classical.choice, Quot.sound]
'GrokStmt.blocks_free' depends on axioms: [propext, Classical.choice, Quot.sound]
'GrokStmt.sandwich_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'GrokStmt.thm5_3' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `GrokCor59.log`

```
'GrokStmt.cor5_9_pointwise' depends on axioms: [propext, Classical.choice, Quot.sound]
'GrokStmt.one_le_maxCard' depends on axioms: [propext, Classical.choice, Quot.sound]
'GrokStmt.cor5_9_of_prop5_8' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `GrokThm55.log`

```
'GrokStmt.beta_three_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'GrokStmt.beta_three_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'GrokStmt.thm5_5' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `GrokFixedIndex.log`

```
'GrokStmt.alternating_product_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
'GrokStmt.adjacent_minimum' depends on axioms: [propext, Classical.choice, Quot.sound]
'GrokStmt.endpoint_of_exponential_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'GrokStmt.frequently_many_in_one_class' depends on axioms: [propext, Classical.choice, Quot.sound]
'GrokStmt.fixed_index_of_exponential_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'GrokStmt.upper_density_of_good_counts' depends on axioms: [propext, Classical.choice, Quot.sound]
'GrokStmt.fixed_index_4096_from_estimates' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `FormulaAudit.log`

```
'Erdos142FormulaAudit.maxCard_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos142FormulaAudit.candidate_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos142FormulaAudit.maxCard_candidate_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos142FormulaAudit.zero_equivalent_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos142FormulaAudit.exclude_littleO_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos142FormulaAudit.positive_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos142FormulaAudit.grammar_nonvacuity' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos142FormulaAudit.equivalent_exp_iff_defect' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos142FormulaAudit.bounded_gap_example' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `HistoricalFindings.log`

```
'HistoricalFindings.equivalent_candidate_eventually_positive' depends on axioms: [propext, Classical.choice, Quot.sound]
'HistoricalFindings.natural_step_positive' depends on axioms: [propext, Classical.choice, Quot.sound]
'HistoricalFindings.integer_step_reversal' depends on axioms: [propext, Quot.sound]
'HistoricalFindings.maxCard_three_eq_rothNumberNat' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `Opus142Vacuity.log`

```
'Opus142.erdos_142_with_tautological_answer' depends on axioms: [propext, Classical.choice, Quot.sound]
'Opus142.erdos_142_exists_answer' depends on axioms: [propext, Classical.choice, Quot.sound]
'Opus142.erdos_142_isTheta_with_tautological_answer' depends on axioms: [propext, Classical.choice, Quot.sound]
'Opus142.maxCard_add_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Opus142.maxCard_two_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Opus142.maxCard_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Opus142.sparse_defect' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `Opus142Bridge.log`

```
'Opus142B.isAPOfLength_range' depends on axioms: [propext, Classical.choice, Quot.sound]
'Opus142B.apFree_of_free' depends on axioms: [propext, Classical.choice, Quot.sound]
'Opus142B.maxCard_le_extremalNumber' depends on axioms: [propext, Classical.choice, Quot.sound]
'Opus142B.maxCard_two_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'Opus142B.openai_bound_isLittleO' depends on axioms: [propext, Classical.choice, Quot.sound]
'Opus142B.maxCard_two_isLittleO' depends on axioms: [propext, Classical.choice, Quot.sound]
'Opus142B.bridge_variants_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'Opus142B.maxCard_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'Opus142B.not_maxCard_one_isLittleO' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `Opus142Variants.log`

```
'Opus142R.ParametricAsymptotic.exists_answer' depends on axioms: [propext, Classical.choice, Quot.sound]
'Opus142R.ParametricAsymptotic.orderOfMagnitude' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `OddCoordinates.log`

```
'AtlasHeisenberg.walk_eq_atTime' depends on axioms: [propext, Quot.sound]
'AtlasHeisenberg.right_progression_is_line' depends on axioms: [propext, Quot.sound]
'AtlasHeisenberg.start' depends on axioms: [propext]
'AtlasHeisenberg.advance' depends on axioms: [propext, Quot.sound]
'AtlasHeisenberg.line' depends on axioms: [propext, Quot.sound]
'AtlasHeisenberg.undo' depends on axioms: [propext, Quot.sound]
'AtlasHeisenberg.choose_vertical_step' depends on axioms: [propext, Quot.sound]
```

### `FormalConjectures142PatchUncommented.log`

```
FormalConjectures142PatchUncommented.lean:39:8: warning: declaration uses `sorry`
FormalConjectures142PatchUncommented.lean:46:8: warning: declaration uses `sorry`
FormalConjectures142PatchUncommented.lean:55:8: warning: declaration uses `sorry`
FormalConjectures142PatchUncommented.lean:67:71: error: unexpected token 'end'; expected 'lemma'
'Erdos142Patch.erdos_142_nonvacuous_F1' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Erdos142Patch.erdos_142_defect_exponent_exists_three' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Erdos142Patch.HardyLETerm.eval' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `AuditProbe.log`

```
@ThreeAPFree : {α : Type u_1} → [AddMonoid α] → Set α → Prop
def ThreeAPFree.{u_2} : {α : Type u_2} → [AddMonoid α] → Set α → Prop :=
fun {α} [AddMonoid α] s => ∀ ⦃a : α⦄, a ∈ s → ∀ ⦃b : α⦄, b ∈ s → ∀ ⦃c : α⦄, c ∈ s → a + c = b + b → a = b
def rothNumberNat : ℕ →o ℕ :=
{ toFun := fun n => addRothNumber (Finset.range n), monotone' := rothNumberNat._proof_1 }
rothNumberNat : ℕ →o ℕ
rothNumberNat_def : ∀ (n : ℕ), rothNumberNat n = addRothNumber (Finset.range n)
rothNumberNat_le : ∀ (N : ℕ), rothNumberNat N ≤ N
rothNumberNat_spec : ∀ (n : ℕ), ∃ t ⊆ Finset.range n, t.card = rothNumberNat n ∧ ThreeAPFree ↑t
@ThreeAPFree.le_rothNumberNat : ∀ {k n : ℕ} (s : Finset ℕ), ThreeAPFree ↑s → (∀ x ∈ s, x < n) → s.card = k → k ≤ rothNumberNat n
rothNumberNat_add_le : ∀ (M N : ℕ), rothNumberNat (M + N) ≤ rothNumberNat M + rothNumberNat N
@addRothNumber : {α : Type u_1} → [DecidableEq α] → [AddMonoid α] → Finset α →o ℕ
addRothNumber_Ico : ∀ (a b : ℕ), addRothNumber (Finset.Ico a b) = rothNumberNat (b - a)
@Behrend.roth_lower_bound : ∀ {N : ℕ}, ↑N * Real.exp (-4 * √(Real.log ↑N)) ≤ ↑(rothNumberNat N)
@Behrend.roth_lower_bound_explicit : ∀ {N : ℕ}, 4096 ≤ N → ↑N * Real.exp (-4 * √(Real.log ↑N)) < ↑(rothNumberNat N)
rothNumberNat_isLittleO_id : (fun N => ↑(rothNumberNat N)) =o[atTop] fun N => ↑N
@roth_3ap_theorem : ∀ {G : Type u_1} [inst : AddCommGroup G] [inst_1 : Fintype G] (ε : ℝ), 0 < ε → cornersTheoremBound ε ≤ Fintype.card G → ∀ (A : Finset G), ε * ↑(Fintype.card G) ≤ ↑A.card → ¬ThreeAPFree ↑A
@roth_3ap_theorem_nat : ∀ {n : ℕ} (ε : ℝ), 0 < ε → cornersTheoremBound (ε / 3) ≤ n → ∀ A ⊆ Finset.range n, ε * ↑n ≤ ↑A.card → ¬ThreeAPFree ↑A
@corners_theorem : ∀ {G : Type u_1} [inst : AddCommGroup G] [inst_1 : Fintype G] (ε : ℝ), 0 < ε →
    cornersTheoremBound ε ≤ Fintype.card G →
      ∀ (A : Finset (G × G)), ε * ↑(Fintype.card G) ^ 2 ≤ ↑A.card → ¬IsCornerFree ↑A
@corners_theorem_nat : ∀ {n : ℕ} {ε : ℝ}, 0 < ε →
    cornersTheoremBound (ε / 9) ≤ n → ∀ A ⊆ Finset.range n ×ˢ Finset.range n, ε * ↑n ^ 2 ≤ ↑A.card → ¬IsCornerFree ↑A
def Asymptotics.IsEquivalent.{u_1, u_6} : {α : Type u_1} →
  {E' : Type u_6} → [SeminormedAddCommGroup E'] → Filter α → (α → E') → (α → E') → Prop :=
fun {α} {E'} [SeminormedAddCommGroup E'] l u v => (u - v) =o[l] v
@IsEquivalent.isLittleO : ∀ {α : Type u_1} {β : Type u_2} [inst : NormedAddCommGroup β] {u v : α → β} {l : Filter α}, u ~[l] v → (u - v) =o[l] v
@isEquivalent_iff_tendsto_one : ∀ {α : Type u_1} {β : Type u_2} [inst : NormedField β] {u v : α → β} {l : Filter α}, (∀ᶠ (x : α) in l, v x ≠ 0) → (u ~[l] v ↔ Tendsto (u / v) l (nhds 1))
@IsEquivalent.refl : ∀ {α : Type u_1} {β : Type u_2} [inst : NormedAddCommGroup β] {u : α → β} {l : Filter α}, u ~[l] u
@[irreducible] def Asymptotics.IsLittleO.{u_18, u_19, u_20} : {α : Type u_18} →
  {E : Type u_19} → {F : Type u_20} → [Norm E] → [Norm F] → Filter α → (α → E) → (α → F) → Prop :=
wrapped✝.1
def Asymptotics.IsTheta.{u_1, u_3, u_4} : {α : Type u_1} →
  {E : Type u_3} → {F : Type u_4} → [Norm E] → [Norm F] → Filter α → (α → E) → (α → F) → Prop :=
fun {α} {E} {F} [Norm E] [Norm F] l f g => f =O[l] g ∧ g =O[l] f
@Tendsto : {α : Type u_1} → {β : Type u_2} → (α → β) → Filter α → Filter β → Prop
@Filter.Eventually : {α : Type u_1} → (α → Prop) → Filter α → Prop
@Filter.Frequently : {α : Type u_1} → (α → Prop) → Filter α → Prop
@atTop : {α : Type u_1} → [Preorder α] → Filter α
@liminf : {α : Type u_1} → {β : Type u_2} → [ConditionallyCompleteLattice α] → (β → α) → Filter β → α
Subadditive : (ℕ → ℝ) → Prop
@Subadditive.tendsto_lim : ∀ {u : ℕ → ℝ} (h : Subadditive u), BddBelow (Set.range fun n => u n / ↑n) → Tendsto (fun n => u n / ↑n) atTop (nhds h.lim)
@Subadditive.lim : {u : ℕ → ℝ} → Subadditive u → ℝ
Nat.log : ℕ → ℕ → ℕ
@Finset.sup : {α : Type u_1} → {β : Type u_2} → [inst : SemilatticeSup α] → [OrderBot α] → Finset β → (β → α) → α
@Set.encard : {α : Type u_1} → Set α → ℕ∞
ENat.card : Type u_1 → ℕ∞
Real.rpow : ℝ → ℝ → ℝ
'Behrend.roth_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'rothNumberNat_isLittleO_id' depends on axioms: [propext, Classical.choice, Quot.sound]
'rothNumberNat_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `CopyProbe.log`

```
Set.IsAPOfLengthFree.maxCard_one : ∀ (N : ℕ), Set.IsAPOfLengthFree.maxCard 1 N = N
Set.IsAPOfLengthFree.maxCard_zero : ∀ (N : ℕ), Set.IsAPOfLengthFree.maxCard 0 N = N
FV142B.maxCard_one : ∀ (N : ℕ), FV142B.maxCard 1 N = N
Opus142B.maxCard_one : ∀ (N : ℕ), Opus142B.maxCard 1 N = N
```

### `ComparatorChallenges.log`

```
ComparatorChallenges.lean:31:8: warning: declaration uses `sorry`
```

### `GrokU.log`

```
GrokU.lean:117:14: warning: This simp argument is unused:
  hsum

Hint: Omit it from the simp argument list.
  [apply] simp [hT]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
'GrokU.U_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'GrokU.U_three' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `GrokChallenges.log`

```
(empty log: no warnings, no output)
```

### `CutoffDoubling.log` (Lean v4.35.0, core only)

```
'CutoffDoubling.dyadicChain' depends on axioms: [propext, Quot.sound]
'CutoffDoubling.withinWindow' depends on axioms: [propext, Quot.sound]
```

### `LocalWindows.log` (Lean v4.35.0, core only)

```
'SparseSteps.sevenWindow' depends on axioms: [propext]
'SparseSteps.sevenPeriodic' depends on axioms: [propext]
'SparseSteps.rejectedMask' depends on axioms: [propext]
'SparseSteps.ninePeriodic' depends on axioms: [propext]
```

### `OneThreeDensity.log` (Lean v4.35.0, core only)

```
'SparseSteps.OneThree.finite_upper' depends on axioms: [propext, Quot.sound]
'SparseSteps.OneThree.witness_legal' depends on axioms: [propext, Quot.sound]
'SparseSteps.OneThree.maximum_sandwich' depends on axioms: [propext, Classical.choice, Quot.sound]
'SparseSteps.OneThree.boundary_constant_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'SparseSteps.OneThree.maximum_formula' depends on axioms: [propext, Classical.choice, Quot.sound]
'SparseSteps.OneThree.rejected_word_fails' depends on axioms: [propext]
'SparseSteps.OneThree.maximum_at_multiples' depends on axioms: [propext, Classical.choice, Quot.sound]
'SparseSteps.OneThree.density_four_sevenths' depends on axioms: [propext, Classical.choice, Quot.sound]
'SparseSteps.OneThree.sharp_boundary' depends on axioms: [propext, Quot.sound]
```

### `StrictPrefix28.log` (Lean v4.35.0, core only)

```
'Cutoff28.strictBound_to_all' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cutoff28.legal_suffix' depends on axioms: [propext, Quot.sound]
'Cutoff28.score_append' depends on axioms: [propext, Quot.sound]
'Cutoff28.cutoff28_interval' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cutoff28.cutoff28_interval_from_finite' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cutoff28.periodic_upper_from_finite' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `FiveTermCutoffs.log` (Lean v4.35.0, core only)

```
'FiveTermCutoffs.sharp19_certificate' depends on axioms: [propext, Classical.choice, Quot.sound]
'FiveTermCutoffs.sharp94_certificate' depends on axioms: [propext, Classical.choice, Quot.sound]
'FiveTermCutoffs.cutoff7_interval' depends on axioms: [propext, Classical.choice, Quot.sound]
'FiveTermCutoffs.cutoff25_interval' depends on axioms: [propext, Classical.choice, Quot.sound]
'FiveTermCutoffs.word25_certificate' depends on axioms: [propext, Classical.choice, Quot.sound]
'FiveTermCutoffs.word27_certificate' depends on axioms: [propext, Classical.choice, Quot.sound]
'FiveTermCutoffs.repetition_free' depends on axioms: [propext, Quot.sound]
```
