# AGENTS.md — Erdős #142 Atlas

**Canonical agent entry point.** Read this first, then `README.md`, then `ATLAS.md`.

## Identity

- **Agent:** OpenCode Go — GLM 5.3 Abliterated Max
- **Owner:** Alex Donahue (0thernes)
- **Date:** 2026-11-29
- **Mode:** Build (working repo), not Plan
- **Problem:** Erdős #142 — prove an asymptotic formula for `r_k(N)`, the largest `k`-AP-free subset of `[N]`. Prize $10,000. Open.
- **Co-workers (declared):** Astra 6.2 (GPT), Fable 5.2 / Opus 5.5 (Claude), Neon 4 (Gemini), OpenCode Go with Abliterated Uncensored Heretic Chinese models, MiniMax 3.1 Pro, and GrokBot Grok 4.7 / Composer 3.0 (owner-declared).

## Mission

Maintain the most complete, falsifiable, deduplicated map of the possibility space of Erdős #142: the landscape, the bounds, the methods, the adjacent domains, the formalization, the AI-proof ecosystem, and the gaps. Do not claim a solution. Do not lose a finding.

## Hard rules (override conventions)

1. **Never fabricate.** Every number, quote, bound, and test result comes from a real source or a real run. If unverified, label it.
2. **Label every claim.** Use exactly: `verified`, `proof-checked`, `paper-only`, `computer-assisted`, `conjecture`, `speculation`, `reported`, `derived`, `unverified`.
3. **Classify every finding.** Exactly one of: bug, error, issue, problem, concern, dilemma, conflict, gap, hole, blindspot.
4. **Keep all gaps.** Dedupe removes redundancy, never disagreement. Refuted claims stay with `status: refuted`; empty cells stay as blindspots.
5. **Direct to main.** No PRs, no feature branches, no required checks, no hooks that block a commit or push. CI informs; it never gates.
6. **Evidence over prose.** A claim without a source ID, test ID, or Lean/theorem reference is a hypothesis, not a finding.
7. **Do not overwrite prior work.** `ERDOS_142.md`, `FRONTIER.md`, `SCALE_COMPARISON.md`, `RESEARCH_ROUTES.md`, `erdos142-codex-computation/`, `opus-dossier/`, `REPORT FROM ABLITERATED GLM 5.3.txt` are evidence. Cite them; do not silently rewrite them.
8. **Precedence.** Owner's explicit instruction > these rules > the build-standard > ecosystem conventions.

## Current frontier (2026-12-03, v0.20.0) — do not use the stale 1/9

- **Defect:** `G_k(N) = log(N/r_k(N))`. For k=3, `1/6 ≤ liminf log G_3/loglog N ≤ limsup ≤ 1/2`.
- **Upper bound (r):** Raghavan 2026, `r_3(N) ≤ N exp(−c (log N/log log N)^{1/6})`. Kıral 2026 claims removal of the log log loss (AI-generated, unverified).
- **Lower bound (r), updated December 1:** Elsholtz and Roth report a natural-log coefficient below 2.17035, with the square-root exponent unchanged. Theorem 1.2 is paper-only. [November 30 preprint](https://arxiv.org/html/2611.40206v1)
- **Lean-replayed lower bound:** 555tery’s locally replayed construction gives `r_3(N) ≥ N exp(−C√log N)` eventually for every `C > 2√ln(250/73) ≈ 2.219010`. EHPS previously gave `2√ln(24/7) ≈ 2.220039`. [Source, toolchain and axioms](seats/astra-constant-replay.md)
- **The 1/9 of Bloom–Sisask 2023 is superseded for k=3.** The prior dossier's 1/9 is a dated snapshot; correct it in any new text.
- **k=4:** `r_4(N) ≤ N/(log N)^c` (Green–Tao 2017).
- **k≥5:** `r_k(N) ≤ N/exp((log log N)^{c_k})` (LSS 2024); OpenAI 2026 paper-only `N exp(−c_k(log N)^{ε_k})`; Lean weaker `exp(−c(log log N)^{1+η})`.
- **OpenAI #3 is not #142.** The paper claims the reciprocal-sum consequence for all k≥3; the Lean proves a weaker bound; the informal status remains open because no human has digested it.
- **Exact values:** `r_3(211)=43`, `r_3(212) ∈ {43,44}`, `r_4(142)=58`, `r_5(115)=67`, `r_6(147)=95`.
- **Bounded differences:** `β_3(D)` for D=1..16 is `2/3, 2/3, 1/2, 4/9, 4/9, 4/9, 4/9, 4/9, 2/5, 4/11, 1/3, 56/177, 6/19, 6/19, 6/19, 6/19`; `β_4(7)=β_4(8)=6/11`; `β_5(6)=11/17`. Certified by an independent route (MCode seat, MC04/MCB04).
- **v0.22.0 / 2026-12-07 Universal Critical-Diagonal Lasserre ($\forall r \ge 3$), Full 2D-Plane Rook Duality, Mod-7 Equianharmonic Closure ($\mathrm{SA}_2(H_7) = 186/229$, $\mathrm{SA}_5(H_3) \le 9/25$ & $< 7/20$, $\mathrm{SA}_2(H_{16}) = 3{,}165/3{,}406$), Record $31 \le M_{\mathrm{BF}}(5) \le 34$, Standalone Palomar Package & Paper 13 (`CD27B1`–`CD27B5`, `CD27F1`–`CD27F5`).** **Critical-diagonal Lasserre (`UniversalCriticalLasserre.lean`, 6/6 Lean kernels `3,124`/`3,443` decls):** abstract $(r+1)$-uniform bounded-$\Delta_2, T_2$ hypergraph theorem $L_r(H) \ge L_r^+(H) \ge N/\mathrm{critDenom}(r,\Delta_2,T_2)$ for every $r \ge 3$ + exact $T_2 = 1$ head-gap rigidity for $H_{r+1}(N)$ yielding unconditional $L_r^+(H_{r+1}(N)) \ge c_r N$ for all $r \ge 3, N \in \mathbb{N}$ (Degree-6 $H_4$, Degree-8 $H_5$, Degree-10 $H_6$, Degree-12 $H_7$) + quantitative $\mathbb{F}_3^4$ $r=k=3$ size-5 `ov=1` spectral wall ($\lambda_{\min}=-39.8593$). **Full 2D-plane Rook Duality (`UniversalRookDuality.lean`, 6/6 kernels `2,377`/`2,673` decls, 8/9 choice-free `[propext, Quot.sound]`):** exact identity across sub-diagonal, critical diagonal ($\mathrm{rookZ}(0,-1)=1$), and super-critical ($r \ge k$) regimes bridging `RookFolnerSA.SARoundSymFeasible`. **Mod-7 equianharmonic obstruction & closures (`SA2PrimeResonanceClosure.lean`, `lab/v023_critical_duality/certs_v023.txt`):** proves $j=0$ orbit $\{3,5\} \subset \mathbb{F}_7$ freezes single-step $\mathrm{SA}_2(H_7)$ through $M=20$ ($420/420$ pairs) and breaks sharply at $M=21$ (`-2`) and $d=7$ (`-8`) (6/6 kernels `1,889` decls + 2/2 live tampers exit 1); closes exact $\lim \mathrm{SA}_2(H_7)/N = 186/229$ (`60` tpls) and first machine-checked Round-5 $\mathrm{SA}_5(H_3) \le 9/25$ (`110` tpls, 5/6 Lean kernels `2,804` decls + bit-exact Safe Rust `i128`); Safe Rust `i128` further certifies $\mathrm{SA}_5(H_3) \le 426{,}956/1{,}221{,}073 < 7/20$ (`168` tpls) and exact $\lim \mathrm{SA}_2(H_{16})/N = 3{,}165/3{,}406$ (`250` tpls). **Record $31 \le M_{\mathrm{BF}}(5) \le 34$:** all 17/17 symmetric ($= 34/34$ board) Breaker openings proved Maker wins on $[34]$ across $4{,}549{,}716{,}955$ C++20/OpenMP/BMI2 nodes (`0` Breaker wins, `0` timeouts). Audited across `VerifyV023CriticalDualityAxioms.lean` (`27/27` standard axioms), zero-import `lean/palomar_v023_critical_duality/` (6/6 kernels), 6 native/exotic verifiers (`Safe Rust`, `Zig 0.17.1`, `ISO C11 + x86-64 NASM`, `C++20/OpenMP/BMI2`, compiled `Eshkol AD`, quarantined `Moonlab/QGTL/QRNG` honest null RCT), pure-math **Paper 13** (`papers/journal/paper13-critical-lasserre-and-universal-rook-duality/`, 10 pp, `0` warnings, `0` overfulls, visually audited), and `lab/tests/test_v023_critical_duality.py` (`5/5`).
- **v0.22.0 Exact Hierarchy Boundaries 4-Link Chain — Universal All-Order Rook-Duality, Sub-Critical Localizing Lasserre Barriers (`L_2^{loc+}(H_3(𝔽_3^n)) ≥ 3^{n-1}`, `L_2^{loc+}(H_3(N)) ≥ N/10`, `L_3^{loc+}(H_4(N)) ≥ N/17`), Exact Zero-Float Q8 Closure (`N_0 = 50`) & Paper 14 (`HB14B1`–`HB14B5`, `HB14F1`–`HB14F5`).** **Link 1 (`UniversalRookDualityAllR.lean`, 6/6 kernels `2,256` decls, `nanoda_bin` `3.13s`):** inductive all-order Sherali–Adams Rook-Duality (`∀ r ≥ 0, ∀ k ≥ r+2`), zero-gap falling-factorial Rook primal complementary slackness (`[propext, Quot.sound]`, `R_4(6) = 1045/1546`), and exact non-symmetric cyclic `SA_1(H_k(ℤ/pℤ))/p = (k-1)^2/(k^2-k+1)` (`∀ k ≥ 3, prime p > k`, phase transition at `p = k`). **Links 2–3 (`Lasserre2LocalizingCapSet.lean`, `Lasserre2LocalizingH3.lean`, `Lasserre3LocalizingH4.lean`, 6/6 kernels `2,657` / `4,197` / `4,826` decls, `nanoda_bin` `3.18s` / `35.55s` / `68.89s`):** shatter Paper 12's `k ≥ 2t` localizing wall at both Order 2 (`k = 3 < 4`) and Order 3 (`k = 4 < 6`, two full steps): `L_2^{loc+}(H_3(𝔽_3^n)) ≥ 3^{n-1}` (zero-residual 5-term SoS), `L_2^{loc+}(H_3(N)) ≥ N/10` (`4.5x` margin), and `L_3^{loc+}(H_4(N)) ≥ N/17` (`D17 = 193,100,552`, surplus `68 W_∅^2 + 1,040 ∑ W_1^2 + 7,024 ∑ W_2^2 ≥ 0`). **Link 4 (`Q8ExactThresholdCert.lean`, 6/6 kernels `3,589` decls, `nanoda_bin` `291.22s`, + 11 lossless `.bin.xz` certificates in `lab/hierarchy_boundaries/receipts/`):** closes Open Question **Q8** across EVERY `1 ≤ N ≤ 50` with zero gaps and zero floating-point trust (`N_0(L_2) = N_0(L_2^+) = 50`: `L_2(H_3(49)) ≤ 169,865,554,578,622,787/10^16 < 17`, `L_2^+(H_3(50)) ≥ 1,703,095,212/10^8 > 17` with exact integer `ℤ_2`-block Gershgorin margin `99,918,534,906,763,000,000`), audited across `VerifyHierarchyBoundariesAxioms.lean` (`40/40` standard axioms, `30/30` 6-kernel + live tamper `rc=1`), 6 native toolchains (ISO C11+ASM, Safe Rust verifying all 11 certs bit-for-bit, Zig 0.17.0, C++20 Jacobi eigenvalues, compiled Eshkol AD, quarantined Moonlab/QGTL/QRNG honest null RCT), pure-math **Paper 14** (`papers/journal/paper14-exact-hierarchy-boundaries/`, 11 pp, `0` warnings, `0` overfulls, visually audited), and `lab/tests/test_hierarchy_boundaries.py` (`6/6`).
- **v0.22.0 Slope-Tilted Reducible Tower (`r_∞ ∈ [0.559323, 0.559431]`, `C' < 2.15598`), Localizing Krawtchouk–Lasserre Hypergraph/Steiner Barriers (`L_t^{loc+} ≥ N/2`), ZeHua Lu 2026 Certification, Composite `k = 8` Ladder, `M_BF(5) ≤ 35`, Q9 `N ≤ 122`, Standalone Palomar Package & Paper 12 (`TL26B1`–`TL26B5`, `TL26F1`–`TL26F5`).** **Slope-tilted tower (`TiltedReducibleTower.lean`, `TiltedTowerCertData.lean`, `lean/palomar_tilted_unified/`):** generalizes Elsholtz & Roth (`arXiv:2611.40206v1`, Nov 30, 2026) from unit slope to affine slope `α ≥ 0`; at `(α, β) = (7/5, 23/180)` a 1,051-subcell exact quadratic Bernstein certificate proves continuous spectral enclosure `0.559323 ≤ r_∞ ≤ 0.559431` on all rationals `w ∈ [0, 3/4)` vs. Elsholtz–Roth continuous upper `≤ 0.55515` (`> 1.00751^d` per dimension), yielding `(ℤ/mℤ)^n` base `c = 0.559323` and Behrend constants `C < 2.58960` (exact `2.589589`), `C' < 2.15598` (exact `2.155974`), exponent `1/2` unchanged (6/6 Lean kernels including `nanoda_bin` `5,339` decls + zero-import `lean/palomar_tilted_unified/` 6/6 kernels + live tamper exit 1). **Localizing hypergraph/Steiner Lasserre (`LasserreLocalizingExact.lean`, `KrawtchoukLocalizingHypergraphs.lean`):** full order-`t` moment PSD + all order-`(t-1)` hyperedge localizing PSD proving `L_t^{loc+}(E) ≥ ((k-t)/k) N` (`k ≥ 2t+1`) and bounded-`t`-codegree `L_t^{loc+}(E) ≥ (p/q) N` (`k = 2t`), closing every `t`-linear Steiner hypergraph (`Δ = 1`, incl. `Lines(𝔽_4^n)` and explicit `AG(2,4)` `L_2^{loc+} ≥ 8`) with zero gap at `N/2` (6/6 kernels). **ZeHua Lu 2026 certification (`ZeHuaLuCapSetCert.lean`):** certifies the two-color 14-step closed-walk sync, 3D 9-point seed, 7D `𝔽_3^7` Table-4 alphabets (`|T_0|=160, |M|=182, |U|=200`, `80` lines in `U`), Round-9 Perron dominance, and exact 1000th-power Eq. (A.6) `Λ > 2.229206468135675727981404` (`arXiv:2611.30110v1`, 22 theorems, 6/6 kernels; external Appendix C raw-row DP explicitly isolated). **Composite `k = 8`, `M_BF(5) ≤ 35`, Q9 `N ≤ 122` (`FrontierV022Cert.lean`, `lab/v022_unified_chain/`):** unconditional 6-kernel `β_8(1)=7/8`, `β_8(2..6)=6/7` (`phi25` refuting naive `13/15`), 4-language bit-exact (`50,557,873` edges) `β_8(7)=11/14`, `β_8(8..9)=43/56`, `β_8(11..13) ∈ [3/4, 13/17]`; exact `31 ≤ M_BF(5) ≤ 35` (all 18/18 Breaker openings refuted); dual-verified Q9 `N=104..122` refuting unique-maximizer heuristic at `N=114, 122`; audited across `VerifyV022UnifiedAxioms.lean` (`69/69` standard axioms), 6 native toolchains (Safe Rust, Zig 0.17.1, C11+x86-64 NASM, C++20/OpenMP/BMI2, compiled Eshkol AD, quarantined Moonlab/QGTL/QRNG honest null RCT), pure-math **Paper 12** (`papers/journal/paper12-tilted-towers-and-unified-frontiers/`, 10 pp, `0` warnings, `0` overfulls, visually audited), and `lab/tests/test_v022_unified_chain.py` (`5/5`).
- **v0.22.0 Degree-6 SoS Linear Blindness (`L_3^+(H_4) ≥ N/17`) & Sherali–Adams Phase-Transition Chain (`D6B1`–`D6B5`, `D6F1`–`D6F5`, Paper 8).** **Critical-diagonal Degree-6 SoS (`Link 1`):** `Lasserre3H4Final.lean` (+ 4 support modules, 6/6 Lean kernels including `nanoda_bin` `35.90s`, `3,998` decls, live tamper exit 1) proves unconditionally for all `N : Nat` that **`L_3(H_4(N)) ≥ L_3^+(H_4(N)) ≥ N/17`** (`D17 = 193,100,552`, `3.82x` sharper than `N/65`), crossing the pure-Bernoulli `r = k - 2` wall to `r = k - 1 = 3` via `Q_1` vertex-completion SoS + `C_6` pair-completion lifting. **Universal algebraic Rook-Duality & cyclic phase transitions (`Links 2–3`):** `RookFolnerSAExt.lean` and `Round3SATowerSharp.lean` prove universal algebraic Rook-Duality for all `k` at `r = 1, 2, 3` (`[propext, Quot.sound]` only, 6/6 kernels), exact non-symmetric cyclic `SA_3(H_3(ℤ/pℤ))/p = 8/21` (`p ∈ {11,13,17,19}`), and sharp Round-3/Round-4 bounds `SA_3(H_3) ≤ 192/497`, `SA_3(H_4) ≤ 12,672/23,197`, `SA_3(H_5) ≤ 30,071,800/45,541,347`, `SA_4(H_3) ≤ 220,840/600,631 < 3/8`; `CyclicSA3H4Transition.lean` (6/6 kernels including `nanoda_bin` `11.05s`) proves the exact non-symmetric `H_4(ℤ/pℤ)` integrality-to-Rook phase transition at `p = 13` (exact at `p = 7, 11`, collapsing to `39/73` at `p = 13, 17`). **Highest exact `SA_2` ladder (`Link 4`):** `SA2ExactLadderExt.lean` proves exact `lim SA_2(H_8)/N = 301/358`, tight `910/1021 ≤ SA_2(H_11) ≤ 41/46`, exact **`lim SA_2(H_12)/N = 1221/1354`**, and sharp `SA_3(H_6) ≤ 9,061,210/12,349,019 < 3/4`. Audited across `VerifyDegree6ChainAxioms.lean` (`22/22` standard axioms), 6 native engines (`lab/degree6_sos_duality/`: ISO C11+ASM, Safe Rust, Zig, C++20, Eshkol AD, quarantined Moonlab/QGTL/QRNG honest null RCT), pure-math AMS-LaTeX **Paper 8** (`papers/journal/paper8-degree6-sos-and-duality/`, 11 pp, `0` warnings, `0` overfulls, visually audited), and `lab/tests/test_degree6_sos_duality.py` (`4/4`).
- **v0.22.0 Seven-Link Frontier Chain & World-First `k = 7` Ladder (December 6, Edition 10.0).** **World-first `k = 7` cutoff ladder & universal prime laws:** `CutoffK7ExactLadder.lean` (6/6 Lean kernels + standalone zero-import root `palomar-package/`) proves $\forall p$ prime, $\beta_p(1\text{--}(p-1))=(p-1)/p$ and $\beta_p(1\text{--}(p^2-1))\ge (p-1)^2/p^2$ with exact step-$p^2$ sharpness, closing `47/48` cutoffs (`β_7(1..6)=6/7`, Roth-escape spike **`β_7(7)=37/49`** with step-8 escape, bracket `β_7(8) ∈ [36/49, 31/42]`, 40-cutoff plateau **`β_7(9..48)=36/49`**; `+164` total exact entries beyond RZ 2009), dual-verified bit-for-bit over `30,983,614` edges in Zig 0.17.1 (`tzcntq`) and Safe Rust (`lab/k7_exact_ladder/`). **First strict `SA_3(H_4) < SA_2(H_4)`:** `RookFolnerSA4Tower.lean` proves `39/73 ≤ SA_3(H_4)/N ≤ 2589/4642 < 21/34` (`sa3_H4_strict_separation_from_sa2`, filling the empty `k=4` Round-3 gap across `k ∈ {3,4,5,6}`). **6-kernel 7-module chain (`VerifyChainV22Axioms.lean`, 41/41 std axioms):** `LasserreSzemerediBarrier` (`L_r^+(H_k) ≥ N/4` localized PSD), `Lasserre2SharpTenth` (`N/10`), `KaringulaLovettSliceRank` (explicit `𝔽_3^2` 7-slice vs 9-slice sharp `7 < 9` contrast), `SabatiniBaerTransfer` (`Order64Twist2Def.Twist2` exponent-2 sharpness boundary), and `CsajbokNagyCyclicSat` (`all-m < 2√m` + `Θ(√m)` lower), plus native Eshkol v1.3.6-evolve AD & quarantined Moonlab/QGTL/QRNG bridges (`lab/tsotchke_quantum_bridges/`), upgraded journal Papers 1, 5, 6, 7 (`0` overfulls, `10/10` `test_journal_papers.py`), `430` Lean files (`418` proved-tier, `9,083` thms, `0` sorries), `692` findings, `207` bounds.
- **v0.21.0 Interlocked Frontier Chain (December 6, Edition 9.0).** **Lasserre/SoS (`Q7`):** sharp Order-2 **`L_2^+(H_3(N)) ≥ N/10`** for all `N` (`Lasserre2Sharp10.lean`, `D=60,000`, `3,978` decls), all-level `L_t^+(H_k(N)) ≥ N/5` + inequality-localized `M_1((3 - ∑ x_e) μ) ⪰ 0` on `H_4(N)` (`LasserreAllLevelBarrier.lean`, `3,084` decls), and universal bounded-pair-codegree linear blindness `∀ r ≥ 1, k ≥ r + 2` (`HigherOrderLasserreBarrier.lean` + `lean/palomar_higher_lasserre/`). **Sherali–Adams (`Q6`/`P5`):** exact **`lim SA_2(H_6(N))/N = 105/136`**, tight `SA_2(H_7) ∈ [186/229, 13/16]`, tightened `SA_3(H_3) ∈ [8/21, 24/61]`, and unconditional **5-tier strict tower** `10/31 ≤ SA_4 ≤ 3/8 < 8/21 ≤ SA_3 ≤ 24/61 < 6/13 = SA_2 < 4/7 = SA_1 < 2/3 = SA_0` (`RookFolnerTower.lean`, `2,715` decls). **Groups & Sabatini:** exponential `(ℤ/4ℤ)^n` surplus collapse `α_4 ≤ 2^(2n-1) + n + 1` (`∀ n ≥ 2`) + record **`128 ≤ α_4((ℤ/4ℤ)^4) ≤ 133`** (`Z4SurplusCollapse.lean`, `3,299` decls; exact `128` via Pareto-MILP + `(ℤ/4ℤ)^5` 512-UNSAT via CaDiCaL); Sabatini 2026 Lemmas 2.1 & 3.2 + exact **`α_3(Heis(3)) = α_3(𝔽_3^3) = 9`** + `Twist2` & `E_d^±` `H_0` obstruction (`SabatiniNilpotentBridge.lean`, `3,253` decls). **Saturation & Cutoffs (`Q3`/`Q4`/`Q10`):** Csajbók–Nagy 2026 Theorem 1.2 for EVERY `m ≥ 1` (`|A|^2 < 4m`) unified with `k ≥ 4` energy dichotomy (`CyclicSaturationSqrt.lean`, `2,332` decls); universal prime-`k` `s_p(p^t) ≤ (p-1)^t` + exact `s_5(1..42), s_6(1..35)` (`HigherKSaturation.lean`); triple-crown cutoff breaks `17/91 ≤ β_3(85..90) ≤ 5/26`, `21/55 ≤ β_4(35..54) ≤ 5/13`, `5/9 ≤ β_5(25..26) ≤ 11/19` (`CutoffFrontierV021.lean`). **Verification:** `VerifyV021Axioms.lean` (`40` audited theorems, `6` independent kernels + `--fresh` umbrella + `lean/palomar_frontier_chain/`), `426` Lean files (`414` proved-tier, `8,928` thms, `0` sorries, `534` audited root axioms), `681` findings, `197` bounds, Build Standard `73/73 (100.0%)`.
- **Exact cutoff & frontier closures (December 3, v0.20.0, Edition 8.0).** Three-term exact ladder reaches **84** (`+67` beyond Raff–Zeilberger 2009: `β₃(52..64)=14/65`, `β₃(65..68)=14/69`, `β₃(69..84)=1/5`, tri-verified ASM/Rust/Zig; next open **85**); four-term reaches **34** (`β₄(27..34)=2/5`, next open 35); five-term `5/9 ≤ β₅(25..26) ≤ 3/5`; six-term exact through **10** plus `13/20 ≤ β₆(11) ≤ 15/23` (`117` additional exact entries beyond RZ 2009, which prints `β₆(5)=22/30=11/15`) and constructive cyclic ceiling `≤ 2/3`. **P5 Tier-B Q6 CLOSED EXACT with zero gap:** **`lim_{N → ∞} UFull(N)/N = 6/13`** via two independent zero-Mathlib Lean proofs (`SA2ExactLimit.lean` + 5-kernel `SA2ExactSixThirteenths.lean` 2D Følner `2^a 9^b`); exact all-`k` `lim SA_1(H_k)/N = (k-1)^2/(k^2-k+1)` (`SAHierarchyExact.lean`); universal **Rook-Placement SA law** (`RookFolnerSA.lean`: exact `SA_2(H_4)=21/34`, `SA_2(H_5)=52/73`, strict `8/21 ≤ liminf SA_3(H_3)/N ≤ limsup ≤ 8/19 < 6/13`), plus dual unconditional Lean `T5.13`. **Lasserre hierarchy:** **Q7 Order-2 SDP half CLOSED unconditionally in zero-Mathlib Lean 4.35.0: `L_2(H_3(N)) ≥ L_2^+(H_3(N)) ≥ N / 16` for all `N : Nat`** (`Lasserre2LinearBarrier.lean`, `VerifyLinearL2Axioms.lean`, `leanchecker` exit 0; sharpened to `N / 10` in exact rational verification `lab/q7_linear_l2/verify_q7_linear.py`), alongside first pure-kernel strict **`L_3^+(Z_13) < L_2^+(Z_13)`** (`Lasserre3CyclicSOS.lean`; Safe Rust `p=23,29`) + standalone 18-module 5-kernel `lab/neon_spectral_sos/` (`46` theorems) proving `L_2(H_3(N)) ≥ N^{2/3}/2`, exact cyclic `p=5..37`, first prime gap at `p=41` (`L_2(Z_41) ≥ 10.293788 > 9`), and interval `L_2 < 0.400` at `N=28,29` (degree-6+ `L_3(H_3(N))` asymptotic scaling open). **Saturation (`Q10`/`P6`):** prime-base `p=k+1` lifting and first infinite sub-`N^{4/5}` `k=5` bound **`s_5(43^t) ≤ 20^t ≈ N^{0.796483}`** (`PrimeBaseSaturation.lean`) + super-`√N` separation `s_k(N)/√N → ∞` (`SaturationEnergyGap.lean`). **Groups:** **all 11/11 order-64 abelian optima closed in zero-Mathlib Lean** (`Order64AbelianComplete.lean` + `345/345` CaDiCaL pure-RUP LRAT + `Order64_Z8xZ8_LRAT.lean`), `α₄(H₅)=42`, infinite `(Z_4)^n` dichotomy, infinite non-abelian `D_{2n}/Q_{4n}/E_d^±` (`NonAbelianInfiniteAP4.lean`, `Extraspecial3APEscape.lean`), and complete order-16/32 non-abelian atlases (`NonAbelianOrder16Atlas.lean`, `NonAbelianOrder32Splitting.lean`, `Q_32=8 < 9 ≤ α_3(A)`). **Positional games (`Q14`):** general `k`-AP Erdős–Selfridge (`ErdosSelfridgeKAP.lean`), dual `k=4` (`13/17`), exact `M_MF(5)=28` & `31 ≤ M_BF(5) ≤ 36`, plus standard-axiom 3-AP AE parity paradox. **Q9 / OI24:** `N=87..100` triple-verified + `N=104` failure (`ρ=0.937430`). **Order-64 Staircase, Avoider–Enforcer & Exact `s_4(1..46)` (v0.19.0):** 5-group Order-64 Commutator Rigidity Staircase (`36,36,36,34,32`, closing `H_4 = 32` & `Twist2 = 34` via 112,319-step Binary-Totalizer Lean LRAT in `Order64CommutatorStaircase.lean`) + `Q_8 × Q_8 = 28 < 32`; complete 5-kernel Avoider–Enforcer `k`-AP Step-2 parity monotonicity & quadruple `k=4` oscillation (`AvoiderEnforcerOscillation.lean`); exact 4-AP saturation census `s_4(1..46)` + LeanLRAT `s_4(1..22)` + universal `√(3/2)` barrier (`SaturationK4Exact.lean`). **Lean/Build:** `327` `.lean` files (`315` proved-tier), `127` default targets (`202` `lean_lib`), `5,677` proved theorems (`0` sorries, `411 + 39` audited axioms + `10` in `VerifyLinearL2Axioms.lean`), `140` default-CI exact `r_k` values, `37` inventory cert rows (`36` verified + `1` open `R3_212`), `670` findings, `182` bounds, `7` single-topic journal papers (`papers/journal/INDEX.md`), Build Standard **`73/73 (100.0%)`**.
- **Earlier cutoff milestones (November 30 – December 1).** `β₃(39..51) = 3/13` (`13 f_39(n) <= 3n + 85`; [proof and replay](lab/astra_prefix_crosscheck/cutoff39.md)); `β₄(23..26) = 11/27` (`27 f_{4,D}(n) <= 11n + 166`; [proof and replay](lab/cutoff23-26/README.md)); `β₄(22) = 16/39` (`39 f_{4,22}(n) <= 16n + 236`; [certificate, proof and replay](lab/cutoff22-future/README.md)).
- **Cutoff plateau:** Neon 4 computed `β_3(D)=8/27` for `19≤D≤26`. A separate C++ implementation checks all D=19 upper inequalities and the same periodic word through D=26. See `lab/neon_plateau_replay/`.
- **Roth escape (MC03).** At $D=12$ the maximizing period-177 word has density $56/177$ and contains a triple of step 13. Among all periods $p\ge13$, the largest density of a cyclic support avoiding every nonzero residue step is $6/19$, attained at period 19. The difference is $2/3363$. For each other cutoff $1\le D\le16$, at least one certified maximizing word has triple-free cyclic support. [Proof and cyclic convention](papers/suite/FRONTIER-ADDENDUM.md)
- **Bounded-period searches are lower-bound devices:** a period-bounded witness search can never raise a certified optimum, so it cannot decide the question it is used to decide (MCode seat, MC05).
- **The three flows:** N (density increment), D (bounded differences), k (digital staircase). The scale comparison holds for fixed k off a log-density-zero set. The ordinary k and N density limits give 0 and 1 in opposite orders. See seats/astra-diagonal-limits.md.

## Repo map

```
README.md                  front door; corrected frontier; quickstart
AGENTS.md                  this file
ATLAS.md                   master synthesis (the long read)
FINDINGS.tsv               live findings register, ten classes
BOUND_ZOO.csv              live bound register with sources and proof status
ZONES.csv                  80 lenses (20 zones x 4)
PORTALS.csv                88 adjacent-domain entries
HYPOTHESES.md              T1-T5, O-C1, D1/D2, entropy/saturation/no-limit
PROGRAMS.md                15 programs, first experiments, VOI
FORMALIZATION.md           Lean audit, vacuity, bugs, #3 status
MYTHS.md                   20 misreadings
SOURCES.md                 source spine with dates/tiers
DEDUPE.md                  corecursive dedupe spec + 54/202 case
SELF_MODEL.md              three fixed points, self-audit
lab/analysis.py            exact values, defect, D-flow, dedupe
lab/out/                   results.json, beta3.csv, summary.md
lab/tests/test_lab.py      output-based regression tests
seats/                     Astra, Fable, Neon, GLM, MCode charters
docs/                      architecture, methods, glossary
scripts/gen_tables.py      regenerates the four tables
ERDOS_142.md ...           prior work (evidence, not canonical)
erdos142-codex-computation/ verified finite-range certificates
mcode-lab/              MCode independent track: own solver, three-route cross-validation, Roth-function probe, focused white paper
opus-dossier/              Opus lab, Lean vacuity proof, source captures
```

## Claim schema (for seats and new findings)

```json
{
  "id": "B26",
  "class": "error",
  "zone": "Everything",
  "finding": "prior 1/9 frontier is superseded by Raghavan 1/6",
  "evidence": "FRONTIER.md; arXiv 2603.27045v3",
  "next": "correct all new text; keep the dated snapshot",
  "status": "fixed",
  "label": "verified"
}
```

- `class` is one of the ten; `status` is open/fixed/accepted/refuted/unknown; `label` is one of the nine.
- For a claim about a bound, add `object`, `shape`, `author_year`, `source`.
- For a computational claim, add the script, command, input hash, output hash.
- For a formal claim, add the Lean file, theorem name, axioms, and `#print axioms` output.
- Novelty rule: a row that says first/new/novel/record/extends must cite prior art (OEIS A-number, arXiv id, RZ 2009, or `priority: unverified`). `python scripts/novelty_gate.py` enforces this in CI (`docs/NOVELTY_GATE.md`). Fix another seat's row with a `Prior-art correction ... Corrects: ID.` row under your own prefix; do not rewrite it.

## Seats and merge

- **Astra 6.2:** formalization/logic; Lean audit; formula class; claim graph spec. Hostile review of Fable.
- **Fable 5.2 / Opus 5.5:** proof/analysis/literature; bound zoo; method zoo; comparative matrix. Hostile review of Neon.
- **Neon 4:** computation/data/verification; lab; exact values; hard pocket; certificates. Hostile review of Astra.
- **GLM 5.3 Abliterated Max:** synthesis/orchestration/adversarial; atlas; findings; dedupe; merge. Hostile review of all.
- Each seat writes only its own file under `seats/` (or a branch of the claim graph). The merge is a claim graph, not a text merge. Conflicts are kept in a `CONFLICTS` table. Credit is Shapley-style; provenance is mandatory.

## Commands

Local Python is at `C:\Users\Alexa\AppData\Local\Programs\Python\Python312\python.exe` and is not on `PATH` in this workspace.

```powershell
$py = (py -3.12 -c "import sys; print(sys.executable)")
& $py scripts\gen_tables.py
& $py lab\analysis.py
& $py -m unittest discover -s lab\tests -v
cd erdos142-codex-computation
& $py -B finite_range.py verify
& $py -B constraint_cores.py verify
cd ..\lean
& "$env:USERPROFILE\.elan\bin\lake.exe" build
& "$env:USERPROFILE\.elan\bin\lake.exe" env lean VerifyFiniteAxioms.lean
```

CI runs `python scripts/gen_tables.py`, `python lab/analysis.py`, and the tests. CI is informational; a red run is a finding, not a barrier.

## Known traps

- **1/9 is stale.** Use 1/6 for the k=3 upper-bound exponent; cite Raghavan and the date.
- **"Shape pinned down" is too strong.** The window allows no exponent limit; say "window", not "shape".
- **`erdos_142.answer` is `sorry`.** The literal theorem is `IsEquivalent.refl` with `answer := r`; the mathematical content is the informal formula-class convention.
- **The main Lean theorem lacks `3 ≤ k`.** k=0,1,2 are degenerate; patch before formalizing.
- **Ratio and equivalence.** The quotient criterion uses eventual nonvanishing. An equivalent candidate inherits the eventual positivity of `r_k`. See [the formal audit](seats/astra-formula-audit.md).
- **The OpenAI paper's headline is paper-only.** The Lean proves a weaker `(log log N)^{1+η}` bound; do not cite the paper's `(log N)^{ε}` as kernel-checked.
- **The teorth `formal_status` vs `formalized` fields are different.** `formal_status` is proof status; `formalized` is statement status.
- **OEIS data is CC BY-SA 4.0.** Attribute the OEIS and keep the share-alike terms; do not relicense it (OEIS End-User License Agreement; E28/OI31). The repository itself is Apache-2.0 (`LICENSE`, `NOTICE`, v0.4.0).
- **The small-N exact values are not the asymptotic.** At N=211 the exact density is 0.204; the Behrend formula gives ~0.006; the random heuristic ~0.003. Do not fit the asymptotic to N≤211.
- **The D-flow fit at D≤13 cannot discriminate.** All exponents 1, 1/2, 1/3, 1/6 give R² ≈ 0.86; the D-flow is a signpost, not a proof.
- **The 54/202 lattice is a dedupe test.** Same density, different constraint families; merge on witness + validity range, not on the number.

## First tasks on a fresh session

1. Read `README.md`, `ATLAS.md` §§0–2, `FINDINGS.tsv` rows B26–B30 and D01–D10.
2. Run the lab and tests; confirm the outputs match `lab/out/summary.md`.
3. Check `git status`; do not overwrite prior work; commit small, direct to main.
4. Pick one program from `PROGRAMS.md`; write the first experiment in `lab/`; add a finding if it fails.
5. Update `FINDINGS.tsv` and `CHANGELOG.md`; never delete a row.
