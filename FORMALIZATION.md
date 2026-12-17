# Formalization — Erdős #142

The atlas uses Lean both to audit the formulation of Erdős #142 and to prove auxiliary results. The following statements have different mathematical inputs. Each link leads to the declaration with its complete hypotheses.

| Lean declaration | Mathematical content | Evidence supplied separately |
|---|---|---|
| `G2SequentialCounter.g2_model_iff` | For $k\ge2$ and $1\le t\le n$, an input extends to a model of the typed G2 clauses exactly when its selected sites form a $k$-AP-free subset of size at least $t$. | The finite replay numbers auxiliary cells, compares every counter row and reproduces all 312 historical DIMACS hashes. A general proof covering numbering, byte serialization and parsing remains open. [Lean theorem](lean/G2SequentialCounter.lean) · [Executable comparison](lab/astra_audit/check_lean_clauses.py) |
| `CutoffWindow.density_sandwich` and `window_threshold` (in `Erdos142Patched`) | A padded extremizer gives a lower density bound. Every window of at most $(k-1)(D+1)$ sites gives an upper bound. The next window admits a progression with step $D+1$. | The sandwich assumes a rational density satisfying the atlas specification. Lean checks both inequalities and the sharp window criterion for arbitrary $k\ge2$. [Proof and scope](lean/CutoffWindow.md) |
| `Erdos142Patched.r_is_interval_maximum` | For every $N$ and $k\ge1$, an admissible subset of $[0,N)$ has exactly $r(k,N)$ sites, and every admissible subset has at most that many. | Both directions follow from the recursion in the patched model. [Maximum proof](lean/IntervalMaximum.lean) · [Axiom audit](lab/out/lean_axioms.log) |
| `CosetCounterexample.heisenberg_four_counterexample`, `heisenberg_counterexample` and `seven_bad_and_good` | In the order-64 Heisenberg group, explicit four- and five-term progressions satisfy the corresponding cardinality bound on every cyclic coset. In the cyclic group of order seven, two three-element sets passing the same bounds differ in whether they contain a triple. | Lean checks the cyclic capacities, the witnesses and the inequalities over all starts and increments. [Formal counterexamples](lab/astra_heisenberg/CosetCounterexample.lean) · [Independent enumeration](lab/astra_heisenberg/coset_cuts.py) |
| `SparseSteps.OneThree.maximum_formula` | For triples with prescribed steps 1 and 3, the exact maximum at length $n$ is $\lceil 4n/7\rceil$ except at $n=5$, where it is 4. | The finite upper and lower bounds are both proved. [Theorem](lab/sparse_formal/OneThreeDensity.lean) |
| `HeisenbergFive.support_multiplicity` | Each of the 512 five-point supports has exactly two ordered listings. | The kernel also checks completeness and injectivity of the enumeration. [Classification](lab/astra_heisenberg/FiveTermIncrements.lean) |
| `CosetRelaxation.affine_four_and_five` | In the affine space over the field of five elements in dimension three, every line has at most three occupied sites exactly when the set avoids four-term progressions. The corresponding cap for five terms is four. | The assertion quantifies over every subset and every nonzero direction. [Affine proof](lab/astra_heisenberg/CosetRelaxation.lean) |
| `Comb042.return_locality` | For each even time $2r$, agreement of the two defect maps on $[-r,r]$ suffices for equality of the return numerators. | At four steps the boundary site 2 can change the return probability. [Locality and boundary check](lab/comb042_replay/ReturnCone.lean) |
| `HeisenbergFive.heisenberg_maximum` and `abelian_maximum` | On 64 sites, the maxima avoiding five distinct right-progression terms are 48 for the Heisenberg law and 64 for coordinatewise addition modulo four. The theorems quantify over all Boolean supports. | Both the upper bounds and the attaining supports are checked in Lean. [Source](lab/astra_heisenberg/FiveTerm.lean) · [Axiom output](lab/astra_heisenberg/five-term-axioms.txt) |
| `CyclicDensity.sharp_over_all_periods` | Among all cyclically triple-free sets of period at least 13, density is at most 6/19 and a six-site word of period 19 attains it. Every nonzero residue step is forbidden. | The Lean theorem assumes two all-length interval inequalities. The Python certificate replay supplies the cutoff-12 and cutoff-13 inequalities used here. [Lean theorem](lab/atlas_review_20261130/CyclicDensity.lean) · [Certificate verifier](erdos142-codex-computation/finite_range.py) |
| `Comb042.checkedWalk`, `uniqueMaxReturn`, `secondMomentRank`, and `participationRank` | Lean recomputes all five observables for every row of the deposited table. The ternary support ranks first by decreasing return, thirteenth by increasing raw spatial second moment, and sixteenth by increasing participation. | Two independent exhaustive enumeration programs establish that the 20 rows cover every maximum support. [Lean recurrence and ranks](lab/comb042_replay/WalkRankings.lean) · [Enumeration and dynamics](lab/comb042_replay/README.md) |
| `SAHierarchyBlindness.sa2Feasible_blocks_absurd`, `sa2Full_symmetric_opt_6_over_13`, and `sa_general_level_blindness` | Proves Erratum `E34` (`SA2DualSoundness.SA2Feasible` admits $4N/7$, rendering `CertifiedSA2Blocks SA2Upper → False`), proves exact symmetric round-2 optimum $6/13$ (`[propext, Quot.sound]` only), and proves $\mathrm{SA}_t(H_k(N)) \ge \frac{k-1}{t+k}N$ for all $k\ge 3, t\ge 0, N\ge 1$ via `kSubsets` hypergeometric local distributions. | 5-kernel / 6-run verified in Lean 4.35.0 (zero Mathlib, zero `sorry`). [Source](lean/SAHierarchyBlindness.lean) · [5-kernel audit](lab/zig_dflow_frontier/six_kernel_chain_audit.txt) |
| `Exponent4GroupBound.exponent4_abelian_upper`, `exact_Z4xZ4xZ4`, and `Z4RankObstruction.z4Pow_sharp_dichotomy` | Proves $2\lvert S\rvert \le \lvert G\rvert + \lvert G[2]\rvert$ for every finite abelian group of exponent dividing $4$ (closing $\alpha_4(\mathbb{Z}_4^3) = 36$ in zero search, part of the complete 11/11 order-64 abelian Lean closure), and proves the infinite-dimensional sharp dichotomy $\alpha_4(\mathbb{Z}_4^n) \le 2^{n-1}(2^n+1)$ with equality if and only if $n\in\{1,2,3\}$ and strict drop for every $n\ge 4$ ($\alpha_4(\mathbb{Z}_4^4)\le 135$). | Completely unconditional, zero search, zero Mathlib, 5-kernel verified. [Exponent-4 bound](lean/Exponent4GroupBound.lean) · [Rank obstruction](lean/Z4RankObstruction.lean) |
| `GeneralCompression.compressed_potential_sound_all_k` and `HigherCutoffsFrontier.beta6_7_isDensity`..`beta6_10_isDensity` | Proves uniform lossless `(recent_{(k-2)D}, blocked_D)` state compression for all $k\ge 3, D\ge 1$ (`[propext, Quot.sound]` only) and kernel-verifies all five $k=6$, $7\le D\le 11$ hyper-periodic Roth-escape witnesses (`word123`, `word412`, `word112`, `word26`, `word60`), step-$(D+1)$ escapes, and density transfer theorems. | Upper finite potential closures (`127.66M` total edges) dual-verified bit-for-bit by Zig 0.17.1 and Safe Rust 1.94.1. [Compression](lean/GeneralCompression.lean) · [Witnesses](lean/HigherCutoffsFrontier.lean) · [Zig/Rust suite](lab/zig_dflow_frontier/README.md) |
| `SheraliAdamsHierarchyBarrier.sa_full_all_level_barrier`, `ufull_Z7_exact_six_thirteenths`, and `ufull_ti_upper_W36` | Proves the all-level barrier $\mathrm{SA}_t^{\mathrm{full}}(H_k(N))\ge\frac{k-1}{t+k}N$ for all $k\ge3,t\ge1,N\ge1$, exact cyclic $U_{\mathrm{full}}(\mathbb{Z}_7)/7=6/13$ (`[propext, Quot.sound]` only), and the 65-term translation-invariant dual $\lim U_{\mathrm{full}}(N)/N\le 1137/2423\approx 0.469253$ (strictly beating $N=26$ and $N=40$, tightening Q6 to $[6/13,1137/2423]$). | All 5 independent Lean 4.35.0 kernels exit 0 (`leanchecker`, `paranoid`, `con-leche`, `con-ron`, `nanoda_bin`) + Python `Fraction` & Eshkol AD audit. [Source](lean/SheraliAdamsHierarchyBarrier.lean) · [Multi-kernel receipt](lab/sa_hierarchy/six_kernel_audit_receipt.txt) |
| `MakerBreaker4AP.es_breaker_wins_breakerTurn`, `maker_first_4ap_threshold`, and `breaker_first_4ap_threshold` | Constructively proves the Erdős–Selfridge (1973) Potential Theorem (`[propext, Quot.sound]` only) and closes both exact all-$N$ 4-AP Maker–Breaker thresholds ($N\ge 13$ Maker first, $N\ge 17$ Breaker first) via four $O(1)$-witness static `STree8` DAGs (`142, 125, 2979, 2693` nodes). | Verified by `lean`, `leanchecker`, `leanchecker-paranoid`, and full `con-ron --verified` (`2,495` decls), plus `con-leche`/`nanoda_bin` on Erdős–Selfridge & Maker-first, and clean-room Safe Rust (`0.029 s`). [Source](lean/MakerBreaker4AP.lean) · [Solver & Rust replay](lab/maker_breaker/README.md) |
| `CutoffFrontierExt.period_ge_412_of_density_277_412` and `k6_frontier_strict_ladder` | Proves via `Nat.Coprime 277 412` that no periodic word of period $<412$ can attain $\beta_6(8)=277/412$ (axioms `[propext, Quot.sound]` only) alongside exact $k=6, D=7,8$ lower bounds and strict ladder ordering. | All 5 independent Lean 4.35.0 kernels exit 0 + 4-language bit-exact upper closure (x86-64 BMI2-SHLD ASM == C++20 == Safe Rust == Zig 0.17). [Source](lean/CutoffFrontierExt.lean) · [4-language replay](lab/hpc_cutoffs/README.md) |
| `Cutoff65Plateau.exact_of_checkpoints` and `Cutoff69Plateau.exact_of_checkpoints` | Extends exact $\beta_3(D)$ through $D=84$ ($\beta_3(65\text{--}68)=14/69$, sharp intercept $530$; $\beta_3(69\text{--}84)=1/5$, sharp intercept $39$; drop $56/4485$ and $1/345$). | Tri-verified bit-for-bit by C++20/OpenMP/BMI2 ASM, Safe Rust, and Zig `ReleaseSafe` with live peak-tamper rejection. [Cutoff 65–68](lean/Cutoff65Plateau.lean) · [Cutoff 69–84](lean/Cutoff69Plateau.lean) |
| `SA2CertsKernel.thm_5_13_unconditional` and `SA2FullCerts.thm_5_13_unconditional` | Two independent zero-Mathlib unconditional Lean 4.35.0 proofs of P1 Theorem 5.13 ($U_{\mathrm{full}}(N)<N/2$ for all $N\ge 17$, upgrading `T5.13` to `proved`): 8-way radix trie (`SA2CertsKernel.lean`, plus $N=40$ `0.471702065`) and binary trie (`SA2FullCerts.lean`, all 12 duals $N\in\{10,12,17,\dots,26\}$ + 3 live tamper controls). | 6-kernel verified (`lean`, `VerifyFiniteAxioms`, `leanchecker`, `leanchecker-paranoid`, `con-leche`, `con-ron`, `nanoda_bin`). [Oct-trie](lean/SA2CertsKernel.lean) · [Binary-trie](lean/SA2FullCerts.lean) · [6-kernel receipt](lab/neon_frontier_chain/results/six_kernel_audit.json) |
| `K6RothEscape.k6_d5_roth_escape` and `RothEscapeCascade.cyclic6_ceiling_all_ge_8` | Proves exact $\beta_6(1\text{--}6)$ and $5/7$ cyclic ceiling unconditionally (`K6RothEscape.lean`), and constructively (`[propext, Quot.sound]` only) proves $\operatorname{cap}_6(\mathbb{Z}_8)\le 4$, $\operatorname{cap}_6(\mathbb{Z}_9)\le 5$, $\operatorname{cap}_6(\mathbb{Z}_{10})\le 5$, and $\sup_{P\ge 8}\operatorname{cap}_6(\mathbb{Z}_P)/P \le 2/3 < \beta_6(9) < \beta_6(8) < \beta_6(7)$ (`RothEscapeCascade.lean`). | 6-kernel verified + C++20 gap-DP & Zig 0.17.1 1-bit fixed-point DP with 4 live tamper rejections. [K6RothEscape](lean/K6RothEscape.lean) · [RothEscapeCascade](lean/RothEscapeCascade.lean) |
| `H5AffineCap.subset_ge_42_has_plane_ge_10` and `h5_exact_42_of_pencil_refutation` | Independent self-contained $H_5/\mathrm{AG}(3,5)$ affine 3-cap bridge with sharper 155-plane double counting ($+660 > 186$ for every $\lvert C\rvert \ge 42$, zero reliance on Edel–Landjev Thm 8), complementing `HeisenbergH5.lean`. | 6-kernel verified + dual C++20 $\{0,1,2\}$ and Rust `u128` $\{0,2,4\}$ exhaustive refutations ($>50$B states). [Source](lean/H5AffineCap.lean) · [Receipt](lab/neon_frontier_chain/results/h5_affine_cap_42.json) |
| `MakerBreaker5AP.maker_wins_5ap_ge_28` and `MakerBreaker5AP.tamper_bogus_fork_rejected` | Unconditionally proves $\forall N \ge 28$, Maker has a winning first-player strategy in the 5-AP Maker–Breaker game on $[N]$ via board-enlargement monotonicity, mirror symmetry, 16-subtree BST of `10,202` canonical states, and `52,285` inline $O(1)$ 2-move fork witnesses checked `by decide` across 8 shards + 2 live tamper controls. | 6-kernel verified + dual C++20/Rust solvers confirming exact $M_{\mathrm{MF}}(5)=28$ ($N\le 27$ Breaker) and $31\le M_{\mathrm{BF}}(5)\le 37$ + Python DAG verifier. [Core](lean/MakerBreaker5AP.lean) · [Final](lean/MakerBreaker5APFinal.lean) · [Receipt](lab/neon_frontier_chain/results/q14_maker_breaker_5ap.json) |
| `GrokMaxCardBitFast49.r3_49` | Extends default-CI zero-Mathlib kernel-checked exact $r_3(N)$ table through $N=49$ ($r_3(49)=16$, split `noExtBit3.eq_3` across `Take01`/`Take0Skip1`/`Skip`), bringing default CI to `140` exact $(k,N)$ values. | Compiled & `leanchecker`-verified in default CI. [Source](lean/GrokMaxCardBitFast49.lean) |
| `SA2ExactLimit.sa2Full_exact_limit_6_over_13` & `SA2ExactSixThirteenths.sa2Full_exact_limit_six_thirteenths` | Two independent zero-Mathlib closures of P5 Tier-B `Q6` with **zero gap**: $\lim_{N\to\infty} U_{\mathrm{full}}(N)/N = 6/13$ (4-template `2^a 3^b` and 5-inequality `2^a 9^b` 2D multiplicative Følner grids). | 5-kernel verified + exact rational Python checker (`lab/sa2_exact_limit/`). [SA2ExactLimit](lean/SA2ExactLimit.lean) · [SA2ExactSixThirteenths](lean/SA2ExactSixThirteenths.lean) · [Receipt](lab/three_pillars_audit/cache_pillar1_sa2_exact.json) |
| `SAHierarchyExact.sa1_exact_limit_all_k` and `RookFolnerSA.rook_sa_lower_all_k_r` | Proves exact all-$k$ $\lim_{N\to\infty} \mathrm{SA}_1(H_k(N))/N = \frac{(k-1)^2}{k^2-k+1}$, the universal **Rook-Placement SA law** with Rook Transpose Duality `rookBoard_symm`, exact zero-gap $\lim \mathrm{SA}_2(H_4)/N = 21/34$ and $\lim \mathrm{SA}_2(H_5)/N = 52/73$, and unconditional strict separation $8/21 \le \liminf \mathrm{SA}_3(H_3)/N \le \limsup \le 8/19 < 6/13$. | Zero-Mathlib Lean 4.35.0, audited via `#print axioms` (`[propext, Classical.choice, Quot.sound]`). [SA1 all-k](lean/SAHierarchyExact.lean) · [Rook-Følner SA](lean/RookFolnerSA.lean) |
| `PrimeBaseSaturation.k5_base43_sub_four_fifths` and `SaturationEnergyGap.super_sqrt_saturation_all_k_ge_4` | Proves universal prime-base $p=k+1$ lifting $s_k((k+1)^t)\le (k-1)^t$, the first infinite sub-$N^{4/5}$ $k=5$ saturation bound $s_5(43^t)\le 20^t \approx N^{0.796483}$ ($20^5=3{,}200{,}000 < 3{,}418{,}801=43^4$), and super-$\sqrt{N}$ separation $s_k(N)/\sqrt{N}\to\infty$ for every $k\ge 4$. | 5-kernel verified + exact Python verifier (`lab/prime_base_saturation/`). [Prime-base](lean/PrimeBaseSaturation.lean) · [Super-sqrt](lean/SaturationEnergyGap.lean) · [Receipt](lab/three_pillars_audit/cache_pillar2_prime_saturation.json) |
| `Order64CommutatorStaircase.five_group_commutator_rigidity_staircase` | Kernel-proves the **5-group Order-64 Commutator Rigidity Staircase (`36,36,36,34,32`)** closing $H_4 = 32$ and $\mathrm{Twist}_2 = 34$ via 112,319-step Binary-Totalizer Lean LRAT. | 5-kernel verified + Zig/Safe Rust/C++20 (`lab/order64_staircase/`). [Staircase](lean/Order64CommutatorStaircase.lean) · [Axioms](lean/VerifyStaircaseAxioms.lean) |
| `AvoiderEnforcerOscillation.ae_k4_quadruple_parity_oscillation` | Proves universal all-$N,k$ Step-2 parity monotonicity, exact all-$N$ $k=3$, and quadruple $k=4$ parity oscillation ($10\text{--}15$ AF, $11\text{--}16$ EF) in zero-Mathlib Lean 4.35.0. | 5-kernel verified + Zig 0.17.0 (`26/26`) & C++20 $N=16$ AF DAG (`lab/maker_breaker_k4/`). [AE Oscillation](lean/AvoiderEnforcerOscillation.lean) |
| `SaturationK4.exact_s4_1_to_22` | Lean proves the exact values of $s_4(N)$ for $1\le N\le22$, upper witnesses for $23\le N\le46$ and a palindromic witness at $N=33$. The [general bounds](lean/SaturationK4Theory.lean) give $N\le\lvert S\rvert^2$ for $k\ge4$ and $2N\le3\lvert S\rvert^2-\lvert S\rvert$ for $k=3$. | [Lean declarations](lean/SaturationK4Exact.lean) · [Zig verification](lab/saturation_k4/README.md) checks 46 witnesses and all 30 CaDiCaL LRAT proofs for $4\le N\le33$. [Rust census](lab/saturation4_certificates/README.md) through $N=54$. |
| `Order64AbelianComplete.all_eleven_order64_abelian_exact` | Completes all **11/11 order-64 abelian 4-AP-free optima** in zero-Mathlib Lean 4.35.0 by adding kernel-verified `Order64TreeEngine` branch-and-bound certificates for $\mathbb{Z}_{64}=24$, $\mathbb{Z}_8\times\mathbb{Z}_8=28$, and $\mathbb{Z}_4\times\mathbb{Z}_{16}=26$. | `12/12` `leanchecker` DAG + independent `345/345` CaDiCaL 2.1.2 pure-RUP LRAT proofs (`464,086` adds, `0` RAT, `lab/order64_lrat/`). [Source](lean/Order64AbelianComplete.lean) · [Receipt](lab/three_pillars_audit/cache_pillar3_order64_complete.json) |
| `Lasserre3CyclicSOS.strict_L3_lt_L2_separation_Z13` and `lab/neon_spectral_sos/` (`46` theorems) | Proves the **first pure-kernel strict $L_3^+ < L_2^+$ separation** on $\mathbb{Z}_{13}$ ($4 \le L_3^+(\mathbb{Z}_{13}) \le 40001/10000 < 40859/10000 \le L_2^+(\mathbb{Z}_{13})$); companion 18-module 5-kernel `lab/neon_spectral_sos/` suite proves all-$N$ $L_2(H_3(N))\ge N^{2/3}/2$ ($\forall N\ge 1000$), exact cyclic $L_2(\mathbb{Z}_p)=\operatorname{cap}_3(\mathbb{Z}_p)$ ($5\le p\le 37$), first prime integrality gap at $p=41$ ($L_2(\mathbb{Z}_{41})\ge 10.293788 > 9$), interval $L_2(H_3(N))<0.400$ ($N=28,29$), and 0-axiom 3-AP Avoider–Enforcer parity paradox. | Safe Rust zero-float `i128` verifiers extend $L_3^+$ separation to $p=23,29$ (`lab/lasserre3_agl/`) and cross-check $L_2(\mathbb{Z}_p)$ (`lab/neon_spectral_sos/`); 5-kernel audit `six_kernel_audit.txt` (`46` theorems, `0` warnings). [Lasserre-3](lean/Lasserre3CyclicSOS.lean) · [Spectral SoS suite](lab/neon_spectral_sos/README.md) |
| `NonAbelianInfiniteAP4.dihedral_ap4_exact_all_n`, `Extraspecial3APEscape`, `NonAbelianOrder16Atlas`, and `NonAbelianOrder32Splitting` | Proves infinite non-abelian formulas $\alpha_4(D_{2n})=2\alpha_4(\mathbb{Z}_n)$ ($\forall n\ge 1$, $D_{64}=26$) and $\alpha_4(Q_{4n})=\alpha_4(\mathbb{Z}_{2n})+\alpha_4^{\mathrm{anti}}(\mathbb{Z}_{2n})$ ($\forall n\ge 2$, $Q_{64}=24$, `[propext, Quot.sound]` only), infinite extraspecial 2-group half-density escape $\alpha_3(E_d^\pm)\ge \lvert E_d^\pm\rvert/2$ ($\forall d\ge 1$), and complete order-16 (`14` groups, `42` values) & order-32 (`51` groups, $Q_{32}=8<9\le\alpha_3(A)$, $2.0\times$ quadruple 3-AP split) non-abelian atlases. | Cross-checked by Safe Rust (`14/14` groups, `91` non-isos, `42` values) and Zig 0.17.0 (`51/51` groups, `102` witnesses, `7` LRAT proofs + tamper rejection) in `lab/nonabelian_atlas/`. [Infinite AP4](lean/NonAbelianInfiniteAP4.lean) · [Extraspecial](lean/Extraspecial3APEscape.lean) · [Order 32](lean/NonAbelianOrder32Splitting.lean) |
| `ErdosSelfridgeKAP.erdos_selfridge_breaker_wins` and `MakerBreakerKAPMaster` | Proves the general $k$-AP Erdős–Selfridge Potential Theorem for all $k\ge 2, N\in\mathbb{N}$ (`[propext, Quot.sound]` only) and provides an independent balanced-Trie 4-AP Maker–Breaker master proof (`13/17`). | Cross-checked by Zig 0.17.0 (`21/21` checks, `lab/maker_breaker_k4/`). [General k-AP ES](lean/ErdosSelfridgeKAP.lean) · [4-AP Master](lean/MakerBreakerKAPMaster.lean) |

These files use Lean 4.35.0 and the standard library. The Heisenberg maxima are unconditional finite theorems. In the cyclic comparison, repeating a period removes the constant error in each interval inequality. At period 13 the cutoff-12 bound yields at most four occupied sites. Lean checks the period-19 witness directly. The asymptotic formula itself remains an open declaration. [Upstream statement and vacuity audit](#1-the-upstream-statement)

---

## 1. The upstream statement

At the audited upstream revision, both the proposed asymptotic equivalent and the order-of-magnitude answer take $k$ as an argument. Each is a function of the interval length once $k$ is fixed. [Pinned problem statement](https://github.com/google-deepmind/formal-conjectures/blob/b33be91e8e889f85f7de0506442871927212ab35/FormalConjectures/ErdosProblems/142.lean)

```lean
noncomputable abbrev r := Set.IsAPOfLengthFree.maxCard

def erdos_142.answer (k : ℕ) : ℕ → ℝ := sorry

@[category research open, question value, AMS 11]
theorem erdos_142 (k : ℕ) : (fun N => (r k N : ℝ)) ~[atTop] erdos_142.answer k := by
  sorry
```

Variants:

```lean
theorem erdos_142.variants.lower (k : ℕ) (hk : 1 < k) :
    (fun N => (r k N : ℝ)) =o[atTop] (fun N : ℕ => N / (N : ℝ).log) := by sorry

theorem erdos_142.variants.isTheta (k : ℕ) :
    (fun N => (r k N : ℝ)) =Θ[atTop] erdos_142.variants.isTheta.answer k := by sorry

theorem erdos_142.variants.three : (fun N => (r 3 N : ℝ)) ~[atTop] erdos_142.variants.three.answer := by sorry
```

---

## 2. The vacuity proof (`opus-dossier/lean/Opus142Vacuity.lean`)

The file copies the definitions verbatim (with attribution, Apache-2.0) into namespace `Opus142` and proves:

```lean
theorem erdos_142_with_tautological_answer (k : ℕ) :
    (fun N => (r k N : ℝ)) ~[atTop] (fun N => (r k N : ℝ)) :=
  IsEquivalent.refl

theorem erdos_142_exists_answer (k : ℕ) :
    ∃ f : ℕ → ℝ, (fun N => (r k N : ℝ)) ~[atTop] f :=
  ⟨_, IsEquivalent.refl⟩

theorem erdos_142_isTheta_with_tautological_answer (k : ℕ) :
    (fun N => (r k N : ℝ)) =Θ[atTop] (fun N => (r k N : ℝ)) :=
  Asymptotics.isTheta_refl _ _

theorem isAPOfLengthFree_zero (s : Set α) : IsAPOfLengthFree s 0 := by
  intro _ _ _
  exact zero_le_one
```

For each fixed $k$, substituting $r_k$ itself for the answer gives equivalence by reflexivity. The upstream project already excludes tautological answers by convention. The local formula grammar makes one possible restriction explicit and checkable. The earlier issue about an answer missing its $k$ parameter had already been corrected at the audited revision. [Opus provenance and prior reports](opus-dossier/DOSSIER_ROUND3.md) · [Pinned statement](https://github.com/google-deepmind/formal-conjectures/blob/b33be91e8e889f85f7de0506442871927212ab35/FormalConjectures/ErdosProblems/142.lean)

---

## 3. Interpretation of the upstream declarations

| ID | Class | Observation | Local treatment |
|---|---|---|---|
| F01 | bug | `erdos_142 (k : ℕ)` lacks `3 ≤ k`; k=0,1,2 degenerate | add `3 ≤ k` (or `2 < k`) |
| F02 | specification | Reflexivity accepts the tautological substitution at the level of types. The upstream convention requires an informative answer. | An explicit expression grammar |
| F03 | proved | The quotient characterization uses eventual nonvanishing. Eventual positivity of the extremal function transfers to every equivalent candidate. | [Proof in the real-valued model](seats/astra-formula-audit.md) |
| F04 | bug | `variants.isTheta` lacks `3 ≤ k` | add `3 ≤ k` |
| F05 | issue | `variants.lower` uses `1 < k`; main uses none | unify the hypothesis |
| F06 | issue | `answer` codomain `ℕ → ℝ`, not `ℝ≥0` | check/document |
| F07 | convention | The upstream natural-number progression predicate checks the cardinality of the generated set. For length at least two this excludes a zero step. | [Copied definition](opus-dossier/lean/Opus142Vacuity.lean) |
| F08 | issue | `formal_status: unformalized` versus `formalized: yes` in teorth YAML | document schema |

The upstream extremal function maximizes cardinality over subsets of $\{1,\ldots,N\}$. Its predicate `IsAPOfLengthWith` requires the set generated by the start and step to have cardinality exactly $k$. If $d=0$ and $k\ge2$, the generated set is a singleton, so the cardinality test fails. Over the natural numbers a nonzero step is positive. The local interval model imposes $d>0$ explicitly on $[0,N)$. Translating an interval by one preserves these progressions. [Upstream definitions as copied in the atlas](opus-dossier/lean/Opus142Vacuity.lean) · [Local interval model](lean/Erdos142Patched.lean)

---

## 4. The #3 status conflict

Teorth `data/problems.yaml` (fetched 2026-11-29):

```yaml
- number: "3"
  prize: "$5000"
  informal_status:
    state: "open"
  formal_status:
    state: "Lean"
    last_update: "2026-10-16"
    note: "Linked as the formal proof of erdos_3 in formal-conjectures (#6898). Not
      yet digested by a human reader, so the informal status remains open."
  status:
    state: "open (Lean)"
```

The distinction is epistemic: kernel-checked is not the same as human-digested. #142 should inherit it: a formal proof of a weaker statement is not a solution; a paper-only headline is not a kernel-checked theorem.

---

## 5. The OpenAI scope

- Paper: `r_k(N) ≤ C_k N exp(−c_k(log N)^{ε_k})` for all k≥3 (Theorem 1.1, 198 pp, 2026-09-23).
- Lean: `r_k(N) ≤ C N exp(−c(log log N)^{1+η})` (the selected theorem; `lean/docs/159.md` says the quantitative bound is outside the statement).
- The Lean proves a weaker bound; the paper's headline is paper-only; the k=3 exponent is not improved by the paper (authors' claim).
- For #142: the paper narrows k≥4 but does not give an asymptotic formula; do not cite the paper's `(log N)^{ε}` as kernel-checked.

---

## 6. The fix (P10)

The local proposal restricts the research question to $k\ge3$ and asks for a witness from an explicitly defined expression grammar. The adopted grammar is a modeling choice. Changing its constructors can change which functions qualify as answers. Its natural-number division, subtraction and logarithm all have specified semantics. In particular, the floor in $2^{\lfloor\log_2 N\rfloor}$ can change a ratio-one assertion. [Grammar and candidate](lean/Erdos142Patched.lean) · [Formal rounding counterexample](neon4-dossier/lean/Neon4Erdos142/PatchedGrammarRefutation.lean)

Eventual positivity of a candidate follows from equivalence and positivity of the extremal function. The local proof uses the singleton at length one, monotonicity in interval length, and the relative upper inequality with precision parameter two. It applies to every candidate for every $k\ge2$. [Proof and exact axiom dependencies](lab/out/lean_axioms.log)

---

## 7. Verification status

- The vacuity proof is checked by reading; the Lean file is in `opus-dossier/lean/`.
- It uses `IsEquivalent.refl`, `Asymptotics.isTheta_refl`, and `zero_le_one`; no `sorry`.
- It does not require Mathlib beyond the imported definitions; the copied definitions are from upstream (Apache-2.0).
- The upstream `142.lean` is not modified in this repo; the patch is a proposal.

## 8. The P10 artifact: `lean/Erdos142Patched.lean` (2026-11-29/30)

A standalone zero-Mathlib Lean 4.35.0 project (`lean/`) containing the patched statement:

- `APFreeList`, `r` (the extremal function on `[0, N)`, classical), `RelOne` (core-only `f/g → 1` for ℕ-valued functions: `∀ m ≥ 2, eventually (1−1/m)·g ≤ f ≤ (1+1/m)·g`), `Formula` grammar (`var, const, add, sub, mul, div, pow, log₂`) with `eval`, `candLogPow` (`N / log₂ᶜ N`), `class_nonempty`.
- **Kernel-checked theorems** (`lake build`, Lean 4.35.0, zero Mathlib):
  - `r_three_one : r 3 1 = 1`;
  - `relOne_refl : RelOne f f`;
  - `r_pos` proves positivity for $k\ge2$ on every nonempty interval.
  - `relOne_zero_iff` characterizes equivalence to the zero candidate exactly as eventual vanishing of the target.
  - `candidate_eventually_pos` proves eventual positivity of every equivalent candidate for $r_k$ when $k\ge2$.
- The general conjecture `erdos_142_patched` has one explicit admission. Its three-term specialization invokes that declaration. Both accordingly report `sorryAx`. The auxiliary lemmas above use only standard Lean axioms. [Source](lean/Erdos142Patched.lean) · [Declaration-by-declaration audit](lab/out/lean_axioms.log)

The local and upstream predicates make different choices at the smallest lengths. Locally an occupied site already supplies a one-term progression, so $r_1(N)=0$. At length zero even the empty list fails the local avoidance predicate. Upstream, the conclusion `l ≤ 1` makes every set admissible at these two lengths. The $k\ge3$ research question lies entirely within the shared nondegenerate range. [Formal boundary cases](lean/IntervalMaximum.lean) · [Upstream predicate](opus-dossier/lean/Opus142Vacuity.lean)

### Relation to Astra's `FormulaAudit` (dedupe)

Astra's seat report `seats/astra-formula-audit.md` (Mathlib, against the host formal-conjectures checkout) goes further on the class question and **supersedes part of P10's motivation**:

1. For both formulations, $0$ is equivalent to itself. In the natural-number model the zero candidate works exactly for eventually zero targets. For the actual extremal function, both models imply positivity of any equivalent candidate on all sufficiently large indices. At that point the ordinary quotient is defined. [Natural-number proof](lean/Erdos142Patched.lean) · [Real-valued proof](lab/sparse_formal/FormulaAudit.lean)
2. **A countable grammar can always be escaped**: for every enumerated family `(g_j)` of real sequences there is a `{1,2}`-valued sequence asymptotically incomparable to every member (kernel-checked diagonalization). So "explicit formula" is inherently language-dependent; the grammar must be *chosen*, not derived.
3. For every fixed real $A$ and every $C>0$, published upper bounds imply $r_3(N)/(C N/(\log N)^A)\to0$. This excludes this whole family of candidate formulas. Identifying an asymptotic equivalent, including the additive precision of its logarithmic deficit, remains open. [Estimates and proof scope](seats/astra-formula-audit.md)
4. **Defect precision**: `N·exp(−E)` is ratio-1 for `r` if and only if `D_k(N) − E_k(N) → 0` with *additive* `o(1)`; an `O(1)` error leaves a constant factor (kernel-checked, with the `D≡1, E≡0` counterexample).

The `3 ≤ k` hypothesis is (as of this artifact) present only here; the upstream template and Astra's grammar file do not add it. Proposed upstream patch: `hk : 3 ≤ k` + a chosen grammar + the Astra positivity observation.

## Maximal sets on integer intervals

**Proof-checked.** For $k\ge4$, adjoining a missing point to a maximal $k$-progression-free set completes a progression. Two terms on one side of that point give $x=2u-v$. Counting representations by parity yields $N\le s(s-1)+1$ for odd $s$, where $N$ is the interval length and $s$ the set size. A three-term counterexample identifies the role of the hypothesis on $k$. The seven declarations have a kernel replay and individual axiom reports. [Statement, assumptions and replay](lab/saturation_endpoints/README.md)

## The four-term density at cutoff 22

**Proof-checked implication.** For any rational density satisfying the atlas limit specification, `Erdos142Patched.CertificateGap.four22_density_bracket` derives $11/27\le\beta_4(22)\le23/55$ from the finite upper inequality $55\,\#1(w)\le23|w|+318$ for every admissible word $w$. The proof checks all prefixes of the period-27 lower witness. The theorem `four22_bracket_arithmetic` checks the exact width $16/1485$ and the improvement $1/2365$ over the previous upper bound. The separate computer programs supply the upper-inequality hypothesis. [Lean declarations](lean/CertificateGap.lean) · [Full certificate replay](lab/cutoff22-23-55/README.md)

## December 1 formal and computational results

**proof-checked.** The period-78 construction attains a prefix lower bound at each length. An all-word upper inequality at the same slope gives the actual limiting density $16/39$. A separate block induction covers finite words ending inside either the initial or a repeating block. The published compact binary certificate establishes its numerical premises by native replay. [Lower construction and limit transfer](lab/cutoff22-lower/Period78.lean) · [Block induction](lab/cutoff22-future/BlockInduction.lean) · [Complete replay](lab/cutoff22-future/README.md)

**proof-checked.** `Cutoff22Compression.step_compress` proves that a legal extension of a full history induces the same compressed state as extending its 44 recent occupancy bits and 22 forbidden endpoint flags. `identical_continuations` lifts that equality to a sequence of jumps with the same final score. The independent coordinate reader has a corresponding state transition. Kernel verification of the binary parser and complete native traversal remains open. [Compression theorems](lab/cutoff22-future/Compression.lean)

**proof-checked.** A single upper inequality at cutoff 23 implies the exact density $11/27$ at every cutoff from 23 through 26. The periodic lower bound, the minimum additive constant 166 at slope $11/27$ for all cutoffs at least 23, and the first failing length 82 of the period-27 construction at cutoff 27 have Lean proofs. [Plateau declarations](lean/Cutoff23Plateau.lean) · [Finite upper evidence](lab/cutoff23-26/README.md)

**proof-checked.** At every length, including zero, the formal-conjectures three-term interval extremal function equals Mathlib’s `rothNumberNat`. This identifies the endpoints of an earlier sandwich. [Declaration and replay](docs/research/HISTORICAL_REPLAY.md)

**computer-assisted.** For the older $23/55$ certificate the native Lean reader checked every transition in the original binary dump. The kernel proves the deduction from the transition conditions. [Run and axiom reports](lab/cutoff22-23-55/README.md)

**derived.** A fixed adjacent ratio has limit inferior zero and obeys a shrinking bound on a set of positive upper density. Lean proves the fixed-index statement from the two explicit analytic estimates on $r_3$ and $r_{4097}$. [Published hypotheses and formal theorem](lab/fixed_index_density/README.md)
