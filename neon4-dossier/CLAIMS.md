# CLAIMS.md — Audited Epistemic Claims Ledger (`neon4-dossier`)

**Author:** Alexander Stephen Donahue (`Independent Researcher, Spokane, WA, USA`, ORCID `0009-0006-8168-9648`, lab handle `0thernes`)  
**Standard:** Build Standard v1.2.0 (`B04`, `B05`, `B06`, `B41`, `B42`) & Defensible Independent AI Research Playbook v1.3  
**Grand Conjecture Status:** Erdős Problem #142 remains **OPEN** (`0` grand Mega-Atlas problems retired). **Not peer reviewed.**

---

## Epistemic Class Legend (Playbook v1.3)
- **(A)** Open literature questions answered
- **(B)** New proved theorems / machine-checked original results
- **(C)** Bounded / finite-range / exact computational results & reduction theorems (`REDUCTION_ONLY`)
- **(D)** Refutations / formal red-team counterexamples / sibling & upstream error corrections
- **(E)** Known structural results independently formalized in zero-Mathlib Lean 4.35.0
- **(F)** Verification infrastructure / negative tests / differential oracles

---

## Claims Ledger

| Claim ID | Class | Precise Claim | Evidence / Artifact | Exact vs Numerical | What Would Falsify It (`B42`) |
|---|---|---|---|---|---|
| **C01** | **(B)/(E)** | For all $N \in \mathbb{N}$ and every inclusion-maximal 3-AP-free $A \subseteq [0, N)$, $2N \le 2|A| + 3|A|(|A|-1)$; moreover `s_3(16) = 4` (tight via `[5, 6, 9, 10]`). | Lean 4.35.0 `Neon4Erdos142.saturation_quadratic_bound`, `exact_s3_16_eq_4` (`lake build` + `leanchecker` exit 0); `verify_all_probes.py` $2^N$ brute force | **EXACT** (Lean kernel + brute force) | A maximal 3-AP-free subset of `[0, 16)` of size $\le 3$ (impossible by kernel proof). |
| **C02** | **(D)** | Unconstrained `∃ f : Nat → Nat, AsympEquiv (r k) (f k)` (mirroring `FormalConjectures/142.lean`) is tautologically provable in 1 line (`f := r`). | Lean 4.35.0 `FormalAudit.tautology_exploit_unconstrained_asymptotic` (`[propext, Quot.sound]`) | **EXACT** (Lean kernel) | Upstream adding a syntactic/complexity predicate (e.g., $\mathcal{F}_1$ or $\mathcal{F}_3$) to `erdos_142.answer`. |
| **C03** | **(D)** | `OAI.Erdos3.APFree` and `FormalConjectures.Set.IsAPOfLengthFree` agree for all $k \ge 2$ (`0` axioms!) and diverge at $k \in \{0, 1\}$. | Lean 4.35.0 `oai_eq_fc_of_ge_two`, `oai_vs_fc_diverge_k0`, `oai_vs_fc_diverge_k1` | **EXACT** (Lean kernel) | Disagreement at some $k \ge 2$ or agreement at $k=0, 1$ (impossible by kernel proof). |
| **C04** | **(D)** | `FormalConjectures/142.lean` tags `erdos_142.variants.lower` ($r_k(N) = o(N/\log N)$, $k>1$) as `open` despite `3.lean` accepting `openai/math`'s stronger `QuantitativeDensityTheorem` ($\exp(-c(\log\log N)^{1+\eta})$). | Primary-source inspection of `142.lean`, `3.lean`, and `openai/math/Model.lean` | **EXACT** (source audit) | Upstream PR re-tagging `erdos_142.variants.lower` as `solved` or retracting `openai/math` from `3.lean`. |
| **C05** | **(E)** | Carry-free supermultiplicative product: for all $k \ge 3, m \ge 1, v \ge 1$, $A + 2mB \subseteq [0, 2mv)$ is $k$-AP-free of size $|A|\cdot|B|$; plus subadditivity, monotonicity, 1-Lipschitz. | Lean 4.35.0 `Core.carryFree_product_valid`, `validSubset_split_subadditive`, `validSubset_lipschitz_one` (0 `Classical.choice` on product & subadditivity) | **EXACT** (Lean kernel) | A counterexample pair $(A, B)$ with $A+2mB$ containing a $k$-AP (impossible by kernel proof). |
| **C06** | **(C)** | `REDUCTION_ONLY`: Exact `Nat` dyadic telescoping identity, pigeonhole adjacent-ratio min-factor lemma, and monotone dense-grid squeeze theorem; plus `C_3` blocking all of `[0, 27)`. | Lean 4.35.0 `Reductions.lean` & `ExactWitnesses.cantorCrystal14_blocks_all_27` (`[propext, Quot.sound]`) | **EXACT** (Lean kernel) | Any failure of `leanchecker` or invalid `NonVacuity` witness. |
| **C07** | **(C)** | Exact saturation numbers $s_3(1..36)$ (with $s_3(16)=4$, $s_3(36)=8$ 100% center-localized), $s_4(1..22)$, and zero holes in the maximal 3-AP-free size spectrum for $N \le 25$. | `lab/probe_opposite_duals.py` (`P1A`) + `verify_all_probes.py` $2^N$ differential oracle (`N=1..16`) & witness checks (`N=1..36`) | **EXACT** (integer) | Finding a valid maximal 3-AP-free set strictly smaller than $s_3(N)$ or a hole at $N \le 25$. |
| **C08** | **(C)/(D)** | Cyclic $\mathbb{Z}/N\mathbb{Z}$ `Def A` ($d \neq 0$) vs `Def B` (3 distinct elements) disagree at 12 of 17 even $N \le 34$, and `Def B` suffers 8 non-monotonic drops up to $N=34$ (including $14\to 15$: $6\to 4$). | Lean `cyclic_defA_vs_defB_diverge_mod2` + `P1B` + `verify_all_probes.py` | **EXACT** (Lean + integer) | Valid cyclic witness exceeding computed optimum. |
| **C09** | **(C)** | Certified Affine-$L$-Cut LP dual upper bounds at $N=40$ ($r_3(40)=15$) are non-monotonic in $L$: $L\in\{3,4,5\} \mapsto 26.67$, $L=9 \mapsto 22.67$, $L=14 \mapsto 24.00$. | `P1D` with exact `Fraction` dual feasibility check (`dual_obj >= r3(N)` enforced) | **EXACT** (`Fraction` dual certificates) | A dual-feasible vector violating `A^T y + z >= 1`. |
| **C10** | **(C)** | Exact partition function $Z_N(z)$ ($N=1..24$) is 100% log-concave & unimodal (`0` failures), non-real-rooted, with complex Lee-Yang zeros approaching $\mathbb{R}_{>0}$ (`min_dist` $0.397 \to 0.153$). | `P2A` + `verify_all_probes.py` $2^N$ brute force (`N=1..16`); roots tagged `numerical_approximation` | **EXACT** coeffs; **numerical_approximation** roots/Cv | Mismatch in $c_{N,j}$ against $2^N$ enumeration. |
| **C11** | **(C)** | Extremizer space $\mathcal{E}_3(N)$ ($N=1..38$) breathes between crystals (deg 1–2) and glassy plateaus (deg up to 232), shatters into up to 15 disconnected 2-swap basins ($N=29$), exhibits exact Overlap Gaps (`{9,10}` at $N=31$, `{5,6,7}` at $N=37$), and packs outer quartiles up to $1.80\times$ center ($N=36$). | `P2B` + `verify_all_probes.py` brute force (`N=1..16`) | **EXACT** (integer / `Fraction`) | Finding a valid 2-swap path bridging disconnected basins or an extremizer pair inside a forbidden overlap band. |
| **C12** | **(C)** | Pre-asymptotic spectral inversion (`N ∈ {14,20,26,32,36,38}`): true extremizers have lower additive energy $E(A)/|A|^3$ (-6.6% to -17.2%), higher doubling $K(A)$ (+22% to +25%), and lower max non-DC Fourier bias (-18% to -23%) on $\mathbb{Z}/(2N+1)\mathbb{Z}$ than same-size random subsets. | `P2C` (`E_norm`, `K` exact; DFT/Gowers tagged `numerical_approximation`) | **EXACT** $E(A), K(A)$; **numerical_approximation** DFT/$U^2, U^3$ | Computing opposite inequality direction on the same $\mathcal{E}_3(N)$ vs uniform random ensemble. |
| **C13** | **(C)** | Exact Sprague-Grundy Nimbers $\mathcal{G}_3(1..21)$ have 15 P-positions (center-play mirror poisoning), follow $\mathcal{G}_3(2m)=\mathcal{G}_3(2m+1)$ for 8 pairs, then shatter at $N=17$ ($\mathcal{G}_3(17)=2$); Maker-Breaker ladder is $N_{\text{MB}}^{(1)}=5 < W(3,2)=9 < N_{\text{MB}}^{(2)}=10 < 17$ ($2r_3<N$). | `P2D` + independent un-symmetrized brute-force verifier (`N=1..11`) | **EXACT** (integer minimax) | Any counter-strategy refuting a claimed P/N outcome or opening move. |
| **C14** | **(D)/(C)** | Exact Salem–Spencer base-3 $\limsup$ is $2^{\log_3 2}\approx 1.54856265$ at $(3^{j+1}+1)/2$ (16.60% above Opus `E6`'s `1.29152`); exact integer Behrend spheres first beat Salem–Spencer at $(d,m)=(11,14)$, $N = 27^{11} \approx 5.56\times 10^{15}$ ($9{,}194{,}279{,}765 > 2^{33}$, fixing Opus `E8`'s $m=2$ artifact); Behrend/EHPS dimension jumps damp as $O(1/\sqrt{\log N})$. | `P3A`–`P3C` (exact Kronecker integer polynomial pow) + independent `dict`-DP cross-check in `verify_all_probes.py` | **EXACT** integer counts; **analytic** asymptotic damping | A smaller $(d, m)$ pair whose exact Behrend sphere exceeds $S((2m-1)^d)$, or a DP count mismatch at $(11, 14)$. |
| **C15** | **(F)** | Negative tamper verification: both the Lean 4.35.0 kernel (`NegativeTamperTest.lean`, exit 1) and Python verifier (`verify_all_probes.py`) reject deliberately false claims. | Live runs recorded below | **EXACT** | Tamper test exiting with code `0`. |

---

## Verbatim Lean 4.35.0 `#print axioms` Output (`VerifyAxioms.lean`)

Executed live on `leanprover/lean4:v4.35.0` (`lake build` exit `0`, `leanchecker Neon4Erdos142` exit `0`, `NegativeTamperTest.lean` exit `1`):

```text
'Neon4Erdos142.validSubset_split_subadditive' depends on axioms: [propext, Quot.sound]
'Neon4Erdos142.validSubset_lipschitz_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'Neon4Erdos142.carryFree_product_valid' depends on axioms: [propext, Quot.sound]
'Neon4Erdos142.saturation_quadratic_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Neon4Erdos142.saturation_16_ge_4' depends on axioms: [propext, Classical.choice, Quot.sound]
'Neon4Erdos142.tautology_exploit_unconstrained_asymptotic' depends on axioms: [propext, Quot.sound]
'Neon4Erdos142.oai_eq_fc_of_ge_two' does not depend on any axioms
'Neon4Erdos142.oai_vs_fc_diverge_k0' depends on axioms: [propext, Quot.sound]
'Neon4Erdos142.oai_vs_fc_diverge_k1' depends on axioms: [propext, Quot.sound]
'Neon4Erdos142.cyclic_defA_vs_defB_diverge_mod2' depends on axioms: [propext, Quot.sound]
'Neon4Erdos142.dyadic_telescoping_identity' depends on axioms: [propext, Quot.sound]
'Neon4Erdos142.pigeonhole_adjacent_ratio' depends on axioms: [propext, Quot.sound]
'Neon4Erdos142.monotone_grid_squeeze' depends on axioms: [propext, Quot.sound]
'Neon4Erdos142.exact_s3_16_eq_4' depends on axioms: [propext, Classical.choice, Quot.sound]
'Neon4Erdos142.cantorCrystal14_valid' depends on axioms: [propext, Quot.sound]
'Neon4Erdos142.cantorCrystal14_blocks_all_27' depends on axioms: [propext, Quot.sound]
'Neon4Erdos142.carryFree_cantor_squared' depends on axioms: [propext, Quot.sound]
```

**Audit result:** **0 `sorryAx`**, **0 `Lean.ofReduceBool`**, **0 `Lean.trustCompiler`**, **0 custom axioms**, **13/17 theorems completely free of `Classical.choice`** (`1` uses zero axioms; `12` strictly `[propext, Quot.sound]`).
