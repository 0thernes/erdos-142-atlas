/-
INCOMPLETE DRAFT — not a certified theorem, not a solution of Erdős #142.
Erdős #142 remains OPEN. The `sorry` proofs in this file are unproved holes.
This scratch_elab copy is a duplicate draft of `../FV142Variants.lean`.

AI-assisted working document, not peer-reviewed.
Prepared for the user by claude-opus-5-5 (workflow 2, formal-variants researcher FV), 2026-11-30 PT.

FV142Variants.lean : non-vacuous formal variants of Erdős #142 (note 25 §3; E142-SP-04, SP-07).

Builds on FV142BridgeB.lean (formal-conjectures definitions copied there from
google-deepmind/formal-conjectures @ d0fda09; `r_k = maxCard k`, ground set {1,…,N},
non-triviality via "exactly k distinct elements"). Compile FV142BridgeB.lean to an .olean first.

Design rules (note 25 §3):
* No `answer := sorry` slot. Every variant is either an answer-free proposition about `r_k`
  (a limit exists, a window holds, a ratio tends to 0, a doubling ratio tends to 2) or a
  NEGATED statement on the Erdős #765 model (`¬ r_k ~ f` for an explicit family `f`).
  `IsEquivalent.refl` therefore cannot close any of them.
* Variants are `def … : Prop` (open questions: neither proved nor disproved here).
* Known results are `theorem`s whose proofs are `sorry` = UNPROVED HERE; each docstring names
  the literature result and its status. A `sorry` never means "open".
* Junk values: Lean has `Real.log 0 = 0` and `x / 0 = 0`. For `k ≥ 3` and `N ≥ 3`,
  `1 ≤ r_k(N) < N`, so `log (N / r_k N) > 0` and the defect is honest; the degenerate cases
  `k ≤ 2` (r = N or 1) give junk-but-harmless values and are excluded by hypotheses `3 ≤ k`.
-/
import Mathlib
import FV142BridgeB

open Filter Topology Asymptotics

namespace FV142V

open FV142B

/-- `r_k(N)`: formal-conjectures `Set.IsAPOfLengthFree.maxCard k N`. -/
noncomputable abbrev r (k N : ℕ) : ℕ := maxCard k N

/-! ## 0. The vacuity of the current headline statement (for contrast) -/

/-- formal-conjectures `erdos_142` with `answer k := r k` is `IsEquivalent.refl`: the headline
statement is closed by a tautological answer (acknowledged in FC CONTRIBUTING.md and PR #5810). -/
theorem erdos_142_tautological (k : ℕ) :
    ∃ f : ℕ → ℝ, (fun N => (r k N : ℝ)) ~[atTop] f :=
  ⟨_, IsEquivalent.refl⟩

/-! ## 1. The defect and the exponent of saving -/

/-- Defect `G_k(N) = log (N / r_k(N))` (natural log), so `r_k(N) = N · exp(-G_k(N))`. -/
noncomputable def G (k N : ℕ) : ℝ := Real.log ((N : ℝ) / r k N)

/-- Exponent of saving of an arbitrary positive sequence `f`:
`λ_f(N) = log log (N / f N) / log log N`. -/
noncomputable def lamOf (f : ℕ → ℝ) (N : ℕ) : ℝ :=
  Real.log (Real.log ((N : ℝ) / f N)) / Real.log (Real.log N)

/-- `λ_k(N) = log G_k(N) / log log N`. -/
noncomputable def lam (k N : ℕ) : ℝ := lamOf (fun M => (r k M : ℝ)) N

/-- "`θ` exists" for an arbitrary sequence. -/
def ThetaExistsFor (f : ℕ → ℝ) : Prop := ∃ θ : ℝ, Tendsto (lamOf f) atTop (𝓝 θ)

/-- **(V1) θ_k exists.** The limit `θ_k = lim log G_k(N) / log log N` exists, where
`G_k(N) = log(N / r_k(N))`. Informal: the exponent of the saving in `r_k(N) = N exp(-G_k(N))`
converges. Open for every `k ≥ 3` (note 08a level H3). Answer-free: the trivial answer cannot
close it; it can fail (see `oscillatingModel_not_thetaExists`). -/
def ThetaExists (k : ℕ) : Prop := ThetaExistsFor (fun M => (r k M : ℝ))

/-! ## 2. Liminf / limsup windows (ε-form, avoiding `Filter.liminf` junk on unbounded data) -/

/-- `liminf_N λ_k(N) ≥ a`. -/
def LiminfLamGe (k : ℕ) (a : ℝ) : Prop := ∀ ε > 0, ∀ᶠ N in atTop, a - ε ≤ lam k N

/-- `limsup_N λ_k(N) ≤ b`. -/
def LimsupLamLe (k : ℕ) (b : ℝ) : Prop := ∀ ε > 0, ∀ᶠ N in atTop, lam k N ≤ b + ε

/-- **(V2) Window** `a ≤ liminf λ_k ≤ limsup λ_k ≤ b`. -/
def LamWindow (k : ℕ) (a b : ℝ) : Prop := LiminfLamGe k a ∧ LimsupLamLe k b

/-- **(V2a) Refereed window for k = 3: [1/12, 1/2].** Lower end: Kelley–Meka (FOCS 2023;
Bloom–Sisask exposition, Essential Number Theory 2023, exponent 1/12). Upper end: Behrend
(1946), r_3(N) ≥ N exp(-C √log N). KNOWN; UNPROVED HERE (Kelley–Meka is not in Mathlib; the
upper end is reachable from Mathlib `Behrend.roth_lower_bound` plus a bridge
`rothNumberNat N = maxCard 3 N` that is not written). -/
theorem window_three_refereed : LamWindow 3 (1 / 12) (1 / 2) := by
  sorry

/-- Raghavan's bound as a hypothesis (arXiv:2603.27045v3 Thm 1.4, unrefereed):
`r_3(N) ≤ N exp(-c (log N / log log N)^(1/6))` eventually. -/
def RaghavanBound : Prop :=
  ∃ c > (0 : ℝ), ∀ᶠ N in atTop,
    (r 3 N : ℝ) ≤ N * Real.exp (-c * (Real.log N / Real.log (Real.log N)) ^ ((1 : ℝ) / 6))

/-- **(V2b) Window [1/6, 1/2] for k = 3, conditional on Raghavan.** The (log log N)^(-1/6) loss
does not move the exponent. UNPROVED HERE (elementary given the hypothesis and Behrend). -/
theorem window_three_of_raghavan (h : RaghavanBound) : LamWindow 3 (1 / 6) (1 / 2) := by
  sorry

/-- **(V2c) Rankin / O'Bryant upper end for general k:** `limsup λ_k ≤ 1/⌈log₂ k⌉`
(O'Bryant, EJC 18 (2011) P59). KNOWN; UNPROVED HERE. -/
theorem limsup_rankin (k : ℕ) (hk : 3 ≤ k) :
    LimsupLamLe k (1 / (Nat.clog 2 k : ℝ)) := by
  sorry

/-! ## 3. Erdős's [Er80] ratio question and its weak forms -/

/-- `r_k(N) / r_{k+1}(N) → 0`. -/
def RatioToZero (k : ℕ) : Prop :=
  Tendsto (fun N => (r k N : ℝ) / r (k + 1) N) atTop (𝓝 0)

/-- **(V3a) [Er80] as asked:** for some `k ≥ 3`, `r_k / r_{k+1} → 0`. OPEN. -/
def Er80Some : Prop := ∃ k ≥ 3, RatioToZero k

/-- **(V3b) Strong form:** for every `k ≥ 3`, `r_k / r_{k+1} → 0`. OPEN. -/
def Er80All : Prop := ∀ k ≥ 3, RatioToZero k

/-- `liminf_N r_j(N) / r_{j+1}(N) = 0`. -/
def LiminfRatioZero (j : ℕ) : Prop := ∀ ε > 0, ∃ᶠ N in atTop, (r j N : ℝ) ≤ ε * r (j + 1) N

/-- **(V3c) Weak form with an explicit range:** some `j ∈ [3, J]` has liminf ratio 0. -/
def WeakRatioUpTo (J : ℕ) : Prop := ∃ j, 3 ≤ j ∧ j ≤ J ∧ LiminfRatioZero j

/-- **(V3d) Weak form, unbounded:** infinitely many `j` have liminf ratio 0. OPEN
(follows from OpenAI Theorem 1.1, which is paper-only; note 91 SP-05 (iii)). -/
def WeakRatioInfinitelyOften : Prop := ∀ K, ∃ j ≥ K, LiminfRatioZero j

/-- (V3c) with `J = 4096`: refereed inputs only (Kelley–Meka exponent 1/12 against
O'Bryant's exponent 1/13 for `k = 4097`). Derived in the dossier (08a Q2; V_meaning-logic),
unrefereed as an argument. UNPROVED HERE. With Bloom–Sisask 1/9 (preprint) `J = 512`; with
Raghavan (preprint) `J = 64`. -/
theorem weakRatio_4096 : WeakRatioUpTo 4096 := by
  sorry

/-! ## 4. Regular variation and its density forms -/

/-- **(V4a) Doubling regular variation:** `r_k(2N) / r_k(N) → 2`. OPEN. -/
def RegVarDoubling (k : ℕ) : Prop :=
  Tendsto (fun N => (r k (2 * N) : ℝ) / r k N) atTop (𝓝 2)

/-- **(V4b) Full regular variation of index 1:** `r_k(⌊tN⌋) / r_k(N) → t` for every `t > 0`.
Equivalent to (V4a) given subadditivity and monotonicity (dossier C18; derived, unrefereed). -/
def RegVarFull (k : ℕ) : Prop :=
  ∀ t : ℝ, 0 < t → Tendsto (fun N : ℕ => (r k ⌊t * N⌋₊ : ℝ) / r k N) atTop (𝓝 t)

/-- A doubling scale `N` is `ε`-bad if `r_k(2N) < (2 - ε) r_k(N)`. -/
def BadDoubling (k : ℕ) (ε : ℝ) (N : ℕ) : Prop := (r k (2 * N) : ℝ) < (2 - ε) * r k N

/-- Partial logarithmic density `(Σ_{N ≤ X, P N} 1/N) / log X`. -/
noncomputable def logDensityPartial (P : ℕ → Prop) (X : ℕ) : ℝ := by
  classical
  exact (∑ N ∈ (Finset.Icc 1 X).filter P, (1 : ℝ) / N) / Real.log X

/-- Partial natural density `#{N ≤ X : P N} / X`. -/
noncomputable def natDensityPartial (P : ℕ → Prop) (X : ℕ) : ℝ := by
  classical
  exact (((Finset.Icc 1 X).filter P).card : ℝ) / X

/-- **(V4c) Weak form:** for every `ε > 0` the `ε`-bad doubling scales have logarithmic density 0.
Derived in the dossier (V_meaning-logic P4; note 22), unrefereed. Statement only. -/
def RegVarLogDensity (k : ℕ) : Prop :=
  ∀ ε > 0, Tendsto (logDensityPartial (BadDoubling k ε)) atTop (𝓝 0)

/-- **(V4d)** Natural density 0 of the `ε`-bad doubling scales, for every `ε > 0`.
Equivalent to (V4a) (note 22, derived, unrefereed). OPEN. -/
def RegVarNatDensity (k : ℕ) : Prop :=
  ∀ ε > 0, Tendsto (natDensityPartial (BadDoubling k ε)) atTop (𝓝 0)

/-! ## 5. Negated variants on the Erdős #765 model ("no formula of type X") -/

/-- **(V5a)** `r_k` is not asymptotic to any power law `c N^α`. -/
def NoPowerLaw (k : ℕ) : Prop :=
  ∀ c α : ℝ, 0 < c → ¬ (fun N => (r k N : ℝ)) ~[atTop] (fun N : ℕ => c * (N : ℝ) ^ α)

/-- **(V5b)** `r_k` is not asymptotic to any polylogarithmic saving `c N / (log N)^A`. -/
def NoPolylog (k : ℕ) : Prop :=
  ∀ c A : ℝ, 0 < c → ¬ (fun N => (r k N : ℝ)) ~[atTop] (fun N : ℕ => c * N / Real.log N ^ A)

/-- **(V5c)** `r_k` is not asymptotic to `a N exp(-c (log N)^θ)` for any `a > 0`, `c`. -/
def NoStretchedExp (k : ℕ) (θ : ℝ) : Prop :=
  ∀ a c : ℝ, 0 < a →
    ¬ (fun N => (r k N : ℝ)) ~[atTop] (fun N : ℕ => a * N * Real.exp (-c * Real.log N ^ θ))

/-- (V5a) for k = 3: Behrend (α < 1), Roth (α = 1), `r ≤ N` (α > 1). KNOWN; UNPROVED HERE
(Mathlib has `Behrend.roth_lower_bound` and `rothNumberNat_isLittleO_id`; the bridge
`rothNumberNat = maxCard 3` is not written). -/
theorem three_noPowerLaw : NoPowerLaw 3 := by
  sorry

/-- (V5b) for k = 3: Kelley–Meka. KNOWN; UNPROVED HERE. For `k ≥ 4` it follows from OpenAI's
Lean bound (kernel-checked per third parties) via FV142BridgeB-style analysis. -/
theorem three_noPolylog : NoPolylog 3 := by
  sorry

/-- (V5c) for k = 3 outside the refereed window: `θ < 1/12` (Kelley–Meka) or `θ > 1/2`
(Behrend). KNOWN; UNPROVED HERE. -/
theorem three_noStretchedExp_outside (θ : ℝ) (hθ : θ < 1 / 12 ∨ 1 / 2 < θ) :
    NoStretchedExp 3 θ := by
  sorry

/-- A finite-parameter class of candidate formulas (note 08a Q3, option 3):
`f(N) = a N exp(-c (log N)^θ (log log N)^b)` with `a > 0`. -/
def ParamClass : Set (ℕ → ℝ) :=
  {f | ∃ a c θ b : ℝ, 0 < a ∧
    f = fun N : ℕ => a * N * Real.exp (-c * Real.log N ^ θ * Real.log (Real.log N) ^ b)}

/-- `r_k` has an asymptotic formula inside a fixed class `F`. -/
def AsymptoticInClass (F : Set (ℕ → ℝ)) (k : ℕ) : Prop :=
  ∃ f ∈ F, (fun N => (r k N : ℝ)) ~[atTop] f

/-- **(V5d) #142 inside the parametric class.** OPEN, either way. -/
def Erdos142Param (k : ℕ) : Prop := AsymptoticInClass ParamClass k

/-- **(V5e) Negative #142 relative to the parametric class (#765 model).** OPEN. A proof would
be a "corrective" answer that the current `answer`-slot formalism cannot express. -/
def Erdos142ParamNeg (k : ℕ) : Prop := ¬ AsymptoticInClass ParamClass k

/-! ## 6. The precision ladder (within the stretched-exponential family) -/

/-- Rung 2: `G_k(N) / (log N)^θ → c` for some `c > 0`, `θ`. -/
def LadderConstant (k : ℕ) : Prop :=
  ∃ c θ : ℝ, 0 < c ∧ Tendsto (fun N => G k N / Real.log N ^ θ) atTop (𝓝 c)

/-- Rung 3 (order of magnitude inside the family): `G_k(N) = c (log N)^θ + O(1)`,
i.e. `r_k ≍ N exp(-c (log N)^θ)`. -/
def LadderBoundedFactor (k : ℕ) : Prop :=
  ∃ c θ : ℝ, 0 < c ∧ (fun N => G k N - c * Real.log N ^ θ) =O[atTop] (fun _ => (1 : ℝ))

/-- Rung 4 (asymptotic formula inside the family): `G_k(N) = c (log N)^θ + o(1)`,
i.e. `r_k ~ N exp(-c (log N)^θ)`. -/
def LadderRelative (k : ℕ) : Prop :=
  ∃ c θ : ℝ, 0 < c ∧ Tendsto (fun N => G k N - c * Real.log N ^ θ) atTop (𝓝 0)

/-! ## 7. Witness pairs: the shapes are satisfiable and refutable -/

/-- `ParamClass` shape is satisfiable: `N ↦ N` is in the class (a = 1, c = 0). -/
theorem paramClass_witness_true : ∃ f ∈ ParamClass, (fun N : ℕ => (N : ℝ)) ~[atTop] f := by
  refine ⟨fun N : ℕ => (N : ℝ), ⟨1, 0, 0, 0, one_pos, ?_⟩, IsEquivalent.refl⟩
  funext N
  simp

/-- `ParamClass` shape is refutable: the zero sequence is asymptotic to no member. -/
theorem paramClass_witness_false : ¬ ∃ f ∈ ParamClass, (fun _ : ℕ => (0 : ℝ)) ~[atTop] f := by
  rintro ⟨f, ⟨a, c, θ, b, ha, rfl⟩, hf⟩
  have h1 := hf.isLittleO.neg_left
  have h2 : (fun N : ℕ => a * N * Real.exp (-c * Real.log N ^ θ * Real.log (Real.log N) ^ b))
      =o[atTop] (fun N : ℕ => a * N * Real.exp (-c * Real.log N ^ θ * Real.log (Real.log N) ^ b)) := by
    simpa using h1
  refine Asymptotics.isLittleO_irrefl ?_ h2
  refine Filter.Eventually.frequently ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  exact (mul_pos (mul_pos ha hN') (Real.exp_pos _)).ne'

/-- `θ` exists for the Behrend-shaped model `N / exp(√ log N)` (θ = 1/2). -/
theorem behrendModel_thetaExists :
    ThetaExistsFor (fun N : ℕ => (N : ℝ) / Real.exp (Real.sqrt (Real.log N))) := by
  refine ⟨1 / 2, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [eventually_ge_atTop 3] with N hN
  have hN' : (0 : ℝ) < N := by positivity
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog1 : 1 < Real.log N := by
    rw [Real.lt_log_iff_exp_lt hN']
    have := Real.exp_one_lt_d9
    linarith
  have hll : 0 < Real.log (Real.log N) := Real.log_pos hlog1
  have h1 : (N : ℝ) / ((N : ℝ) / Real.exp (Real.sqrt (Real.log N))) =
      Real.exp (Real.sqrt (Real.log N)) := by
    field_simp
  show 1 / 2 = Real.log (Real.log ((N : ℝ) / ((N : ℝ) / Real.exp (Real.sqrt (Real.log N))))) /
    Real.log (Real.log N)
  rw [h1, Real.log_exp, Real.log_sqrt (by linarith)]
  field_simp

theorem lamOf_congr {f g : ℕ → ℝ} {N : ℕ} (h : f N = g N) : lamOf f N = lamOf g N := by
  unfold lamOf
  rw [h]

/-- For the model `N / exp((log N)^θ)` with `θ > 0`, `λ(N) = θ` exactly once `N ≥ 3`. -/
theorem lamOf_rpowModel (θ : ℝ) (hθ : 0 < θ) (N : ℕ) (hN : 3 ≤ N) :
    lamOf (fun M : ℕ => (M : ℝ) / Real.exp (Real.log M ^ θ)) N = θ := by
  have hN' : (0 : ℝ) < N := by positivity
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog1 : 1 < Real.log N := by
    rw [Real.lt_log_iff_exp_lt hN']
    have := Real.exp_one_lt_d9
    linarith
  have hlogpos : 0 < Real.log N := by linarith
  have hll : 0 < Real.log (Real.log N) := Real.log_pos hlog1
  have h1 : (N : ℝ) / ((N : ℝ) / Real.exp (Real.log N ^ θ)) = Real.exp (Real.log N ^ θ) := by
    field_simp
  show Real.log (Real.log ((N : ℝ) / ((N : ℝ) / Real.exp (Real.log N ^ θ)))) /
    Real.log (Real.log N) = θ
  rw [h1, Real.log_exp, Real.log_rpow hlogpos]
  field_simp

/-- An oscillating model: exponent 1/2 on even `N`, 1/3 on odd `N`. -/
noncomputable def oscModel (N : ℕ) : ℝ :=
  if Even N then (N : ℝ) / Real.exp (Real.log N ^ ((1 : ℝ) / 2))
  else (N : ℝ) / Real.exp (Real.log N ^ ((1 : ℝ) / 3))

/-- The `θ exists` shape is refutable: `θ` does not exist for `oscModel`, although it is
squeezed in the window [1/3, 1/2]. So (V1) is not vacuous. -/
theorem oscillatingModel_not_thetaExists : ¬ ThetaExistsFor oscModel := by
  rintro ⟨θ, hθ⟩
  have h2 : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
    tendsto_atTop_mono (fun n => by show n ≤ 2 * n; omega) tendsto_id
  have h2' : Tendsto (fun n : ℕ => 2 * n + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => by show n ≤ 2 * n + 1; omega) tendsto_id
  have hev : Tendsto (fun n : ℕ => lamOf oscModel (2 * n)) atTop (𝓝 θ) := hθ.comp h2
  have hodd : Tendsto (fun n : ℕ => lamOf oscModel (2 * n + 1)) atTop (𝓝 θ) := hθ.comp h2'
  have hev' : Tendsto (fun n : ℕ => lamOf oscModel (2 * n)) atTop (𝓝 ((1 : ℝ) / 2)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hE : Even (2 * n) := even_two_mul n
    have hval : oscModel (2 * n) =
        (fun M : ℕ => (M : ℝ) / Real.exp (Real.log M ^ ((1 : ℝ) / 2))) (2 * n) := by
      simp only [oscModel, if_pos hE]
    rw [lamOf_congr (g := fun M : ℕ => (M : ℝ) / Real.exp (Real.log M ^ ((1 : ℝ) / 2))) hval,
      lamOf_rpowModel _ (by norm_num) _ (by omega)]
  have hodd' : Tendsto (fun n : ℕ => lamOf oscModel (2 * n + 1)) atTop (𝓝 ((1 : ℝ) / 3)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hO : ¬ Even (2 * n + 1) := by
      rw [Nat.not_even_iff_odd]
      exact odd_two_mul_add_one n
    have hval : oscModel (2 * n + 1) =
        (fun M : ℕ => (M : ℝ) / Real.exp (Real.log M ^ ((1 : ℝ) / 3))) (2 * n + 1) := by
      simp only [oscModel, if_neg hO]
    rw [lamOf_congr (g := fun M : ℕ => (M : ℝ) / Real.exp (Real.log M ^ ((1 : ℝ) / 3))) hval,
      lamOf_rpowModel _ (by norm_num) _ (by omega)]
  have e1 := tendsto_nhds_unique hev hev'
  have e2 := tendsto_nhds_unique hodd hodd'
  rw [e1] at e2
  norm_num at e2

end FV142V

#print axioms FV142V.erdos_142_tautological
#print axioms FV142V.paramClass_witness_true
#print axioms FV142V.paramClass_witness_false
#print axioms FV142V.behrendModel_thetaExists
#print axioms FV142V.lamOf_rpowModel
#print axioms FV142V.oscillatingModel_not_thetaExists
#print axioms FV142V.window_three_refereed
