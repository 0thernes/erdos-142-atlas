/-
INCOMPLETE DRAFT / STATEMENT SKETCHES — not certified theorems, not a solution of Erdős #142.
Erdős #142 remains OPEN. Each `sorry` marks an unproved sketch.

AI-assisted working document, not peer-reviewed.
Prepared for the user by claude-sonnet-5-5 (repo campaign, Lean backlog builder), 2026-12-01 PT.

LBSketches.lean : statement sketches for the 40 highest-value rows of research_notes/.../reconciled/LB_backlog.csv.
Scratch artefact: elaborated against Lean v4.33.1 / Mathlib 0df444a (trusted environment) only to confirm that the
statements type-check and which Mathlib names exist. `sorry` marks a sketch, never an open claim.
The FC block copies formal-conjectures definitions (Apache-2.0) verbatim, as FV142BridgeB does.
-/
import Mathlib

open Filter Topology Asymptotics

namespace LB

/-! ## Definitions used by the sketches -/

/-- OpenAI convention: a k-progression with positive difference inside `A`. -/
def HasAP (A : Set ℕ) (k : ℕ) : Prop := ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A

/-- Decidable twin of `HasAP` on a finset (equivalent for `k ≥ 1`; differs at `k = 0`). -/
def HasAPd (S : Finset ℕ) (k : ℕ) : Prop :=
  ∃ a ∈ S, ∃ d ∈ Finset.Icc 1 (S.sup id), ∀ i ∈ Finset.range k, a + i * d ∈ S

instance (S : Finset ℕ) (k : ℕ) : Decidable (HasAPd S k) := by unfold HasAPd; infer_instance

/-- `r_k(N)`, computable (for small `N`). -/
def rd (k N : ℕ) : ℕ :=
  ((Finset.Icc 1 N).powerset.filter (fun S => ¬ HasAPd S k)).sup Finset.card

/-- `r_k(N)`, the OpenAI/Opus definition (noncomputable, `HasAP`). -/
noncomputable def rO (k N : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 N).powerset.filter fun S : Finset ℕ => ¬ HasAP (S : Set ℕ) k).sup Finset.card

theorem rd_eq_rO (k N : ℕ) (hk : 1 ≤ k) : rd k N = rO k N := by sorry

/-- Cyclic word with residue set `R` mod `p` has no `k`-term progression with step in `[1, D]`. -/
def cycFreeK (k D p : ℕ) (R : Finset ℕ) : Prop :=
  ∀ a ∈ Finset.range p, ∀ d ∈ Finset.Icc 1 D, ¬ (∀ i ∈ Finset.range k, (a + i * d) % p ∈ R)

instance (k D p : ℕ) (R : Finset ℕ) : Decidable (cycFreeK k D p R) := by unfold cycFreeK; infer_instance

abbrev cycFree (D p : ℕ) (R : Finset ℕ) : Prop := cycFreeK 3 D p R

/-- `S ⊆ ℕ` has no `k`-term progression whose step lies in the finset `T`. -/
def BDFreeS (k : ℕ) (T : Finset ℕ) (S : Finset ℕ) : Prop :=
  ∀ a ∈ Finset.range (S.sup id + 1), ∀ d ∈ T, 1 ≤ d → ¬ (∀ i ∈ Finset.range k, a + i * d ∈ S)

instance (k : ℕ) (T S : Finset ℕ) : Decidable (BDFreeS k T S) := by unfold BDFreeS; infer_instance

/-- `f_{k,T}(n)`: the largest `BDFreeS k T` subset of `{0,…,n-1}`. -/
def fb (k : ℕ) (T : Finset ℕ) (n : ℕ) : ℕ :=
  ((Finset.range n).powerset.filter (BDFreeS k T)).sup Finset.card

/-! ### formal-conjectures block (verbatim bodies, copied as in FV142BridgeB) -/
section FC
variable {α : Type*} [AddCommMonoid α]
def IsAPOfLengthWith (s : Set α) (l : ℕ∞) (a d : α) : Prop :=
  ENat.card s = l ∧ s = {a + n • d | (n : ℕ) (_ : n < l)}
def IsAPOfLength (s : Set α) (l : ℕ∞) : Prop := ∃ a d : α, IsAPOfLengthWith s l a d
def IsAPOfLengthFree (s : Set α) (l : ℕ∞) : Prop := ∀ t ⊆ s, IsAPOfLength t l → l ≤ 1
end FC

noncomputable def maxCard (k : ℕ) (N : ℕ) : ℕ :=
  sSup {Finset.card S | (S) (_ : S ⊆ Finset.Icc 1 N) (_ : IsAPOfLengthFree (S : Set ℕ) k)}

def QuantitativeDensityBound (k : ℕ) : Prop :=
  ∃ C c η : ℝ, 0 < C ∧ 0 < c ∧ 0 < η ∧
    ∀ N : ℕ, 3 ≤ N →
      (rO k N : ℝ) ≤ C * N * Real.exp (-c * (Real.log (Real.log N)) ^ (1 + η))

def QuantitativeDensityTheorem : Prop := ∀ k : ℕ, 3 ≤ k → QuantitativeDensityBound k

/-! ## LB-E001 submultiplicativity fails at N = 9 (L1) -/
theorem LB_E001_submult_fails : rd 3 3 = 2 ∧ rd 3 9 = 5 ∧ rd 3 3 * rd 3 3 < rd 3 9 := by
  decide +kernel

/-! ## LB-E002 GGK Theorem 4.18 as stated is false (L1) -/
def val5 (v : ℤ × ℤ) : ℤ := v.1 + 5 * v.2
def sqnorm (v : ℤ × ℤ) : ℤ := v.1 ^ 2 + v.2 ^ 2
def allNonzero (v : ℤ × ℤ) : Prop := v.1 ≠ 0 ∧ v.2 ≠ 0

theorem LB_E002_ggk418_counterexample :
    val5 (-1, 1) = 4 ∧ val5 (0, 1) = 5 ∧ val5 (1, 1) = 6 ∧
    sqnorm (0, 1) = 1 ∧ sqnorm (-1, 1) = 2 ∧ sqnorm (1, 1) = 2 ∧
    allNonzero (-1, 1) ∧ allNonzero (1, 1) ∧ (4 : ℤ) + 6 = 2 * 5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | decide | norm_num [val5, sqnorm, allNonzero]

/-! ## LB-E003 `erdos_142` is closed by `answer := r` (vacuity) (L0) -/
theorem LB_E003_vacuity (r : ℕ → ℕ → ℕ) (k : ℕ) :
    (fun N : ℕ => (r k N : ℝ)) ~[atTop] (fun N : ℕ => (r k N : ℝ)) := IsEquivalent.refl

/-! ## LB-E004 conventions disagree at k = 1 (L0) -/
theorem LB_E004_maxCard_one (N : ℕ) : maxCard 1 N = N := by sorry
theorem LB_E004_extremalNumber_one (N : ℕ) : rO 1 N = 0 := by sorry
theorem LB_E004_disagree (N : ℕ) (hN : 1 ≤ N) : maxCard 1 N ≠ rO 1 N := by sorry

/-! ## LB-E005 opposite regime: `N - 1` fails at `N = 2k - 1` for even k (L1) -/
theorem LB_E005_r4_7 : rd 4 7 = 5 ∧ rd 4 6 = 5 ∧ rd 4 7 ≠ 7 - 1 := by decide +kernel
theorem LB_E005_opposite_regime (k N : ℕ) (hk : 3 ≤ k) (h1 : k ≤ N) (h2 : N + 2 ≤ 2 * k) :
    rd k N = N - 1 := by sorry

/-! ## LB-E006 even-modulus fake 3-AP in Z_N (L1) -/
theorem LB_E006_even_landmine (m : ℕ) (x : ZMod (2 * m)) :
    x + x = 2 * (x + (m : ZMod (2 * m))) := by
  have h := ZMod.natCast_self (2 * m)
  push_cast at h
  linear_combination (-1 : ZMod (2 * m)) * h

/-! ## LB-E007 interval maximum is not bounded by N times the limit density (L1) -/
theorem LB_E007_AAR1 : fb 3 (Finset.Icc 1 1) 2 = 2 ∧ (2 : ℚ) * (2 / 3) < fb 3 (Finset.Icc 1 1) 2 := by
  have h : fb 3 (Finset.Icc 1 1) 2 = 2 := by decide +kernel
  rw [h]; norm_num

/-! ## LB-E008 the table errata r_3(100) = 27 and r_3(150) = 35 (L2) -/
theorem LB_E008_r3_100 : rd 3 100 = 27 := by sorry   -- certificate: DRAT/LRAT + witness
theorem LB_E008_r3_150 : rd 3 150 = 35 := by sorry

/-! ## LB-V001 .. V005 exact values -/
theorem LB_V001_r3_211 : rd 3 211 = 43 := by sorry   -- lower: Witness211.lean (L0); upper: LRAT (L2)
theorem LB_V002_r3_212 : 43 ≤ rd 3 212 ∧ rd 3 212 ≤ 44 := by sorry  -- the unit-gap open case
theorem LB_V003_szekeres_small : rd 3 2 = 2 ∧ rd 3 5 = 4 := by decide +kernel
theorem LB_V003_szekeres_lower (t : ℕ) : 2 ^ t ≤ rO 3 ((3 ^ t + 1) / 2) := by sorry
theorem LB_V003_szekeres_122 : rd 3 122 = 32 := by sorry
theorem LB_V004_frontier : rd 4 142 = 58 ∧ rd 5 115 = 67 ∧ rd 6 147 = 95 := by sorry
theorem LB_V005_pegg_false :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 1092 ∧ S.card = 128 ∧ ¬ HasAPd S 3 := by sorry  -- witness data

/-! ## LB-D001 bounded-difference framework -/
theorem LB_D001_fb_subadditive (k : ℕ) (T : Finset ℕ) (m n : ℕ) :
    fb k T (m + n) ≤ fb k T m + fb k T n := by sorry

/-! ## LB-D002 plateau 6/19 at D = 13..18 : period-19 word (L1 lower; L2 upper) -/
theorem LB_D002_word19_free : cycFree 18 19 ({7, 9, 12, 13, 16, 18} : Finset ℕ) := by decide +kernel
theorem LB_D002_upper : ∀ n : ℕ, ∀ S : Finset ℕ, S ⊆ Finset.range n →
    BDFreeS 3 (Finset.Icc 1 13) S → 19 * S.card ≤ 6 * n + 68 := by sorry

/-! ## LB-D003 Roth escape at D = 12 (L2) -/
theorem LB_D003_roth_escape :
    ∃ R : Finset ℕ, R.card = 56 ∧ cycFree 12 177 R ∧ ¬ cycFree 13 177 R := by sorry

/-! ## LB-D004 plateau 8/27 at D = 19..26 -/
theorem LB_D004_cantor27 : cycFree 26 27 ({0, 1, 3, 4, 9, 10, 12, 13} : Finset ℕ) := by decide +kernel
theorem LB_D004_upper : ∀ n : ℕ, ∀ S : Finset ℕ, S ⊆ Finset.range n →
    BDFreeS 3 (Finset.Icc 1 19) S → 27 * S.card ≤ 8 * n + 104 := by sorry

/-! ## LB-D005 strict-prefix ladder starts: beta_3(27) = 2/7 -/
theorem LB_D005_period28 : cycFree 27 28 ({0, 1, 3, 4, 9, 10, 12, 13} : Finset ℕ) ∧
    ¬ cycFree 28 28 ({0, 1, 3, 4, 9, 10, 12, 13} : Finset ℕ) := by decide +kernel
theorem LB_D005_upper : ∀ n : ℕ, ∀ S : Finset ℕ, S ⊆ Finset.range n →
    BDFreeS 3 (Finset.Icc 1 27) S → 7 * S.card ≤ 2 * n + 30 := by sorry

/-! ## LB-D006 plateau 3/13 at D = 39..51 -/
theorem LB_D006_period52 : cycFree 51 52 ({0, 1, 3, 7, 8, 10, 18, 32, 37, 38, 41, 43} : Finset ℕ) := by
  decide +kernel
theorem LB_D006_upper : ∀ n : ℕ, ∀ S : Finset ℕ, S ⊆ Finset.range n →
    BDFreeS 3 (Finset.Icc 1 39) S → 13 * S.card ≤ 3 * n + 85 := by sorry

/-! ## LB-D007 / D008 four-term cutoffs -/
theorem LB_D007_beta4_22 :
    (∃ R : Finset ℕ, R.card = 32 ∧ cycFreeK 4 22 78 R ∧ ¬ cycFreeK 4 23 78 R) ∧
    (∀ n : ℕ, ∀ S : Finset ℕ, S ⊆ Finset.range n → BDFreeS 4 (Finset.Icc 1 22) S →
      39 * S.card ≤ 16 * n + 236) := by sorry
theorem LB_D008_beta4_23_26 :
    (∃ R : Finset ℕ, R.card = 11 ∧ cycFreeK 4 26 27 R) ∧
    (∀ n : ℕ, ∀ S : Finset ℕ, S ⊆ Finset.range n → BDFreeS 4 (Finset.Icc 1 23) S →
      27 * S.card ≤ 11 * n + 166) := by sorry

/-! ## LB-D011 steps {1,3}: ceil(4n/7) except n = 5 -/
theorem LB_D011_steps13 (n : ℕ) (hn : n ≠ 5) : fb 3 {1, 3} n = (4 * n + 6) / 7 := by sorry
theorem LB_D011_n5 : fb 3 {1, 3} 5 = 4 := by sorry

/-! ## LB-L001 .. L011 derived lemmas -/
theorem LB_L001_mono (k : ℕ) {M N : ℕ} (h : M ≤ N) : rd k M ≤ rd k N := by sorry
theorem LB_L001_succ (k N : ℕ) : rd k (N + 1) ≤ rd k N + 1 := by sorry
theorem LB_L001_subadd (k M N : ℕ) : rd k (M + N) ≤ rd k M + rd k N := by sorry

theorem LB_L002_lemmaG (k M L N : ℕ) (hk : 3 ≤ k) (h : M + 2 * L ≤ N + 1) :
    rd k M + rd (k + 1) L ≤ rd (k + 1) N := by sorry

def Erdos3At (k : ℕ) : Prop :=
  ∀ A : Set ℕ, ¬ Summable (fun a : A => (1 : ℝ) / (a : ℝ)) → HasAP A k

theorem LB_L003_dyadic_criterion (k : ℕ) (hk : 3 ≤ k) :
    Erdos3At k ↔ Summable (fun m : ℕ => (rO k (2 ^ m) : ℝ) / 2 ^ m) := by sorry

def ExpBound3 (θ : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, (rO 3 N : ℝ) ≤ N * Real.exp (-c * (Real.log N) ^ θ)

def RankinLower : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
    (N : ℝ) * Real.exp (-C * (Real.log N) ^ (1 / (Nat.clog 2 k : ℝ))) ≤ rO k N

theorem LB_L004_weak_ratio (θ : ℝ) (hθ : 0 < θ) (J : ℕ) (hJ : 1 / θ < (Nat.clog 2 J : ℝ))
    (hU : ExpBound3 θ) (hL : RankinLower) :
    ∃ j : ℕ, 3 ≤ j ∧ j < J ∧ ∀ ε : ℝ, 0 < ε → ∃ᶠ N : ℕ in atTop, (rO j N : ℝ) < ε * rO (j + 1) N := by
  sorry

theorem LB_L005_threshold (θ : ℝ) (hθ : 0 < θ) (k : ℕ) (hk : 1 / θ < (Nat.clog 2 k : ℝ))
    (hU : ExpBound3 θ) (hL : RankinLower) :
    Tendsto (fun N : ℕ => (rO 3 N : ℝ) / rO k N) atTop (𝓝 0) := by sorry

theorem LB_L006_thresholds :
    Nat.clog 2 64 = 6 ∧ Nat.clog 2 65 = 7 ∧ Nat.clog 2 128 = 7 ∧ Nat.clog 2 129 = 8 ∧
    Nat.clog 2 256 = 8 ∧ Nat.clog 2 257 = 9 ∧ Nat.clog 2 512 = 9 ∧ Nat.clog 2 513 = 10 ∧
    Nat.clog 2 2048 = 11 ∧ Nat.clog 2 2049 = 12 ∧ Nat.clog 2 4096 = 12 ∧ Nat.clog 2 4097 = 13 := by
  first | decide | norm_num [Nat.clog] | simp [Nat.clog]

/-- bad doubling scales, the regular-variation ladder (note 22 D1-D5). -/
noncomputable def Dflow (k N : ℕ) : ℝ := Real.log (2 * rO k N / rO k (2 * N))

theorem LB_L007_rv_equiv (k : ℕ) (hk : 3 ≤ k) :
    Tendsto (fun N : ℕ => Dflow k N) atTop (𝓝 0) ↔
      ∀ η : ℝ, 0 < η → Set.Finite {N : ℕ | η ≤ Dflow k N} := by sorry

theorem LB_L008_digit_product (k M N : ℕ) (hk : 3 ≤ k) (hM : 1 ≤ M) :
    rd k M * rd k N ≤ rd k ((2 * M - 1) * N) := by sorry

theorem LB_L010_no_power_law :
    ¬ ∃ c α : ℝ, 0 < c ∧ (fun N : ℕ => (rO 3 N : ℝ)) ~[atTop] (fun N : ℕ => c * (N : ℝ) ^ α) := by sorry
theorem LB_L010_no_polylog :
    ¬ ∃ c A : ℝ, 0 < c ∧ (fun N : ℕ => (rO 3 N : ℝ)) ~[atTop] (fun N : ℕ => c * N / (Real.log N) ^ A) := by
  sorry

theorem LB_L011_equiv_pos {u v : ℕ → ℝ} (h : u ~[atTop] v) (hu : ∀ᶠ n in atTop, 0 < u n) :
    ∀ᶠ n in atTop, 0 < v n := h.symm.eventually_pos hu

/-! ## LB-F001 / F002 bridges to `erdos_142.variants.lower` -/
theorem LB_F001_bridgeA (h : ∀ k : ℕ, 3 ≤ k → Erdos3At k) (k : ℕ) (hk : 1 < k) :
    (fun N : ℕ => (maxCard k N : ℝ)) =o[atTop] (fun N : ℕ => (N : ℝ) / Real.log N) := by sorry

theorem LB_F002_bridgeB (h : QuantitativeDensityTheorem) (k : ℕ) (hk : 1 < k) :
    (fun N : ℕ => (maxCard k N : ℝ)) =o[atTop] (fun N : ℕ => (N : ℝ) / Real.log N) := by sorry

theorem LB_F003_maxCard_eq_rO (k N : ℕ) (hk : 2 ≤ k) : maxCard k N = rO k N := by sorry

theorem LB_F004_roth_bridge (N : ℕ) : rd 3 N = rothNumberNat N := by sorry

theorem LB_F005_behrend_sharp (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (N : ℝ) * Real.exp (-(2 * Real.sqrt (2 * Real.log 2) + ε) * Real.sqrt (Real.log N))
        ≤ rothNumberNat N := by sorry

/-! ## LB-C001 ordering of the lower-bound constants (exact part) -/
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

/-! ## LB-B001 Raghavan hypothesis and the G_3 window (conditional, L4) -/
def RaghavanBound : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
    (rO 3 N : ℝ) ≤ N * Real.exp (-c * (Real.log N / Real.log (Real.log N)) ^ (1 / 6 : ℝ))

noncomputable def lam3 (N : ℕ) : ℝ :=
  Real.log (Real.log ((N : ℝ) / rO 3 N)) / Real.log (Real.log N)

theorem LB_B001_window_lower (h : RaghavanBound) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, 1 / 6 - ε ≤ lam3 N := by sorry

/-! ## Mathlib names we could not use unmodified are listed in 32_lean_backlog.md. -/
#check @rothNumberNat
#check @Behrend.roth_lower_bound
#check @ThreeAPFree
#check @addRothNumber_Ico
#check @IsEquivalent.eventually_pos
#check @Nat.clog
#check @Real.sqrt_lt_sqrt
#check @ZMod.natCast_self

end LB
