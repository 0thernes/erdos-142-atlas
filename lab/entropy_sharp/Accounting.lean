/- SPDX-License-Identifier: Apache-2.0
   Assembly of the ordinary-pair estimate and the charges of D and S pairs.
   The combinatorial construction of the input data is a separate step. -/
import CoverMatching
import Finner
import Ports
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open Finset E1.Finner E1.Ports E1.Matching E1.Cover
namespace E1.Accounting
noncomputable section
set_option maxHeartbeats 1000000
open Port

/-- An ordinary row identifies a local second moment and its multiplicative allowance. -/
inductive Row : ℝ → ℝ → Prop where
  | one (a b c d : Port) (ab : ¬ (a = unmatched ∧ b = unmatched))
      (cd : ¬ (c = unmatched ∧ d = unmatched)) :
      Row (norm1 a b c d) (↑(cost a * cost b * cost c * cost d : ℚ))
  | two (a b : Port) (ha : a ≠ unmatched) (hb : b ≠ unmatched) :
      Row (norm2 a b) (↑(cost a * cost b : ℚ))

theorem Row.bound {v w : ℝ} (h : Row v w) : v ≤ 19/28 * w := by
  cases h with
  | one a b c d ab cd =>
    have hl := (single_bound a b c d ab cd).le
    unfold x2 at hl
    have hh := (Rat.cast_le (K := ℝ)).mpr hl
    push_cast at hh ⊢
    simpa only [mul_assoc] using hh
  | two a b ha hb =>
    have hl := (double_bound a b ha hb).le
    unfold x2 at hl
    have hh := (Rat.cast_le (K := ℝ)).mpr hl
    push_cast at hh ⊢
    simpa only [mul_assoc] using hh

def X := Real.sqrt (19/28)
theorem Xsq : X^2 = 19/28 := Real.sq_sqrt (by norm_num)
theorem Xpos : 0 < X := Real.sqrt_pos.2 (by norm_num)

variable {V : Type*} [DecidableEq V]
def scale (u c d s : ℕ) : ℝ :=
  (7/8:ℝ)^u * X^c * (23/28:ℝ)^d * (79/98:ℝ)^s

theorem settle (u c d s r : ℕ) :
    (scale u c d s)^2 * ((19/28:ℝ)^r * ((201/200:ℝ)^d * (51/50:ℝ)^(2*s))) ≤
    ((7/8:ℝ)^u * X^(c+d+s+r))^2 := by
  have hD : ((23/28:ℝ)^2 * (201/200))^d ≤ (X^2)^d :=
    pow_le_pow_left₀ (by positivity) (by rw [Xsq]; norm_num) _
  have hS : ((79/98:ℝ)^2 * (51/50)^2)^s ≤ (X^2)^s :=
    pow_le_pow_left₀ (by positivity) (by rw [Xsq]; norm_num) _
  have hx := Xpos
  have hp := mul_le_mul hD hS (by positivity) (by positivity)
  have hh := mul_le_mul_of_nonneg_left hp (show 0 ≤ (7/8:ℝ)^(2*u)*X^(2*c)*X^(2*r) by positivity)
  rw [← Xsq]
  unfold scale
  simp only [mul_pow, pow_add, ← pow_mul] at hh ⊢
  convert hh using 1 <;> ring

/-- All data after replacing the unmatched pieces, then D and S, then
integrating the internal and biased bits of the remaining pairs. -/
structure Stage (U : Finset V) (F : Finset (Finset V)) (M : Pairs V) where
  fair : Finset V
  ord : Pairs V
  supp : (Finset V × Finset V) → Finset V
  f : (Finset V × Finset V) → Finset V → ℝ
  w : (Finset V × Finset V) → ℝ
  c : ℕ
  d : ℕ
  s : ℕ
  count : M.card = c+d+s+ord.card
  nn : ∀ i ∈ ord, ∀ t, 0 ≤ f i t
  dep : ∀ i ∈ ord, ∀ t t', t ∩ supp i = t' ∩ supp i → f i t = f i t'
  two : ∀ a ∈ fair, (ord.filter fun i => a ∈ supp i).card ≤ 2
  rows : ∀ i ∈ ord, Row (avg fair fun t => (f i t)^2) (w i)
  ports : ∏ i ∈ ord, w i ≤ (201/200:ℝ)^d * (51/50:ℝ)^(2*s)
  extract : ((covers U F).card : ℝ) ≤
    2^U.card * scale (exposedSet F M).card c d s * (avg fair fun t => ∏ i ∈ ord, f i t)

theorem Stage.bound {U : Finset V} {F : Finset (Finset V)} {M : Pairs V}
    (a : Stage U F M) :
    ((covers U F).card : ℝ) ≤ 2^U.card * (7/8:ℝ)^(exposedSet F M).card * X^M.card := by
  have hx := Xpos
  have est := read_twice a.fair a.ord a.supp a.f a.nn a.dep a.two
  have mom : (∏ i ∈ a.ord, avg a.fair fun t => (a.f i t)^2) ≤
      (19/28:ℝ)^a.ord.card * ((201/200:ℝ)^a.d * (51/50:ℝ)^(2*a.s)) := by
    calc
      _ ≤ ∏ i ∈ a.ord, (19/28:ℝ) * a.w i := by
        refine prod_le_prod₀ (fun i _ => ?_) (fun i hi => (a.rows i hi).bound)
        unfold avg
        exact div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      _ ≤ _ := by rw [prod_mul_distrib, prod_const]; exact mul_le_mul_of_nonneg_left a.ports (by positivity)
  refine a.extract.trans ?_
  rw [mul_assoc, mul_assoc, a.count]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left (est.trans mom) (sq_nonneg _)).trans (settle _ _ _ _ _)

/-- The outstanding construction is isolated explicitly. -/
def StageExists (V : Type*) [DecidableEq V] : Prop :=
  ∀ (U : Finset V) (F : Finset (Finset V)) (M : Pairs V),
    (∀ e ∈ F, e ⊆ U ∧ e.card = 3) →
    (∀ x : V, (F.filter fun e => x ∈ e).card ≤ 2) →
    Best F M → Nonempty (Stage U F M)

theorem staged (make : StageExists V) : MatchedEstimate V := by
  intro U F M full sparse best
  obtain ⟨a⟩ := make U F M full sparse best
  exact a.bound

theorem independent_of_stage (make : StageExists V)
    (U : Finset V) (F : Finset (Finset V)) (t m : ℕ) (inside : ∀ e ∈ F, e ⊆ U)
    (rank : ∀ e ∈ F, e.card ≤ 3) (low : ∀ s ∈ covers U F, t ≤ s.card)
    (far : E1.Deletion.Far 3 U F m) :
    ((U.powerset.filter (fun s => ∀ e ∈ F, ¬ e ⊆ s)).card : ℝ) ≤
      2^U.card * (7/8:ℝ)^t * (Real.sqrt (304 / 343))^m :=
  independent_of_matched (staged make) U F t m inside rank low far

#print axioms settle
#print axioms Stage.bound
#print axioms independent_of_stage
end
end E1.Accounting
