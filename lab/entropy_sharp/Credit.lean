/- SPDX-License-Identifier: Apache-2.0
   Sum of local second-moment exponents for arbitrary matchings of triples.
   The deliberately redundant rows make the rational test independent of
   any additional exchange argument. -/
import Residual

open Finset E1.Finner E1.Matching E1.Perfect E1.Reduce E1.Biased E1.Residual
namespace E1.Credit
noncomputable section
variable {V : Type*} [DecidableEq V]
variable {U : Finset V} {F : Finset (Finset V)} {M : Pairs V}

def fee (m l r : ℕ) : ℕ :=
  if m = 1 then
    if l = 2 ∧ r = 2 then 16 else if l = 2 ∨ r = 2 then 6 else 0
  else
    if l = 1 ∧ r = 1 then 14 else if l = 1 ∨ r = 1 then 5 else 0

def rate : ℝ := 501/500

theorem rate_pos : 0 < rate := by norm_num [rate]

set_option maxHeartbeats 1400000 in
theorem row (m l r : ℕ) (lo : 1 ≤ m) (hi : m ≤ 2) (left : m+l ≤ 3) (right : m+r ≤ 3) :
    cost m l r * rate^4 ≤ (19/28:ℝ) * rate^(fee m l r) := by
  have alt : m = 1 ∨ m = 2 := by omega
  rcases alt with a | a
  · have aa : l = 0 ∨ l = 1 ∨ l = 2 := by omega
    have bb : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases aa with b | b | b <;> rcases bb with c | c | c <;>
      rw [a,b,c] <;> norm_num [fee,rate,cost,E1.Biased.interpolate,E1.Biased.test]
  · have aa : l = 0 ∨ l = 1 := by omega
    have bb : r = 0 ∨ r = 1 := by omega
    rcases aa with b | b <;> rcases bb with c | c <;>
      rw [a,b,c] <;> norm_num [fee,rate,cost,E1.Biased.interpolate,E1.Biased.test]

def charge (S : Finset V) (e : Finset V × Finset V) : ℕ :=
  fee (common e).card (e.1 ∩ S).card (e.2 ∩ S).card

theorem moment_row (h : Valid F M) (full : ∀ a ∈ F, a ⊆ U ∧ a.card = 3)
    (sparse : ∀ y : V, (F.filter fun a => y ∈ a).card ≤ 2)
    (e : Finset V × Finset V) (he : e ∈ M) :
    moment (T F M) e * rate^4 ≤ (19/28:ℝ) * rate^(charge (T F M) e) := by
  obtain ⟨a,b,n,link⟩ := h.good _ he
  have ha := (full e.1 a).2
  have hb := (full e.2 b).2
  have ca : common e ⊆ e.1 := inter_subset_left
  have cb : common e ⊆ e.2 := inter_subset_right
  have hi : (common e).card < 3 := by
    by_contra! ge
    exact n ((eq_of_subset_of_card_le ca (ha ▸ ge)).symm.trans (eq_of_subset_of_card_le cb (hb ▸ ge)))
  have dis := private_link h sparse he
  have side (z : Finset V) (sz : z.card = 3) (sub : common e ⊆ z) :
      (common e).card + (z ∩ T F M).card ≤ 3 := by
    rw [← card_union_of_disjoint (dis.mono_right (show z ∩ T F M ⊆ T F M from inter_subset_right))]
    exact (card_le_card (union_subset sub inter_subset_left)).trans sz.le
  unfold moment charge
  rw [pair_exact _ _ ha hb dis]
  exact row _ _ _ (card_pos.mpr link) (by omega) (side _ ha ca) (side _ hb cb)

theorem moment_nn (S : Finset V) (p : Finset V × Finset V) : 0 ≤ moment S p :=
  avg_nonneg _ fun _ => sq_nonneg _

theorem power_total {ι : Type*} (I : Finset ι) (g : ι → ℕ) :
    (∏ x ∈ I, rate ^ g x) = rate^(∑ x ∈ I, g x) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert x I ni ih => rw [prod_insert ni,sum_insert ni,pow_add,ih]

theorem settle {S : Finset V}
    (localCost : ∀ e ∈ M, moment S e * rate^4 ≤ (19/28:ℝ)*rate^(charge S e))
    (budget : (∑ e ∈ M, charge S e) ≤ 4*M.card) :
    (∏ p ∈ M, moment S p) ≤ (19/28:ℝ)^M.card := by
  have r := rate_pos
  have h := prod_le_prod₀ (fun p hp => mul_nonneg (moment_nn S p) (pow_nonneg r.le 4)) localCost
  rw [prod_mul_distrib,prod_mul_distrib,prod_const,prod_const,power_total] at h
  have cmp := pow_le_pow_right₀ (show 1 ≤ rate by norm_num [rate]) budget
  rw [pow_mul] at cmp
  exact le_of_mul_le_mul_right
    (h.trans (mul_le_mul_of_nonneg_left cmp (by positivity))) (by positivity)

theorem weighted_count (h : Best F M) (full : ∀ a ∈ F, a ⊆ U ∧ a.card = 3)
    (sparse : ∀ y : V, (F.filter fun a => y ∈ a).card ≤ 2)
    (budget : (∑ e ∈ M, charge (T F M) e) ≤ 4*M.card) :
    (((U.powerset.filter (fun s => ∀ a ∈ F, ¬ a ⊆ s)).card : ℝ) / 2^U.card)^2 ≤
      ((7/8:ℝ)^(exposedSet F M).card)^2 * (19/28:ℝ)^M.card :=
  (count_product h full sparse).trans (mul_le_mul_of_nonneg_left
    (settle (moment_row h.toValid full sparse) budget) (sq_nonneg _))

def Ordinary (S : Finset V) (e : Finset V × Finset V) : Prop :=
  (e.1 ∩ S).card ≤ 1 ∧ (e.2 ∩ S).card ≤ 1 ∧
    ((common e).card = 2 → tilted S e = ∅)

/-- This specialization allows unmatched triples and has the same
    moment bound as a perfect matching after paying 7/8 per source. -/
theorem ordinary_count (h : Best F M) (full : ∀ a ∈ F, a ⊆ U ∧ a.card = 3)
    (sparse : ∀ y : V, (F.filter fun a => y ∈ a).card ≤ 2)
    (ok : ∀ e ∈ M, Ordinary (T F M) e) :
    (((U.powerset.filter (fun s => ∀ a ∈ F, ¬ a ⊆ s)).card : ℝ) / 2^U.card)^2 ≤
      ((7/8:ℝ)^(exposedSet F M).card)^2 * (43/64:ℝ)^M.card := by
  refine (count_product h full sparse).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  rw [← prod_const]
  refine prod_le_prod₀ (fun p _ => moment_nn (T F M) p) ?_
  intro p hp
  obtain ⟨a,b,ne,link⟩ := h.good _ hp
  obtain ⟨l,r,d⟩ := ok p hp
  exact pair_moment_strong (T F M) p (full _ a).2 (full _ b).2 ne link
    (private_link h.toValid sparse hp) l r d

theorem transfer {t m : ℕ} (h : Best F M) (full : ∀ a ∈ F, a ⊆ U ∧ a.card = 3)
    (low : ∀ s ∈ E1.Cover.covers U F, t ≤ s.card) (far : E1.Deletion.Far 3 U F m)
    (sq : (((U.powerset.filter (fun s => ∀ a ∈ F, ¬ a ⊆ s)).card : ℝ) / 2^U.card)^2 ≤
      ((7/8:ℝ)^(exposedSet F M).card)^2 * (19/28:ℝ)^M.card) :
    ((U.powerset.filter (fun s => ∀ a ∈ F, ¬ a ⊆ s)).card : ℝ) ≤
      2^U.card * (7/8:ℝ)^t * (Real.sqrt (304 / 343))^m := by
  obtain ⟨hm,ht⟩ := h.bounds full low far
  let g := Real.sqrt (304/343)
  have g0 : 0 ≤ g := Real.sqrt_nonneg _
  have gg : g^2 = 304/343 := Real.sq_sqrt (by norm_num)
  have g1 : g ≤ 1 := by nlinarith
  have t' := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 7/8) (by norm_num) ht
  have m' := pow_le_pow_of_le_one g0 g1 hm
  rw [mul_assoc]
  apply (div_le_iff₀' (by positivity : (0:ℝ) < 2^U.card)).mp
  refine le_trans ?_ (mul_le_mul t' m' (by positivity) (by positivity))
  apply le_of_sq_le_sq _ (by positivity)
  refine sq.trans_eq ?_
  have price : (19/28 : ℝ) = ((7/8)*g)^2 := by rw [mul_pow,gg]; norm_num
  rw [price, pow_add]
  simp only [mul_pow, ← pow_mul]
  ring

theorem sharp_count {t m : ℕ} (h : Best F M) (full : ∀ a ∈ F, a ⊆ U ∧ a.card = 3)
    (sparse : ∀ y : V, (F.filter fun a => y ∈ a).card ≤ 2)
    (budget : (∑ e ∈ M, charge (T F M) e) ≤ 4*M.card)
    (low : ∀ s ∈ E1.Cover.covers U F, t ≤ s.card) (far : E1.Deletion.Far 3 U F m) :
    ((U.powerset.filter (fun s => ∀ a ∈ F, ¬ a ⊆ s)).card : ℝ) ≤
      2^U.card * (7/8:ℝ)^t * (Real.sqrt (304 / 343))^m :=
  transfer h full low far (weighted_count h full sparse budget)

#print axioms row
#print axioms weighted_count
#print axioms ordinary_count
#print axioms sharp_count
end
end E1.Credit
