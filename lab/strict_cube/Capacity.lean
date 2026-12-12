/-
Copyright (c) 2026 Alexander Stephen Donahue
SPDX-License-Identifier: Apache-2.0
-/
import StrictProduct
import Mathlib.Algebra.Group.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Finite capacity separation for non-mid-point reducible alphabets. -/
namespace StrictProduct
variable {G : Type*} [AddCommGroup G]

/-- No progression except a constant triple. -/
def Free (A : Set G) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x + z = y + y → x = y ∧ y = z

/-- Give the first letter removed a cost greater than twice the remaining maximum. -/
theorem cost [Fintype G] (S : Set G) (hr : Reducible S) :
    ∃ (w : G → ℕ) (C : ℕ), (∀ a, w a ≤ C) ∧
      ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x + z = y + y → x ≠ z →
        w y + w y < w x + w z := by
  classical
  by_cases h : S.Nonempty
  · obtain ⟨u, hu, he⟩ := hr S (Set.Subset.refl _) h
    let T := S \ {u}
    have hsub : T ⊆ S := fun _ ht => ht.1
    have hlt : T.ncard < S.ncard :=
      Set.ncard_lt_ncard ⟨hsub, fun ht => (ht hu).2 rfl⟩ (Set.toFinite _)
    obtain ⟨w, C, hc, hw⟩ := cost T (fun V hv => hr V (hv.trans hsub))
    refine ⟨fun a => if a = u then 2*C + 1 else w a, 2*C + 1, ?_, ?_⟩
    · intro a
      dsimp only
      split
      · exact le_rfl
      · have := hc a
        omega
    · intro x hx y hy z hz eq ne
      have hyu : y ≠ u := by
        rintro rfl
        exact ne (he x hx z hz eq)
      dsimp only
      rw [ite_eq_right hyu]
      have b := hc y
      by_cases xu : x = u
      · rw [ite_eq_left xu]
        omega
      by_cases zu : z = u
      · rw [ite_eq_left zu]
        omega
      rw [ite_eq_right xu, ite_eq_right zu]
      exact hw x ⟨hx,xu⟩ y ⟨hy,hyu⟩ z ⟨hz,zu⟩ eq ne
  · exact ⟨fun _ => 0, 0, fun _ => le_rfl, fun x hx => (h ⟨x,hx⟩).elim⟩
termination_by S.ncard

/-- An elementary finite pigeonhole estimate. -/
theorem large_fibre {α : Type*} [Fintype α] (f : α → ℕ) (K : ℕ)
    (hf : ∀ x, f x ≤ K) : ∃ t, Fintype.card α ≤
    (K + 1) * (Finset.univ.filter fun x => f x = t).card := by
  classical
  have hm : Set.MapsTo f (↑(Finset.univ : Finset α)) (↑(Finset.range (K+1))) :=
    fun x _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (hf x))
  let g := fun t => (Finset.univ.filter fun x => f x = t).card
  have he : ∑ t ∈ Finset.range (K + 1), g t = Fintype.card α :=
    (Finset.card_eq_sum_card_fiberwise hm).symm.trans Finset.card_univ
  by_contra no
  have hn : ∀ t, (K+1)*g t < Fintype.card α :=
    fun t => Nat.lt_of_not_le (fun h => no ⟨t,h⟩)
  have lt : ∑ t ∈ Finset.range (K+1), (K+1)*g t <
      ∑ _t ∈ Finset.range (K+1), Fintype.card α :=
    Finset.sum_lt_sum (fun t _ => (hn t).le) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _), hn 0⟩
  rw [← Finset.mul_sum, he, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at lt
  exact (Nat.lt_irrefl _ lt)

/-- One cost layer in every power with at most a linear loss. -/
theorem layers [Fintype G] (dbl : Function.Injective (fun x : G => x + x))
    {S : Set G} (hr : Reducible S) :
    ∃ C : ℕ, ∀ n : ℕ, ∃ A : Set (Fin n → G), Free A ∧
      S.ncard ^ n ≤ (n*C + 1)*A.ncard := by
  classical
  obtain ⟨w,C,hc,hw⟩ := cost S hr
  refine ⟨C, fun n => ?_⟩
  let f : (Fin n → S) → ℕ := fun v => ∑ i, w (v i)
  have hf : ∀ v, f v ≤ n*C := by
    intro v
    simpa [f] using Finset.sum_le_card_nsmul Finset.univ (fun i => w (v i)) C (fun i _ => hc _)
  obtain ⟨t, ht⟩ := large_fibre f _ hf
  let T := Finset.univ.filter fun x => f x = t
  let j : (Fin n → S) → (Fin n → G) := fun v i => v i
  have hj : Function.Injective j := fun _ _ e => funext fun i => Subtype.ext (congrFun e i)
  refine ⟨j '' (T : Set (Fin n → S)), ?_, ?_⟩
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩ he
    have hap (i) : (x i : G) + (z i : G) = (y i : G) + (y i : G) := congrFun he i
    have same (i) (h : (x i : G) = (z i : G)) : (x i : G) = (y i : G) :=
      dbl (by simpa only [← h] using hap i)
    have lt (i) (h : (x i : G) ≠ (z i : G)) :
        w (y i) + w (y i) < w (x i) + w (z i) :=
      hw _ (x i).property _ (y i).property _ (z i).property (hap i) h
    have eq (i) : (x i : G) = (z i : G) := by
      by_contra h
      have bad : ∑ l, (w (y l) + w (y l)) < ∑ l, (w (x l) + w (z l)) := by
        refine Finset.sum_lt_sum ?_ ⟨i, Finset.mem_univ _, lt i h⟩
        intro l _
        by_cases e : (x l : G) = (z l : G)
        · rw [← e, ← same l e]
        · exact (lt l e).le
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at bad
      change f y + f y < f x + f z at bad
      rw [(Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2,
          (Finset.mem_filter.mp hz).2] at bad
      exact Nat.lt_irrefl _ bad
    exact ⟨funext fun i => same i (eq i), funext fun i => (same i (eq i)).symm.trans (eq i)⟩
  · have htcard : (T : Set (Fin n → S)).ncard = T.card := by
      rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
      exact Fintype.card_coe T
    rw [Set.ncard_image_of_injective _ hj, htcard]
    rw [Fintype.card_fun, Fintype.card_fin] at ht
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    exact ht

/-- A purely integral comparison of exponential gain against linear loss. -/
theorem beats_linear (M C : ℕ) :
    ∃ n : ℕ, 0 < n ∧ (n*C+1)*M^n < (M+1)^n := by
  by_cases hM : M = 0
  · exact ⟨1, Nat.one_pos, by simp [hM]⟩
  have mp : 0 < M := Nat.pos_of_ne_zero hM
  have first (k : ℕ) : (M+k)*M^k ≤ M*(M+1)^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        _ ≤ (M+k)*M^k*(M+1) := by
          rw [pow_succ]
          have he : (M + (k+1)) * (M^k*M) + k*M^k = (M+k)*M^k*(M+1) := by ring
          omega
        _ ≤ M*(M+1)^(k+1) := by rw [pow_succ, ← mul_assoc]; exact Nat.mul_le_mul_right _ ih
  have base : 2*M^M ≤ (M+1)^M := by
    apply Nat.le_of_mul_le_mul_left _ mp
    rw [show M * (2*M^M) = (M+M)*M^M by ring]
    exact first M
  let L := 2*M*C+2
  have lp : 0 < L := Nat.succ_pos _
  have small : 2*M*C+1 < L := Nat.lt_succ_self _
  have gap : (M*(L*2))*C+1 < 2^(L*2) := by
    have a : L*(2*M*C+1) ≤ L*L := Nat.mul_le_mul_left _ small.le
    have b : L*L ≤ 2^L * 2^L := Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le
    have eq : L*(2*M*C+1) = M*(L*2)*C + L := by ring
    have hl : 1 < L := by unfold L; omega
    rw [pow_mul, pow_two]
    omega
  refine ⟨M*(L*2), Nat.mul_pos mp (Nat.mul_pos lp (by decide)), ?_⟩
  refine lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right gap (pow_pos mp _)) ?_
  rw [pow_mul M, pow_mul (M+1), ← mul_pow]
  exact Nat.pow_le_pow_left base _

/-- The cube with at most linear loss in every power. -/
theorem quantitative [Fintype G] [Nontrivial G]
    (dbl : Function.Injective (fun x : G => x + x))
    {S : Set G} (hr : Reducible S) :
    ∃ C : ℕ, ∀ n : ℕ, ∃ A : Set (Fin n → G × G × G), Free A ∧
      (S.ncard ^ 3 + 1) ^ n ≤ (n*C + 1)*A.ncard := by
  obtain ⟨B,hb,eq⟩ := strict_cube dbl hr
  have hd : Function.Injective (fun x : G × G × G => x + x) := by
    intro x y h
    exact Prod.ext (dbl (congrArg Prod.fst h))
      (Prod.ext (dbl (congrArg (fun z => z.2.1) h)) (dbl (congrArg (fun z => z.2.2) h)))
  rw [← eq]
  exact layers hd hb

/-- A progression-free finite power strictly beats the input rate.
Here n copies of G³ have exactly 3n copies of the original ambient group. -/
theorem strict_free_power [Fintype G] [Nontrivial G]
    (dbl : Function.Injective (fun x : G => x + x))
    {S : Set G} (hr : Reducible S) :
    ∃ n : ℕ, 0 < n ∧ ∃ A : Set (Fin n → G × G × G), Free A ∧
      S.ncard ^ (3*n) < A.ncard := by
  obtain ⟨C,h⟩ := quantitative dbl hr
  obtain ⟨n,hn,hg⟩ := beats_linear (S.ncard^3) C
  obtain ⟨A,ha,hc⟩ := h n
  refine ⟨n,hn,A,ha,?_⟩
  rw [pow_mul]
  exact Nat.lt_of_mul_lt_mul_left (hg.trans_le hc)

#print axioms cost
#print axioms layers
#print axioms beats_linear
#print axioms quantitative
#print axioms strict_free_power
end StrictProduct
