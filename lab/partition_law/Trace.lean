import Endpoint

/-!
# Weighted traces of a free set

The incidence cap is needed only on sites of the given set. The summation
identity also holds for signed weights.
-/

noncomputable section
namespace APBudget
open Finset

def hits (S : Finset ℕ) (a d m : ℕ) : ℝ :=
  (((range m).filter (fun i => a+i*d ∈ S)).card : ℝ)

def block (a d m : ℕ) : Finset ℕ :=
  (range m).image (fun i => a+i*d)

theorem hits_le {k : ℕ} {S : Finset ℕ} (hf : Free k S)
    (a d m : ℕ) (hd : 0 < d) : hits S a d m ≤ actual k m := by
  unfold hits actual
  exact_mod_cast trace_card_le hf a d m hd

theorem hits_eq (S : Finset ℕ) (a d m : ℕ) (hd : 0 < d) :
    hits S a d m = ((S.filter (fun t => t ∈ block a d m)).card : ℝ) := by
  let f : ℕ → ℕ := fun i => a+i*d
  have hinj : Function.Injective f := by
    intro i j h
    exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel h)
  have he : ((range m).filter (fun i => a+i*d ∈ S)).image f =
      S.filter (fun t => t ∈ block a d m) := by
    ext t
    constructor
    · intro ht
      obtain ⟨i, hi, rfl⟩ := mem_image.mp ht
      obtain ⟨hi₁,hi₂⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨hi₂,mem_image.mpr ⟨i,hi₁,rfl⟩⟩
    · intro ht
      obtain ⟨htS,htB⟩ := mem_filter.mp ht
      obtain ⟨i,hi,rfl⟩ := mem_image.mp htB
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,htS⟩,rfl⟩
  rw [← he, card_image_of_injective _ hinj]
  rfl

theorem mass_bound {k n : ℕ} {S : Finset ℕ} (hs : S ⊆ range n) (hf : Free k S)
    (I : Finset ℕ) (a d m : ℕ → ℕ) (w : ℕ → ℝ) (hd : ∀ i ∈ I, 0 < d i)
    (hc : ∀ t ∈ S, (∑ i ∈ I, if t ∈ block (a i) (d i) (m i) then w i else 0) ≤ 1) :
    (∑ i ∈ I, w i * hits S (a i) (d i) (m i)) ≤ actual k n := by
  calc
    (∑ i ∈ I, w i * hits S (a i) (d i) (m i)) =
        ∑ i ∈ I, ∑ t ∈ S, if t ∈ block (a i) (d i) (m i) then w i else 0 := by
      refine sum_congr rfl fun i hi => ?_
      rw [hits_eq _ _ _ _ (hd i hi), ← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ _t ∈ S, (1 : ℝ) := by
      rw [sum_comm]
      exact sum_le_sum hc
    _ = (S.card : ℝ) := by simp
    _ ≤ actual k n := by
      unfold actual
      exact_mod_cast card_le_rk hs hf

#print axioms hits_le
#print axioms hits_eq
#print axioms mass_bound

end APBudget
