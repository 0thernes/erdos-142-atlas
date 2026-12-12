-- SPDX-License-Identifier: Apache-2.0
import StrictProduct
import Mathlib.Data.ZMod.Basic

/-!
# A sharp obstruction to the square lift

The ternary plane has at most four points in any reducible set.
The proof uses closure under sums of distinct points in a hypothetical
five-point example, after normalizing at an extreme point.
-/

namespace StrictProduct

abbrev TernaryPlane := ZMod 3 × ZMod 3

private theorem ternary_double : ∀ x : TernaryPlane, x + x = -x := by decide

private theorem ternary_inj : Function.Injective (fun x : TernaryPlane => x + x) := by
  intro x y h
  exact neg_injective ((ternary_double x).symm.trans (h.trans (ternary_double y)))

/-- Any zero-sum triple in a ternary reducible set has equal first two terms. -/
private theorem ternary_pair {D : Set TernaryPlane} (hd : Reducible D)
    {x y z : TernaryPlane} (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D)
    (eq : x + y = -z) : x = y := by
  have eq₀ := eq_neg_iff_add_eq_zero.mp eq
  have eyz : y + z = x + x := by
    rw [ternary_double, eq_neg_iff_add_eq_zero, add_comm (y + z), ← add_assoc]
    exact eq₀
  have exz : x + z = y + y := by
    rw [ternary_double, eq_neg_iff_add_eq_zero, add_assoc, add_comm z y, ← add_assoc]
    exact eq₀
  have exy : x + y = z + z := eq.trans (ternary_double z).symm
  have sub : ({x,y,z} : Set TernaryPlane) ⊆ D := by
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨hx,hy,hz⟩
  have tx : x ∈ ({x,y,z} : Set TernaryPlane) := by simp
  have ty : y ∈ ({x,y,z} : Set TernaryPlane) := by simp
  have tz : z ∈ ({x,y,z} : Set TernaryPlane) := by simp
  obtain ⟨w,hw,he⟩ := hd _ sub ⟨x,tx⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
  rcases hw with h | h | h
  · subst w
    have e := he y ty z tz eyz
    rw [← e] at eyz
    exact (ternary_inj eyz).symm
  · subst w
    have e := he x tx z tz exz
    rw [← e] at exz
    exact ternary_inj exz
  · subst w
    exact he x tx y ty exy

/-- A reducible subset of the ternary plane contains at most four points. -/
theorem plane_upper {S : Set TernaryPlane} (hs : Reducible S) : S.ncard ≤ 4 := by
  obtain ⟨D,hd,hc,h0,_⟩ := normalize_set ternary_inj hs
  by_contra hbig
  let E := Neg.neg '' D
  have he : E.ncard = D.ncard := Set.ncard_image_of_injective _ neg_injective
  have sub : D ∩ E ⊆ ({0} : Set TernaryPlane) := by
    rintro _ ⟨hu,v,hv,rfl⟩
    exact Set.mem_singleton_iff.mpr (h0 _ hu v hv (neg_add_cancel v))
  have hsmall := Set.ncard_le_ncard sub
  rw [Set.ncard_singleton] at hsmall
  have count := Set.ncard_union_add_ncard_inter D E
  have whole : D ∪ E = Set.univ := by
    apply Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card]
    omega
  have closed : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → x + y ∈ D := by
    intro x hx y hy ne
    have hxy : x + y ∈ D ∪ E := whole.symm ▸ Set.mem_univ _
    rcases hxy with h | ⟨z,hz,eq⟩
    · exact h
    · exact (ne (ternary_pair hd hx hy hz eq.symm)).elim
  obtain ⟨x,hx,hx0⟩ := Set.exists_ne_of_one_lt_ncard (s := D) (by omega) 0
  have nex : ¬D ⊆ {x,0} := by
    intro h
    have h' := Set.ncard_le_ncard h
    rw [Set.ncard_pair hx0] at h'
    omega
  obtain ⟨y,hy,hn⟩ := Set.not_subset.mp nex
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hn
  have hz := closed x hx y hy (Ne.symm hn.1)
  have ha := closed x hx (x+y) hz (by simpa using hn.2)
  have hb := closed y hy (x+y) hz (by simpa using hx0)
  rw [← add_assoc, ternary_double] at ha
  rw [add_comm x y, ← add_assoc, ternary_double] at hb
  have hab : (-x + y) + (-y + x) = 0 := by
    rw [add_assoc, ← add_assoc y, add_neg_cancel, zero_add, neg_add_cancel]
  have hyx := h0 _ ha _ hb hab
  apply hn.1
  exact add_left_cancel (hyx.trans (neg_add_cancel x).symm)

/-- A line with two points and its square meet the plane bound exactly. -/
theorem square_obstruction :
    ∃ S : Set (ZMod 3), Reducible S ∧ S.ncard = 2 ∧
      Reducible (S ×ˢ S) ∧ (S ×ˢ S).ncard = S.ncard ^ 2 ∧
      ∀ T : Set TernaryPlane, Reducible T → T.ncard ≤ S.ncard ^ 2 := by
  let S : Set (ZMod 3) := {0,1}
  have h : Reducible S := by
    intro T hT hne
    obtain ⟨y,hy⟩ := hne
    refine ⟨y,hy,?_⟩
    intro x hx z hz e
    have hit : ∀ a b c : ZMod 3, (a = 0 ∨ a = 1) → (b = 0 ∨ b = 1) →
        (c = 0 ∨ c = 1) → a + c = b + b → a = c := by decide
    exact hit x y z (hT hx) (hT hy) (hT hz) e
  have n : S.ncard = 2 := Set.ncard_pair (by decide : (0 : ZMod 3) ≠ 1)
  have dbl : Function.Injective (fun a : ZMod 3 => a + a) := by
    unfold Function.Injective
    decide
  refine ⟨S,h,n,fibres dbl h (fun _ => S) (fun _ _ => h), ?_, ?_⟩
  · rw [Set.ncard_prod, pow_two]
  · intro T ht
    rw [n]
    exact plane_upper ht

#print axioms plane_upper
#print axioms square_obstruction

end StrictProduct
