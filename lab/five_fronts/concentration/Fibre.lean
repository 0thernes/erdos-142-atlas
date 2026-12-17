import Spread

namespace Spread
open Finset

private theorem good_mass {X : Type} [Fintype X] (r n B H : ℕ) (w : X → ℤ) (c : ℤ)
    (hr : 0 < r) (hb : 0 < B) (hh : 0 < H) (hn : n ≤ H*H)
    (hvar : ∑ i, ((r:ℤ)*w i-c)^2 ≤ (Fintype.card X:ℤ)*n*((r:ℤ)*B)^2) :
    Fintype.card X ≤ 2 * #{i : X | |(r:ℤ)*w i - c| ≤ 2 * (H:ℤ) * (r * (B:ℤ))} := by
  classical
  let T := (H:ℤ) * (r * (B:ℤ))
  have hp : 0 < T := by unfold T; positivity
  let p i := |(r:ℤ)*w i - c| ≤ 2 * T
  have hsum : ∑ _i : X, 4*T^2 ≤ ∑ i : X, ((if p i then 4*T^2 else 0) + ((r:ℤ)*w i-c)^2) := by
    apply sum_le_sum
    intro i _
    split
    · exact le_add_of_nonneg_right (sq_nonneg _)
    · rename_i h
      change ¬ |(r:ℤ)*w i - c| ≤ 2 * T at h
      rw [zero_add]
      have h' := pow_le_pow_left₀ (show 0 ≤ 2*T by omega) (le_of_not_ge h) 2
      rw [sq_abs] at h'
      nlinarith
  rw [sum_add_distrib, ← sum_filter (p:=p) (f:=fun _ => 4*T^2)] at hsum
  simp only [sum_const, nsmul_eq_mul, card_univ] at hsum
  have hv : ∑ i, ((r:ℤ)*w i-c)^2 ≤ (Fintype.card X:ℤ)*T^2 := by
    apply hvar.trans
    calc
      _ ≤ (Fintype.card X:ℤ)*((H:ℤ)*H)*((r:ℤ)*B)^2 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by exact_mod_cast hn) (by positivity)) (sq_nonneg _)
      _ = _ := by unfold T; ring
  have hb' : (Fintype.card X:ℤ) ≤ 2 * (#{i : X | p i} : ℤ) := by
    apply le_of_mul_le_mul_right _ (show 0 < T^2 by positivity)
    nlinarith [mul_nonneg (Int.natCast_nonneg (Fintype.card X)) (sq_nonneg T)]
  rw [mul_assoc (2:ℤ)]
  exact_mod_cast hb'

private theorem pigeon {X : Type} (s : Finset X) (f : X → ℕ) (W : ℕ)
    (hp : 0 < W) (h : ∀ i ∈ s, f i < W) :
    ∃ j : ℕ, s.card ≤ W * #{i ∈ s | f i = j} ∧ j < W := by
  classical
  let t := range W
  obtain ⟨j, hj, hm⟩ := t.exists_max_image (fun a => #{i ∈ s | f i = a})
    ⟨0, mem_range.mpr hp⟩
  refine ⟨j, ?_, mem_range.mp hj⟩
  have hsum := sum_fiberwise_of_maps_to (s:=s) (t:=t) (g:=f)
    (fun i hi => mem_range.mpr (h i hi)) (fun _ => (1:ℕ))
  simp only [sum_const, smul_eq_mul, mul_one] at hsum
  rw [← hsum]
  calc
    _ ≤ ∑ _k ∈ t, #{i ∈ s | f i = j} := sum_le_sum hm
    _ = _ := by simp [t]

/-- One common value carries a fraction at least 1/(10 H B). -/
theorem fibre {r n B H : ℕ} {P : ℤ → ℤ → Prop} (h : Family r n B P)
    (hr : 0 < r) (hb : 0 < B) (hh : 0 < H) (hn : n ≤ H*H) :
    ∃ (Y : Type) (_ : Fintype Y) (x : Y → ℤ) (a : ℤ), Function.Injective x ∧
      (∀ i, P a (x i)) ∧ r^n ≤ 10 * H * B * Fintype.card Y := by
  classical
  obtain ⟨X, F, w, x, c, card, inj, good, var⟩ := h
  let s := (univ : Finset X).filter (fun i => |(r:ℤ)*w i - c| ≤ 2 * (H:ℤ) * (r * (B:ℤ)))
  have hs : Fintype.card X ≤ 2*s.card := good_mass r n B H w c hr hb hh hn var
  let a := c/(r:ℤ) - 2 * (H:ℤ) * B
  let tag i := (w i-a).toNat
  let W := 4 * H * B + 1
  have bounds (i : X) (hi : i ∈ s) : (tag i : ℤ) = w i - a ∧ tag i < W := by
    have hd := abs_le.mp (mem_filter.mp hi).2
    have rp : 0 < (r:ℤ) := by omega
    have lo := Int.ediv_mul_le c (ne_of_gt rp)
    have up := Int.lt_ediv_add_one_mul_self c rp
    have h₁ : a ≤ w i := by
      apply le_of_mul_le_mul_right _ rp
      unfold a
      linarith
    have h₂ : w i - a < (W:ℤ) := by
      apply lt_of_mul_lt_mul_right _ rp.le
      unfold a W
      push_cast
      linarith
    unfold tag
    omega
  obtain ⟨j, hcard, _⟩ := pigeon s tag W (by unfold W; omega) (fun i hi => (bounds i hi).2)
  let t := s.filter (fun i => tag i = j)
  refine ⟨↥t, inferInstance, fun i => x i.val, (j:ℤ)+a,
    fun _ _ e => Subtype.ext (inj e), ?_, ?_⟩
  · intro i
    obtain ⟨hi, eq⟩ := mem_filter.mp i.property
    have he := (bounds i.val hi).1
    rw [eq] at he
    rw [show (j:ℤ)+a = w i.val by omega]
    exact good i.val
  rw [Fintype.card_coe, ← card]
  have hB : 0 < H * B := Nat.mul_pos hh hb
  calc
    _ ≤ 2 * s.card := hs
    _ ≤ 2 * (W * t.card) := Nat.mul_le_mul_left _ hcard
    _ = (2 * W) * t.card := by ring
    _ ≤ _ := by
      apply Nat.mul_le_mul_right
      unfold W
      rw [mul_assoc 4, mul_assoc 10]
      omega

#print axioms fibre
end Spread
