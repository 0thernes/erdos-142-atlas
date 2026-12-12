import Decay

/-!
# From dyadic drops to uniform slow variation

Slow variation is stated with multiplicative inequalities over positive
integer arguments. This avoids any choice of extension off the integers.
-/

namespace Dyadic

def density (r : Nat → Nat) (n : Nat) : Rat := (r n : Rat) / (n : Rat)

def Slow (r : Nat → Nat) : Prop :=
  ∀ C : Nat, ∀ ε : Rat, 0 < ε → ∃ N : Nat, 0 < N ∧
    ∀ x y : Nat, N ≤ x → x ≤ y → y ≤ C*x →
      density r x ≤ (1+ε)*density r y ∧ density r y ≤ (1+ε)*density r x

variable {r : Nat → Nat}

private theorem box (hr : Profile r) {j h t : Nat}
    (lo : 2^j ≤ t) (hi : t ≤ 2^(j+(h+1))) :
    density r t ≤ d r j + u r j * d r j ∧
    d r j ≤ density r t + win (theta r) j (h+1) * ((2^(h+1):Nat):Rat) * d r j +
      u r j * d r j ∧
    d r j ≤ ((2^(h+1):Nat):Rat) * density r t := by
  let T := (2:Nat)^(j+(h+1))
  let B := (2:Nat)^(h+1)
  have he : T = 2^j * B := Nat.pow_add 2 j (h+1)
  have ht : 0 < t := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) lo
  have ht' := Rat.natCast_pos.mpr ht
  have hd : density r t * (t:Rat) = r t := Rat.div_mul_cancel (Rat.ne_of_gt ht')
  have hn : 0 ≤ density r t := by
    apply Rat.le_of_mul_le_mul_right _ ht'
    rw [hd, Rat.zero_mul]
    exact Rat.natCast_nonneg
  have h₁ := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr lo)
    (Rat.mul_nonneg (u_bound hr j).1 (Rat.le_of_lt (d_pos hr j)))
  refine ⟨?_, ?_, ?_⟩
  · apply Rat.le_of_mul_le_mul_right _ ht'
    have hu := block hr j t
    rw [← d_mul r j] at hu
    grind
  · let c := T - t
    have hc : T = t+c := (Nat.add_sub_of_le hi).symm
    have hs : (r T:Rat) ≤ (r t:Rat) + r c := by
      rw [← Rat.natCast_add, Rat.natCast_le_natCast, hc]
      exact hr.sub _ _
    have hb := block hr j c
    rw [← d_mul r j] at hb
    have hv := Rat.mul_le_mul_of_nonneg_right (d_drop hr j (h+1)).2
      (show 0 ≤ (T:Rat) from Rat.natCast_nonneg)
    have hq := Rat.mul_le_mul_of_nonneg_right
      (Rat.natCast_le_natCast.mpr (show T ≤ t*B by
        rw [he]; exact Nat.mul_le_mul_right _ lo))
      (Rat.mul_nonneg (win_nn (theta_nn hr) j (h+1)) (Rat.le_of_lt (d_pos hr j)))
    rw [Rat.natCast_mul] at hq
    have hw : d r (j+(h+1)) * (T:Rat) = r T := d_mul _ _
    have hx : (T:Rat) * d r j = ((t:Rat)+c)*d r j := by
      rw [← Rat.natCast_add, ← hc]
    apply Rat.le_of_mul_le_mul_right _ ht'
    change d r j * t ≤ (density r t + win (theta r) j (h+1) * (B:Rat) *
      d r j + u r j * d r j) * t
    grind
  · apply Rat.le_of_mul_le_mul_right _
      (Rat.natCast_pos.mpr (show 0 < (2:Nat)^j by exact Nat.pow_pos (by decide)))
    have hz := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hi) hn
    change (t:Rat) * density r t ≤ (T:Rat) * density r t at hz
    rw [he, Rat.natCast_mul] at hz
    rw [d_mul]
    have hm := Rat.natCast_le_natCast.mpr (hr.mono lo)
    change (r (2^j):Rat) ≤ (B:Rat) * density r t * ((2^j:Nat):Rat)
    grind

/-- A finite comparison inside a box of bounded aspect ratio. -/
theorem compare_box (hr : Profile r) {j h x y : Nat}
    (lx : 2^j ≤ x) (hx : x ≤ 2^(j+(h+1)))
    (ly : 2^j ≤ y) (hy : y ≤ 2^(j+(h+1))) :
    density r x ≤ (1 + error r j h 0 * (((2^(h+1):Nat):Rat)*((2^(h+1):Nat):Rat)))
      * density r y := by
  have hn := (box hr lx hx).1
  have ⟨hp, hq⟩ := (box hr ly hy).2
  have hb := Rat.natCast_le_natCast.mpr (show 1 ≤ (2:Nat)^(h+1) from Nat.pow_pos (by decide))
  have hd := Rat.le_of_lt (d_pos hr j)
  have hu := (u_bound hr j).1
  have hw := win_nn (theta_nn hr) j (h+1)
  have ht := Rat.mul_le_mul_of_nonneg_right hb (Rat.mul_nonneg hu hd)
  have hv := Rat.mul_nonneg (Rat.mul_nonneg hw hd)
    (show 0 ≤ ((2^(h+1):Nat):Rat) from Rat.natCast_nonneg)
  have he : 0 ≤ error r j h 0 := by rw [error]; grind
  have hm := Rat.mul_le_mul_of_nonneg_left hq
    (Rat.mul_nonneg he (Rat.natCast_nonneg (a:=2^(h+1))))
  rw [error] at hm ⊢
  grind

private theorem density_nonneg (r : Nat → Nat) {t : Nat} (ht : 0 < t) :
    0 ≤ density r t := by
  have hp := Rat.natCast_pos.mpr ht
  apply Rat.le_of_mul_le_mul_right _ hp
  rw [density, Rat.div_mul_cancel (Rat.ne_of_gt hp), Rat.zero_mul]
  exact Rat.natCast_nonneg

theorem slow_of_vanishes (hr : Profile r) (ht : Vanishes (theta r)) : Slow r := by
  intro C ε hε
  let h := C.log2 + 1
  let B : Rat := ((2^(h+1):Nat):Rat)
  have hB : 0 < B := Rat.natCast_pos.mpr (Nat.pow_pos (by decide))
  have hp := Rat.mul_pos hB hB
  have he : ε / (B*B) * (B*B) = ε := Rat.div_mul_cancel (Rat.ne_of_gt hp)
  have hq : 0 < ε / (B*B) := by
    apply Rat.lt_of_mul_lt_mul_right _ (Rat.le_of_lt hp)
    rw [he, Rat.zero_mul]
    exact hε
  obtain ⟨J, hj⟩ := error_vanishes hr ht h _ hq
  refine ⟨2^J, Nat.pow_pos (by decide), ?_⟩
  intro x y hx hxy hy
  have xp : 0 < x := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) hx
  have yp := Nat.lt_of_lt_of_le xp hxy
  have xlo := Nat.log2_self_le (Nat.ne_of_gt xp)
  have ylo := Nat.le_trans xlo hxy
  have yhi : y ≤ 2^(x.log2+(h+1)) := by
    have hc : C ≤ 2^h := Nat.le_of_lt Nat.lt_log2_self
    have hu := Nat.mul_le_mul hc (Nat.le_of_lt (Nat.lt_log2_self (n:=x)))
    rw [← Nat.pow_add, show h + (x.log2 + 1) = x.log2 + (h+1) by omega] at hu
    exact Nat.le_trans hy hu
  have xhi := Nat.le_trans hxy yhi
  have hm := (hj x.log2 ((Nat.le_log2 (Nat.ne_of_gt xp)).mpr hx)).2
  have hn := Rat.mul_le_mul_of_nonneg_right hm (Rat.le_of_lt hp)
  rw [he] at hn
  constructor
  · have hw := Rat.mul_le_mul_of_nonneg_right hn (density_nonneg r yp)
    have hv := compare_box hr xlo xhi ylo yhi
    unfold B at hw
    grind
  · have hw := Rat.mul_le_mul_of_nonneg_right hn (density_nonneg r xp)
    have hv := compare_box hr ylo yhi xlo xhi
    unfold B at hw
    grind

theorem vanishes_of_slow (hr : Profile r) (hs : Slow r) : Vanishes (theta r) := by
  intro ε hε
  obtain ⟨N, _, hn⟩ := hs 2 ε hε
  refine ⟨N, ?_⟩
  intro j hj
  have h₀ : N ≤ 2^j := Nat.le_trans hj (Nat.le_of_lt Nat.lt_two_pow_self)
  have h₁ : 2^j ≤ (2:Nat)^(j+1) := by rw [Nat.pow_succ]; omega
  have h₂ : (2:Nat)^(j+1) ≤ 2*2^j := by rw [Nat.pow_succ]; omega
  have h₃ : d r j ≤ (1+ε)*d r (j+1) := (hn _ _ h₀ h₁ h₂).1
  have h₄ := Rat.mul_le_mul_of_nonneg_left (d_step hr j) (Rat.le_of_lt hε)
  refine ⟨theta_nn hr j, ?_⟩
  apply Rat.le_of_mul_le_mul_right _ (d_pos hr j)
  rw [theta_mul hr]
  grind

theorem slow_iff_vanishes (hr : Profile r) : Slow r ↔ Vanishes (theta r) :=
  ⟨vanishes_of_slow hr, slow_of_vanishes hr⟩

#print axioms compare_box
#print axioms slow_of_vanishes
#print axioms vanishes_of_slow
#print axioms slow_iff_vanishes

end Dyadic
