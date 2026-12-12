import Dyadic

/-!
# Pointwise decay from the dyadic drop

All sequences are rational. The condition below is convergence to zero
for an eventually nonnegative sequence, using positive rational tolerances.
-/

namespace Dyadic

def Vanishes (f : Nat → Rat) : Prop :=
  ∀ ε : Rat, 0 < ε → ∃ J : Nat, ∀ j, J ≤ j → 0 ≤ f j ∧ f j ≤ ε

private theorem long_enough {ε : Rat} (hε : 0 < ε) : ∃ L : Nat, 4 ≤ (L : Rat)*ε := by
  let q := 4/ε
  let L := q.ceil.toNat
  have hh : q.ceil ≤ (L : Int) := by unfold L; omega
  have hv := Rat.intCast_le_intCast.mpr hh
  rw [Rat.intCast_natCast] at hv
  have hq : q ≤ (L : Rat) := Rat.le_trans Rat.le_ceil hv
  have ht := Rat.mul_le_mul_of_nonneg_right hq (Rat.le_of_lt hε)
  unfold q at ht
  rw [Rat.div_mul_cancel (Rat.ne_of_gt hε)] at ht
  exact ⟨L, ht⟩

/-- If the drop stays at most ε/8, then at each step the residual
either stays below ε or decreases by at least ε/4. -/
private theorem enter {r : Nat → Nat} (hr : Profile r) {ε : Rat} (hε : 0 < ε)
    {J : Nat} (ht : ∀ j, J ≤ j → theta r j ≤ ε/8) (n : Nat) :
    u r (J+n) ≤ ε ∨ 4*u r (J+n) ≤ 4 - (n : Rat)*ε := by
  induction n with
  | zero =>
    right
    have := (u_bound hr J).2
    rw [Nat.add_zero]
    grind
  | succ n ih =>
    have hs := u_step r (J+n)
    have hq := ht (J+n) (Nat.le_add_right _ _)
    have he : ε/8*8 = ε := Rat.div_mul_cancel (by decide)
    rw [← Nat.add_assoc, Rat.natCast_add]
    grind

theorem u_vanishes {r : Nat → Nat} (hr : Profile r) (ht : Vanishes (theta r)) :
    Vanishes (u r) := by
  intro ε hε
  have he : ε/8*8 = ε := Rat.div_mul_cancel (by decide)
  have hp : 0 < ε/8 := by grind
  obtain ⟨J, hj⟩ := ht (ε/8) hp
  obtain ⟨L, hl⟩ := long_enough hε
  refine ⟨J+L, ?_⟩
  intro j h
  refine ⟨(u_bound hr j).1, ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (show J ≤ j by omega)
  have hh := Rat.mul_le_mul_of_nonneg_right
    (Rat.natCast_le_natCast.mpr (show L ≤ n by omega)) (Rat.le_of_lt hε)
  have he' := enter hr hε (J:=J) (fun i hi => (hj i hi).2) n
  grind

theorem win_vanishes {f : Nat → Rat} (hf : Vanishes f) (h : Nat) :
    Vanishes (fun j => win f j h) := by
  induction h with
  | zero =>
    intro ε hε
    exact ⟨0, fun _ _ => ⟨Rat.le_refl, Rat.le_of_lt hε⟩⟩
  | succ h ih =>
    intro ε hε
    have he : ε/2*2 = ε := Rat.div_mul_cancel (by decide)
    have hp : 0 < ε/2 := by grind
    obtain ⟨A, ha⟩ := ih (ε/2) hp
    obtain ⟨B, hb⟩ := hf (ε/2) hp
    refine ⟨A+B, ?_⟩
    intro j hj
    have h₁ := ha j (by omega)
    have h₂ := hb (j+h) (by omega)
    change 0 ≤ win f j (h+1) ∧ win f j (h+1) ≤ ε
    rw [win]
    grind

theorem error_vanishes {r : Nat → Nat} (hr : Profile r) (ht : Vanishes (theta r)) (h : Nat) :
    Vanishes (fun j => error r j h 0) := by
  intro ε hε
  have he : ε/4*4 = ε := Rat.div_mul_cancel (by decide)
  have hp : 0 < ε/4 := by grind
  obtain ⟨A, ha⟩ := u_vanishes hr ht (ε/4) hp
  obtain ⟨B, hb⟩ := win_vanishes ht (h+1) (ε/4) hp
  refine ⟨A+B, ?_⟩
  intro j hj
  have h₁ := ha j (by omega)
  have h₂ := hb j (by omega)
  change 0 ≤ error r j h 0 ∧ error r j h 0 ≤ ε
  rw [error]
  grind

#print axioms u_vanishes
#print axioms win_vanishes
#print axioms error_vanishes

end Dyadic
