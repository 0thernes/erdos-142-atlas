import Bridge
import Variation

/-! The supplied tolerances range over all positive rationals.
The population requirement is 2^b/(2^b+1) of the actual maximum. -/
namespace Stability
open Interval Dyadic

def Stable (k b h : Nat) : Prop :=
  ∀ ε : Rat, 0 < ε → ∃ J : Nat, ∀ j, J ≤ j → Controls k (2^b) j h ε

theorem enlarge {k B j h : Nat} {E F : Rat} (hc : Controls k B j h E)
    (hle : E ≤ F) : Controls k B j h F := by
  refine ⟨Rat.le_trans hc.1 hle, ?_⟩
  intro N w s hl hu hw hm hq hs hn hx
  have ht := hc.2 N w s hl hu hw hm hq hs hn hx
  grind

theorem criterion {k : Nat} (hk : 3 ≤ k) (b h : Nat) :
    Stable k b h ↔ Vanishes (theta (r k)) := by
  constructor
  · intro hs ε hε
    let C : Rat := 2 * ((2^b : Nat) : Rat)
    have hc : 0 < C := Rat.mul_pos (by decide) (Rat.natCast_pos.mpr (Nat.pow_pos (by decide)))
    have he : ε/C*C = ε := Rat.div_mul_cancel (Rat.ne_of_gt hc)
    have hp : 0 < ε/C := by
      apply Rat.lt_of_mul_lt_mul_right (c := C) _ (Rat.le_of_lt hc)
      rw [Rat.zero_mul, he]
      exact hε
    obtain ⟨J, hj⟩ := hs (ε/C) hp
    refine ⟨J+b, ?_⟩
    intro j h'
    refine ⟨theta_nn (profile hk) j, ?_⟩
    have hg : 2^b * 2^(j-b) = (2:Nat)^j := by rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
    have hu : theta (r k) j ≤ C * (ε/C) := converse hk (hj j (by omega)) hg
    rw [Rat.mul_comm, he] at hu
    exact hu
  · intro ht ε hε
    obtain ⟨J, hj⟩ := error_vanishes (profile hk) ht h ε hε
    refine ⟨J+h, ?_⟩
    intro j h'
    obtain ⟨ℓ, hℓ⟩ := Nat.exists_eq_add_of_le (by omega : h ≤ j)
    rw [hℓ, Nat.add_comm]
    exact enlarge (upper hk _ ℓ h) (hj ℓ (by omega)).2

theorem reverse_budget {k b J : Nat} (hk : 3 ≤ k)
    (hJ : b ≤ J) (h H : Nat) (E : Nat → Rat)
    (hc : ∀ j, J ≤ j → j < J+H → Controls k (2^b) j h (E j)) :
    win (theta (r k)) J H ≤ 2 * ((2^b : Nat) : Rat) * win E J H := by
  induction H with
  | zero => rw [win, win, Rat.mul_zero]; exact Rat.le_refl
  | succ H ih =>
    have hs := ih (fun j hj hl => hc j hj (by omega))
    have hg : 2^b * 2^(J+H-b) = (2:Nat)^(J+H) := by
      rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
    have hl := converse hk (hc (J+H) (by omega) (by omega)) hg
    rw [win, win]
    grind

theorem slow_iff_stable {k : Nat} (hk : 3 ≤ k) (b h : Nat) :
    Slow (r k) ↔ Stable k b h :=
  (slow_iff_vanishes (profile hk)).trans (criterion hk b h).symm

#print axioms slow_iff_stable
#print axioms criterion
#print axioms reverse_budget
end Stability
