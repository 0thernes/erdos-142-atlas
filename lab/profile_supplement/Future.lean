-- SPDX-License-Identifier: Apache-2.0
-- Alexander Stephen Donahue. AI-assisted verification supplement.
import Gap
import Profile
set_option autoImplicit false

namespace FutureGap
open Adjacent

def GapLower (k L b : Nat) : Prop := ∀ N ≥ L, b ≤ r (k+1) N - r k N

private theorem lower_exists (k L : Nat) :
    ∃ b, GapLower k L b ∧ b ≤ r (k+1) L - r k L ∧
    ∀ x, GapLower k L x → x ≤ r (k+1) L - r k L → x ≤ b :=
  AdjacentWindows.best (GapLower k L) (fun _ _ => Nat.zero_le _) _

/-- Greatest lower bound on the entire future, including the current length. -/
noncomputable def floorGap (k L : Nat) : Nat := Classical.choose (lower_exists k L)

theorem lower (k L : Nat) : GapLower k L (floorGap k L) :=
  (Classical.choose_spec (lower_exists k L)).1

theorem greatest {k L b : Nat} (h : GapLower k L b) : b ≤ floorGap k L :=
  (Classical.choose_spec (lower_exists k L)).2.2 _ h (h L (Nat.le_refl _))

theorem minimum (k L : Nat) :
    ∃ N ≥ L, r (k+1) N - r k N = floorGap k L := by
  apply Classical.byContradiction
  intro no
  have h : GapLower k L (floorGap k L + 1) := by
    intro N hn
    have le := lower k L N hn
    have ne : r (k+1) N - r k N ≠ floorGap k L := fun e => no ⟨N,hn,e⟩
    omega
  have := greatest h
  omega

theorem monotone (k : Nat) {L M : Nat} (le : L ≤ M) : floorGap k L ≤ floorGap k M :=
  greatest (fun N hn => lower k L N (Nat.le_trans le hn))

/-- Extend the short transfer to every N from L, even before the buffer fits. -/
theorem all_future (k L N : Nat) (hk : 3 ≤ k) (le : L ≤ N) :
    r k N + r (k+1) L ≤ r (k+1) N + r k (2*L-1) := by
  by_cases h : 2*L-1 ≤ N
  · exact transfer_short k L N (by omega) h
  · have := mono k (show N ≤ 2*L-1 by omega)
    have := mono (k+1) le
    omega

noncomputable def deficit (k L : Nat) : Nat := r (k+1) L - floorGap k L

theorem comparison (k L : Nat) (hk : 3 ≤ k) :
    r k L ≤ deficit k L ∧ deficit k L ≤ r k (2*L-1) ∧ r k (2*L-1) ≤ 2*r k L := by
  have up := lower k L L (Nat.le_refl _)
  have len := length_mono k L (by omega)
  have h : GapLower k L (r (k+1) L - r k (2*L-1)) := by
    intro N hn
    have := all_future k L N hk hn
    omega
  have := greatest h
  have := subadd k L L
  have := mono k (show 2*L-1 ≤ L+L by omega)
  unfold deficit
  omega

/-- A multiplicative witness certifies a relative all-future floor at once. -/
theorem certificate {k L D : Nat} (hk : 3 ≤ k) (small : D*r k L ≤ r (k+1) L) :
    D * deficit k L ≤ 2*r (k+1) L := by
  obtain ⟨_,a,b⟩ := comparison k L hk
  calc
    _ ≤ D*(2*r k L) := Nat.mul_le_mul_left _ (Nat.le_trans a b)
    _ = 2*(D*r k L) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left 2 small

theorem recovery {k L D : Nat} (hk : 3 ≤ k) (h : D*deficit k L ≤ r (k+1) L) :
    D*r k L ≤ r (k+1) L := Nat.le_trans (Nat.mul_le_mul_left D (comparison k L hk).1) h

/-- In particular the same index has an arbitrarily large permanent surplus. -/
theorem surplus {k L b D : Nat} (hk : 3 ≤ k) (pos : 0 < r k L)
    (big : b+2 ≤ D) (small : D*r k L ≤ r (k+1) L) : b ≤ floorGap k L := by
  have h := Nat.le_trans (Nat.mul_le_mul_right (r k L) big) small
  rw [Nat.add_mul] at h
  have u := Nat.mul_le_mul_left b (show 1 ≤ r k L by omega)
  rw [Nat.mul_one] at u
  obtain ⟨_,v,w⟩ := comparison k L hk
  unfold deficit at v
  omega

#print axioms minimum
#print axioms monotone
#print axioms all_future
#print axioms comparison
#print axioms certificate
#print axioms recovery
#print axioms surplus
end FutureGap
