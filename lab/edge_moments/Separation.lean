import MomentBounds
import SquareRow
import SlackSum
import Threshold

/-! A normalized separating functional at one order below the sharp transfer. -/
set_option autoImplicit false
namespace EdgeTransfer
noncomputable section

variable {E Y : Site}

theorem witness_linear (E Y : Site) (a : ℝ) (f g : Fn) :
    witness E Y (fun S => a*f S + g S) = a * witness E Y f + witness E Y g := by
  unfold witness
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

theorem witness_psd (hk : 3 ≤ E.card) (dis : Disjoint E Y) {g : Fn}
    (h : Deg (Y.card + (E.card+1)/2 - 1) g) :
    0 ≤ witness E Y (fun S => (g S)^2) := by
  obtain ⟨p, dp, eq⟩ := difference_sum dis h
  calc
    0 ≤ amplitude E * (p E)^2 := mul_nonneg (amplitude_pos hk).le (sq_nonneg _)
    _ = amplitude E * ∑ S ∈ proper E, signAt E S * (p S)^2 := by
      rw [signed_eval (E := E) dp.sq (by omega)]
    _ ≤ witness E Y (fun S => (g S)^2) := by
      rw [Finset.mul_sum, witness]
      refine Finset.sum_le_sum fun S hs => ?_
      rw [eq S (mem_proper.mp hs).1, ← mul_assoc]
      exact square_row hk g

theorem violation (hk : 3 ≤ E.card) (dis : Disjoint E Y) :
    witness E Y (fun S => slack E S * (gate Y S)^2) = -1 := by
  have top (S : Site) : slack E (S ∪ Y) * (gate Y (S ∪ Y))^2 = slack E S := by
    rw [slack_context dis]
    simp [gate]
  have rest (S : Site) (hs : S ∈ proper E) (U : Site) (hu : U ∈ proper Y) :
      slack E (S ∪ U) * (gate Y (S ∪ U))^2 = 0 := by
    have miss : ¬ Y ⊆ S ∪ U := by
      intro h
      apply (mem_proper.mp hu).2
      intro i hi
      exact (Finset.mem_union.mp (h hi)).resolve_left
        (fun m => Finset.disjoint_left.mp dis ((mem_proper.mp hs).1 m) hi)
    simp [gate, miss]
  rw [split_weight, baseWeight]
  simp_rw [top]
  rw [signed_eval (slack_deg E) (by omega), slack_full]
  have kill (S : Site) (hs : S ∈ proper E) :
      slack E S + background E Y *
        (∑ U ∈ proper Y, slack E (S ∪ U) * (gate Y (S ∪ U))^2) = slack E S := by
    rw [Finset.sum_eq_zero (rest S hs), mul_zero, add_zero]
  rw [Finset.sum_congr rfl kill, slack_total hk]
  ring

def normalized (E Y : Site) (f : Fn) : ℝ :=
  witness E Y f / witness E Y (fun _ => 1)

/-- Positivity on squares is the quadratic form formulation of the moment test.
The null condition retains every identity of the allowed configurations. -/
structure Separator (ok : Site → Prop) (E Y : Site) (d : ℕ) (L : Fn → ℝ) : Prop where
  linear : ∀ (a : ℝ) (f g : Fn), L (fun S => a*f S + g S) = a*L f + L g
  mass : L (fun _ => 1) = 1
  null : ∀ f : Fn, (∀ S, ok S → f S = 0) → L f = 0
  moments : ∀ T : Site, 0 ≤ L (gate T) ∧ L (gate T) ≤ 1
  psd : ∀ g : Fn, Deg d g → 0 ≤ L (fun S => (g S)^2)
  fails : L (fun S => slack E S * (gate Y S)^2) < 0

theorem separates {ok : Site → Prop} (hk : 3 ≤ E.card) (dis : Disjoint E Y)
    (iso : ∀ S : Site, S ⊂ E → ∀ U : Site, U ⊆ Y → ok (S ∪ U)) :
    Separator ok E Y (Y.card + (E.card+1)/2 - 1) (normalized E Y) := by
  obtain ⟨pos, bound⟩ := mass_moments hk Y
  constructor
  · intro a f g
    unfold normalized
    rw [witness_linear, add_div, mul_div_assoc]
  · exact div_self pos.ne'
  · intro f h
    rw [normalized, support_zero iso h, zero_div]
  · intro T
    exact ⟨div_nonneg (bound T).1 pos.le, (div_le_one pos).mpr (bound T).2⟩
  · intro g hg
    exact div_nonneg (witness_psd hk dis hg) pos.le
  · rw [normalized, violation hk dis]
    exact div_neg_of_neg_of_pos (by norm_num) pos

theorem interval_separator (k t h n : ℕ) (hk : 3 ≤ k) (ht : t ≤ 2^h)
    (hn : contextLength k h ≤ n) :
    ∃ Y : Site, Y.card = t ∧ Disjoint (Finset.range k) Y ∧ Y ⊆ Finset.range n ∧
      Separator (Allowed k n) (Finset.range k) Y (t + (k+1)/2 - 1)
        (normalized (Finset.range k) Y) := by
  obtain ⟨Y, card, dis, sub, iso⟩ := context_bounded k t h hk ht
  have inside := sub.trans (Finset.range_mono hn)
  refine ⟨Y, card, dis, Finset.subset_union_right.trans inside, ?_⟩
  simpa only [card, Finset.card_range] using
    separates (by simpa using hk) dis (restricted inside dis iso)

end
end EdgeTransfer

#print axioms EdgeTransfer.signed_gate
#print axioms EdgeTransfer.mass_moments
#print axioms EdgeTransfer.witness_psd
#print axioms EdgeTransfer.violation
#print axioms EdgeTransfer.separates
#print axioms EdgeTransfer.interval_separator
