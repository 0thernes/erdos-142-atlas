/- A finite, denominator-cleared step in the one-dilation criterion.
   On any finite collection of cutoffs the rational densities can be
   multiplied by a common denominator and represented by b : Nat → Nat. -/
namespace CutoffDoubling

theorem dyadicChain (b : Nat → Nat) (p q D h : Nat)
    (step : ∀ j < h, p * b (2^j * D) ≤ q * b (2^(j+1) * D)) :
    p^h * b D ≤ q^h * b (2^h * D) := by
  induction h with
  | zero => simp
  | succ h ih =>
    have prev := ih (fun j hj => step j (Nat.lt_succ_of_lt hj))
    have last := step h (Nat.lt_succ_self h)
    calc
      p^(h+1) * b D = p * (p^h * b D) := by rw [Nat.pow_succ]; ac_rfl
      _ ≤ p * (q^h * b (2^h * D)) := Nat.mul_le_mul_left p prev
      _ = q^h * (p * b (2^h * D)) := by ac_rfl
      _ ≤ q^h * (q * b (2^(h+1) * D)) := Nat.mul_le_mul_left _ last
      _ = q^(h+1) * b (2^(h+1) * D) := by rw [Nat.pow_succ q]; ac_rfl

theorem withinWindow (b : Nat → Nat) (p q D h n : Nat)
    (decreasing : ∀ i j, i ≤ j → b j ≤ b i) (inWindow : n ≤ 2^h * D)
    (step : ∀ j < h, p * b (2^j * D) ≤ q * b (2^(j+1) * D)) :
    p^h * b D ≤ q^h * b n := by
  exact Nat.le_trans (dyadicChain b p q D h step)
    (Nat.mul_le_mul_left _ (decreasing n _ inWindow))

#print axioms dyadicChain
#print axioms withinWindow

end CutoffDoubling
