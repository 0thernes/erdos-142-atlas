import Weights
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! A single top slice plus its lower slices dominates the signed square
of the alternating difference, even when the context is empty. -/
set_option autoImplicit false
namespace EdgeTransfer
noncomputable section

theorem square_row {E Y S : Site} (hk : 3 ≤ E.card) (g : Fn) :
    amplitude E * signAt E S * (g (S ∪ Y) - ∑ U ∈ proper Y, signAt Y U * g (S ∪ U))^2 ≤
      (1 + amplitude E * signAt E S) * (g (S ∪ Y))^2 +
        background E Y * ∑ U ∈ proper Y, (g (S ∪ U))^2 := by
  have sign_sq (X T : Site) : signAt X T ^ 2 = 1 := by
    unfold signAt
    rw [neg_sq, ← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  let a := amplitude E
  let s := signAt E S
  let z := g (S ∪ Y)
  let u := ∑ U ∈ proper Y, signAt Y U * g (S ∪ U)
  let q := ∑ U ∈ proper Y, (g (S ∪ U))^2
  have ha : 0 < a := amplitude_pos hk
  have hs : s ^ 2 = 1 := sign_sq E S
  have hle : s ≤ 1 := by nlinarith only [hs]
  have cs : u^2 ≤ ((proper Y).card : ℝ) * q := by
    simpa only [sign_sq, Finset.sum_const, nsmul_eq_mul, mul_one] using
      Finset.sum_mul_sq_le_sq_mul_sq (proper Y) (signAt Y) (fun U => g (S ∪ U))
  have payment : (a ^ 2 + a * s) * u^2 ≤ background E Y * q := by
    calc
      _ ≤ a * (a + 1) * u^2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        linarith only [mul_le_mul_of_nonneg_left hle ha.le]
      _ ≤ a * (a + 1) * (((proper Y).card : ℝ) * q) :=
        mul_le_mul_of_nonneg_left cs (by positivity)
      _ = _ := (mul_assoc _ _ _).symm
  change a * s * (z - u)^2 ≤ (1 + a * s) * z^2 + background E Y * q
  have eq : (1 + a * s) * z^2 + (a ^ 2 + a * s) * u^2 =
      a * s * (z - u)^2 + (z + a * s * u)^2 := by
    rw [add_sq z, mul_pow, mul_pow, hs]
    ring
  linarith only [eq, payment, sq_nonneg (z + a * s * u)]

end
end EdgeTransfer

#print axioms EdgeTransfer.square_row
