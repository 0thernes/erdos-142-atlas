import RankFilter
namespace M03.RankFilter
set_option maxHeartbeats 1000000
def prodCount (m : Nat) : Nat × Nat :=
  match m with
  | 0 => (1,0)
  | m+1 => let (z,o) := prodCount m; (9*z+16*o,4*z+21*o)

theorem prodCount_total (m : Nat) : (prodCount m).1 + 4*(prodCount m).2 = 25^m := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [Nat.pow_succ, ← ih]
    simp only [prodCount]
    omega

theorem prodCount_gap (m : Nat) : (prodCount m).1 = (prodCount m).2 + 5^m := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [Nat.pow_succ]
    simp only [prodCount]
    omega

theorem prodCount_formula (m : Nat) : 5*(prodCount m).1 = 25^m + 4*5^m := by
  have h1 := prodCount_total m
  have h2 := prodCount_gap m
  omega

-- Exact ratio numerator: 625 * count / sample space =
-- (25^m + 4*5^m)/(25*25^m). The count is strictly below half alpha^4.
theorem ratio_exact_lt_half (m : Nat) :
    2*(25^m + 4*5^m) < 25 * 25^m := by
  have h : 5^m ≤ 25^m := Nat.pow_le_pow_left (by decide) m
  have hp : 0 < 25^m := Nat.pow_pos (by decide)
  omega

#print axioms prodCount_total
#print axioms prodCount_gap
#print axioms prodCount_formula
#print axioms ratio_exact_lt_half
end M03.RankFilter
