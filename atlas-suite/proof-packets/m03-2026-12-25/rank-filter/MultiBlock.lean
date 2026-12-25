import ProductCounts
namespace M03.RankFilter
theorem multiblock_rank_budget (r k s : Nat) (hs : s ≤ r) :
    let m := 2*r+k+3
    let R := 2*m*k+2*r+8*k+6
    2*(r+k)+6 ≤ 2*m-2*s ∧
    2*(r+k)+6 ≤ R-6*k-2*m*k := by
  dsimp
  omega

theorem multiblock_ratio (m k : Nat) :
    (25^m+4*5^m)^k * 5^k ≤ (25*25^m)^k := by
  have h : 5^m ≤ 25^m := Nat.pow_le_pow_left (by decide) m
  have hh : (25^m+4*5^m)*5 ≤ 25*25^m := by omega
  rw [← Nat.mul_pow]
  exact Nat.pow_le_pow_left hh k

theorem multiblock_ratio_strict (m k : Nat) (hm : 0 < m) (hk : 0 < k) :
    2*(25^m+4*5^m)^k < (25*25^m)^k := by
  have h : 5^m ≤ 25^m := Nat.pow_le_pow_left (by decide) m
  have hp : 0 < 25^m := Nat.pow_pos (by decide)
  have h1 : 5*(25^m+4*5^m) ≤ 25*25^m := by omega
  have h2 := Nat.pow_le_pow_left h1 k
  rw [Nat.mul_pow] at h2
  have h3 : 5 ≤ 5^k := by
    calc 5 = 5^1 := by decide
         _ ≤ 5^k := Nat.pow_le_pow_right (by decide) hk
  have h4 : 0 < (25^m+4*5^m)^k := Nat.pow_pos (by omega)
  have h5 := Nat.mul_le_mul_right ((25^m+4*5^m)^k) h3
  omega

#print axioms multiblock_rank_budget
#print axioms multiblock_ratio
#print axioms multiblock_ratio_strict
end M03.RankFilter
