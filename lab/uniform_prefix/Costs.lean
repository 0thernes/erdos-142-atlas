import Mesh

/-! Prime lift estimates for a pair of complementary intervals and a thin gap. -/
namespace ScaleGrowth

private theorem prime_cost {k p B z i : Nat} (hp : IsPrime p)
    (hk : p ≤ k) (h : p*z ≤ i*B) : (p-1)*r k z ≤ i*r k B := by
  have pos : 0 < p := Nat.lt_of_lt_of_le (by decide) hp.1
  obtain ⟨a,ha⟩ := budget hp hp.1 (Nat.le_refl _) hk B
  have cover : p*p*z ≤ (i*p+0*p)*B := by
    have e := Nat.mul_le_mul_left p h
    grind only
  have c := two_costs (N:=z) (i:=i) (j:=0) (by omega) pos ha ha cover
  apply Nat.le_of_mul_le_mul_left _ pos
  grind only

/-- The two block counts can be rounded up at total cost at most p+1. -/
theorem split_cost {k p B z : Nat} (hp : IsPrime p) (hk : p ≤ k)
    (hz : z ≤ B) : (p-1)*(r k z + r k (B-z)) ≤ (p+1)*r k B := by
  let i := p*z/B
  have lo : i*B ≤ p*z := Nat.div_mul_le_self _ _
  have hi : p*z ≤ (i+1)*B := by
    by_cases h : B = 0
    · have : z = 0 := by omega
      simp [h,this]
    have h1 : i*B + (p*z)%B = p*z := by
      unfold i
      rw [Nat.mul_comm,Nat.div_add_mod]
    have h2 := Nat.mod_lt (p*z) (show 0 < B by omega)
    rw [Nat.succ_mul]
    omega
  have ip : i ≤ p := by
    by_cases h : B = 0
    · simp [i,h]
    apply Nat.le_of_mul_le_mul_right _ (show 0 < B by omega)
    exact Nat.le_trans lo (Nat.mul_le_mul_left _ hz)
  have right : p*(B-z) ≤ (p-i)*B := by
    rw [Nat.mul_sub,Nat.sub_mul]
    omega
  have a := prime_cost hp hk hi
  have b := prime_cost hp hk right
  have e : i+1+(p-i) = p+1 := by omega
  rw [Nat.mul_add,← e,Nat.add_mul]
  exact Nat.add_le_add a b

/-- The loss for the thin interval is at most two prime blocks. -/
theorem gap_cost {k p L : Nat} (hp : IsPrime p) (hk : p ≤ k) (h : p ≤ k-1) :
    (p-1)*r k ((2*L-1)/(k-1)) ≤ 2 * r k L := by
  apply prime_cost hp hk
  have u := Nat.mul_le_mul_right ((2*L-1)/(k-1)) h
  have v := Nat.mul_div_le (2*L-1) (k-1)
  omega

#print axioms split_cost
#print axioms gap_cost
end ScaleGrowth
