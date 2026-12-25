import Std
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace FourC.GrowingPeriod

theorem finite_remainder_coprime (p q : Nat) (hq : 0 < q)
    (h : ∀ r : Fin q, r.val ≠ 0 → r.val.gcd q = 1)
    (hp : p % q ≠ 0) : Nat.Coprime p q := by
  change p.gcd q = 1
  rw [Nat.gcd_comm p q, Nat.gcd_rec q p]
  exact h ⟨p % q, Nat.mod_lt _ hq⟩ hp

theorem remainder13 : ∀ r : Fin 13, r.val ≠ 0 → r.val.gcd 13 = 1 := by decide
theorem remainder17 : ∀ r : Fin 17, r.val ≠ 0 → r.val.gcd 17 = 1 := by decide
theorem remainder19 : ∀ r : Fin 19, r.val ≠ 0 → r.val.gcd 19 = 1 := by decide
theorem remainder23 : ∀ r : Fin 23, r.val ≠ 0 → r.val.gcd 23 = 1 := by decide
theorem remainder29 : ∀ r : Fin 29, r.val ≠ 0 → r.val.gcd 29 = 1 := by decide
theorem remainder31 : ∀ r : Fin 31, r.val ≠ 0 → r.val.gcd 31 = 1 := by decide
theorem remainder37 : ∀ r : Fin 37, r.val ≠ 0 → r.val.gcd 37 = 1 := by decide
theorem remainder41 : ∀ r : Fin 41, r.val ≠ 0 → r.val.gcd 41 = 1 := by decide
theorem remainder43 : ∀ r : Fin 43, r.val ≠ 0 → r.val.gcd 43 = 1 := by decide
theorem remainder47 : ∀ r : Fin 47, r.val ≠ 0 → r.val.gcd 47 = 1 := by decide

theorem compact_period_cover (p : Nat) (hp : 0 < p) (hbound : p < 266186053068611) :
    ∃ L : Nat, 12 ≤ L ∧ L ≤ 47 ∧ Nat.Coprime p L ∧ 47 * p ≥ L * p := by
  by_cases h13 : p % 13 = 0
  case neg => exact ⟨13, by decide, by decide, finite_remainder_coprime p 13 (by decide) remainder13 h13, Nat.mul_le_mul_right p (by decide)⟩
  by_cases h17 : p % 17 = 0
  case neg => exact ⟨17, by decide, by decide, finite_remainder_coprime p 17 (by decide) remainder17 h17, Nat.mul_le_mul_right p (by decide)⟩
  by_cases h19 : p % 19 = 0
  case neg => exact ⟨19, by decide, by decide, finite_remainder_coprime p 19 (by decide) remainder19 h19, Nat.mul_le_mul_right p (by decide)⟩
  by_cases h23 : p % 23 = 0
  case neg => exact ⟨23, by decide, by decide, finite_remainder_coprime p 23 (by decide) remainder23 h23, Nat.mul_le_mul_right p (by decide)⟩
  by_cases h29 : p % 29 = 0
  case neg => exact ⟨29, by decide, by decide, finite_remainder_coprime p 29 (by decide) remainder29 h29, Nat.mul_le_mul_right p (by decide)⟩
  by_cases h31 : p % 31 = 0
  case neg => exact ⟨31, by decide, by decide, finite_remainder_coprime p 31 (by decide) remainder31 h31, Nat.mul_le_mul_right p (by decide)⟩
  by_cases h37 : p % 37 = 0
  case neg => exact ⟨37, by decide, by decide, finite_remainder_coprime p 37 (by decide) remainder37 h37, Nat.mul_le_mul_right p (by decide)⟩
  by_cases h41 : p % 41 = 0
  case neg => exact ⟨41, by decide, by decide, finite_remainder_coprime p 41 (by decide) remainder41 h41, Nat.mul_le_mul_right p (by decide)⟩
  by_cases h43 : p % 43 = 0
  case neg => exact ⟨43, by decide, by decide, finite_remainder_coprime p 43 (by decide) remainder43 h43, Nat.mul_le_mul_right p (by decide)⟩
  by_cases h47 : p % 47 = 0
  case neg => exact ⟨47, by decide, by decide, finite_remainder_coprime p 47 (by decide) remainder47 h47, Nat.mul_le_mul_right p (by decide)⟩
  have d13 : 13 ∣ p := Nat.dvd_of_mod_eq_zero h13
  have d221 : 221 ∣ p := Nat.Coprime.mul_dvd_of_dvd_of_dvd (m := 13) (n := 17) (by decide) d13 (Nat.dvd_of_mod_eq_zero h17)
  have d4199 : 4199 ∣ p := Nat.Coprime.mul_dvd_of_dvd_of_dvd (m := 221) (n := 19) (by decide) d221 (Nat.dvd_of_mod_eq_zero h19)
  have d96577 : 96577 ∣ p := Nat.Coprime.mul_dvd_of_dvd_of_dvd (m := 4199) (n := 23) (by decide) d4199 (Nat.dvd_of_mod_eq_zero h23)
  have d2800733 : 2800733 ∣ p := Nat.Coprime.mul_dvd_of_dvd_of_dvd (m := 96577) (n := 29) (by decide) d96577 (Nat.dvd_of_mod_eq_zero h29)
  have d86822723 : 86822723 ∣ p := Nat.Coprime.mul_dvd_of_dvd_of_dvd (m := 2800733) (n := 31) (by decide) d2800733 (Nat.dvd_of_mod_eq_zero h31)
  have d3212440751 : 3212440751 ∣ p := Nat.Coprime.mul_dvd_of_dvd_of_dvd (m := 86822723) (n := 37) (by decide) d86822723 (Nat.dvd_of_mod_eq_zero h37)
  have d131710070791 : 131710070791 ∣ p := Nat.Coprime.mul_dvd_of_dvd_of_dvd (m := 3212440751) (n := 41) (by decide) d3212440751 (Nat.dvd_of_mod_eq_zero h41)
  have d5663533044013 : 5663533044013 ∣ p := Nat.Coprime.mul_dvd_of_dvd_of_dvd (m := 131710070791) (n := 43) (by decide) d131710070791 (Nat.dvd_of_mod_eq_zero h43)
  have d266186053068611 : 266186053068611 ∣ p := Nat.Coprime.mul_dvd_of_dvd_of_dvd (m := 5663533044013) (n := 47) (by decide) d5663533044013 (Nat.dvd_of_mod_eq_zero h47)
  have hh := Nat.le_of_dvd hp d266186053068611
  exact False.elim ((Nat.not_lt_of_ge hh) hbound)

theorem phase_difference_unique (p L a b : Nat) (hab : a ≤ b) (hb : b < p)
    (hcop : Nat.Coprime p L) (hd : p ∣ (b-a)*L) : a = b := by
  have hdiv : p ∣ b-a := hcop.dvd_of_dvd_mul_right hd
  by_cases h : a = b
  · exact h
  · have hpos : 0 < b-a := by omega
    have hle := Nat.le_of_dvd hpos hdiv
    omega

theorem growing_period_length (p : Nat) (hp : 0 < p) :
    ∃ L : Nat, 12 ≤ L ∧ L ≤ p+11 ∧ p ∣ L-1 := by
  by_cases hz : 11 % p = 0
  · refine ⟨12, by decide, by omega, ?_⟩
    exact Nat.dvd_of_mod_eq_zero hz
  · let L := p * (11 / p + 1) + 1
    have h11 := Nat.mod_add_div 11 p
    have hr := Nat.mod_lt 11 hp
    have hL : L = p * (11/p) + p + 1 := by
      dsimp [L]
      rw [Nat.mul_add, Nat.mul_one]
    have hb : 12 ≤ L := by rw [hL]; omega
    have hb2 : L ≤ p+11 := by rw [hL]; omega
    refine ⟨L, hb, hb2, 11/p+1, ?_⟩
    simp [L]

theorem coprime_of_dvd_pred (p L : Nat) (hL : 0 < L) (h : p ∣ L-1) : Nat.Coprime p L := by
  change p.gcd L = 1
  have h₀ : p.gcd L ∣ L := Nat.gcd_dvd_right p L
  have h₁ : p.gcd L ∣ L-1 := Nat.dvd_trans (Nat.gcd_dvd_left p L) h
  have h₂ := Nat.dvd_sub h₀ h₁
  have he : L-(L-1)=1 := by omega
  rw [he] at h₂
  exact Nat.dvd_one.mp h₂

theorem all_period_length_budget (p n : Nat) (hp : 0 < p)
    (hn : p*(p+11) ≤ n) : ∃ L, 12 ≤ L ∧ Nat.Coprime p L ∧ p*L ≤ n := by
  obtain ⟨L,h₁,h₂,h₃⟩ := growing_period_length p hp
  exact ⟨L,h₁,coprime_of_dvd_pred p L (by omega) h₃,Nat.le_trans (Nat.mul_le_mul_left p h₂) hn⟩

theorem compact_period_budget (p n : Nat) (hp : 0 < p)
    (hbound : p < 266186053068611) (hn : 47*p ≤ n) :
    ∃ L, 12 ≤ L ∧ Nat.Coprime p L ∧ p*L ≤ n := by
  obtain ⟨L,h₁,h₂,h₃,h₄⟩ := compact_period_cover p hp hbound
  exact ⟨L,h₁,h₃,Nat.le_trans (Nat.mul_le_mul_left p h₂) (by simpa [Nat.mul_comm] using hn)⟩

#print axioms finite_remainder_coprime
#print axioms compact_period_cover
#print axioms phase_difference_unique
#print axioms growing_period_length
#print axioms coprime_of_dvd_pred
#print axioms all_period_length_budget
#print axioms compact_period_budget
end FourC.GrowingPeriod
