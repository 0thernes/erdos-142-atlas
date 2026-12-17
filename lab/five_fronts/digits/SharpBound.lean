import Realize
namespace Sharp
open Geometry Prefix

private theorem four : ¬ Pass 4 0 2 2 4 := by
  intro pass
  have space : ∀ i ≤ 4, 3 + i*5 < 4^3 := by intro i hi; omega
  have words : ∀ i ≤ 4, Word 4 0 2 2 4 3 (3+i*5) := by
    intro i hi j hj
    have h : digit 4 (3+i*5) j < 4 := Nat.mod_lt _ (by decide)
    omega
  have eq : ∀ i ≤ 4, weight 4 (3+i*5) 3 = weight 4 3 3 := by
    intro i hi
    rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 by omega) with rfl|rfl|rfl|rfl|rfl <;> decide
  have bad := pass 3 3 5 (by decide) (by decide) space words eq 1 (by decide) 0 (by decide)
  exact (by decide : ¬ (digit 4 (2*(3+0*5)) 1 + digit 4 (2*(3+2*5)) 1 =
      2*digit 4 (2*(3+1*5)) 1)) bad

theorem sharp_upper {q L U H V : Nat} (hL : L ≤ U) (hU : 2*U ≤ q) (hH : q ≤ 2*H)
    (hV : H ≤ V) (ht : V ≤ q) (pass : Pass q L U H V) :
    5*((U-L)+(V-H)) ≤ 3*q+5 := by
  apply Classical.byContradiction
  intro hbad
  have bad : 3*q+5 < 5*((U-L)+(V-H)) := by omega
  by_cases h : 6 ≤ q
  · exact impossible ⟨h,hL,hU,hH,hV,ht,bad⟩ pass
  · have k : q=4 ∧ L=0 ∧ U=2 ∧ H=2 ∧ V=4 := by omega
    rcases k with ⟨rfl,rfl,rfl,rfl,rfl⟩
    exact four pass

private theorem avoids (A B : Nat) (avoid : ∀ i ≤ 4, (A+i*B)%5 ≠ 2) : B%5 = 0 := by
  have small : ∀ a b : Fin 5, b.val ≠ 0 →
      ∃ i : Fin 5, (a.val + i.val*b.val)%5 = 2 := by decide
  by_cases z : B%5=0
  · exact z
  obtain ⟨i,hit⟩ := small ⟨A%5,by omega⟩ ⟨B%5,by omega⟩ z
  apply False.elim
  apply avoid i.val (by omega)
  change (A%5 + i.val*(B%5))%5 = 2 at hit
  rw [Nat.add_mod, Nat.mul_mod]
  rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, Nat.mod_mod] at hit
  exact hit

private theorem divStep (d A B : Nat)
    (words : ∀ i ≤ 4, Word 5 0 2 3 5 d (A+i*B)) : 5^d ∣ B := by
  induction d generalizing A B with
  | zero => simp
  | succ d ih =>
    have z := avoids A B (by
      intro i hi
      have r := words i hi 0 (by omega)
      simp only [digit,Nat.pow_zero,Nat.div_one] at r
      omega)
    obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero z
    have next (i : Nat) (hi : i ≤ 4) : Word 5 0 2 3 5 d (A/5+i*t) := by
      intro j hj
      have a := words i hi (j+1) (by omega)
      have e : digit 5 (A+i*B) (j+1) = digit 5 (A/5+i*t) j := by
        unfold digit
        rw [Nat.pow_succ,Nat.mul_comm (5^j),← Nat.div_div_eq_div_mul, ht,
          Nat.mul_left_comm i 5, Nat.add_mul_div_left _ _ (by decide)]
      rwa [e] at a
    rw [ht,Nat.pow_succ,Nat.mul_comm (5^d)]
    exact Nat.mul_dvd_mul_left 5 (ih _ _ next)

/-- At radix five the four noncentral digits contain no such progression at any depth. -/
theorem extremizer : Pass 5 0 2 3 5 := by
  intro d A B _ pos cap words
  have z := Nat.le_of_dvd pos (divStep d A B words)
  have y := cap 1 (by decide)
  omega

theorem sharp_attained :
    ∃ q L U H V : Nat, 2 ≤ q ∧ q%2=1 ∧ L ≤ U ∧ 2*U ≤ q ∧ q ≤ 2*H ∧ H ≤ V ∧ V ≤ q ∧
      Pass q L U H V ∧ 5*((U-L)+(V-H)) = 3*q+5 :=
  ⟨5,0,2,3,5,by decide,by decide,by decide,by decide,by decide,by decide,by decide,
    extremizer,by decide⟩
#print axioms sharp_upper
#print axioms extremizer
#print axioms sharp_attained
end Sharp
