import Spread
import Bound

namespace DigitsWide
open Five

private theorem write {s x w : ℤ} {n : ℕ} (hs : 0 < s)
    (h : Good (15*s) n w x) (j : ℤ) (hj : 0 ≤ j) (hu : j < 9*s) :
    let q := 15*s
    let y := x + q^n * symbol s j
    Good q (n+1) (w + if j < 5*s then 0 else 1) y ∧
      y / q^n = symbol s j ∧ y % q^n = x := by
  let q := 15*s
  let y := x + q^n * symbol s j
  have hq : 0 < q := by unfold q; omega
  have hm : 0 < q^n := Int.pow_pos hq
  have hx : 0 ≤ x ∧ x < q^n := h.1
  have hsym := symbolBand hj hu
  have hl : 0 ≤ symbol s j := by omega
  have hh : symbol s j < q := by unfold q; omega
  have eq : y / q^n = symbol s j ∧ y % q^n = x :=
    (Int.ediv_emod_unique hm).mpr ⟨rfl, hx⟩
  have hy : 0 ≤ y ∧ y < q^(n+1) := by
    refine ⟨Int.add_nonneg hx.1 (Int.mul_nonneg hm.le hl), ?_⟩
    have hp := Int.mul_le_mul_of_nonneg_left (show symbol s j + 1 ≤ q by omega) hm.le
    rw [Int.mul_add, Int.mul_one] at hp
    unfold y
    rw [Int.pow_succ]
    omega
  have prev (i : ℕ) (hi : i < n) : y % q^(i+1) = x % q^(i+1) := by
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ n by omega)
    unfold y
    rw [hr, Int.pow_add, Int.mul_assoc, Int.add_mul_emod_self_left]
  have same (k : ℕ) (hk : k ≤ n) : weight (labels q y) k = weight (labels q x) k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have h₁ : labels q y k = labels q x k := by unfold labels; rw [prev _ hk]
      rw [weight, weight, ih (by omega), h₁]
  have top : labels q y n = if j < 5*s then 0 else 1 := by
    unfold labels label
    rw [Int.emod_eq_of_lt hy.1 hy.2, Int.pow_succ]
    unfold y
    by_cases hj' : j < 5*s
    · rw [ite_eq_left hj']
      have hp := Int.mul_le_mul_of_nonneg_left (show 2*(symbol s j+1) ≤ q by
        unfold symbol q; rw [ite_eq_left hj']; omega) hm.le
      rw [ite_eq_left (show 2 * (x + q^n * symbol s j) < q^n*q by nlinarith [hx.2])]
    · rw [ite_eq_right hj']
      have hp := Int.mul_le_mul_of_nonneg_left (show q ≤ 2*symbol s j by
        unfold symbol q; rw [ite_eq_right hj']; omega) hm.le
      rw [ite_eq_right (show ¬ 2 * (x + q^n * symbol s j) < q^n*q by nlinarith [hx.1])]
  refine ⟨⟨hy, ?_, ?_⟩, eq⟩
  · intro i hi
    by_cases hid : i = n
    · subst i
      apply symbolPrefix (j:=j) hs hj hu
      change y / q^n % q = symbol s j
      rw [eq.1, Int.emod_eq_of_lt hl hh]
    · rw [prev _ (by omega)]
      exact h.2.1 i (by omega)
  · rw [weight, same n (le_refl _), top]
    exact congrArg (fun z => z + if j < 5*s then 0 else 1) h.2.2

theorem outer_pop (s n : ℕ) (hs : 0 < s) :
    Spread.Family (9*s) n 1 (Good (15*(s:ℤ)) n) := by
  induction n with
  | zero =>
    apply Spread.zero
    simp [Good,weight]
  | succ n ih =>
    let q := 15 * (s:ℤ)
    let f (j : Fin (9*s)) : ℤ := if (j.val:ℤ) < 5*(s:ℤ) then 0 else 1
    let g (x : ℤ) (j : Fin (9*s)) := x + q^n * symbol s j.val
    have lift (w x : ℤ) (h : Good q n w x) (j : Fin (9*s)) :
        Good q (n+1) (w + f j) (g x j) ∧
        g x j / q^n = symbol s j.val ∧ g x j % q^n = x :=
      write (s:=s) (by omega) h j.val (by omega) (by omega)
    apply Spread.step ih f (by intro j; unfold f; split <;> omega) g
      (fun w x h j => (lift w x h j).1)
    intro w x v y hx hy j k he
    have a := (lift w x hx j).2
    have b := (lift v y hy k).2
    rw [he] at a
    have e := symbolInj (a.1.symm.trans b.1) (by omega)
    exact ⟨a.2.symm.trans b.2, Fin.ext (by omega)⟩

def Inner (m t : ℕ) (a y : ℤ) : Prop :=
  (0 ≤ y ∧ y < (m:ℤ)^t) ∧
    ∃ g : ℕ → ℤ, Small m t g ∧ energy t g = a ∧ digitSum m t g = y

private theorem energy_shift (n : ℕ) (g : ℕ → ℤ) :
    energy (n+1) g = energy n (fun i => g (i+1)) + g 0 * g 0 := by
  induction n with
  | zero => simp [energy]
  | succ n ih =>
    rw [energy, ih, energy]
    ring

theorem inner_pop (m t : ℕ) (hm : 1 < m) :
    Spread.Family ((m+3)/4) t (m*m) (Inner m t) := by
  induction t with
  | zero =>
    apply Spread.zero
    exact ⟨by simp, fun _ => 0, by simp [Small], rfl, rfl⟩
  | succ t ih =>
    let r := (m+3)/4
    let f (j : Fin r) := (j.val:ℤ)*j.val
    let g (y : ℤ) (j : Fin r) := (j.val:ℤ) + (m:ℤ)*y
    have low (j : Fin r) : 0 ≤ (j.val:ℤ) ∧ 4*(j.val:ℤ) < m := by
      have hj := j.isLt
      unfold r at hj
      omega
    apply Spread.step ih f _ g
    · intro a y h j
      obtain ⟨hy, z, hz, he, hd⟩ := h
      have hj := low j
      let z' : ℕ → ℤ := fun i => match i with | 0 => j.val | l+1 => z l
      refine ⟨?_, z', ?_, ?_, ?_⟩
      · unfold g
        rw [Int.pow_succ]
        constructor
        · exact add_nonneg hj.1 (mul_nonneg (by omega) hy.1)
        · have hp := Int.mul_le_mul_of_nonneg_left (show y+1 ≤ (m:ℤ)^t by omega)
            (show 0 ≤ (m:ℤ) by omega)
          rw [Int.mul_add, Int.mul_one, Int.mul_comm _ ((m:ℤ)^t)] at hp
          omega
      · intro i hi
        cases i with
        | zero => exact hj
        | succ i => exact hz i (by omega)
      · rw [energy_shift]
        change energy t z + f j = a + f j
        rw [he]
      · change (j.val:ℤ) + (m:ℤ)*digitSum m t z = _
        rw [hd]
    · intro a y b z _ _ j k e
      have hj := low j
      have hk := low k
      unfold g at e
      have eq := congrArg (fun v : ℤ => v % m) e
      simp only [Int.add_mul_emod_self_left,
        Int.emod_eq_of_lt hj.1 (show (j.val:ℤ) < m by omega),
        Int.emod_eq_of_lt hk.1 (show (k.val:ℤ) < m by omega)] at eq
      exact ⟨Int.eq_of_mul_eq_mul_left (show (m:ℤ) ≠ 0 by omega) (by omega),
        Fin.ext (by omega)⟩
    · intro j
      unfold f
      have h := low j
      rw [Int.natCast_mul]
      exact ⟨mul_nonneg h.1 h.1,
        mul_le_mul (by omega) (by omega) h.1 (by omega)⟩

#print axioms outer_pop
#print axioms inner_pop
end DigitsWide
