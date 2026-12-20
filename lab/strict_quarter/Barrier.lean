import Record
import History
set_option autoImplicit false
set_option exponentiation.threshold 400
namespace Strict

/-- Keep the terminal value z fixed while tracing back so it controls every
earlier scale in a run of s single steps. -/
private theorem preceding {R g : Nat → Nat} (ini : R 0 ≤ 10*g 0)
    (step : ∀ i, 10*g (i+1) < R (i+1) → R (i+1) ≤ 3*R i ∧ g i ≤ g (i+1))
    {B z : Nat} (hb : 10 ≤ B) (s n : Nat) (hg : g n ≤ z)
    (hn : B * 3^s * z < R n) :
    ∃ t, n = t+s ∧ ∀ i, t ≤ i → i ≤ n →
      B*z < R i ∧ g i ≤ z ∧ R n ≤ 3^(n-i)*R i := by
  induction s generalizing n with
  | zero =>
    rw [Nat.pow_zero, Nat.mul_one] at hn
    refine ⟨n, rfl, fun i hi hj => ?_⟩
    rw [show i = n by omega, Nat.sub_self, Nat.pow_zero, Nat.one_mul]
    exact ⟨hn, hg, Nat.le_refl _⟩
  | succ s ih =>
    have far : B*z < R n :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_right z
        (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))) hn
    have small := Nat.lt_of_le_of_lt (Nat.mul_le_mul hb hg) far
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨hr, hmono⟩ := step n small
      have hprev : B * 3^s * z < R n := by
        rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm _ 3, Nat.mul_assoc 3] at hn
        omega
      obtain ⟨t, ht, run⟩ := ih n (Nat.le_trans hmono hg) hprev
      refine ⟨t, by omega, fun i hi hj => ?_⟩
      by_cases last : i = n+1
      · rw [last, Nat.sub_self, Nat.pow_zero, Nat.one_mul]
        exact ⟨far, hg, Nat.le_refl _⟩
      · obtain ⟨a,b,c⟩ := run i hi (by omega)
        refine ⟨a,b, Nat.le_trans hr ?_⟩
        rw [show n+1-i = n-i+1 by omega, Nat.pow_succ, Nat.mul_comm _ 3, Nat.mul_assoc 3]
        exact Nat.mul_le_mul_left 3 c


/-- A first violation of the uniform ratio bound would force 298 successive
failed selections immediately before the record endpoint. -/
theorem barrier (m R g d f : Nat → Nat)
    (pm : ∀ i, 0 < m i) (pr : ∀ i, 0 < R i) (pg : ∀ i, 0 < g i)
    (ini : R 0 ≤ 10*g 0) (rate : ∀ i, R (i+1) ≤ 11*R i)
    (weak : ∀ i, (m (i+1)=3*m i ∧ R (i+1) ≤ 3*R i ∧ g (i+1)=g i+2*d i ∧
      d i+R (i+1)=3*R i) ∨ R (i+1) ≤ 10*g (i+1))
    (growth : ∀ i, 10*g (i+1) < R (i+1) → 10*g (i+2) < R (i+2) →
      301*g i ≤ 300*g (i+2))
    (fd : ∀ i, f i ≤ d i)
    (fail : ∀ i, 10*g (i+1) < R (i+1) → 10*g (i+2) < R (i+2) →
      10*g (i+3) < R (i+3) → 1000000*g (i+3) < R i →
      (∃ j, 10000*R j ≤ g i ∧ m j*R i ≤ m i*R j ∧
        100000*(m i*R j) ≤ 100001*(m j*R i)) →
      17*(98*g i+200*d i+100*f (i+1)) <
        400*(6*d i+2*d (i+1)+f (i+2)) + 200*g i) :
    ∃ K : Nat, ∀ i, R i ≤ K*g i := by
  have step (i : Nat) (h : 10*g (i+1) < R (i+1)) :
      R (i+1) ≤ 3*R i ∧ g i ≤ g (i+1) := by
    obtain ⟨_,hr,hg,_⟩ := (weak i).resolve_right (Nat.not_le.mpr h)
    exact ⟨hr, by omega⟩
  have weak' (i : Nat) : (m (i+1)=3*m i ∧ R (i+1) ≤ 3*R i ∧
      g (i+1)+2*R (i+1)=g i+6*R i) ∨ R (i+1) ≤ 10*g (i+1) := by
    rcases weak i with ⟨hm,hr,hg,hd⟩ | h
    · exact .inl ⟨hm,hr,by omega⟩
    · exact .inr h
  obtain ⟨L,hL⟩ : ∃ L : Nat, 600000000000000 ≤ L := ⟨_,Nat.le_refl _⟩
  let B := 1000000 * 3^L
  let K := B * 3^300
  have hb : 1000000 ≤ B := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
  have hk : 0 < K := Nat.mul_pos (by omega) (Nat.pow_pos (by decide))
  refine ⟨K, fun n => ?_⟩
  induction n using Nat.strongRecOn with
  | ind n ih =>
    apply Nat.le_of_not_gt
    intro bad
    obtain ⟨t, ht, run⟩ := preceding ini step (B := B) (by omega) 300 n (Nat.le_refl _) bad
    have small (i : Nat) (hi : t ≤ i) (hj : i ≤ n) : B * g i < R i := by
      obtain ⟨h,hg,_⟩ := run i hi hj
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left B hg) h
    have far (i : Nat) (hi : t ≤ i) (hj : i ≤ n) : 10 * g i < R i :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (show 10 ≤ B by omega)) (small i hi hj)
    refine record (fun i => g (t+i)) (fun i => d (t+i)) (fun i => f (t+i))
      (pg _) ?_ (fun i _ => fd (t+i)) ?_ ?_
    · intro i hi
      exact ((weak (t+i)).resolve_right (Nat.not_le.mpr
        (far (t+i+1) (by omega) (by omega)))).2.2.1
    · intro i hi
      change g (t+300) ≤ 3^(300-i)*g (t+i)
      by_cases last : i = 300
      · simp [last]
      · have hr := (run (t+i) (by omega) (by omega)).2.2
        have ub := Nat.le_trans hr (Nat.mul_le_mul_left _ (ih (t+i) (by omega)))
        rw [show n-(t+i) = 300-i by omega, Nat.mul_left_comm _ K] at ub
        rw [← ht]
        exact Nat.le_of_mul_le_mul_left (Nat.le_trans (Nat.le_of_lt bad) ub) hk
    · intro i hi
      apply fail (t+i) (far _ (by omega) (by omega)) (far _ (by omega) (by omega))
        (far _ (by omega) (by omega))
      · have lo := (run (t+i) (by omega) (by omega)).1
        have hi3 := (run (t+i+3) (by omega) (by omega)).2.1
        exact Nat.lt_of_le_of_lt (Nat.mul_le_mul hb hi3) lo
      · exact past m R g pm pr pg ini rate weak' growth L (t+i) hL
          (small _ (by omega) (by omega))

#print axioms barrier
end Strict
