import Std
namespace B17Pairwise

def sr : Nat → (Nat → Nat) → Nat
| 0, _ => 0
| n+1, f => sr n f + f n

theorem period_shift (f : Nat → Nat) (h : ∀ x, f (x+3) = f x) (m i : Nat) :
    f (3*m+i) = f i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 3*(m+1)+i = (3*m+i)+3 by omega, h, ih]

theorem sum_period3 (f : Nat → Nat) (h : ∀ x, f (x+3) = f x) (m : Nat) :
    sr (3*m) f = m * (f 0 + f 1 + f 2) := by
  induction m with
  | zero => simp [sr]
  | succ m ih =>
    rw [show 3*(m+1) = 3*m+1+1+1 by omega]
    simp only [sr]
    rw [show 3*m+1+1 = 3*m+2 by omega]
    rw [period_shift f h m 2, period_shift f h m 1,
      show 3*m = 3*m+0 by omega] at *
    simp only [Nat.add_zero] at *
    rw [show f (3*m) = f 0 from period_shift f h m 0, ih, Nat.add_mul]
    simp only [Nat.one_mul]
    omega

def sr2 (n : Nat) (g : Nat → Nat → Nat) : Nat := sr n (fun x => sr n (g x))

theorem sum2_period3 (g : Nat → Nat → Nat)
    (hx : ∀ x d, g (x+3) d = g x d) (hd : ∀ x d, g x (d+3) = g x d)
    (m : Nat) :
    sr2 (3*m) g = m * (m * (sr2 3 g)) := by
  unfold sr2
  have hfun : (fun x => sr (3*m) (g x)) =
      fun x => m * (g x 0 + g x 1 + g x 2) := by
    funext x
    exact sum_period3 (g x) (hd x) m
  rw [hfun, sum_period3 _ (by intro x; simp [hx])]
  simp only [sr, Nat.zero_add]
  congr 1
  repeat rw [← Nat.mul_add]

def nu (x : Nat) : Nat := if x % 3 = 0 then 0 else 3

theorem nu_period (x : Nat) : nu (x+3) = nu x := by
  simp [nu, show (x+3)%3 = x%3 by omega]

theorem nu_wrap (m x : Nat) : nu (x % (3*m)) = nu x := by
  unfold nu
  rw [Nat.mod_mod_of_dvd x (show 3 ∣ 3*m by exact ⟨m, rfl⟩)]

theorem nu_plus3mul (x d : Nat) : nu (x+3*d) = nu x := by
  simp [nu, show (x+3*d)%3 = x%3 by omega]

def pair (i j x d : Nat) : Nat := nu (x+i*d) * nu (x+j*d)
def triple (x d : Nat) : Nat := nu x * nu (x+d) * nu (x+2*d)

theorem pair_x (i j x d : Nat) : pair i j (x+3) d = pair i j x d := by
  unfold pair
  rw [show x+3+i*d = x+i*d+3 by omega, show x+3+j*d = x+j*d+3 by omega]
  rw [nu_period, nu_period]

theorem pair_d (i j x d : Nat) : pair i j x (d+3) = pair i j x d := by
  unfold pair
  rw [Nat.mul_add, Nat.mul_add, ← Nat.add_assoc, ← Nat.add_assoc]
  rw [Nat.mul_comm i 3, Nat.mul_comm j 3]
  rw [nu_plus3mul, nu_plus3mul]

theorem triple_x (x d : Nat) : triple (x+3) d = triple x d := by
  unfold triple
  rw [show x+3+d = x+d+3 by omega,show x+3+2*d = x+2*d+3 by omega]
  rw [nu_period, nu_period, nu_period]

theorem triple_d (x d : Nat) : triple x (d+3) = triple x d := by
  unfold triple
  rw [show x+(d+3)=x+d+3 by omega,show x+2*(d+3)=x+2*d+3+3 by omega]
  rw [nu_period, nu_period, nu_period]

theorem mass (m : Nat) : sr (3*m) nu = 6*m := by
  rw [sum_period3 nu nu_period]
  change m*6 = 6*m
  omega

theorem second (m : Nat) : sr (3*m) (fun x => nu x * nu x) = 18*m := by
  rw [sum_period3 _ (by intro x; rw [nu_period])]
  change m*18 = 18*m
  omega

theorem pairs (m i j : Nat) (hi : i < j) (hj : j ≤ 2) :
    sr2 (3*m) (pair i j) = m*m*36 := by
  rw [sum2_period3 (pair i j) (pair_x i j) (pair_d i j)]
  have h : (i=0 ∧ j=1) ∨ (i=0 ∧ j=2) ∨ (i=1 ∧ j=2) := by omega
  rcases h with h | h | h
  all_goals
    rcases h with ⟨rfl,rfl⟩
    change m*(m*36) = m*m*36
    exact (Nat.mul_assoc m m 36).symm

theorem AP3 (m : Nat) : sr2 (3*m) triple = m*m*54 := by
  rw [sum2_period3 triple triple_x triple_d]
  change m*(m*54) = m*m*54
  exact (Nat.mul_assoc m m 54).symm

theorem counting_counterexample (m : Nat) (hm : 0 < m) :
  sr2 (3*m) triple < m*m*72 := by
  rw [AP3]
  exact Nat.mul_lt_mul_of_pos_left (by decide) (Nat.mul_pos hm hm)

#print axioms mass
#print axioms second
#print axioms pairs
#print axioms AP3
#print axioms nu_wrap
#print axioms counting_counterexample
end B17Pairwise

namespace B17Pairwise

theorem nu_cap (x : Nat) : nu x ≤ 3 := by
  unfold nu
  split <;> decide

theorem pair_cyclic (m i j x d : Nat) :
    nu ((x+i*d) % (3*m)) * nu ((x+j*d) % (3*m)) = pair i j x d := by
  simp only [nu_wrap, pair]

theorem triple_cyclic (m x d : Nat) :
    nu (x % (3*m)) * nu ((x+d) % (3*m)) * nu ((x+2*d) % (3*m)) = triple x d := by
  simp only [nu_wrap, triple]

-- Direct all-positive-size obstruction: cleared integer equalities for normalized ν/2.
theorem obstruction (m : Nat) (hm : 0 < m) :
    (∀ x, nu x ≤ 3) ∧ sr (3*m) nu = 2*(3*m) ∧
    sr (3*m) (fun x => nu x * nu x) < 8*(3*m) ∧
    (∀ i j : Nat, i<j → j≤2 → sr2 (3*m) (pair i j) = 4*((3*m)*(3*m))) ∧
    4 * sr2 (3*m) triple = 3 * (8*((3*m)*(3*m))) ∧
    sr2 (3*m) triple < 8*((3*m)*(3*m)) := by
  refine ⟨nu_cap, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mass]; omega
  · rw [second]; omega
  · intro i j hi hj
    rw [pairs m i j hi hj]
    calc
      m*m*36 = (m*m)*(4*(3*3)) := rfl
      _ = 4*((3*m)*(3*m)) := by ac_rfl
  · rw [AP3]
    calc
      4*(m*m*54) = m*m*(4*54) := by ac_rfl
      _ = m*m*(3*8*3*3) := rfl
      _ = 3*(8*((3*m)*(3*m))) := by ac_rfl
  · calc
      sr2 (3*m) triple < m*m*72 := counting_counterexample m hm
      _ = (m*m)*(8*3*3) := rfl
      _ = 8*((3*m)*(3*m)) := by ac_rfl

#print axioms nu_cap
#print axioms pair_cyclic
#print axioms triple_cyclic
#print axioms obstruction
end B17Pairwise
