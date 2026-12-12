/-! Complementary cuts and dyadic interpolation, Lean 4.35.0. -/
namespace Cuts

def Sub (f : Nat → Nat) : Prop := ∀ x y, f (x+y) ≤ f x + f y
def Mono (f : Nat → Nat) : Prop := ∀ x y, x ≤ y → f x ≤ f y
def F (f : Nat → Nat) (j : Nat) := f (2^j)
def loss (f : Nat → Nat) (j : Nat) := 2 * F f j - F f (j+1)
def error (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | j+1 => error f j + loss f j

def Growth (f : Nat → Nat) : Prop :=
  ∀ p q : Nat, 0 < p → 0 < q → p < 2*q → ∃ J : Nat, ∀ j : Nat, J ≤ j →
    p * F f j < q * F f (j+1)

def AllCuts (f : Nat → Nat) : Prop :=
  ∀ q : Nat, 0 < q → ∃ N : Nat, ∀ x y : Nat, N ≤ x + y →
    q * (f x + f y) ≤ (q+1) * f (x+y)

variable {f : Nat → Nat}

theorem step (sub : Sub f) (j : Nat) : F f (j+1) ≤ 2 * F f j := by
  unfold F
  rw [Nat.pow_succ, Nat.mul_two, Nat.two_mul]
  exact sub _ _

theorem accounting (sub : Sub f) (j : Nat) :
    F f (j+1) + loss f j = 2 * F f j := by
  unfold loss
  have := step sub j
  omega

/-- Split a dyadic interval into two arbitrary pieces. -/
theorem complement (zero : f 0 = 0) (sub : Sub f) (j : Nat) :
    ∀ a b, a + b = 2^j → f a + f b ≤ F f j + error f j := by
  induction j with
  | zero =>
    intro a b he
    rw [Nat.pow_zero] at he
    rcases (show (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) by omega) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      simp [zero, error, F]
  | succ j ih =>
    intro a b he
    rw [Nat.pow_succ, Nat.mul_two] at he
    have ha : ∀ x y, x + y = 2^j + 2^j → x ≤ 2^j →
        f x + f y ≤ F f (j+1) + error f (j+1) := by
      intro x y hxy hx
      have small := ih x (2^j-x) (by omega)
      have large := sub (2^j) (2^j-x)
      rw [show 2^j + (2^j-x) = y by omega] at large
      change f y ≤ F f j + f (2^j-x) at large
      have bal := accounting sub j
      rw [error]
      omega
    by_cases h : a ≤ 2^j
    · exact ha a b he h
    · rw [Nat.add_comm (f a)]
      exact ha b a (by omega) (by omega)

/-- Two complementary cuts control every pair up to the dyadic scale. -/
theorem pair_bound (zero : f 0 = 0) (sub : Sub f) (j x y : Nat)
    (hx : x ≤ 2^j) (hy : y ≤ 2^j) :
    f x + f y ≤ f (x+y) + 2 * error f j + loss f j := by
  have ax := complement zero sub j x (2^j-x) (by omega)
  have ay := complement zero sub j y (2^j-y) (by omega)
  have total := sub (x+y) ((2^j-x)+(2^j-y))
  rw [show x+y+((2^j-x)+(2^j-y)) = 2^(j+1) by rw [Nat.pow_succ, Nat.mul_two]; omega] at total
  change F f (j+1) ≤ _ at total
  have t := sub (2^j-x) (2^j-y)
  have bal := accounting sub j
  omega

/-- For three consecutive pieces, split at the dyadic midpoint. Either a
single piece contains a half, or the two halves each need one cut. -/
theorem three (zero : f 0 = 0) (sub : Sub f) (j : Nat) :
    ∀ x y z, x+y+z = 2^j → f x + f y + f z ≤ F f j + 2 * error f j := by
  induction j with
  | zero =>
    intro x y z he
    rw [Nat.pow_zero] at he
    rcases (show (x=0 ∧ y=0 ∧ z=1) ∨ (x=0 ∧ y=1 ∧ z=0) ∨
        (x=1 ∧ y=0 ∧ z=0) by omega) with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
      simp [zero, error, F]
  | succ j ih =>
    intro x y z he
    rw [Nat.pow_succ, Nat.mul_two] at he
    have bal := accounting sub j
    rw [error]
    have big : ∀ a b c, a+b+c = 2^j+2^j → 2^j ≤ a →
        f a+f b+f c ≤ 2*F f j + 2*error f j := by
      intro a b c eq ha
      have h := ih (a-2^j) b c (by omega)
      have s := sub (2^j) (a-2^j)
      rw [Nat.add_sub_of_le ha] at s
      change f a ≤ F f j + f (a-2^j) at s
      omega
    by_cases hx : 2^j ≤ x
    · have := big x y z he hx
      omega
    by_cases hz : 2^j ≤ z
    · have := big z x y (by omega) hz
      omega
    have a := complement zero sub j x (2^j-x) (by omega)
    have b := complement zero sub j z (2^j-z) (by omega)
    have s := sub (2^j-x) (2^j-z)
    rw [show 2^j-x+(2^j-z) = y by omega] at s
    omega

/-- A sharp bound on the whole triangle, including pieces longer than 2^j. -/
theorem triangle (zero : f 0 = 0) (sub : Sub f) (j x y : Nat)
    (h : x+y ≤ 2^(j+1)) :
    f x + f y ≤ f (x+y) + 2 * error f j + loss f j := by
  rw [Nat.pow_succ, Nat.mul_two] at h
  have big : ∀ a b, a+b ≤ 2^j+2^j → 2^j ≤ a →
      f a + f b ≤ f (a+b) + 2 * error f j + loss f j := by
    intro a b hab ha
    have t := three zero sub j (a-2^j) b (2^j+2^j-(a+b)) (by omega)
    have s := sub (2^j) (a-2^j)
    rw [Nat.add_sub_of_le ha] at s
    change f a ≤ F f j + f (a-2^j) at s
    have u := sub (a+b) (2^j+2^j-(a+b))
    rw [Nat.add_sub_of_le hab, ← Nat.mul_two, ← Nat.pow_succ] at u
    rw [← Nat.mul_two, ← Nat.pow_succ] at t
    change F f (j+1) ≤ _ at u
    have := accounting sub j
    omega
  by_cases hx : 2^j ≤ x
  · exact big x y h hx
  by_cases hy : 2^j ≤ y
  · rw [Nat.add_comm (f x), Nat.add_comm x]
    exact big y x (by omega) hy
  exact pair_bound zero sub j x y (by omega) (by omega)

/-- Charge each loss to the increase in the sampled values. -/
theorem small_error (sub : Sub f) (g : Growth f) (q : Nat) :
    ∃ J, ∀ j, J ≤ j → q * error f j ≤ F f j := by
  obtain ⟨K,hK⟩ := g (2*(2*q)+1) (2*q+1) (by omega) (by omega) (by omega)
  have hcost : ∀ i, K ≤ i → 2*q * loss f i + F f i < F f (i+1) := by
    intro i hi
    have h := hK i hi
    rw [Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.one_mul,
        Nat.mul_comm 2 (2*q), Nat.mul_assoc (2*q), ← accounting sub i, Nat.mul_add] at h
    omega
  have both : ∀ n, 2*q * error f (K+n) ≤ 2*q * error f K + F f (K+n) ∧
      n ≤ F f (K+n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h := hcost (K+n) (by omega)
      rw [← Nat.add_assoc, error, Nat.mul_add]
      omega
  refine ⟨K + 2*q * error f K, ?_⟩
  intro j hj
  obtain ⟨n,rfl⟩ := Nat.le.dest (show K ≤ j by omega)
  have h := both n
  simp only [Nat.mul_assoc] at h hj
  omega

theorem cover (m : Nat) (hm : 0 < m) :
    ∃ j : Nat, m ≤ 2^j ∧ 2^j ≤ 2*m := by
  induction m with
  | zero => omega
  | succ n ih =>
    by_cases hz : n = 0
    · exact ⟨0, by simp [hz], by simp [hz]⟩
    obtain ⟨j,lo,hi⟩ := ih (by omega)
    by_cases h : n+1 ≤ 2^j
    · exact ⟨j,h,by omega⟩
    · exact ⟨j+1, by rw [Nat.pow_succ]; omega, by rw [Nat.pow_succ]; omega⟩

theorem allCuts_of_growth (zero : f 0 = 0) (mono : Mono f) (sub : Sub f)
    (g : Growth f) : AllCuts f := by
  intro q _
  obtain ⟨J,hJ⟩ := small_error sub g (8*q)
  refine ⟨2^J, ?_⟩
  intro x y hn
  obtain ⟨j,lo,hi⟩ := cover (x+y) (Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) hn)
  have hj : J ≤ j+1 := by
    by_cases hc : j+1 < J
    · have a : 2^(j+1) ≤ (2:Nat)^J := Nat.pow_le_pow_right (by decide) (Nat.le_of_lt hc)
      rw [Nat.pow_succ] at a
      have : 0 < (2:Nat)^j := Nat.pow_pos (by decide)
      omega
    · omega
  have e := hJ (j+1) hj
  rw [error, Nat.mul_add, Nat.mul_assoc, Nat.mul_assoc] at e
  have up : F f j ≤ f ((x+y)+(x+y)) := mono (2^j) _ (by omega)
  have dbl := step sub j
  have s := sub (x+y) (x+y)
  have pair := Nat.mul_le_mul_left q (pair_bound zero sub j x y (by omega) (by omega))
  rw [Nat.mul_add q (_ + _) (loss f j), Nat.mul_add q (f (x+y)), Nat.mul_left_comm q 2] at pair
  rw [Nat.succ_mul]
  omega

end Cuts

#print axioms Cuts.pair_bound
#print axioms Cuts.triangle
#print axioms Cuts.small_error
#print axioms Cuts.allCuts_of_growth
