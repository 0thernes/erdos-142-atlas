import Std

/-!
Structural reductions for two finite progression problems.
Coordinates start at zero. No output of an external search is an axiom here.
-/
namespace Attack18

def Free (A : Nat → Bool) : Prop :=
  ∀ x y z : Nat, x < y → y < z → x + z = 2 * y →
    A x = true → A y = true → A z = true → False

def count (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => count f n + f n

def val (A : Nat → Bool) (x : Nat) := (A x).toNat

theorem count_le (f : Nat → Nat) (n : Nat)
    (h : ∀ i, i < n → f i ≤ 1) : count f n ≤ n := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    rw [count]
    have h₁ := h n (by omega)
    have h₂ := ih (fun i hi => h i (by omega))
    omega

/-- Five low-order ternary digits, each read from one binary digit. -/
def digits : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, i => i % 2 + 3 * digits n (i / 2)

theorem digit_bound (n i : Nat) : 2 * digits n i + 1 ≤ 3^n := by
  induction n generalizing i with
  | zero => simp [digits]
  | succ n ih =>
    rw [digits, Nat.pow_succ]
    have h := ih (i/2)
    omega

def seedCount (A : Nat → Bool) :=
  count (fun i => val A (digits 5 i) + val A (364 - digits 5 i)) 32

/-- Each antipodal pair contributes at most one when the centre is present. -/
theorem central (A : Nat → Bool) (h : Free A) (c : A 182 = true) :
    seedCount A ≤ 32 := by
  apply count_le
  intro i _
  have hb := digit_bound 5 i
  change 2 * digits 5 i + 1 ≤ 243 at hb
  have hh := h (digits 5 i) 182 (364 - digits 5 i) (by omega)
    (by omega) (by omega)
  unfold val
  cases hl : A (digits 5 i) <;> cases hr : A (364 - digits 5 i) <;>
    first | exact (hh hl c hr).elim | decide

theorem split (f : Nat → Nat) (m n : Nat) :
    count f (m+n) = count f m + count (fun i => f (m+i)) n := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    change count f (m+n) + f (m+n) =
      count f m + (count (fun i => f (m+i)) n + f (m+n))
    rw [ih, Nat.add_assoc]

/-- Counts the two blocks [0,181] and [183,364] independently of orientation. -/
theorem heavy (A : Nat → Bool) (h : Free A)
    (card : count (val A) 365 = 65) (near : 32 < seedCount A) :
    A 182 = false ∧
    (33 ≤ count (val A) 182 ∨ 33 ≤ count (fun i => val A (183+i)) 182) := by
  have c : A 182 = false := by
    cases e : A 182 with
    | false => rfl
    | true => have := central A h e; omega
  have z : val A 182 = 0 := by simp [val,c]
  have t := split (val A) 183 182
  change count (val A) 365 = count (val A) 182 + val A 182 +
    count (fun i => val A (183+i)) 182 at t
  exact ⟨c, by omega⟩

/-- The pair search counts full pairs and singleton orbits separately. -/
def paired (A : Nat → Bool) (i : Nat) :=
  (A i && A (211-i)).toNat
def single (A : Nat → Bool) (i : Nat) :=
  (A i != A (211-i)).toNat

theorem reverse_count (f : Nat → Nat) (m n : Nat) :
    count (fun i => f (m+n-1-i)) n = count (fun i => f (m+i)) n := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    change count (fun i => f (m+(n+1)-1-i)) n + f (m+(n+1)-1-n) =
      count (fun i => f (m+i)) (n+1)
    conv => rhs; rw [Nat.add_comm n 1]
    rw [split (fun i => f (m+i)) 1 n]
    have e : (fun i => f (m+(n+1)-1-i)) = (fun i => f ((m+1)+n-1-i)) := by
      funext i
      congr 1
      omega
    rw [e, ih (m+1)]
    rw [show m+(n+1)-1-n = m by omega, Nat.add_comm]
    simp only [count, Nat.add_zero, Nat.zero_add, Nat.add_assoc]

theorem orbit_identity (A : Nat → Bool) (n : Nat) :
    count (val A) n + count (fun i => val A (211-i)) n =
      2 * count (paired A) n + count (single A) n := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    have e : val A n + val A (211-n) = 2 * paired A n + single A n := by
      unfold val paired single
      cases A n <;> cases A (211-n) <;> decide
    simp only [count]
    omega

theorem pair_account (A : Nat → Bool) (card : count (val A) 212 = 44) :
    2 * count (paired A) 106 + count (single A) 106 = 44 := by
  have h := reverse_count (val A) 106 106
  change count (fun i => val A (211-i)) 106 = _ at h
  rw [← orbit_identity, h, ← split]
  exact card

theorem unpaired (A : Nat → Bool) (card : count (val A) 212 = 44)
    (bound : count (paired A) 106 ≤ 19) : 6 ≤ count (single A) 106 := by
  have := pair_account A card
  omega

#print axioms central
#print axioms heavy
#print axioms pair_account
#print axioms unpaired


set_option maxHeartbeats 2000000 in
theorem digit_distinct (i j : Nat) (hi : i < 32) (hj : j < 32)
    (eq : digits 5 i = digits 5 j) : i = j := by
  have h : ∀ u v : Fin 32, digits 5 u.val = digits 5 v.val → u.val = v.val := by
    decide +kernel
  exact h ⟨i,hi⟩ ⟨j,hj⟩ eq

def flip (s x : Nat) := if s ≤ 211 then x else 211 - x
def orient (s : Nat) := if s ≤ 211 then s else 422 - s
def delta (s : Nat) := (211 - orient s) / 2

theorem normalize (x y s : Nat) (h : x < y) (h' : y < 212) (hs : x+y = s) :
    let u := flip s x + delta s
    let v := flip s y + delta s
    u < 212 ∧ v < 212 ∧ u ≠ v ∧ (u + v = 210 ∨ u + v = 211) ∧
    flip s (u - delta s) = x ∧ flip s (v - delta s) = y := by
  by_cases e : s ≤ 211 <;> simp only [flip, delta, orient, e, ite_true, ite_false] <;> omega

theorem ap_invariant (x y z s t : Nat) (hx : x < 212) (hy : y < 212) (hz : z < 212) :
    (flip s x + t) + (flip s z + t) = 2 * (flip s y + t) ↔ x + z = 2 * y := by
  unfold flip
  split <;> omega

#print axioms digit_distinct
#print axioms normalize
#print axioms ap_invariant

end Attack18
