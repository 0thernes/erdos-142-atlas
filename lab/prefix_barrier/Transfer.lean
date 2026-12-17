import Rows
/-!
# Simultaneous realization of balanced independent rows
Appending one row to the left of the lower words incurs a carry in {0,…,4}.
Four unused cells at the right of each band absorb it. Only the original
digits and doubled digits of an actual integer progression are tested.
-/
namespace Prefix
open Geometry

def digit (q x j : Nat) := x / q^j % q
def high (q x : Nat) := if 2*x < q then 0 else 1
def weight (q x : Nat) : Nat → Nat
  | 0 => 0
  | d+1 => high q (digit q x d) + weight q x d

def Word (q L U H V d x : Nat) : Prop :=
  ∀ j < d, (L ≤ digit q x j ∧ digit q x j < U) ∨
    (H ≤ digit q x j ∧ digit q x j < V)

def Pass (q L U H V : Nat) : Prop :=
  ∀ d A B : Nat, 0 < d → 0 < B →
  (∀ i ≤ 4, A + i*B < q^d) →
  (∀ i ≤ 4, Word q L U H V d (A + i*B)) →
  (∀ i ≤ 4, weight q (A + i*B) d = weight q A d) →
  ∀ j < d, Affine (fun i => digit q (2*(A + i*B)) j)

variable {q L U H V d A B : Nat}

private theorem quotient (hq : 0 < q)
    (ok : ∀ j < d, Affine (fun i => digit q (2*(A + i*B)) j)) :
    Affine (fun i => 2*(A+i*B) / q^d) := by
  induction d with
  | zero =>
    intro i _
    simp only [Nat.pow_zero, Nat.div_one]
    grind
  | succ d ih =>
    intro i hi
    have lower := ih (fun j hj => ok j (by omega)) i hi
    have here := ok d (by omega) i hi
    unfold digit at here
    simp only [Nat.pow_succ, ← Nat.div_div_eq_div_mul]
    apply Nat.eq_of_mul_eq_mul_left hq
    rw [Nat.mul_add, Nat.mul_left_comm q 2]
    have rem (k : Nat) := Nat.mod_add_div (2*(A+k*B) / q^d) q
    have e := rem i
    have f := rem (i+1)
    have g := rem (i+2)
    dsimp only at lower here
    grind

private theorem same (hq : 0 < q) (x y j : Nat) (hj : j < d) :
    digit q (x + y*q^d) j = digit q x j := by
  obtain ⟨z,hz⟩ := Nat.pow_dvd_pow q (show j+1 ≤ d from hj)
  unfold digit
  rw [hz, Nat.pow_succ, show y * (q^j*q*z) = q^j * (q*(y*z)) by grind,
      Nat.add_mul_div_left _ _ (Nat.pow_pos hq), Nat.add_mul_mod_self_left]

private theorem keep (hq : 0 < q) (x y : Nat) :
    weight q (x + y*q^d) d = weight q x d := by
  have h (k : Nat) (hk : k ≤ d) : weight q (x+y*q^d) k = weight q x k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [weight, weight, same hq x y k hk, ih (by omega)]
  exact h d (Nat.le_refl _)

private theorem carry (ha : A < q^d) (hb : B < q^d) {i : Nat} (hi : i ≤ 4) :
    (A+i*B)/q^d ≤ 4 := by
  have h := Nat.mul_le_mul_right B hi
  have h' : (A+i*B)/q^d < 5 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
  omega

private theorem splitTop (hq : 0 < q) (x z : Nat) :
    (x+z*q^d)/q^d = z+x/q^d := by
  rw [Nat.mul_comm z, Nat.add_mul_div_left _ _ (Nat.pow_pos hq), Nat.add_comm]

private theorem doubled (hq : 0 < q) (x w : Nat)
    (lo : q*w ≤ 2*(x/q^d)) (hi : 2*(x/q^d)+1 < q*(w+1)) :
    2*x/q^(d+1) = w := by
  have hp : 0 < q^d := Nat.pow_pos hq
  have h := Nat.mod_add_div x (q^d)
  have h' := Nat.mod_lt x hp
  have e : 2*(x/q^d) ≤ 2*x/q^d := (Nat.le_div_iff_mul_le hp).mpr (by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _))
  have f : 2*x/q^d < 2*(x/q^d)+2 := (Nat.div_lt_iff_lt_mul hp).mpr (by
    rw [Nat.add_mul, Nat.mul_assoc, ← Nat.mul_add]; apply Nat.mul_lt_mul_of_pos_left _ (by decide); grind)
  rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]
  have a : w ≤ 2*x/q^d/q := (Nat.le_div_iff_mul_le hq).mpr (by rw [Nat.mul_comm]; omega)
  have b : 2*x/q^d/q < w+1 := (Nat.div_lt_iff_lt_mul hq).mpr (by rw [Nat.mul_comm (w+1) q]; omega)
  omega

private theorem step (hq : 0 < q) (hu : 2*U ≤ q) (hh : q ≤ 2*H) (hv : V ≤ q)
    (r : Row q L (U-4) H (V-4)) (ha : A < q^d) (hb : B < q^d)
    {i : Nat} (hi : i ≤ 4) :
    let y := A + r.a*q^d + i*(B+r.b*q^d)
    ((L ≤ digit q y d ∧ digit q y d < U) ∨
     (H ≤ digit q y d ∧ digit q y d < V)) ∧
    high q (digit q y d) = r.h i % 2 ∧ 2*y/q^(d+1) = r.h i := by
  intro y
  have e : y/q^d = r.a+i*r.b + (A+i*B)/q^d := by
    rw [show y = A+i*B + (r.a+i*r.b)*q^d by unfold y; grind, splitTop hq]
  have left := r.lo i hi
  have right := r.hi i hi
  have c := carry ha hb hi
  have c0 := Nat.zero_le ((A+i*B)/q^d)
  have sub (x : Nat) : x-4 = 0 ∨ x-4 + 4 = x := by omega
  have su := sub U
  have sv := sub V
  let k := r.h i / 2
  have p : q*k ≤ y/q^d ∧ y/q^d < q*k + q := by
    unfold k
    split at left <;> split at right <;> omega
  let t := y/q^d - q*k
  have et : y/q^d = t + q*k := by unfold t; omega
  have ht : t < q := by omega
  have ed : digit q y d = t := by
    unfold digit
    rw [et, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht]
  rw [ed]
  have h2 : q * r.h i = 2*(q*k) + q*(r.h i % 2) := by
    conv => lhs; rhs; rw [show r.h i = 2*k + r.h i % 2 by unfold k; omega]
    grind
  change q * r.h i = 2*(q*(r.h i/2)) + q*(r.h i%2) at h2
  change y/q^d = t + q*(r.h i/2) at et
  by_cases odd : r.h i % 2 = 0
  · simp only [odd, ite_true, Nat.mul_zero] at left right h2
    refine ⟨Or.inl (by omega), ?_, doubled hq _ _ (by omega) ?_⟩
    · unfold high; split <;> omega
    · rw [Nat.mul_add, Nat.mul_one]; omega
  · simp only [ite_eq_right odd] at left right
    rw [show r.h i % 2 = 1 by omega, Nat.mul_one] at h2
    refine ⟨Or.inr (by omega), ?_, doubled hq _ _ (by omega) ?_⟩
    · unfold high; split <;> omega
    · rw [Nat.mul_add, Nat.mul_one]; omega

private theorem extend (_hq : 0 < q) {x a : Nat} (hx : x < q^d) (ha : a < q) :
    x+a*q^d < q^(d+1) := by
  have h := Nat.mul_le_mul_right (q^d) (show a+1 ≤ q from ha)
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm q] at h
  rw [Nat.pow_succ]; omega

private theorem inheritWord (hq : 0 < q) {x y : Nat} (hx : Word q L U H V d x)
    (top : (L ≤ digit q (x+y*q^d) d ∧ digit q (x+y*q^d) d < U) ∨
           (H ≤ digit q (x+y*q^d) d ∧ digit q (x+y*q^d) d < V)) :
    Word q L U H V (d+1) (x+y*q^d) := by
  intro j hj
  by_cases h : j = d
  · exact h.symm ▸ top
  · have hj' : j < d := by omega
    rw [same hq x y j hj']
    exact hx j hj'

private theorem inheritTest (hq : 0 < q) (a b : Nat)
    (ok : ∀ j < d+1, Affine (fun i => digit q (2*(A+a*q^d + i*(B+b*q^d))) j)) :
    ∀ j < d, Affine (fun i => digit q (2*(A+i*B)) j) := by
  intro j hj
  have u := ok j (by omega)
  have ee (i : Nat) : digit q (2*(A+a*q^d + i*(B+b*q^d))) j =
      digit q (2*(A+i*B)) j := by
    rw [show 2*(A+a*q^d + i*(B+b*q^d)) = 2*(A+i*B) + (2*(a+i*b))*q^d by grind,
        same hq _ _ _ hj]
  simpa only [ee] using u

theorem realize (hq : 0 < q) (hu : 2*U ≤ q) (hh : q ≤ 2*H) (hv : V ≤ q)
    (rows : List (Row q L (U-4) H (V-4))) :
    ∃ A B : Nat, A < q^rows.length ∧ B < q^rows.length ∧
      (∀ i ≤ 4, Word q L U H V rows.length (A+i*B)) ∧
      (∀ i ≤ 4, weight q (A+i*B) rows.length = (rows.map fun r => r.h i % 2).sum) ∧
      ((∀ j < rows.length, Affine (fun i => digit q (2*(A+i*B)) j)) →
        ∀ r ∈ rows, Affine r.h) := by
  induction rows with
  | nil =>
    refine ⟨0,0,by simp,by simp,?_,?_,by simp⟩
    · intro i hi j hj; simp at hj
    · simp [weight]
  | cons r rs ih =>
    obtain ⟨A,B,ha,hb,words,weights,valid⟩ := ih
    simp only [List.length_cons]
    refine ⟨A+r.a*q^rs.length, B+r.b*q^rs.length, extend hq ha r.ha,
      extend hq hb r.hb, ?_, ?_, ?_⟩
    · intro i hi
      have t := (step hq hu hh hv r ha hb hi).1
      rw [show A+r.a*q^rs.length + i*(B+r.b*q^rs.length) =
        A+i*B + (r.a+i*r.b)*q^rs.length by grind] at t ⊢
      exact inheritWord hq (words i hi) t
    · intro i hi
      rw [weight, (step hq hu hh hv r ha hb hi).2.1]
      rw [show A+r.a*q^rs.length + i*(B+r.b*q^rs.length) =
        A+i*B + (r.a+i*r.b)*q^rs.length by grind, keep hq, weights i hi]
      simp
    · intro ok s hs
      rcases List.mem_cons.mp hs with h | h
      · subst s
        have e := quotient hq ok
        intro i hi
        have u := e i hi
        dsimp only at u
        rw [(step hq hu hh hv r ha hb (i:=i) (by omega)).2.2,
            (step hq hu hh hv r ha hb (i:=i+2) (by omega)).2.2,
            (step hq hu hh hv r ha hb (i:=i+1) (by omega)).2.2] at u
        exact u
      · exact valid (inheritTest hq r.a r.b ok) s h

/-- The high-weight balance of independently chosen rows can be enforced in
one integer progression. An extra leading digit absorbs the final carry. -/
theorem transfer (hq : 0 < q) (hu : 2*U ≤ q) (hh : q ≤ 2*H) (hv : V ≤ q)
    (wide : L+5 ≤ U)
    (rows : List (Row q L (U-4) H (V-4)))
    (balance : ∀ i ≤ 4, (rows.map fun r => r.h i % 2).sum =
                           (rows.map fun r => r.h 0 % 2).sum)
    (bad : ∃ r ∈ rows, ¬ Affine r.h) : ¬ Pass q L U H V := by
  obtain ⟨A,B,ha,hb,words,weights,valid⟩ := realize hq hu hh hv rows
  obtain ⟨r,hr,hn⟩ := bad
  intro pass
  apply hn
  refine valid ?_ r hr
  have pos : 0 < B := by
    by_cases z : B = 0
    · exfalso
      apply hn
      refine valid ?_ r hr
      intro j hj i hi
      simp [z, Nat.two_mul]
    · omega
  let d := rows.length
  have eq (i : Nat) : A+L*q^d + i*B = A+i*B + L*q^d := by grind
  have cap (i : Nat) (hi : i ≤ 4) :
      L ≤ digit q (A+i*B+L*q^d) d ∧ digit q (A+i*B+L*q^d) d < U := by
    have c := carry ha hb hi
    change (A+i*B)/q^d ≤ 4 at c
    have c0 := Nat.zero_le ((A+i*B)/q^d)
    unfold digit
    rw [splitTop hq, Nat.mod_eq_of_lt (by omega)]
    omega
  have space (i : Nat) (hi : i ≤ 4) : A+L*q^d+i*B < q^(d+1) := by
    have c := carry ha hb hi
    change (A+i*B)/q^d ≤ 4 at c
    rw [eq, Nat.pow_succ, Nat.mul_comm (q^d)]
    apply (Nat.div_lt_iff_lt_mul (Nat.pow_pos hq)).mp
    rw [splitTop hq]
    omega
  have allwords (i : Nat) (hi : i ≤ 4) : Word q L U H V (d+1) (A+L*q^d+i*B) := by
    rw [eq]
    exact inheritWord hq (words i hi) (Or.inl (cap i hi))
  have count (i : Nat) (hi : i ≤ 4) : weight q (A+L*q^d+i*B) (d+1) =
      (rows.map fun r => r.h 0 % 2).sum := by
    rw [eq, weight, keep hq, weights i hi, balance i hi]
    have lt := (cap i hi).2
    unfold high
    rw [ite_eq_left (by omega), Nat.zero_add]
  have equal (i : Nat) (hi : i ≤ 4) : weight q (A+L*q^d+i*B) (d+1) =
      weight q (A+L*q^d) (d+1) := by
    rw [count i hi]
    simpa using (count 0 (by decide)).symm
  apply inheritTest hq L 0
  simpa using pass (d+1) (A+L*q^d) B (by omega) pos space allwords equal

#print axioms transfer
end Prefix
