import Maximal
import Stride

/- The denominator P permits exact rational inputs.
The data b j are P times j + (j+1) t(j+1)/t(j). -/
namespace AllStrides
open StrideMaximal
set_option maxHeartbeats 800000

def weight (b : Nat → Nat) (B j : Nat) : Nat :=
  if B < j then 2 * (j * b j - j * b (j-1)) else 0

def Bad (t : Nat → Nat) (r B k : Nat) : Prop :=
  2*B ≤ k ∧ ∃ d, 0 < d ∧ d ≤ k ∧ k+d ≤ r ∧
    t k ^ 2 ≤ t (k-d) * t (k+d)

private theorem noMass (b : Nat → Nat) (B n : Nat) (h : n ≤ B) :
    prefixSum (weight b B) (n+1) = 0 := by
  induction n with
  | zero => simp [prefixSum,weight]
  | succ n ih =>
    rw [prefixSum, ih (by omega), weight, ite_eq_right (by omega)]

-- Telescoping the paid downward jumps bounds all positive variation.
theorem total {b : Nat → Nat} {B r U V D : Nat} (hb : B ≤ r)
    (low : ∀ j, B ≤ j → j ≤ r → U ≤ b j)
    (high : b r ≤ U + V)
    (down : ∀ j, B < j → j ≤ r → j*b (j-1) ≤ j*b j + D) :
    prefixSum (weight b B) (r+1) ≤ 2*r*(D+V) := by
  have aux : ∀ n, B ≤ n → n ≤ r →
      prefixSum (weight b B) (n+1) + 2*(n*U) ≤ 2*(n*b n) + 2*(n*D) := by
    intro n
    induction n with
    | zero => intro hn _; rw [noMass b B 0 (by omega)]; simp
    | succ n ih =>
      intro hn nr
      by_cases h : n < B
      · rw [noMass b B (n+1) (by omega)]
        have := Nat.mul_le_mul_left (n+1) (low (n+1) hn nr)
        omega
      have pr := ih (by omega) (by omega)
      have bn := low n (by omega) (by omega)
      have cost := down (n+1) (by omega) nr
      rw [Nat.add_sub_cancel] at cost
      rw [prefixSum,weight,ite_eq_left (by omega),Nat.add_sub_cancel]
      rw [Nat.succ_mul] at cost
      simp only [Nat.succ_mul] at cost ⊢
      omega
  have hit := aux r hb (by omega)
  have upper := Nat.mul_le_mul_left r high
  rw [Nat.mul_add] at upper
  rw [Nat.mul_assoc, Nat.mul_add]
  omega

theorem interval {b : Nat → Nat} {B i : Nat} (hi : B ≤ i) (j : Nat)
    (hij : i ≤ j) :
    prefixSum (weight b B) (i+1) + 2*((i+1)*b j) ≤
    prefixSum (weight b B) (j+1) + 2*((i+1)*b i) := by
  induction j with
  | zero =>
    have h : i = 0 := by omega
    subst i; omega
  | succ j ih =>
    by_cases eq : i = j+1
    · subst i; omega
    have prev := ih (by omega)
    have inc : (i+1)*b (j+1) ≤
        (i+1)*b j + ((j+1)*b (j+1) - (j+1)*b j) := by
      have h := Nat.mul_le_mul_right (b (j+1)-b j) (show i+1 ≤ j+1 by omega)
      rw [Nat.mul_sub,Nat.mul_sub] at h
      omega
    rw [prefixSucc (weight b B) (j+1),weight,ite_eq_left (by omega),Nat.add_sub_cancel]
    omega

theorem countBad {t b : Nat → Nat} {P r B E D : Nat}
    (pos : ∀ j, j ≤ r → 0 < t j) (hp : 0 < P)
    (defn : ∀ j, j < r → b j * t j = P * (j * t j + (j+1) * t (j+1)))
    (small : 2*E ≤ P*r) (hb : B ≤ r)
    (low : ∀ j, B ≤ j → j ≤ r → P*r ≤ b j + E)
    (high : b r ≤ P*r + E)
    (down : ∀ j, B < j → j ≤ r → j*b (j-1) ≤ j*b j + D)
    (long : ∀ k d, B < d → d ≤ k → k+d ≤ r → t (k-d)*t (k+d) < t k ^ 2) :
    count (Bad t r B) (r+1) * (P*r) ≤ 4*r*(D+2*E) := by
  have mass := total (b:=b) (U:=P*r-E) (V:=2*E) hb
    (fun j hj hr => by have := low j hj hr; omega) (by omega) down
  have cover : ∀ k, k < r+1 → Bad t r B k → Heavy (weight b B) (P*r) (r+1) k := by
    rintro k _ ⟨hk,d,hd,hdk,hkr,fail⟩
    have short : d ≤ B := by
      apply Nat.le_of_not_lt
      intro h
      exact (Nat.not_lt_of_le fail) (long k d (by omega) hdk hkr)
    obtain ⟨i,ilo,ihi,jump⟩ := Stride.witnessJump pos hp defn hd hdk hkr fail
    refine ⟨i+1,i+d+1,by omega,by omega,by omega,?_⟩
    have it := interval (b:=b) (B:=B) (i:=i) (by omega) (i+d) (by omega)
    have bot := low i (by omega) (by omega)
    have scale := Nat.mul_le_mul_left d (show P*r ≤ 2*b i by omega)
    rw [Nat.add_mul (i+1)] at jump
    rw [show i+d+1-(i+1) = d by omega]
    rw [show d*(2*b i) = 2*(d*b i) by grind] at scale
    omega
  have w := weakMaximalOf (weight b B) (P*r) (r+1) (Bad t r B) cover
  rw [show 4*r*(D+2*E) = 2*(2*r*(D+2*E)) by grind]
  omega

/-- One count per center, regardless of how many strides fail there. -/
def Failure (t : Nat → Nat) (r k : Nat) : Prop :=
  ∃ d, 0 < d ∧ d ≤ k ∧ k+d ≤ r ∧ t k ^ 2 ≤ t (k-d) * t (k+d)

private theorem addSmall (t : Nat → Nat) (r B n : Nat) :
    count (Failure t r) n ≤ 2*B + count (Bad t r B) n := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    by_cases h : 2*B ≤ n
    · have eq : Bad t r B n = Failure t r n :=
        propext ⟨fun x => x.2, fun x => ⟨h,x⟩⟩
      rw [countSucc, countSucc, eq]
      omega
    · have u := countSpan (Failure t r) (a:=0) (b:=n+1) (by omega)
      simp only [count, Nat.sub_zero] at u
      rw [countSucc]
      omega

/-- The unit of b is 1/P. The band error B is unscaled.
The conclusion counts all centers with at least one failing stride. -/
theorem countAll {t b : Nat → Nat} {P r B h : Nat}
    (pos : ∀ j, j ≤ r → 0 < t j) (hp : 0 < P) (hr : 0 < r)
    (defn : ∀ j, j < r → b j * t j = P * (j * t j + (j+1) * t (j+1)))
    (low : ∀ j, B ≤ j → j ≤ r → P*r ≤ b j + P*B)
    (high : b r ≤ P*r + P*B)
    (down : ∀ j, B < j → j ≤ r → j*b (j-1) ≤ j*b j + 16*h*(P*B))
    (long : ∀ k d, B < d → d ≤ k → k+d ≤ r → t (k-d)*t (k+d) < t k ^ 2) :
    count (Failure t r) (r+1) ≤ (64*h+10)*B := by
  by_cases small : 2*B ≤ r
  · have sm : 2*(P*B) ≤ P*r := by
      rw [show 2*(P*B) = P*(2*B) by grind]
      exact Nat.mul_le_mul_left P small
    have m := countBad pos hp defn sm (by omega) low high down long
    have large : count (Bad t r B) (r+1) ≤ (64*h+8)*B := by
      apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hp hr)
      refine Nat.le_trans m (Nat.le_of_eq ?_)
      grind
    refine Nat.le_trans (addSmall t r B (r+1)) ?_
    rw [show (64*h+10)*B = 2*B + (64*h+8)*B by grind]
    exact Nat.add_le_add_left large _
  · have u := countSpan (Failure t r) (a:=0) (b:=r+1) (by omega)
    have trivial : count (Failure t r) (r+1) ≤ r+1 := by
      simpa [count] using u
    refine Nat.le_trans trivial (Nat.le_trans (show r+1 ≤ 2*B by omega) ?_)
    exact Nat.mul_le_mul_right B (by omega)

#print axioms total
#print axioms interval
#print axioms countBad
#print axioms countAll
end AllStrides
