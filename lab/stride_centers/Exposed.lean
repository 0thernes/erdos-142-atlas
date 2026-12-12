import Variation

/-! A single count controls every chord through the row, including unequal
distances to its endpoints. All comparisons use powers of integers. -/
namespace Exposed

open StrideMaximal AllStrides
set_option maxHeartbeats 800000

variable {t b : Nat → Nat} {P r B h i j k : Nat}

/-- Compare the geometric mean of the left ratios with a fixed ratio. -/
private theorem leftProduct {x y : Nat} (hx : 0 < x) (hy : 0 < y)
    (lt : i < k) (step : ∀ p, i ≤ p → p < k → t p * x < t (p+1) * y) :
    t i * x^(k-i) < t k * y^(k-i) := by
  induction k with
  | zero => omega
  | succ k ih =>
    have last := step k (by omega) (by omega)
    by_cases eq : i = k
    · subst i
      simpa using last
    have prev := ih (by omega) (fun p lo hi => step p lo (by omega))
    rw [show k.succ-i = (k-i)+1 by omega, Nat.pow_succ, Nat.pow_succ]
    calc
      _ = t i * x^(k-i) * x := by rw [Nat.mul_assoc]
      _ < t k * y^(k-i) * x := Nat.mul_lt_mul_of_pos_right prev hx
      _ = t k * x * y^(k-i) := by rw [Nat.mul_right_comm]
      _ < t (k+1) * y * y^(k-i) :=
        Nat.mul_lt_mul_of_pos_right last (Nat.pow_pos hy)
      _ = _ := by rw [Nat.mul_right_comm, Nat.mul_assoc]

/-- Compare the geometric mean of the right ratios with a fixed ratio. -/
private theorem rightProduct {x y : Nat} (hx : 0 < x) (hy : 0 < y)
    (lt : k < j) (step : ∀ q, k ≤ q → q < j → x * t (q+1) < y * t q) :
    x^(j-k) * t j < y^(j-k) * t k := by
  induction j with
  | zero => omega
  | succ j ih =>
    have last := step j (by omega) (by omega)
    by_cases eq : k = j
    · subst k
      simpa using last
    have prev := ih (by omega) (fun q lo hi => step q lo (by omega))
    rw [show j.succ-k = (j-k)+1 by omega, Nat.pow_succ, Nat.pow_succ]
    calc
      _ = x^(j-k) * (x * t (j+1)) := by rw [Nat.mul_assoc]
      _ < x^(j-k) * (y * t j) := Nat.mul_lt_mul_of_pos_left last (Nat.pow_pos hx)
      _ = y * (x^(j-k) * t j) := by rw [Nat.mul_left_comm]
      _ < y * (y^(j-k) * t k) := Nat.mul_lt_mul_of_pos_left prev hy
      _ = _ := by rw [Nat.mul_left_comm, Nat.mul_assoc]

/-- A geometric mean on the left larger than every right ratio gives
strict separation from the chord, even when the endpoints are unbalanced. -/
theorem chord (pos : ∀ p, p ≤ r → 0 < t p) (ik : i < k) (kj : k < j) (jr : j ≤ r)
    (step : ∀ q, k ≤ q → q < j → t i * (t (q+1))^(k-i) < t k * (t q)^(k-i)) :
    t i^(j-k) * t j^(k-i) < t k^(j-i) := by
  have pr := rightProduct (t := fun q => t q^(k-i))
    (pos i (by omega)) (pos k (by omega)) kj step
  rw [show j-i = (j-k)+(k-i) by omega, Nat.pow_add]
  exact pr

def Failure (t : Nat → Nat) (r k : Nat) : Prop :=
  ∃ i j, i < k ∧ k < j ∧ j ≤ r ∧ t k^(j-i) ≤ t i^(j-k) * t j^(k-i)

/-- Every ratio strictly to the left of a light center and above the
cutoff dominates every ratio on its right. -/
theorem separated (pos : ∀ p, p ≤ r → 0 < t p) (hp : 0 < P)
    (defn : ∀ p, p < r → b p * t p = P * (p * t p + (p+1) * t (p+1)))
    (small : 2*B ≤ r)
    (low : ∀ p, B ≤ p → p ≤ r → P*r ≤ b p + P*B)
    (light : ¬ Heavy (weight b B) (P*r) (r+1) k)
    {p q : Nat} (bp : B ≤ p) (pk : p < k) (kq : k ≤ q) (qr : q < r) :
    t p * t (q+1) < t (p+1) * t q := by
  apply Nat.lt_of_not_le
  intro rev
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show p ≤ q by omega)
  rw [Nat.mul_comm (t p)] at rev
  have jump := Stride.jump pos hp defn qr rev
  have it := interval (b:=b) (B:=B) bp (p+d) (by omega)
  have bot := low p bp (by omega)
  have sm := Nat.mul_le_mul_left P small
  rw [show P*(2*B) = 2*(P*B) by grind] at sm
  have scale := Nat.mul_le_mul_left d (show P*r ≤ 2*b p by omega)
  apply light
  refine ⟨p+1,p+d+1,by omega,by omega,by omega,?_⟩
  rw [Nat.add_mul (p+1)] at jump
  rw [show p+d+1-(p+1) = d by omega]
  rw [show d*(2*b p) = 2*(d*b p) by grind] at scale
  omega

def Sparse (t : Nat → Nat) (r B : Nat) : Prop :=
  ∀ i k q, i < B → i < k → 4*B ≤ k → k ≤ q → q < r →
    t i * (t (q+1))^(k-i) < t k * (t q)^(k-i)

private theorem coverLight (pos : ∀ p, p ≤ r → 0 < t p) (hp : 0 < P)
    (defn : ∀ p, p < r → b p * t p = P * (p * t p + (p+1) * t (p+1)))
    (small : 2*B ≤ r)
    (low : ∀ p, B ≤ p → p ≤ r → P*r ≤ b p + P*B)
    (sparse : ¬ Heavy (weight b B) (P*r) (r+1) k →
      ∀ i q, i < B → i < k → 4*B ≤ k → k ≤ q → q < r →
        t i * (t (q+1))^(k-i) < t k * (t q)^(k-i))
    (hk : 4*B ≤ k) (bad : Failure t r k) :
    Heavy (weight b B) (P*r) (r+1) k := by
  apply Classical.byContradiction
  intro light
  obtain ⟨i,j,ik,kj,jr,fail⟩ := bad
  apply Nat.not_lt_of_le fail
  apply chord pos ik kj jr
  intro q kq qj
  by_cases less : i < B
  · exact sparse light i q less ik hk kq (by omega)
  apply leftProduct (pos _ (by omega)) (pos _ (by omega)) ik
  intro p ip pk
  exact separated pos hp defn small low light (by omega) pk kq (by omega)

theorem cover (pos : ∀ p, p ≤ r → 0 < t p) (hp : 0 < P)
    (defn : ∀ p, p < r → b p * t p = P * (p * t p + (p+1) * t (p+1)))
    (small : 2*B ≤ r)
    (low : ∀ p, B ≤ p → p ≤ r → P*r ≤ b p + P*B)
    (sparse : Sparse t r B) (hk : 4*B ≤ k) (bad : Failure t r k) :
    Heavy (weight b B) (P*r) (r+1) k :=
  coverLight pos hp defn small low (fun _ i q => sparse i k q) hk bad

private theorem countCut (f : Nat → Prop) (c n : Nat) :
    count f n ≤ c + count (fun k => c ≤ k ∧ f k) n := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    by_cases h : c ≤ n
    · rw [countSucc, countSucc]
      by_cases hit : f n
      · rw [ite_eq_left hit, ite_eq_left (And.intro h hit)]
        omega
      · rw [ite_eq_right hit]
        omega
    · have u := countSpan f (a:=0) (b:=n+1) (by omega)
      have bound : count f (n+1) ≤ n+1 := by simpa [count] using u
      omega

private theorem countCovered (hp : 0 < P) (hr : 0 < r)
    (low : ∀ p, B ≤ p → p ≤ r → P*r ≤ b p + P*B)
    (high : b r ≤ P*r + P*B)
    (down : ∀ p, B < p → p ≤ r → p*b (p-1) ≤ p*b p + 16*h*(P*B))
    (cov : 2*B ≤ r → ∀ k, 4*B ≤ k → Failure t r k → Heavy (weight b B) (P*r) (r+1) k) :
    count (Failure t r) (r+1) ≤ (64*h+12)*B := by
  by_cases small : 2*B ≤ r
  · let F := fun k => 4*B ≤ k ∧ Failure t r k
    have mass := total (b:=b) (U:=P*r-P*B) (V:=2*(P*B)) (B:=B) (r:=r)
      (by omega) (fun p bp pr => by have := low p bp pr; omega) (by omega) down
    have bound := weakMaximalOf (weight b B) (P*r) (r+1) F
      (fun k _ fail => cov small k fail.1 fail.2)
    have large : count F (r+1) ≤ (64*h+8)*B := by
      apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hp hr)
      refine Nat.le_trans bound (Nat.le_trans (Nat.mul_le_mul_left 2 mass) ?_)
      exact Nat.le_of_eq (by grind)
    refine Nat.le_trans (countCut (Failure t r) (4*B) (r+1)) ?_
    rw [show (64*h+12)*B = 4*B + (64*h+8)*B by grind]
    exact Nat.add_le_add_left large _
  · have u := countSpan (Failure t r) (a:=0) (b:=r+1) (by omega)
    have trivial : count (Failure t r) (r+1) ≤ r+1 := by simpa [count] using u
    refine Nat.le_trans trivial (Nat.le_trans (show r+1 ≤ 2*B by omega) ?_)
    exact Nat.mul_le_mul_right B (by omega)

/-- All but at most (64h+12)B indices are strict upper hull vertices.
The row, the scaled band and the sparse endpoint test are hypotheses. -/
theorem countAll (pos : ∀ p, p ≤ r → 0 < t p) (hp : 0 < P) (hr : 0 < r)
    (defn : ∀ p, p < r → b p * t p = P * (p * t p + (p+1) * t (p+1)))
    (low : ∀ p, B ≤ p → p ≤ r → P*r ≤ b p + P*B)
    (high : b r ≤ P*r + P*B)
    (down : ∀ p, B < p → p ≤ r → p*b (p-1) ≤ p*b p + 16*h*(P*B))
    (sparse : Sparse t r B) :
    count (Failure t r) (r+1) ≤ (64*h+12)*B :=
  countCovered hp hr low high down (fun small _ => cover pos hp defn small low sparse)

/-- A single anchor at 2B controls the whole initial segment i < B. -/
def Prefix (t : Nat → Nat) (r B : Nat) : Prop :=
  ∀ i, i < B → t i * (r-2*B)^(2*B-i) ≤ 2^B * (2*B)^(2*B-i) * t (2*B)

private theorem tailRatio (pos : ∀ p, p ≤ r → 0 < t p) (hp : 0 < P) (hb : 0 < B)
    (defn : ∀ p, p < r → b p * t p = P * (p * t p + (p+1) * t (p+1)))
    (high : ∀ p, B ≤ p → p ≤ r → b p ≤ P*r + P*B)
    {q : Nat} (bq : 4*B ≤ q) (qr : q < r) :
    4*B * t (q+1) < (r-2*B) * t q := by
  have band := Nat.mul_le_mul_right (t q) (high q (by omega) (by omega))
  rw [defn q qr, ← Nat.mul_add, Nat.mul_assoc] at band
  have scaled := Nat.le_of_mul_le_mul_left band hp
  have lhs := Nat.mul_le_mul_right (t (q+1)) (show 4*B ≤ q+1 by omega)
  have extra := Nat.mul_lt_mul_of_pos_right (show 3*B < q by omega) (pos q (by omega))
  rw [Nat.sub_mul]
  rw [Nat.add_mul r B] at scaled
  rw [show 3*B = B + 2*B by omega, Nat.add_mul] at extra
  omega

theorem prefixRatio (pos : ∀ p, p ≤ r → 0 < t p) (hp : 0 < P) (hb : 0 < B)
    (defn : ∀ p, p < r → b p * t p = P * (p * t p + (p+1) * t (p+1)))
    (high : ∀ p, B ≤ p → p ≤ r → b p ≤ P*r + P*B)
    (cert : Prefix t r B)
    {q : Nat} (ib : i < B) (bq : 4*B ≤ q) (qr : q < r) :
    t i * (t (q+1))^(2*B-i) < t (2*B) * (t q)^(2*B-i) := by
  let m := 2*B-i
  have cmp := tailRatio pos hp hb defn high bq qr
  have pow := Nat.pow_lt_pow_left cmp (show m ≠ 0 by unfold m; omega)
  rw [Nat.mul_pow (4*B) (t (q+1)), Nat.mul_pow (r-2*B) (t q)] at pow
  have dyad : 2^B * (2*B)^m ≤ (4*B)^m := by
    rw [show 4*B = 2*(2*B) by omega, Nat.mul_pow 2 (2*B)]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (show 0 < 2 by decide)
      (show B ≤ m by unfold m; omega))
  have anchor := Nat.le_trans (cert i ib) (Nat.mul_le_mul_right (t (2*B)) dyad)
  apply Nat.lt_of_mul_lt_mul_left (a:=(4*B)^m)
  change (4*B)^m * (t i * t (q+1)^m) < (4*B)^m * (t (2*B) * t q^m)
  calc
    _ = t i * ((4*B)^m * t (q+1)^m) := by rw [Nat.mul_left_comm]
    _ < t i * ((r-2*B)^m * t q^m) := Nat.mul_lt_mul_of_pos_left pow (pos i (by omega))
    _ = t i * (r-2*B)^m * t q^m := by rw [Nat.mul_assoc]
    _ ≤ (4*B)^m * t (2*B) * t q^m := Nat.mul_le_mul_right _ anchor
    _ = _ := by rw [Nat.mul_assoc]

/-- A finite certificate involving only early coefficients suffices
when the band has both an upper side and a lower side. -/
theorem countAllPrefix (pos : ∀ p, p ≤ r → 0 < t p) (hp : 0 < P)
    (hb : 0 < B) (br : 4*B ≤ r)
    (defn : ∀ p, p < r → b p * t p = P * (p * t p + (p+1) * t (p+1)))
    (low : ∀ p, B ≤ p → p ≤ r → P*r ≤ b p + P*B)
    (high : ∀ p, B ≤ p → p ≤ r → b p ≤ P*r + P*B)
    (down : ∀ p, B < p → p ≤ r → p*b (p-1) ≤ p*b p + 16*h*(P*B))
    (cert : Prefix t r B) :
    count (Failure t r) (r+1) ≤ (64*h+12)*B := by
  refine countCovered hp (by omega) low (high r (by omega) (by omega)) down ?_
  intro small k
  refine coverLight pos hp defn small low ?_
  intro light i q ib _ hk kq qr
  have pref := prefixRatio pos hp hb defn high cert ib (show 4*B ≤ q by omega) qr
  have left := leftProduct (t:=t) (pos (q+1) (by omega)) (pos q (by omega))
    (show 2*B < k by omega)
    (fun p bp pk => separated pos hp defn small low light (by omega) pk kq qr)
  rw [show k-i = (2*B-i)+(k-2*B) by omega, Nat.pow_add, Nat.pow_add]
  calc
    _ = t i * t (q+1)^(2*B-i) * t (q+1)^(k-2*B) := by rw [Nat.mul_assoc]
    _ < t (2*B) * t q^(2*B-i) * t (q+1)^(k-2*B) :=
      Nat.mul_lt_mul_of_pos_right pref (Nat.pow_pos (pos _ (by omega)))
    _ = t (2*B) * t (q+1)^(k-2*B) * t q^(2*B-i) := by rw [Nat.mul_right_comm]
    _ < t k * t q^(k-2*B) * t q^(2*B-i) :=
      Nat.mul_lt_mul_of_pos_right left (Nat.pow_pos (pos _ (by omega)))
    _ = _ := by rw [Nat.mul_right_comm, Nat.mul_assoc]

#print axioms chord
#print axioms separated
#print axioms cover
#print axioms countAll
#print axioms prefixRatio
#print axioms countAllPrefix
end Exposed
