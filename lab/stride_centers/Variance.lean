import Init

/-! A lower bound for the variance of a tilted coefficient row.
All weights and denominators are integral. An error e i j is in the same
units as (i-j)(b i - b j), where b is scaled by P. -/

namespace Tilt
set_option maxHeartbeats 1200000

/-- Weighted sum over the half-open interval [0,n). -/
def sum (w : Nat → Nat) : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => sum w n f + w n * f n

def mass (w : Nat → Nat) (r : Nat) := sum w (r+1) (fun _ => 1)
def first (w : Nat → Nat) (r : Nat) := sum w (r+1) (fun i => i)
def second (w : Nat → Nat) (r : Nat) := sum w (r+1) (fun i => i^2)
def errors (w : Nat → Nat) (e : Nat → Nat → Nat) (r : Nat) :=
  sum w (r+1) (fun i => sum w (r+1) (e i))

/-- This is the numerator of Var K with denominator (mass w r)^2. -/
def variance (w : Nat → Nat) (r : Nat) :=
  mass w r * second w r - (first w r)^2

variable {w b : Nat → Nat} {e : Nat → Nat → Nat} {U Q P D r : Nat}

private theorem sumLE (w : Nat → Nat) (n : Nat) {f g : Nat → Nat}
    (le : ∀ i, i < n → f i ≤ g i) : sum w n f ≤ sum w n g := by
  induction n with
  | zero => simp [sum]
  | succ n ih =>
    rw [sum, sum]
    exact Nat.add_le_add (ih (fun i hi => le i (by omega))) (Nat.mul_le_mul_left _ (le n (by omega)))

private theorem sumAdd (w : Nat → Nat) (n : Nat) (f g : Nat → Nat) :
    sum w n (fun i => f i + g i) = sum w n f + sum w n g := by
  induction n with
  | zero => simp [sum]
  | succ n ih =>
    simp only [sum, ih, Nat.mul_add]
    omega

private theorem sumLeft (w : Nat → Nat) (n c : Nat) (f : Nat → Nat) :
    sum w n (fun i => c * f i) = c * sum w n f := by
  induction n with
  | zero => simp [sum]
  | succ n ih => simp only [sum, ih]; grind

private theorem sumRight (w : Nat → Nat) (n : Nat) (f : Nat → Nat) (c : Nat) :
    sum w n (fun i => f i * c) = sum w n f * c := by
  induction n with
  | zero => simp [sum]
  | succ n ih => simp only [sum, ih]; grind

private theorem sumConst (w : Nat → Nat) (r a : Nat) :
    sum w (r+1) (fun _ => a) = mass w r * a := by
  simpa [mass] using sumRight w (r+1) (fun _ => 1) a

private theorem sumScale (w : Nat → Nat) (n c : Nat) :
    sum w n (HMul.hMul c) = c * sum w n (fun i => i) :=
  sumLeft w n c (fun i => i)

/-- The sum includes all ordered pairs, so the error needs no symmetry. -/
theorem covariance
    (pair : ∀ i j, i ≤ r → j ≤ r →
      i*b j + j*b i + 2*D*i*j ≤ i*b i + j*b j + D*i^2 + D*j^2 + e i j) :
    2*first w r * sum w (r+1) b + 2*D*(first w r)^2 ≤
      2*mass w r * sum w (r+1) (fun i => i*b i) +
      2*D*mass w r*second w r + errors w e r := by
  have agg := sumLE w (r+1) (fun i hi =>
    sumLE w (r+1) (fun j hj => pair i j (by omega) (by omega)))
  simp only [sumAdd, sumConst, sumLeft, sumRight, sumScale] at agg
  unfold first second errors
  grind

theorem second_ge_square (w : Nat → Nat) (r : Nat) :
    (first w r)^2 ≤ mass w r * second w r := by
  have pair : ∀ i j : Nat, i*j+j*i ≤ i^2+j^2 := by
    intro i j
    rcases Nat.le_total i j with h | h
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
      calc
        _ ≤ i*(i+d)+(i+d)*i+d^2 := Nat.le_add_right _ _
        _ = _ := by grind
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
      calc
        _ ≤ (j+d)*j+j*(j+d)+d^2 := Nat.le_add_right _ _
        _ = _ := by grind
  have agg := sumLE w (r+1) (fun i _ => sumLE w (r+1) (fun j _ => pair i j))
  simp only [sumAdd, sumConst, sumLeft, sumRight, sumScale] at agg
  unfold first second
  grind

private theorem momentsAux (n : Nat)
    (step : ∀ i, i < n → U * w i * b i = P * (U * i * w i + Q * (i+1) * w (i+1))) :
    U * sum w n b =
      P * ((U+Q) * sum w n (fun i => i) + Q*n*w n) ∧
    U * (sum w n (fun i => i*b i) + sum w n b) =
      P * ((U+Q)*sum w n (fun i => i^2) + U*sum w n (fun i => i) + Q*n^2*w n) := by
  induction n with
  | zero => simp [sum]
  | succ n ih =>
    obtain ⟨a,both⟩ := ih (fun i hi => step i (by omega))
    have last := step n (by omega)
    simp only [sum]
    constructor
    · rw [Nat.mul_add U, a, ← Nat.mul_assoc U (w n), last]
      grind
    · calc
        _ = U*(sum w n (fun i => i*b i)+sum w n b) + (n+1)*(U*w n*b n) := by grind
        _ = _ := by rw [both, last]; grind

/-- The two moment identities are consequences of the weighted recurrence. -/
theorem moments (endpt : w (r+1) = 0)
    (recurrence : ∀ i, i ≤ r → U * w i * b i = P * (U * i * w i + Q * (i+1) * w (i+1))) :
    U * sum w (r+1) b = P * (U+Q) * first w r ∧
    U * sum w (r+1) (fun i => i*b i) + P*Q*first w r = P * (U+Q) * second w r := by
  obtain ⟨a,both⟩ := momentsAux (r+1) (fun i hi => recurrence i (by omega))
  simp only [endpt, Nat.mul_zero, Nat.add_zero] at a both
  unfold first second
  constructor
  · rw [a, Nat.mul_assoc]
  · rw [Nat.mul_add U, a] at both
    rw [Nat.mul_add P, Nat.add_mul U Q] at both
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc] at both ⊢
    omega

private theorem bound {m x y z s E : Nat}
    (one : U*y = P*(U+Q)*x) (two : U*z + P*Q*x = P*(U+Q)*s)
    (cov : 2*x*y + 2*D*x^2 ≤ 2*m*z + 2*D*m*s + E) (sq : x^2 ≤ m*s) :
    2*P*Q*m*x ≤ 2*(P*(U+Q)+U*D)*(m*s-x^2) + U*E := by
  have a : 2*(P*(U+Q)+U*D)*x^2 + 2*P*Q*m*x ≤
      2*(P*(U+Q)+U*D)*(m*s) + U*E := by
    calc
      _ = 2*x*(U*y) + U*(2*D*x^2) + 2*P*Q*m*x := by rw [one]; grind
      _ = U*(2*x*y + 2*D*x^2) + 2*P*Q*m*x := by grind
      _ ≤ U*(2*m*z + 2*D*m*s + E) + 2*P*Q*m*x :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ cov) _
      _ = 2*m*(U*z+P*Q*x) + U*(2*D*m*s) + U*E := by grind
      _ = _ := by rw [two]; grind
  have c := Nat.mul_le_mul_left (2*(P*(U+Q)+U*D)) sq
  rw [Nat.mul_sub]
  omega

/-- For p = U/(U+Q) and δ = D/P this is
(1+pδ) Var K ≥ (1-p) E K − p E[e(K,K')]/(2P).
K and K' are independent with probabilities proportional to w.
The assumptions on positivity guarantee the probabilistic interpretation. -/
theorem lower (_hu : 0 < U) (_hq : 0 < Q) (_hp : 0 < P) (_pos : 0 < w 0)
    (endpt : w (r+1) = 0)
    (recurrence : ∀ i, i ≤ r → U * w i * b i = P * (U * i * w i + Q * (i+1) * w (i+1)))
    (pair : ∀ i j, i ≤ r → j ≤ r →
      i*b j + j*b i + 2*D*i*j ≤ i*b i + j*b j + D*i^2 + D*j^2 + e i j) :
    2*P*Q*mass w r*first w r ≤ 2*(P*(U+Q)+U*D)*variance w r + U*errors w e r := by
  obtain ⟨one,two⟩ := moments endpt recurrence
  exact bound one two (covariance pair) (second_ge_square w r)

/-- All weights are multiplied by Q^r, clearing the tilt (U/Q)^i. -/
def weights (t : Nat → Nat) (r U Q i : Nat) := t i * U^i * Q^(r-i)

variable {t : Nat → Nat}

theorem weightedStep (endpt : t (r+1) = 0)
    (defn : ∀ i, i ≤ r → b i * t i = P * (i*t i + (i+1)*t (i+1)))
    (i : Nat) (ir : i ≤ r) :
    U * weights t r U Q i * b i =
      P * (U*i*weights t r U Q i + Q*(i+1)*weights t r U Q (i+1)) := by
  unfold weights
  calc
    _ = (b i*t i) * U^(i+1) * Q^(r-i) := by rw [Nat.pow_succ]; grind
    _ = _ := by
      rw [defn i ir, Nat.pow_succ]
      by_cases last : i = r
      · subst i
        rw [endpt]
        grind
      rw [show r-i = (r-(i+1))+1 by omega, Nat.pow_succ Q]
      grind

/-- The variance inequality directly for coefficients t and rational tilt U/Q.
The definition of b is required at the top coefficient as well. -/
theorem lowerRow (hu : 0 < U) (hq : 0 < Q) (hp : 0 < P) (pos : 0 < t 0)
    (endpt : t (r+1) = 0)
    (defn : ∀ i, i ≤ r → b i * t i = P * (i*t i + (i+1)*t (i+1)))
    (pair : ∀ i j, i ≤ r → j ≤ r →
      i*b j + j*b i + 2*D*i*j ≤ i*b i + j*b j + D*i^2 + D*j^2 + e i j) :
    let w := weights t r U Q
    2*P*Q*mass w r*first w r ≤ 2*(P*(U+Q)+U*D)*variance w r + U*errors w e r := by
  have wpos : 0 < weights t r U Q 0 := by
    exact Nat.mul_pos (Nat.mul_pos pos (Nat.pow_pos hu)) (Nat.pow_pos hq)
  have top : weights t r U Q (r+1) = 0 := by simp [weights, endpt]
  exact lower hu hq hp wpos top (weightedStep endpt defn) pair

variable {A T H : Nat}

/-- The cutoff A excludes precisely the indices below A. -/
def tailMass (w : Nat → Nat) (r A : Nat) :=
  sum w (r+1) (fun i => if i < A then 1 else 0)

private def penalty (A T i : Nat) := T * (if i < A then 1 else 0)

private theorem ordered
    (scale : H ≤ A*D)
    (down : ∀ j, A < j → j ≤ r → j*b (j-1) ≤ j*b j + H)
    (tail : ∀ i, i < A → i ≤ r → b i ≤ T)
    {i j : Nat} (ij : i ≤ j) (jr : j ≤ r) :
    b i + D*i ≤ b j + D*j + penalty A T i := by
  by_cases small : i < A
  · have bd := tail i small (by omega)
    have d := Nat.mul_le_mul_left D ij
    simp only [penalty, ite_eq_left small, Nat.mul_one]
    omega
  induction j with
  | zero =>
    have eq : i = 0 := by omega
    subst i
    omega
  | succ j ih =>
    by_cases eq : i = j+1
    · subst i
      omega
    have prev := ih (by omega) (by omega)
    have step : b j ≤ b (j+1) + D := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < j+1 by omega)
      have diff := down (j+1) (by omega) jr
      rw [Nat.add_sub_cancel] at diff
      rw [Nat.mul_add]
      exact Nat.le_trans diff (Nat.add_le_add_left
        (Nat.le_trans scale (Nat.mul_le_mul_right D (by omega))) _)
    rw [Nat.mul_succ]
    omega

private theorem sandwich {i j x y a c : Nat} (ij : i ≤ j) (jr : j ≤ r)
    (cmp : x ≤ y + a) :
    j*x+i*y ≤ i*x+j*y+r*(a+c) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le ij
  calc
    _ = i*x+i*y+d*x := by grind
    _ ≤ i*x+i*y+d*(y+a) := Nat.add_le_add_left (Nat.mul_le_mul_left d cmp) _
    _ = i*x+(i+d)*y+d*a := by grind
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul (by omega) (by omega)) _

private theorem pairTail
    (scale : H ≤ A*D)
    (down : ∀ j, A < j → j ≤ r → j*b (j-1) ≤ j*b j + H)
    (tail : ∀ i, i < A → i ≤ r → b i ≤ T)
    (i j : Nat) (ir : i ≤ r) (jr : j ≤ r) :
    i*b j + j*b i + 2*D*i*j ≤
      i*b i + j*b j + D*i^2 + D*j^2 + r*(penalty A T i + penalty A T j) := by
  rcases Nat.le_total i j with le | le
  · have bd := sandwich (c:=penalty A T j) le jr (ordered scale down tail le jr)
    exact Nat.le_trans (Nat.le_of_eq (by grind : _ =
      j*(b i + D*i)+i*(b j + D*j))) (Nat.le_trans bd (Nat.le_of_eq (by grind)))
  · have bd := sandwich (c:=penalty A T i) le ir (ordered scale down tail le ir)
    exact Nat.le_trans (Nat.le_of_eq (by grind : _ =
      i*(b j + D*j)+j*(b i + D*i))) (Nat.le_trans bd (Nat.le_of_eq (by grind)))

private theorem tailError :
    errors w (fun i j => r*(penalty A T i + penalty A T j)) r =
      2*r*T*mass w r*tailMass w r A := by
  unfold errors tailMass
  simp only [penalty, sumAdd, sumLeft, sumConst]
  grind

/-- The pairwise hypothesis is obtained from a weighted one-step bound
above the cutoff and a crude upper bound below it. -/
theorem lowerTail (hu : 0 < U) (hq : 0 < Q) (hp : 0 < P) (pos : 0 < t 0)
    (endpt : t (r+1) = 0)
    (defn : ∀ i, i ≤ r → b i * t i = P * (i*t i + (i+1)*t (i+1)))
    (scale : H ≤ A*D)
    (down : ∀ j, A < j → j ≤ r → j*b (j-1) ≤ j*b j + H)
    (tail : ∀ i, i < A → i ≤ r → b i ≤ T) :
    let w := weights t r U Q
    P*Q*mass w r*first w r ≤
      (P*(U+Q)+U*D)*variance w r + U*r*T*mass w r*tailMass w r A := by
  let w := weights t r U Q
  have res := lowerRow hu hq hp pos endpt defn
    (e:=fun i j => r*(penalty A T i + penalty A T j)) (pairTail scale down tail)
  dsimp only at res ⊢
  rw [tailError] at res
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 by omega)
  exact Nat.le_trans (Nat.le_of_eq (by grind : _ = 2*P*Q*mass w r*first w r))
    (Nat.le_trans res (Nat.le_of_eq (by grind)))

#print axioms covariance
#print axioms second_ge_square
#print axioms moments
#print axioms lower
#print axioms weightedStep
#print axioms lowerRow
#print axioms lowerTail
end Tilt
