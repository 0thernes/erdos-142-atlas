import Std
-- Based on the constant-weight prefix argument in lab/scale_stability/Five.lean
-- at Atlas 3d84b66a. The alphabet and single-weight certificate here are different.

/-!
# A three-band, single-weight lift for five-term progressions

For an integer word, the tested fractions are the entire low prefixes
divided by the corresponding powers of the base. Thus the three modular
equalities are available at every scale before any digit is removed.
-/
namespace SingleWeight

def InBand (q x : Int) : Prop :=
  (0 ≤ x ∧ 63*x < 30*q) ∨
  (32*q ≤ 63*x ∧ 63*x < 36*q) ∨
  (57*q ≤ 63*x ∧ 63*x < 61*q)

def label (q x : Int) : Int := if 2*x < q then 0 else 1

def Line (a b c d e : Int) : Prop :=
  a+c = 2*b ∧ b+d = 2*c ∧ c+e = 2*d

private theorem carry {q x y z : Int}
    (hq : 0 < q) (hx : InBand q x) (hy : InBand q y) (hz : InBand q z)
    (h : q ∣ x - 2*y + z) :
    x - 2*y + z = -q ∨ x - 2*y + z = 0 ∨ x - 2*y + z = q := by
  have dom {z : Int} (h : InBand q z) : 0 ≤ z ∧ z < q := by unfold InBand at h; omega
  have := dom hx
  have dy := dom hy
  have dz := dom hz
  clear hx hy hz
  obtain ⟨a, ha⟩ := h
  have ha₁ : -2 < a := by
    apply Classical.byContradiction
    intro h'
    have hb := Int.mul_le_mul_of_nonneg_left (Int.le_of_not_gt h') (Int.le_of_lt hq)
    rw [Int.mul_neg] at hb
    omega
  have ha₂ : a < 2 := by
    apply Classical.byContradiction
    intro h'
    have hb := Int.mul_le_mul_of_nonneg_left (Int.le_of_not_gt h') (Int.le_of_lt hq)
    omega
  have ht : a = -1 ∨ a = 0 ∨ a = 1 := by omega
  rw [ha]
  rcases ht with rfl | rfl | rfl <;> simp

private theorem cases_band {q x : Int} (_hq : 0 < q) (hx : InBand q x) :
    (0 ≤ x ∧ 63*x < 30*q ∧ label q x = 0 ∧ (2*x) % q = 2*x) ∨
    (32*q ≤ 63*x ∧ 63*x < 36*q ∧ label q x = 1 ∧ (2*x) % q = 2*x-q) ∨
    (57*q ≤ 63*x ∧ 63*x < 61*q ∧ label q x = 1 ∧ (2*x) % q = 2*x-q) := by
  have high (h : q ≤ 2*x) (k : x < q) : label q x = 1 ∧ (2*x)%q = 2*x-q := by
    refine ⟨ite_eq_right (by omega), ?_⟩
    rw [← Int.sub_emod_right (2*x) q, Int.emod_eq_of_lt (by omega) (by omega)]
  rcases hx with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩
  · exact Or.inl ⟨a,b,ite_eq_left (by omega),Int.emod_eq_of_lt (by omega) (by omega)⟩
  · exact Or.inr (Or.inl ⟨a,b,high (by omega) (by omega)⟩)
  · exact Or.inr (Or.inr ⟨a,b,high (by omega) (by omega)⟩)

set_option maxHeartbeats 40000000 in
/-- Every failure of the ordinary lift has strictly positive endpoint excess. -/
theorem localLift {q a b c d e : Int} (hq : 0 < q)
    (ha : InBand q a) (hb : InBand q b) (hc : InBand q c)
    (hd : InBand q d) (he : InBand q e)
    (habc : q ∣ a - 2*b + c) (hbcd : q ∣ b - 2*c + d) (hcde : q ∣ c - 2*d + e) :
    2 * label q c ≤ label q a + label q e ∧
    (label q a + label q e = 2 * label q c →
      Line ((2*a)%q) ((2*b)%q) ((2*c)%q) ((2*d)%q) ((2*e)%q)) := by
  have u := carry hq ha hb hc habc
  have v := carry hq hb hc hd hbcd
  have w := carry hq hc hd he hcde
  have a' := cases_band hq ha
  have b' := cases_band hq hb
  have c' := cases_band hq hc
  have d' := cases_band hq hd
  have e' := cases_band hq he
  clear ha hb hc hd he habc hbcd hcde
  unfold Line
  omega

#print axioms localLift


/-- Sum of the first n entries. -/
def weight (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => weight f n + f n

private theorem weights {f g h : Nat → Int} {n : Nat}
    (hp : ∀ i, i < n → 2*g i ≤ f i + h i) :
    2*weight g n ≤ weight f n + weight h n := by
  induction n with
  | zero => simp [weight]
  | succ n ih =>
    have a := ih (fun i hi => hp i (by omega))
    have b := hp n (by omega)
    simp only [weight]
    omega

/-- The zero-excess condition is forced coordinate by coordinate. -/
theorem constantWeight {f g h : Nat → Int} {n : Nat}
    (hp : ∀ i, i < n → 2*g i ≤ f i + h i)
    (he : weight f n + weight h n = 2*weight g n) :
    ∀ i, i < n → f i + h i = 2*g i := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    have hp' : ∀ i, i < n → 2*g i ≤ f i + h i := fun i hi => hp i (by omega)
    have a := weights hp'
    have b := hp n (by omega)
    simp only [weight] at he
    intro i hi
    by_cases h' : i = n
    · subst i; omega
    · exact ih hp' (by omega) i (by omega)

/-- The i-th label examines the entire low i+1-digit prefix. -/
def labels (Q x : Int) (i : Nat) : Int :=
  label (Q^(i+1)) (x % Q^(i+1))

def Good (Q : Int) (n : Nat) (w x : Int) : Prop :=
  (0 ≤ x ∧ x < Q^n) ∧
  (∀ i, i < n → InBand (Q^(i+1)) (x % Q^(i+1))) ∧
  weight (labels Q x) n = w

def digits (Q x : Int) (i : Nat) : Int :=
  (2*x / Q^i) % Q

private theorem modTriple {a b c : Int} (q : Int) (h : a+c = 2*b) :
    q ∣ a%q - 2*(b%q) + c%q := by
  refine ⟨2*(b/q) - a/q - c/q, ?_⟩
  have ha := Int.emod_add_mul_ediv a q
  have hb := Int.emod_add_mul_ediv b q
  have hc := Int.emod_add_mul_ediv c q
  grind

private theorem doubleMod (x q : Int) : (2*(x%q))%q = (2*x)%q := by
  rw [Int.mul_emod 2 x q, Int.mul_emod 2 (x%q) q, Int.emod_emod]

/-- At every prefix, doubling modulo its own base power produces an
ordinary arithmetic progression. No digit peeling is used here. -/
theorem prefixAP {Q : Int} (hq : 1 < Q) {n : Nat} {w a b c d e : Int}
    (ha : Good Q n w a) (hb : Good Q n w b) (hc : Good Q n w c)
    (hd : Good Q n w d) (he : Good Q n w e) (h : Line a b c d e) :
    ∀ i, i ≤ n → Line ((2*a)%Q^i) ((2*b)%Q^i) ((2*c)%Q^i) ((2*d)%Q^i) ((2*e)%Q^i) := by
  have raw (i : Nat) (hi : i < n) :=
    localLift (Int.pow_pos (show 0 < Q by omega)) (ha.2.1 i hi) (hb.2.1 i hi)
      (hc.2.1 i hi) (hd.2.1 i hi) (he.2.1 i hi)
      (modTriple _ h.1) (modTriple _ h.2.1) (modTriple _ h.2.2)
  have eq := constantWeight (f:=labels Q a) (g:=labels Q c) (h:=labels Q e)
    (n:=n) (fun i hi => (raw i hi).1) (by rw [ha.2.2, hc.2.2, he.2.2]; omega)
  intro i hi
  cases i with
  | zero => simp [Line]
  | succ i =>
    have hi' : i < n := hi
    simpa only [doubleMod] using (raw i hi').2 (eq i hi')


private theorem joinMod (a : Int) {m Q : Int} (hm : 0 < m) (hq : 0 < Q) :
    a % (m*Q) = a%m + m*((a/m)%Q) := by
  have lo := Int.emod_nonneg a (show m ≠ 0 by omega)
  have hi := Int.emod_lt_of_pos a hm
  have l := Int.emod_nonneg (a/m) (show Q ≠ 0 by omega)
  have u := Int.emod_lt_of_pos (a/m) hq
  have e := Int.emod_add_mul_ediv a m
  have f := Int.emod_add_mul_ediv (a/m) Q
  have g := congrArg (m * ·) f
  have h : a / (m*Q) = a/m/Q ∧ a % (m*Q) = a%m + m*((a/m)%Q) := by
    apply (Int.ediv_emod_unique (Int.mul_pos hm hq)).mpr
    refine ⟨by grind, Int.add_nonneg lo (Int.mul_nonneg (by omega) l), ?_⟩
    have bound := Int.mul_le_mul_of_nonneg_left (show (a/m)%Q+1 ≤ Q by omega)
      (show 0 ≤ m by omega)
    rw [Int.mul_add, Int.mul_one] at bound
    omega
  exact h.2

private theorem extendMod {Q : Int} (hq : 1 < Q) (x : Int) (i : Nat) :
    (2*x)%Q^(i+1) = (2*x)%Q^i + Q^i * digits Q x i := by
  rw [Int.pow_succ]
  exact joinMod _ (Int.pow_pos (by omega)) (by omega)

private theorem peel {Q : Int} (hq : 1 < Q) {a b c : Int} {i : Nat}
    (h₀ : (2*a)%Q^i + (2*c)%Q^i = 2*((2*b)%Q^i))
    (h₁ : (2*a)%Q^(i+1) + (2*c)%Q^(i+1) = 2*((2*b)%Q^(i+1))) :
    digits Q a i + digits Q c i = 2 * digits Q b i := by
  rw [extendMod hq a, extendMod hq b, extendMod hq c] at h₁
  exact Int.eq_of_mul_eq_mul_left (Int.pow_ne_zero (m:=i) (show Q ≠ 0 by omega)) (by grind)

/-- Consecutive prefixes yield ordinary APs on each of the doubled digits. -/
theorem digitAP {Q : Int} (hq : 1 < Q) {n : Nat} {w a b c d e : Int}
    (ha : Good Q n w a) (hb : Good Q n w b) (hc : Good Q n w c)
    (hd : Good Q n w d) (he : Good Q n w e) (h : Line a b c d e) :
    ∀ i, i < n → Line (digits Q a i) (digits Q b i) (digits Q c i)
      (digits Q d i) (digits Q e i) := by
  intro i hi
  have p := prefixAP hq ha hb hc hd he h
  have u := p i (by omega)
  have v := p (i+1) hi
  exact ⟨peel hq u.1 v.1, peel hq u.2.1 v.2.1, peel hq u.2.2 v.2.2⟩

private theorem cancelTwo {Q s : Int} (ho : Q % 2 = 1) (h : Q ∣ 2*s) : Q ∣ s := by
  obtain ⟨t, ht⟩ := h
  have hq : Q - (Q/2)*2 = 1 := by omega
  refine ⟨s - (Q/2)*t, ?_⟩
  calc
    s = (Q - (Q/2)*2)*s := by rw [hq, Int.one_mul]
    _ = Q*s - (Q/2)*(2*s) := by rw [Int.sub_mul, Int.mul_assoc]
    _ = Q*s - (Q/2)*(Q*t) := by rw [ht]
    _ = Q*(s - (Q/2)*t) := by grind

/-- Oddness is required only for injectivity of the doubled-digit map. -/
theorem injective {Q : Int} (hq : 1 < Q) (ho : Q % 2 = 1) {n : Nat} {w a b : Int}
    (ha : Good Q n w a) (hb : Good Q n w b)
    (h : ∀ i, i < n → digits Q a i = digits Q b i) : a = b := by
  have powOdd (m : Nat) : Q^m % 2 = 1 := by
    induction m with
    | zero => rw [Int.pow_zero]; decide
    | succ m ih => rw [Int.pow_succ, Int.mul_emod, ih, ho]; decide
  have eq (i : Nat) (hi : i ≤ n) : (2*a)%Q^i = (2*b)%Q^i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [extendMod hq a, extendMod hq b, ih (by omega), h i hi]
  have dvd := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp
    (eq n (Nat.le_refl _)))
  rw [← Int.mul_sub] at dvd
  have hm := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    (Int.emod_eq_zero_of_dvd (cancelTwo (powOdd n) dvd))
  rwa [Int.emod_eq_of_lt ha.1.1 ha.1.2, Int.emod_eq_of_lt hb.1.1 hb.1.2] at hm

#print axioms constantWeight
#print axioms prefixAP
#print axioms digitAP
#print axioms injective



/-- Three intervals, indexed without duplication by 0 ≤ j < 38t. -/
def symbol (t j : Int) : Int :=
  if j < 30*t then j else if j < 34*t then j+2*t else j+23*t

theorem symbolInj {t i j : Int} (h : symbol t i = symbol t j) (ht : 0 < t) : i = j := by
  unfold symbol at h
  repeat' first | split at h | omega

theorem symbolBand {t j : Int} (hl : 0 ≤ j) (hu : j < 38*t) :
    (0 ≤ symbol t j ∧ symbol t j < 30*t) ∨
    (32*t ≤ symbol t j ∧ symbol t j < 36*t) ∨
    (57*t ≤ symbol t j ∧ symbol t j < 61*t) := by
  unfold symbol
  split <;> first | omega | (split <;> omega)

theorem symbolPrefix {t j x : Int} {i : Nat} (ht : 0 < t) (hl : 0 ≤ j) (hu : j < 38*t)
    (hx : x / (63*t)^i % (63*t) = symbol t j) :
    InBand ((63*t)^(i+1)) (x % (63*t)^(i+1)) := by
  have hq : 0 < 63*t := by omega
  have hm : 0 < (63*t)^i := Int.pow_pos hq
  have h0 := Int.emod_nonneg x (show (63*t)^i ≠ 0 by omega)
  have h1 := Int.emod_lt_of_pos x hm
  rw [Int.pow_succ, joinMod x hm hq, hx]
  rcases symbolBand hl hu with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩
  · left
    have al := Int.mul_le_mul_of_nonneg_left a (Int.le_of_lt hm)
    have bl := Int.mul_le_mul_of_nonneg_left (show symbol t j + 1 ≤ 30*t by omega)
      (Int.le_of_lt hm)
    grind
  · right; left
    have al := Int.mul_le_mul_of_nonneg_left a (Int.le_of_lt hm)
    have bl := Int.mul_le_mul_of_nonneg_left (show symbol t j + 1 ≤ 36*t by omega)
      (Int.le_of_lt hm)
    grind
  · right; right
    have al := Int.mul_le_mul_of_nonneg_left a (Int.le_of_lt hm)
    have bl := Int.mul_le_mul_of_nonneg_left (show symbol t j + 1 ≤ 61*t by omega)
      (Int.le_of_lt hm)
    grind

/-- The full-cell alphabet exceeds the two-interval leading term. -/
theorem improvement (t : Nat) (ht : 0 < t) : 3*(63*t) < 5*(38*t) := by omega
#print axioms symbolInj
#print axioms symbolBand
#print axioms symbolPrefix
#print axioms improvement
end SingleWeight
