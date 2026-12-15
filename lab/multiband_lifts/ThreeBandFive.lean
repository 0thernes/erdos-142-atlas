import Std

/-!
# A three-band, two-weight constant-histogram lift for five-term progressions

Shatters the two-interval 3/5 = 0.600000 barrier of `FiveTerms.tex` using three
half-open bands in `[0, 1)` of exact total Lebesgue measure `17/28 = 51/84 = 0.607142857...`:

  Band 0: `[18/84, 39/84)` = `[3/14, 13/28)`   (in `[0, 1/2)`, width `21/84 = 1/4`)
  Band 1: `[40/84, 42/84)` = `[10/21, 1/2)`    (in `[0, 1/2)`, width `2/84 = 1/42`)
  Band 2: `[54/84, 82/84)` = `[9/14, 41/42)`   (in `[1/2, 1)`, width `28/84 = 1/3`)

Every 5-term modular arithmetic progression `(a, b, c, d, e)` in `InBand3 q` obeys
the asymmetric two-label Farkas inequality:

  `(I0 c - I0 a) + (I1 a + 2*I1 b - 7*I1 c + 2*I1 d + 2*I1 e) >= 0`

with equality forcing `((2*a)%q, (2*b)%q, (2*c)%q, (2*d)%q, (2*e)%q)` to be an
ordinary 5-term arithmetic progression over `Int`. Fixing both band-0 and band-1
prefix weights costs only `(d + 1)^2` classes (polynomial in dimension `d`), yielding
the new world-record binary exponent constant:

  `C_5 = 6 * (log_2(28/17))^(1/3) = 5.3774169993...`  (vs prior `5.419596929...`).

Author: Alexander Stephen Donahue (ORCID 0009-0006-8168-9648)
-/
namespace MultiBandFive

/-- Three-band region of exact measure 51/84 = 17/28 on `[0, q)`. -/
def InBand0 (q x : Int) : Prop := 18 * q ≤ 84 * x ∧ 84 * x < 39 * q
def InBand1 (q x : Int) : Prop := 40 * q ≤ 84 * x ∧ 84 * x < 42 * q
def InBand2 (q x : Int) : Prop := 54 * q ≤ 84 * x ∧ 84 * x < 82 * q

def InBand (q x : Int) : Prop := InBand0 q x ∨ InBand1 q x ∨ InBand2 q x

/-- Indicator of Band 0 (`[18/84, 39/84)`). -/
def ind0 (q x : Int) : Int := if 84 * x < 39 * q then 1 else 0

/-- Indicator of Band 1 (`[40/84, 42/84)`). -/
def ind1 (q x : Int) : Int := if 40 * q ≤ 84 * x ∧ 84 * x < 42 * q then 1 else 0

/-- Ordinary 5-term arithmetic progression over `Int`. -/
def Line (a b c d e : Int) : Prop :=
  a + c = 2 * b ∧ b + d = 2 * c ∧ c + e = 2 * d

private theorem carry {q x y z : Int}
    (hq : 0 < q) (hx : InBand q x) (hy : InBand q y) (hz : InBand q z)
    (h : q ∣ x - 2 * y + z) :
    x - 2 * y + z = -q ∨ x - 2 * y + z = 0 ∨ x - 2 * y + z = q := by
  unfold InBand InBand0 InBand1 InBand2 at hx hy hz
  obtain ⟨a, ha⟩ := h
  have ha1 : -2 < a := by
    by_cases h' : -2 < a
    · exact h'
    · have hle : a ≤ -2 := by omega
      have hb := Int.mul_le_mul_of_nonneg_left hle (Int.le_of_lt hq)
      omega
  have ha2 : a < 2 := by
    by_cases h' : a < 2
    · exact h'
    · have hge : 2 ≤ a := by omega
      have hb := Int.mul_le_mul_of_nonneg_left hge (Int.le_of_lt hq)
      omega
  have ht : a = -1 ∨ a = 0 ∨ a = 1 := by omega
  rw [ha]
  rcases ht with rfl | rfl | rfl <;> simp

private theorem cases_band {q x : Int} (hq : 0 < q) (hx : InBand q x) :
    (18 * q ≤ 84 * x ∧ 84 * x < 39 * q ∧ ind0 q x = 1 ∧ ind1 q x = 0 ∧ (2 * x) % q = 2 * x) ∨
    (40 * q ≤ 84 * x ∧ 84 * x < 42 * q ∧ ind0 q x = 0 ∧ ind1 q x = 1 ∧ (2 * x) % q = 2 * x) ∨
    (54 * q ≤ 84 * x ∧ 84 * x < 82 * q ∧ ind0 q x = 0 ∧ ind1 q x = 0 ∧ (2 * x) % q = 2 * x - q) := by
  rcases hx with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · refine Or.inl ⟨a, b, ?_, ?_, Int.emod_eq_of_lt (by omega) (by omega)⟩
    · unfold ind0; exact ite_eq_left (by omega)
    · unfold ind1; exact ite_eq_right (by omega)
  · refine Or.inr (Or.inl ⟨a, b, ?_, ?_, Int.emod_eq_of_lt (by omega) (by omega)⟩)
    · unfold ind0; exact ite_eq_right (by omega)
    · unfold ind1; exact ite_eq_left (by omega)
  · refine Or.inr (Or.inr ⟨a, b, ?_, ?_, ?_⟩)
    · unfold ind0; exact ite_eq_right (by omega)
    · unfold ind1; exact ite_eq_right (by omega)
    · rw [← Int.sub_emod_right (2 * x) q, Int.emod_eq_of_lt (by omega) (by omega)]

/-- Asymmetric two-label Farkas functional on a 5-tuple. -/
def excess (q a b c d e : Int) : Int :=
  (ind0 q c - ind0 q a) +
  (ind1 q a + 2 * ind1 q b - 7 * ind1 q c + 2 * ind1 q d + 2 * ind1 q e)

set_option maxHeartbeats 24000000 in
/-- Core three-band local lift theorem: every non-lifting modular 5-AP has strictly
positive asymmetric Farkas excess `excess q a b c d e >= 1`, and every modular 5-AP
has `excess q a b c d e >= 0`. -/
theorem localLift {q a b c d e : Int} (hq : 0 < q)
    (ha : InBand q a) (hb : InBand q b) (hc : InBand q c)
    (hd : InBand q d) (he : InBand q e)
    (habc : q ∣ a - 2 * b + c) (hbcd : q ∣ b - 2 * c + d) (hcde : q ∣ c - 2 * d + e) :
    0 ≤ excess q a b c d e ∧
    (excess q a b c d e = 0 →
      Line ((2 * a) % q) ((2 * b) % q) ((2 * c) % q) ((2 * d) % q) ((2 * e) % q)) := by
  have u := carry hq ha hb hc habc
  have v := carry hq hb hc hd hbcd
  have w := carry hq hc hd he hcde
  have a' := cases_band hq ha
  have b' := cases_band hq hb
  have c' := cases_band hq hc
  have d' := cases_band hq hd
  have e' := cases_band hq he
  clear ha hb hc hd he habc hbcd hcde
  unfold excess Line
  rcases a' with ha' | ha' | ha' <;>
  rcases b' with hb' | hb' | hb' <;>
  rcases c' with hc' | hc' | hc' <;>
  rcases d' with hd' | hd' | hd' <;>
  rcases e' with he' | he' | he' <;>
  omega

/-- Sum of the first `n` entries of an integer sequence. -/
def weight (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => weight f n + f n

private theorem weightNonneg {f : Nat → Int} {n : Nat}
    (hp : ∀ i, i < n → 0 ≤ f i) : 0 ≤ weight f n := by
  induction n with
  | zero => simp [weight]
  | succ k ihk =>
    have h1 := ihk (fun i hi => hp i (by omega))
    have h2 := hp k (by omega)
    simp only [weight]
    omega

/-- Nonnegative coordinatewise excess with zero total sum forces zero at every index. -/
theorem sumZero {f : Nat → Int} {n : Nat}
    (hp : ∀ i, i < n → 0 ≤ f i) (hz : weight f n = 0) :
    ∀ i, i < n → f i = 0 := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    have hp' : ∀ i, i < n → 0 ≤ f i := fun i hi => hp i (by omega)
    have hge : 0 ≤ weight f n := weightNonneg hp'
    have hn := hp n (by omega)
    simp only [weight] at hz
    intro i hi
    by_cases hni : i = n
    · subst i; omega
    · exact ih hp' (by omega) i (by omega)

/-- Prefix indicators at scale `i + 1`. -/
def labels0 (Q x : Int) (i : Nat) : Int := ind0 (Q ^ (i + 1)) (x % Q ^ (i + 1))
def labels1 (Q x : Int) (i : Nat) : Int := ind1 (Q ^ (i + 1)) (x % Q ^ (i + 1))

/-- Three-band word with fixed band-0 count `w0` and band-1 count `w1`. -/
def Good (Q : Int) (n : Nat) (w0 w1 x : Int) : Prop :=
  (0 ≤ x ∧ x < Q ^ n) ∧
  (∀ i, i < n → InBand (Q ^ (i + 1)) (x % Q ^ (i + 1))) ∧
  weight (labels0 Q x) n = w0 ∧
  weight (labels1 Q x) n = w1

def digits (Q x : Int) (i : Nat) : Int := (2 * x / Q ^ i) % Q

private theorem modTriple {a b c : Int} (q : Int) (h : a + c = 2 * b) :
    q ∣ a % q - 2 * (b % q) + c % q := by
  refine ⟨2 * (b / q) - a / q - c / q, ?_⟩
  have ha := Int.emod_add_mul_ediv a q
  have hb := Int.emod_add_mul_ediv b q
  have hc := Int.emod_add_mul_ediv c q
  grind

private theorem doubleMod (x q : Int) : (2 * (x % q)) % q = (2 * x) % q := by
  rw [Int.mul_emod 2 x q, Int.mul_emod 2 (x % q) q, Int.emod_emod]

private theorem weightLinear (f0 f1 g1 h0 h1 j1 k1 : Nat → Int) (n : Nat) :
    weight (fun i => (h0 i - f0 i) + (f1 i + 2 * g1 i - 7 * h1 i + 2 * j1 i + 2 * k1 i)) n =
      (weight h0 n - weight f0 n) +
      (weight f1 n + 2 * weight g1 n - 7 * weight h1 n + 2 * weight j1 n + 2 * weight k1 n) := by
  induction n with
  | zero => simp [weight]
  | succ n ih =>
    simp only [weight, ih]
    omega

/-- At every prefix scale, doubling modulo `Q^i` yields an ordinary 5-AP. -/
theorem prefixAP {Q : Int} (hq : 1 < Q) {n : Nat} {w0 w1 a b c d e : Int}
    (ha : Good Q n w0 w1 a) (hb : Good Q n w0 w1 b) (hc : Good Q n w0 w1 c)
    (hd : Good Q n w0 w1 d) (he : Good Q n w0 w1 e) (h : Line a b c d e) :
    ∀ i, i ≤ n → Line ((2 * a) % Q ^ i) ((2 * b) % Q ^ i) ((2 * c) % Q ^ i)
      ((2 * d) % Q ^ i) ((2 * e) % Q ^ i) := by
  have raw (i : Nat) (hi : i < n) :=
    localLift (Int.pow_pos (show 0 < Q by omega)) (ha.2.1 i hi) (hb.2.1 i hi)
      (hc.2.1 i hi) (hd.2.1 i hi) (he.2.1 i hi)
      (modTriple _ h.1) (modTriple _ h.2.1) (modTriple _ h.2.2)
  let F (i : Nat) : Int :=
    excess (Q ^ (i + 1)) (a % Q ^ (i + 1)) (b % Q ^ (i + 1))
      (c % Q ^ (i + 1)) (d % Q ^ (i + 1)) (e % Q ^ (i + 1))
  have hsum : weight F n = 0 := by
    have hlin := weightLinear (labels0 Q a) (labels1 Q a) (labels1 Q b)
      (labels0 Q c) (labels1 Q c) (labels1 Q d) (labels1 Q e) n
    change weight (fun i => (labels0 Q c i - labels0 Q a i) +
      (labels1 Q a i + 2 * labels1 Q b i - 7 * labels1 Q c i +
        2 * labels1 Q d i + 2 * labels1 Q e i)) n = 0
    rw [hlin, ha.2.2.1, ha.2.2.2, hb.2.2.2, hc.2.2.1, hc.2.2.2, hd.2.2.2, he.2.2.2]
    omega
  have hzero := sumZero (f := F) (n := n) (fun i hi => (raw i hi).1) hsum
  intro i hi
  cases i with
  | zero => simp [Line]
  | succ i =>
    simpa only [doubleMod] using (raw i hi).2 (hzero i hi)

private theorem joinMod (a : Int) {m Q : Int} (hm : 0 < m) (hq : 0 < Q) :
    a % (m * Q) = a % m + m * ((a / m) % Q) := by
  have lo := Int.emod_nonneg a (show m ≠ 0 by omega)
  have hi := Int.emod_lt_of_pos a hm
  have l := Int.emod_nonneg (a / m) (show Q ≠ 0 by omega)
  have u := Int.emod_lt_of_pos (a / m) hq
  have e := Int.emod_add_mul_ediv a m
  have f := Int.emod_add_mul_ediv (a / m) Q
  have g := congrArg (m * ·) f
  have h : a / (m * Q) = a / m / Q ∧ a % (m * Q) = a % m + m * ((a / m) % Q) := by
    apply (Int.ediv_emod_unique (Int.mul_pos hm hq)).mpr
    refine ⟨by grind, Int.add_nonneg lo (Int.mul_nonneg (by omega) l), ?_⟩
    have bound := Int.mul_le_mul_of_nonneg_left (show (a / m) % Q + 1 ≤ Q by omega)
      (show 0 ≤ m by omega)
    rw [Int.mul_add, Int.mul_one] at bound
    omega
  exact h.2

private theorem extendMod {Q : Int} (hq : 1 < Q) (x : Int) (i : Nat) :
    (2 * x) % Q ^ (i + 1) = (2 * x) % Q ^ i + Q ^ i * digits Q x i := by
  rw [Int.pow_succ]
  exact joinMod _ (Int.pow_pos (by omega)) (by omega)

private theorem peel {Q : Int} (hq : 1 < Q) {a b c : Int} {i : Nat}
    (h0 : (2 * a) % Q ^ i + (2 * c) % Q ^ i = 2 * ((2 * b) % Q ^ i))
    (h1 : (2 * a) % Q ^ (i + 1) + (2 * c) % Q ^ (i + 1) = 2 * ((2 * b) % Q ^ (i + 1))) :
    digits Q a i + digits Q c i = 2 * digits Q b i := by
  rw [extendMod hq a, extendMod hq b, extendMod hq c] at h1
  exact Int.eq_of_mul_eq_mul_left (Int.pow_ne_zero (m := i) (show Q ≠ 0 by omega)) (by grind)

/-- Consecutive prefixes yield ordinary 5-APs on every doubled digit. -/
theorem digitAP {Q : Int} (hq : 1 < Q) {n : Nat} {w0 w1 a b c d e : Int}
    (ha : Good Q n w0 w1 a) (hb : Good Q n w0 w1 b) (hc : Good Q n w0 w1 c)
    (hd : Good Q n w0 w1 d) (he : Good Q n w0 w1 e) (h : Line a b c d e) :
    ∀ i, i < n → Line (digits Q a i) (digits Q b i) (digits Q c i)
      (digits Q d i) (digits Q e i) := by
  intro i hi
  have p := prefixAP hq ha hb hc hd he h
  have u := p i (by omega)
  have v := p (i + 1) hi
  exact ⟨peel hq u.1 v.1, peel hq u.2.1 v.2.1, peel hq u.2.2 v.2.2⟩

private theorem cancelTwo {Q s : Int} (ho : Q % 2 = 1) (h : Q ∣ 2 * s) : Q ∣ s := by
  obtain ⟨t, ht⟩ := h
  have hq : Q - (Q / 2) * 2 = 1 := by omega
  refine ⟨s - (Q / 2) * t, ?_⟩
  calc
    s = (Q - (Q / 2) * 2) * s := by rw [hq, Int.one_mul]
    _ = Q * s - (Q / 2) * (2 * s) := by rw [Int.sub_mul, Int.mul_assoc]
    _ = Q * s - (Q / 2) * (Q * t) := by rw [ht]
    _ = Q * (s - (Q / 2) * t) := by grind

/-- Odd base guarantees injectivity of the doubled-digit map. -/
theorem injective {Q : Int} (hq : 1 < Q) (ho : Q % 2 = 1) {n : Nat} {w0 w1 a b : Int}
    (ha : Good Q n w0 w1 a) (hb : Good Q n w0 w1 b)
    (h : ∀ i, i < n → digits Q a i = digits Q b i) : a = b := by
  have powOdd (m : Nat) : Q ^ m % 2 = 1 := by
    induction m with
    | zero => rw [Int.pow_zero]; decide
    | succ m ih => rw [Int.pow_succ, Int.mul_emod, ih, ho]; decide
  have eq (i : Nat) (hi : i ≤ n) : (2 * a) % Q ^ i = (2 * b) % Q ^ i := by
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

/-- Base `Q = 84*s + 1` (always odd for every `s >= 1`) admits `51*s - 3` complete
digit cells strictly inside the three bands:
  - Band 0: `18*s + 1 .. 39*s - 1` (`21*s - 1` digits)
  - Band 1: `40*s + 1 .. 42*s - 1` (`2*s - 1` digits)
  - Band 2: `54*s + 1 .. 82*s - 1` (`28*s - 1` digits)
Total = `51*s - 3` digits, density `(51*s - 3) / (84*s + 1) -> 51/84 = 17/28`. -/
def symbol (s j : Int) : Int :=
  if j < 21 * s - 1 then (18 * s + 1) + j
  else if j < 23 * s - 2 then (19 * s + 2) + j
  else (31 * s + 3) + j

theorem symbolInj {s i j : Int} (h : symbol s i = symbol s j) (hs : 0 < s) : i = j := by
  unfold symbol at h
  split at h <;> split at h <;> (try split at h) <;> (try split at h) <;> omega

theorem symbolBand {s j : Int} (_hs : 0 < s) (hl : 0 ≤ j) (hu : j < 51 * s - 3) :
    (18 * s + 1 ≤ symbol s j ∧ symbol s j < 39 * s) ∨
    (40 * s + 1 ≤ symbol s j ∧ symbol s j < 42 * s) ∨
    (54 * s + 1 ≤ symbol s j ∧ symbol s j < 82 * s) := by
  unfold symbol
  split
  · left; omega
  · split
    · right; left; omega
    · right; right; omega

/-- Every complete cell in base `q = 84*s + 1` fits strictly inside its band
regardless of all lower digits. -/
theorem symbolPrefix {s j x : Int} {i : Nat} (hs : 0 < s) (hl : 0 ≤ j) (hu : j < 51 * s - 3)
    (hx : x / (84 * s + 1) ^ i % (84 * s + 1) = symbol s j) :
    InBand ((84 * s + 1) ^ (i + 1)) (x % (84 * s + 1) ^ (i + 1)) := by
  let q := 84 * s + 1
  have hq : 0 < q := by unfold q; omega
  have hm : 0 < q ^ i := Int.pow_pos hq
  have h0 := Int.emod_nonneg x (show q ^ i ≠ 0 by omega)
  have h1 := Int.emod_lt_of_pos x hm
  change InBand (q ^ (i + 1)) (x % q ^ (i + 1))
  rw [Int.pow_succ, joinMod x hm hq, hx]
  rcases symbolBand hs hl hu with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · left; unfold InBand0
    have al := Int.mul_le_mul_of_nonneg_left a (Int.le_of_lt hm)
    have bl := Int.mul_le_mul_of_nonneg_left (show symbol s j + 1 ≤ 39 * s by omega) (Int.le_of_lt hm)
    have qdef : q = 84 * s + 1 := rfl
    grind
  · right; left; unfold InBand1
    have al := Int.mul_le_mul_of_nonneg_left a (Int.le_of_lt hm)
    have bl := Int.mul_le_mul_of_nonneg_left (show symbol s j + 1 ≤ 42 * s by omega) (Int.le_of_lt hm)
    have qdef : q = 84 * s + 1 := rfl
    grind
  · right; right; unfold InBand2
    have al := Int.mul_le_mul_of_nonneg_left a (Int.le_of_lt hm)
    have bl := Int.mul_le_mul_of_nonneg_left (show symbol s j + 1 ≤ 82 * s by omega) (Int.le_of_lt hm)
    have qdef : q = 84 * s + 1 := rfl
    grind

#print axioms localLift
#print axioms prefixAP
#print axioms digitAP
#print axioms injective
#print axioms symbolPrefix

end MultiBandFive
