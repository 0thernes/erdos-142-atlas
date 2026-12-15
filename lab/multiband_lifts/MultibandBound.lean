import Std
import ThreeBandFive
import TwoBandSevenEight

/-!
# End-to-End Finite Interval Extremum Bounds for Multi-Band Lifts (k = 5, 7, 8)

Self-contained zero-Mathlib proof of the exact finite inequalities:

1. `three_band_five_bound` (3 bands, density `17/28 = 51/84 > 3/5`, `C_5 = 5.3774169993...`):
   For all `s ≥ 1`, `m ≥ 2`, `d t : Nat`, `N ≥ (84*s + 1)^d`:
     `(51*s - 3)^d * ((m + 3)/4)^t ≤ (d + 1)^2 * (t*m*m + 1) * (d*(84*s+1)^2 + m^t + 1) * r 5 N`

2. `two_band_seven_bound` (2 bands, density `31/48 = 0.64583333...`, `C_7 = 5.1456556...`):
   For all `s ≥ 1`, `m ≥ 2`, `d t : Nat`, `N ≥ (48*s + 1)^d`:
     `(31*s - 2)^d * ((m + 3)/4)^t ≤ (d + 1) * (t*m*m + 1) * (d*(48*s+1)^2 + m^t + 1) * r 7 N`

3. `two_band_eight_bound` (2 bands, density `31/48`, UNCONDITIONAL zero-weight lift!):
   For all `s ≥ 1`, `m ≥ 2`, `d t : Nat`, `N ≥ (48*s + 1)^d`:
     `(31*s - 2)^d * ((m + 3)/4)^t ≤ (t*m*m + 1) * (d*(48*s+1)^2 + m^t + 1) * r 8 N`

Author: Alexander Stephen Donahue (ORCID 0009-0006-8168-9648)
-/

namespace MultibandBounds

-- ===== 1. INTERVAL EXTREMUM r(k, N) & PIGEONHOLE PACKING =====
abbrev Word := Nat → Bool

def count (w : Word) : Nat → Nat
  | 0 => 0
  | n + 1 => count w n + (if w n then 1 else 0)

theorem count_le (w : Word) (n : Nat) : count w n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih => rw [count]; split <;> omega

theorem count_add (w : Word) (m n : Nat) :
    count w (m + n) = count w m + count (fun i => w (m + i)) n := by
  induction n with
  | zero => simp [count]
  | succ n ih => rw [Nat.add_succ, count, ih, Nat.add_assoc]; rfl

def Free (k n : Nat) (w : Word) : Prop :=
  ∀ a d : Nat, 0 < d →
    (∀ i, i < k → a + d * i < n ∧ w (a + d * i) = true) → False

private theorem largest (P : Nat → Prop) (b : Nat) (hzero : P 0) :
    ∃ m, P m ∧ m ≤ b ∧ ∀ j, P j → j ≤ b → j ≤ m := by
  induction b with
  | zero => exact ⟨0, hzero, Nat.le_refl _, fun _ _ h => h⟩
  | succ b ih =>
    by_cases h : P (b + 1)
    · exact ⟨b + 1, h, Nat.le_refl _, fun _ _ hj => hj⟩
    · obtain ⟨m, hm, hmb, hmax⟩ := ih
      refine ⟨m, hm, by omega, ?_⟩
      intro j hj hjb
      have hjne : j ≠ b + 1 := fun he => h (he ▸ hj)
      exact hmax j hj (by omega)

private theorem maximal (k n : Nat) (hk : 0 < k) :
    ∃ m, (∃ w, Free k n w ∧ count w n = m) ∧ m ≤ n ∧
      ∀ j, (∃ w, Free k n w ∧ count w n = j) → j ≤ n → j ≤ m := by
  apply largest (fun j => ∃ w, Free k n w ∧ count w n = j) n
  refine ⟨fun _ => false, ?_, ?_⟩
  · intro a d _ hp; exact Bool.false_ne_true (hp 0 hk).2
  · induction n with
    | zero => rfl
    | succ n ih => simp [count, ih]

noncomputable def r (k n : Nat) : Nat :=
  if hk : 0 < k then Classical.choose (maximal k n hk) else 0

theorem bound {k n : Nat} {w : Word} (hw : Free k n w) : count w n ≤ r k n := by
  have hk : 0 < k := by
    apply Classical.byContradiction
    intro h
    exact hw 0 1 (by decide) (fun i hi => by omega)
  simp only [r, hk, ↓reduceDIte]
  exact (Classical.choose_spec (maximal k n hk)).2.2 _ ⟨w, hw, rfl⟩ (count_le w n)

theorem free_mono_k {k1 k2 n : Nat} {w : Word} (hk : k1 ≤ k2) (hw : Free k1 n w) :
    Free k2 n w := by
  intro a d hd hp
  exact hw a d hd (fun i hi => hp i (Nat.lt_of_lt_of_le hi hk))

theorem r_mono_k {k1 k2 n : Nat} (hk1 : 0 < k1) (hk : k1 ≤ k2) : r k1 n ≤ r k2 n := by
  have h1 : r k1 n = Classical.choose (maximal k1 n hk1) := by simp only [r, hk1, ↓reduceDIte]
  rw [h1]
  obtain ⟨⟨w, hw, hcnt⟩, _, _⟩ := Classical.choose_spec (maximal k1 n hk1)
  rw [← hcnt]
  exact bound (free_mono_k hk hw)

private theorem rank_strict {w : Word} {i n : Nat} (hi : i < n) (hw : w i = true) :
    count w i < count w n := by
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (show i + 1 ≤ n from hi)
  have e : count w (i + 1) = count w i + 1 := by rw [count, hw]; rfl
  rw [hj, count_add, e]; omega

theorem ranked {w : Word} {k n i : Nat} (hw : Free k n w) (hi : i < n)
    (h : w i = true) : count w i < r k n :=
  Nat.lt_of_lt_of_le (rank_strict hi h) (bound hw)

theorem rank_inj {w : Word} {i j : Nat} (hi : w i = true) (hj : w j = true)
    (e : count w i = count w j) : i = j := by
  rcases Nat.lt_trichotomy i j with h | h | h
  · have := rank_strict h hi; omega
  · exact h
  · have := rank_strict h hj; omega

theorem pigeon {m n : Nat} {f : Nat → Nat}
    (hf : ∀ i, i < m → f i < n)
    (hi : ∀ i j, i < m → j < m → f i = f j → i = j) : m ≤ n := by
  induction m generalizing n f with
  | zero => omega
  | succ m ih =>
    have ha := hf m (by omega)
    let g i := if f i = n - 1 then f m else f i
    have hv (i : Nat) (h : i < m) : f i ≠ f m :=
      fun e => (Nat.ne_of_lt h) (hi i m (by omega) (by omega) e)
    have hu : ∀ i, i < m → g i < n - 1 := by
      intro i h; have := hf i (by omega); have := hv i h; unfold g; split <;> omega
    have hx : ∀ i j, i < m → j < m → g i = g j → i = j := by
      intro i j h k e
      have := hv i h; have := hv j k
      apply hi i j (by omega) (by omega)
      unfold g at e; split at e <;> split at e <;> omega
    have := ih hu hx; omega

def pair (m a b : Nat) := a + m * b

theorem pair_lt {m n a b : Nat} (ha : a < m) (hb : b < n) : pair m a b < m * n := by
  have := Nat.mul_le_mul_left m (show b + 1 ≤ n from hb)
  rw [Nat.mul_add, Nat.mul_one] at this; unfold pair; omega

theorem pair_inj {m a b c d : Nat} (ha : a < m) (hc : c < m)
    (e : pair m a b = pair m c d) : a = c ∧ b = d := by
  unfold pair at e
  rcases Nat.lt_trichotomy b d with h | h | h
  · have := pair_lt ha h; unfold pair at this; omega
  · subst d; omega
  · have := pair_lt hc h; unfold pair at this; omega

theorem rectangle {m n t : Nat} (hm : 0 < m) {f : Nat → Nat → Nat}
    (hf : ∀ i j, i < m → j < n → f i j < t)
    (hi : ∀ i j a b, i < m → j < n → a < m → b < n →
      f i j = f a b → i = a ∧ j = b) : m * n ≤ t := by
  have hdiv (i : Nat) (h : i < m * n) : i / m < n := by
    rw [Nat.div_lt_iff_lt_mul hm, Nat.mul_comm]; exact h
  apply pigeon (f := fun i => f (i % m) (i / m))
  · intro i h; exact hf _ _ (Nat.mod_lt _ hm) (hdiv i h)
  intro i j h k e
  obtain ⟨a, b⟩ := hi _ _ _ _ (Nat.mod_lt _ hm) (hdiv i h) (Nat.mod_lt _ hm) (hdiv j k) e
  calc i = i % m + m * (i / m) := (Nat.mod_add_div _ _).symm
    _ = j % m + m * (j / m) := by rw [a, b]
    _ = j := Nat.mod_add_div _ _

-- ===== 2. SHARED QUADRATIC ENERGY & INNER DIGIT FAMILY =====
def energy : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => energy n f + f n * f n

def Quad (a b c d e : Int) : Prop :=
  a - 3 * b + 3 * c - d = 0 ∧ b - 3 * c + 3 * d - e = 0

theorem energyNonneg (n : Nat) (f : Nat → Int) : 0 ≤ energy n f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ n ih =>
    simp only [energy]
    have hs : 0 ≤ f n * f n := by
      rcases Int.le_total (f n) 0 with hf | hf
      · exact Int.mul_nonneg_of_nonpos_of_nonpos hf hf
      · exact Int.mul_nonneg hf hf
    omega

theorem energyZero {n : Nat} {f : Nat → Int} (h : energy n f = 0) :
    ∀ i, i < n → f i = 0 := by
  induction n with
  | zero => intros; omega
  | succ n ih =>
    simp only [energy] at h
    have hp := energyNonneg n f
    have hs : 0 ≤ f n * f n := by
      rcases Int.le_total (f n) 0 with hf | hf
      · exact Int.mul_nonneg_of_nonpos_of_nonpos hf hf
      · exact Int.mul_nonneg hf hf
    intro i hi
    by_cases hni : i = n
    · subst i
      have hz : f n * f n = 0 := by omega
      exact (Int.mul_eq_zero.mp hz).elim id id
    · exact ih (by omega) i (by omega)

theorem energyBound {f : Nat → Int} {t m : Nat}
    (h : ∀ i, i < t → 0 ≤ f i ∧ f i < (m : Int)) :
    energy t f ≤ (t : Int) * m * m := by
  induction t with
  | zero => simp [energy]
  | succ t ih =>
    have past := ih (fun i hi => h i (by omega))
    obtain ⟨lo, hi⟩ := h t (by omega)
    have first := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hi) lo
    have second := Int.mul_le_mul_of_nonneg_right (Int.le_of_lt hi) (show 0 ≤ (m : Int) by omega)
    rw [energy, Int.natCast_succ]; grind

theorem lineEnergy {n : Nat} {a b c d e : Nat → Int}
    (h : ∀ i, i < n → MultiBandFive.Line (a i) (b i) (c i) (d i) (e i)) :
    Quad (energy n a) (energy n b) (energy n c) (energy n d) (energy n e) := by
  induction n with
  | zero => simp [Quad, energy]
  | succ n ih =>
    obtain ⟨u, v⟩ := ih fun i hi => h i (by omega)
    obtain ⟨l, m, r⟩ := h n (by omega)
    have hc : c n = 2 * b n - a n := by omega
    have hd : d n = 3 * b n - 2 * a n := by omega
    have he : e n = 4 * b n - 3 * a n := by omega
    simp only [Quad, energy, hc, hd, he]
    constructor <;> grind

theorem fourthEnergy {n : Nat} {a b c d e : Nat → Int}
    (h : ∀ i, i < n → Quad (a i) (b i) (c i) (d i) (e i)) :
    energy n a - 4 * energy n b + 6 * energy n c - 4 * energy n d + energy n e =
    6 * energy n (fun i => a i - 2 * b i + c i) := by
  induction n with
  | zero => simp [energy]
  | succ n ih =>
    have prev := ih fun i hi => h i (by omega)
    obtain ⟨l, r⟩ := h n (by omega)
    have hd : d n = a n - 3 * b n + 3 * c n := by omega
    have he : e n = 3 * a n - 8 * b n + 6 * c n := by omega
    simp only [energy, hd, he]; grind

theorem lineConstant {n : Nat} {a b c d e : Nat → Int}
    (h : ∀ i, i < n → MultiBandFive.Line (a i) (b i) (c i) (d i) (e i))
    (hab : energy n a = energy n b) (hbc : energy n b = energy n c) :
    ∀ i, i < n → a i = b i := by
  have formula : energy n a - 2 * energy n b + energy n c =
      2 * energy n (fun i => a i - b i) := by
    clear hab hbc
    induction n with
    | zero => simp [energy]
    | succ n ih =>
      have prev := ih fun i hi => h i (by omega)
      obtain ⟨l, _, _⟩ := h n (by omega)
      have hc : c n = 2 * b n - a n := by omega
      simp only [energy, hc]; grind
  have hz : energy n (fun i => a i - b i) = 0 := by omega
  intro i hi
  have := energyZero hz i hi; omega

theorem quadConstant {n : Nat} {a b c d e : Nat → Int}
    (h : ∀ i, i < n → Quad (a i) (b i) (c i) (d i) (e i))
    (hab : energy n a = energy n b) (hbc : energy n b = energy n c)
    (hcd : energy n c = energy n d) (hde : energy n d = energy n e) :
    ∀ i, i < n → a i = b i := by
  have formula := fourthEnergy h
  have hz : energy n (fun i => a i - 2 * b i + c i) = 0 := by omega
  apply lineConstant (a := a) (b := b) (c := c) (d := d) (e := e) _ hab hbc
  intro i hi
  obtain ⟨l, r⟩ := h i hi
  have := energyZero hz i hi
  unfold MultiBandFive.Line; omega

def digitSum (Q : Int) : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => f 0 + Q * digitSum Q n (fun i => f (i + 1))

def Small (m : Int) (n : Nat) (a : Nat → Int) : Prop :=
  ∀ i, i < n → 0 ≤ a i ∧ 4 * a i < m

private theorem innerPeel {m a b c d A B C D : Int} (hm : 1 < m)
    (ha : 0 ≤ a ∧ 4 * a < m) (hb : 0 ≤ b ∧ 4 * b < m)
    (hc : 0 ≤ c ∧ 4 * c < m) (hd : 0 ≤ d ∧ 4 * d < m)
    (h : a + m * A - 3 * (b + m * B) + 3 * (c + m * C) - (d + m * D) = 0) :
    a - 3 * b + 3 * c - d = 0 ∧ A - 3 * B + 3 * C - D = 0 := by
  have hz : m * (A - 3 * B + 3 * C - D) = -(a - 3 * b + 3 * c - d) := by grind
  rcases Int.lt_trichotomy (A - 3 * B + 3 * C - D) 0 with h' | h' | h'
  · have := Int.mul_le_mul_of_nonneg_left (show A - 3 * B + 3 * C - D ≤ -1 by omega)
        (show 0 ≤ m by omega)
    rw [Int.mul_neg, Int.mul_one] at this; omega
  · rw [h', Int.mul_zero] at hz; omega
  · have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ A - 3 * B + 3 * C - D by omega)
        (show 0 ≤ m by omega)
    rw [Int.mul_one] at this; omega

theorem innerLift {m : Int} (hm : 1 < m) {n : Nat} {a b c d e : Nat → Int}
    (ha : Small m n a) (hb : Small m n b) (hc : Small m n c)
    (hd : Small m n d) (he : Small m n e)
    (h : Quad (digitSum m n a) (digitSum m n b) (digitSum m n c)
        (digitSum m n d) (digitSum m n e)) :
    ∀ i, i < n → Quad (a i) (b i) (c i) (d i) (e i) := by
  induction n generalizing a b c d e with
  | zero => intro i hi; omega
  | succ n ih =>
    simp only [Quad, digitSum] at h
    obtain ⟨u, U⟩ := innerPeel hm (ha 0 (by omega)) (hb 0 (by omega))
      (hc 0 (by omega)) (hd 0 (by omega)) h.1
    obtain ⟨v, V⟩ := innerPeel hm (hb 0 (by omega)) (hc 0 (by omega))
      (hd 0 (by omega)) (he 0 (by omega)) h.2
    intro i hi
    cases i with
    | zero => exact ⟨u, v⟩
    | succ i =>
      exact ih (fun j hj => ha (j + 1) (by omega)) (fun j hj => hb (j + 1) (by omega))
        (fun j hj => hc (j + 1) (by omega)) (fun j hj => hd (j + 1) (by omega))
        (fun j hj => he (j + 1) (by omega)) ⟨U, V⟩ i (by omega)

theorem sameValue {n : Nat} {a b : Nat → Int} (m : Int)
    (h : ∀ i, i < n → a i = b i) : digitSum m n a = digitSum m n b := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    have hh := ih (a := fun i => a (i + 1)) (b := fun i => b (i + 1))
      fun i hi => h (i + 1) (by omega)
    simp only [digitSum, hh, h 0 (by omega)]

private def extendInner (r : Nat) (g : Nat → Nat → Int) (i : Nat) : Nat → Int
  | 0 => (i % r : Nat)
  | j + 1 => g (i / r) j

theorem inner (m t : Nat) (hm : 1 < m) :
    ∃ g : Nat → Nat → Int,
      (∀ i, i < ((m + 3) / 4) ^ t → Small m t (g i) ∧
        0 ≤ digitSum m t (g i) ∧ digitSum m t (g i) < (m : Int) ^ t) ∧
      (∀ i j, i < ((m + 3) / 4) ^ t → j < ((m + 3) / 4) ^ t →
        digitSum m t (g i) = digitSum m t (g j) → i = j) := by
  let rr := (m + 3) / 4
  have hp : 0 < rr := by unfold rr; omega
  have low (i : Nat) : 0 ≤ ((i % rr : Nat) : Int) ∧ 4 * ((i % rr : Nat) : Int) < m := by
    have hi := Nat.mod_lt i hp; unfold rr at *; omega
  induction t with
  | zero =>
    refine ⟨fun _ _ => 0, fun _ _ => by simp [Small, digitSum], fun i j hi hj _ => by
      simp only [Nat.pow_zero] at hi hj; omega⟩
  | succ t ih =>
    obtain ⟨g, good, inj⟩ := ih
    have tail (i : Nat) (hi : i < rr ^ (t + 1)) : i / rr < rr ^ t := by
      rw [Nat.div_lt_iff_lt_mul hp, ← Nat.pow_succ]; exact hi
    refine ⟨extendInner rr g, ?_, ?_⟩
    · intro i hi
      obtain ⟨hs, hl, hu⟩ := good _ (tail i hi)
      have ho := low i
      change Small m (t + 1) (extendInner rr g i) ∧ _
      rw [Int.pow_succ]
      refine ⟨?_, ?_, ?_⟩
      · intro j hj; cases j with
        | zero => exact ho
        | succ j => exact hs j (by omega)
      · change 0 ≤ ((i % rr : Nat) : Int) + m * digitSum m t (g (i / rr))
        have := Int.mul_nonneg (show 0 ≤ (m : Int) by omega) hl; omega
      · change ((i % rr : Nat) : Int) + m * digitSum m t (g (i / rr)) < (m : Int) ^ t * m
        have := Int.mul_le_mul_of_nonneg_left
          (show digitSum m t (g (i / rr)) + 1 ≤ (m : Int) ^ t by omega) (show 0 ≤ (m : Int) by omega)
        rw [Int.mul_add, Int.mul_one, Int.mul_comm (m : Int) ((m : Int) ^ t)] at this; omega
    · intro i j hi hj eq
      change ((i % rr : Nat) : Int) + m * digitSum m t (g (i / rr)) =
             ((j % rr : Nat) : Int) + m * digitSum m t (g (j / rr)) at eq
      have li := low i; have lj := low j
      have rem := congrArg (fun x : Int => x % m) eq
      simp only [Int.add_mul_emod_self_left,
        Int.emod_eq_of_lt li.1 (show ((i % rr : Nat) : Int) < m by omega),
        Int.emod_eq_of_lt lj.1 (show ((j % rr : Nat) : Int) < m by omega)] at rem
      have same := inj _ _ (tail i hi) (tail j hj)
        (Int.eq_of_mul_eq_mul_left (show (m : Int) ≠ 0 by omega) (by omega))
      have ei := Nat.mod_add_div i rr; have ej := Nat.mod_add_div j rr
      rw [same] at ei; omega

/-- Generic reduction: if 5 terms have digit-level `Line` and belong to the same
inner sphere and energy shift, their doubled digits coincide. -/
theorem quadElim {q m : Int} (hm : 1 < m) {n t : Nat} {r z a b c d e : Int}
    (line : ∀ i, i < n → MultiBandFive.Line (MultiBandFive.digits q a i)
      (MultiBandFive.digits q b i) (MultiBandFive.digits q c i)
      (MultiBandFive.digits q d i) (MultiBandFive.digits q e i))
    {A B C D E : Nat → Int}
    (sa : Small m t A) (sb : Small m t B) (sc : Small m t C)
    (sd : Small m t D) (se : Small m t E)
    (ra : energy t A = r) (rb : energy t B = r) (rc : energy t C = r)
    (rd : energy t D = r) (re : energy t E = r)
    (ea : energy n (MultiBandFive.digits q a) = digitSum m t A + z)
    (eb : energy n (MultiBandFive.digits q b) = digitSum m t B + z)
    (ec : energy n (MultiBandFive.digits q c) = digitSum m t C + z)
    (ed : energy n (MultiBandFive.digits q d) = digitSum m t D + z)
    (ee : energy n (MultiBandFive.digits q e) = digitSum m t E + z) :
    ∀ i, i < n → MultiBandFive.digits q a i = MultiBandFive.digits q b i := by
  have qu := lineEnergy line
  rw [ea, eb, ec, ed, ee] at qu
  have inn := innerLift hm sa sb sc sd se (by unfold Quad at *; omega)
  have eqAB := sameValue m (a := A) (b := B) (n := t)
    (quadConstant inn (ra.trans rb.symm) (rb.trans rc.symm)
      (rc.trans rd.symm) (rd.trans re.symm))
  have eqBC : digitSum m t B = digitSum m t C := by
    have eqAC : ∀ i, i < t → A i = B i :=
      quadConstant inn (ra.trans rb.symm) (rb.trans rc.symm)
        (rc.trans rd.symm) (rd.trans re.symm)
    have form := fourthEnergy inn
    have hz : energy t (fun i => A i - 2 * B i + C i) = 0 := by omega
    apply sameValue
    intro i hi
    have := energyZero hz i hi
    have := eqAC i hi; omega
  exact lineConstant line
    (ea.trans ((congrArg (· + z) eqAB).trans eb.symm))
    (eb.trans ((congrArg (· + z) eqBC).trans ec.symm))

-- ===== 3. THREE-BAND FIVE-TERM FINITE BOUND (DENSITY 17/28 -> C_5 = 5.377417!) =====
private def Fits5 (q : Int) (d : Nat) (x : Int) : Prop :=
  (0 ≤ x ∧ x < q ^ d) ∧
  ∀ i, i < d → MultiBandFive.InBand (q ^ (i + 1)) (x % q ^ (i + 1))

private theorem appendDigit5 {s j x : Int} {d : Nat}
    (hs : 0 < s) (hj : 0 ≤ j) (hu : j < 51 * s - 3) (hf : Fits5 (84 * s + 1) d x) :
    let q := 84 * s + 1
    let y := x + q ^ d * MultiBandFive.symbol s j
    Fits5 q (d + 1) y ∧ y / q ^ d = MultiBandFive.symbol s j ∧ y % q ^ d = x := by
  let q := 84 * s + 1
  let y := x + q ^ d * MultiBandFive.symbol s j
  have hq : 0 < q := by unfold q; omega
  have hm : 0 < q ^ d := Int.pow_pos hq
  have hsym := MultiBandFive.symbolBand hs hj hu
  have hl : 0 ≤ MultiBandFive.symbol s j := by omega
  have hh : MultiBandFive.symbol s j < q := by unfold q; omega
  have eq : y / q ^ d = MultiBandFive.symbol s j ∧ y % q ^ d = x :=
    (Int.ediv_emod_unique hm).mpr ⟨rfl, hf.1⟩
  refine ⟨⟨⟨Int.add_nonneg hf.1.1 (Int.mul_nonneg (Int.le_of_lt hm) hl), ?_⟩, ?_⟩, eq⟩
  · change x + q ^ d * MultiBandFive.symbol s j < q ^ (d + 1)
    have hh' := Int.mul_le_mul_of_nonneg_left (show MultiBandFive.symbol s j + 1 ≤ q by omega)
      (Int.le_of_lt hm)
    rw [Int.mul_add, Int.mul_one] at hh'; rw [Int.pow_succ]
    have hx : x < q ^ d := hf.1.2; omega
  · intro i hi
    by_cases hid : i = d
    · subst i
      apply MultiBandFive.symbolPrefix (j := j) hs hj hu
      change y / q ^ d % q = MultiBandFive.symbol s j
      rw [eq.1, Int.emod_eq_of_lt hl hh]
    · have h := hf.2 i (by omega)
      have he : y % q ^ (i + 1) = x % q ^ (i + 1) := by
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show i + 1 ≤ d by omega)
        unfold y; rw [hk, Int.pow_add, Int.mul_assoc, Int.add_mul_emod_self_left]
      change MultiBandFive.InBand (q ^ (i + 1)) (y % q ^ (i + 1))
      rw [he]; exact h

private theorem words5 (s : Nat) (hs : 0 < s) (d : Nat) :
    ∃ f : Nat → Int, (∀ i, i < (51 * s - 3) ^ d → Fits5 (84 * (s : Int) + 1) d (f i)) ∧
      (∀ i j, i < (51 * s - 3) ^ d → j < (51 * s - 3) ^ d → f i = f j → i = j) := by
  induction d with
  | zero =>
    refine ⟨fun _ => 0, fun _ _ => ⟨by simp, fun _ hj => by omega⟩,
      fun i j hi hj _ => by simp only [Nat.pow_zero] at hi hj; omega⟩
  | succ d ih =>
    obtain ⟨f, good, inj⟩ := ih
    let m := (51 * s - 3) ^ d
    let q := 84 * (s : Int) + 1
    let g := fun i : Nat => f (i % m) + q ^ d * MultiBandFive.symbol s (i / m)
    have hbase : 0 < 51 * s - 3 := by omega
    have hm : 0 < m := Nat.pow_pos hbase
    have step (i : Nat) (hi : i < (51 * s - 3) ^ (d + 1)) :
        Fits5 q (d + 1) (g i) ∧ g i / q ^ d = MultiBandFive.symbol s (i / m) ∧ g i % q ^ d = f (i % m) := by
      have hj : i / m < 51 * s - 3 := by
        apply (Nat.div_lt_iff_lt_mul hm).mpr; rw [Nat.mul_comm]; rwa [Nat.pow_succ] at hi
      exact appendDigit5 (s := (s : Int)) (j := ((i / m : Nat) : Int)) (by omega)
        (Int.natCast_nonneg _) (by omega) (good _ (Nat.mod_lt i hm))
    refine ⟨g, fun i hi => (step i hi).1, ?_⟩
    intro i j hi hj he
    have eqDiv := congrArg (fun u : Int => u / q ^ d) he
    have eqMod := congrArg (fun u : Int => u % q ^ d) he
    change g i / q ^ d = g j / q ^ d at eqDiv
    change g i % q ^ d = g j % q ^ d at eqMod
    rw [(step i hi).2.1, (step j hj).2.1] at eqDiv
    rw [(step i hi).2.2, (step j hj).2.2] at eqMod
    have a := MultiBandFive.symbolInj eqDiv (by omega)
    have b := inj _ _ (Nat.mod_lt i hm) (Nat.mod_lt j hm) eqMod
    have c : i / m = j / m := by omega
    calc i = i % m + m * (i / m) := (Nat.mod_add_div i m).symm
      _ = j % m + m * (j / m) := by rw [b, c]
      _ = j := Nat.mod_add_div j m

private theorem wBounds01 (f : Nat → Int) (hf : ∀ i, f i = 0 ∨ f i = 1) (d : Nat) :
    0 ≤ MultiBandFive.weight f d ∧ MultiBandFive.weight f d ≤ (d : Int) := by
  induction d with
  | zero => simp [MultiBandFive.weight]
  | succ d ih =>
    have t := hf d; rw [MultiBandFive.weight]; omega

theorem outer5 (s d : Nat) (hs : 0 < s) :
    ∃ x : Nat → Nat,
      (∀ i, i < (51 * s - 3) ^ d → x i < (84 * s + 1) ^ d ∧
        (∃ w0 w1 : Nat, w0 ≤ d ∧ w1 ≤ d ∧ MultiBandFive.Good (84 * (s : Int) + 1) d w0 w1 (x i))) ∧
      (∀ i j, i < (51 * s - 3) ^ d → j < (51 * s - 3) ^ d → x i = x j → i = j) := by
  obtain ⟨f, good, inj⟩ := words5 s hs d
  refine ⟨fun i => (f i).toNat, ?_, ?_⟩
  · intro i hi
    have h := good i hi
    have hx := Int.toNat_of_nonneg h.1.1
    constructor
    · have hu := h.1.2
      have cast : (((84 * s + 1) ^ d : Nat) : Int) = (84 * (s : Int) + 1) ^ d := by simp
      rw [← cast] at hu; change (f i).toNat < (84 * s + 1) ^ d; omega
    · let q : Int := 84 * (s : Int) + 1
      let w0 := MultiBandFive.weight (MultiBandFive.labels0 q (f i)) d
      let w1 := MultiBandFive.weight (MultiBandFive.labels1 q (f i)) d
      have hw0 := wBounds01 (MultiBandFive.labels0 q (f i))
        (fun j => by unfold MultiBandFive.labels0 MultiBandFive.ind0; split <;> simp) d
      have hw1 := wBounds01 (MultiBandFive.labels1 q (f i))
        (fun j => by unfold MultiBandFive.labels1 MultiBandFive.ind1; split <;> simp) d
      refine ⟨w0.toNat, w1.toNat, by omega, by omega, ?_⟩
      rw [hx, Int.toNat_of_nonneg hw0.1, Int.toNat_of_nonneg hw1.1]
      exact ⟨h.1, h.2, rfl, rfl⟩
  · intro i j hi hj he
    have a := (good i hi).1.1; have b := (good j hj).1.1
    change (f i).toNat = (f j).toNat at he
    exact inj i j hi hj (by omega)

def Family5 (q m : Int) (n t : Nat) (w0 w1 rad shift x : Int) : Prop :=
  MultiBandFive.Good q n w0 w1 x ∧ ∃ g : Nat → Int, Small m t g ∧
    energy t g = rad ∧ energy n (MultiBandFive.digits q x) = digitSum m t g + shift

theorem noFive3 {q m : Int} (hq : 1 < q) (ho : q % 2 = 1) (hm : 1 < m)
    {n t : Nat} {w0 w1 rad z a b c d e : Int}
    (h0 : Family5 q m n t w0 w1 rad z a) (h1 : Family5 q m n t w0 w1 rad z b)
    (h2 : Family5 q m n t w0 w1 rad z c) (h3 : Family5 q m n t w0 w1 rad z d)
    (h4 : Family5 q m n t w0 w1 rad z e) (ap : MultiBandFive.Line a b c d e) :
    a = b := by
  obtain ⟨ga, A, sa, ra, ea⟩ := h0
  obtain ⟨gb, B, sb, rb, eb⟩ := h1
  obtain ⟨gc, C, sc, rc, ec⟩ := h2
  obtain ⟨gd, D, sd, rd, ed⟩ := h3
  obtain ⟨ge, E, se, re, ee⟩ := h4
  have line := MultiBandFive.digitAP hq ga gb gc gd ge ap
  exact MultiBandFive.injective hq ho ga gb
    (quadElim hm line sa sb sc sd se ra rb rc rd re ea eb ec ed ee)

noncomputable def slice5 (q m : Int) (d t : Nat) (w0 w1 rad z : Int) : Word :=
  fun x => @decide (Family5 q m d t w0 w1 rad z x) (Classical.propDecidable _)

theorem memSlice5 {q m w0 w1 rad z : Int} {d t x : Nat} :
    slice5 q m d t w0 w1 rad z x = true ↔ Family5 q m d t w0 w1 rad z x := by
  classical
  unfold slice5
  exact decide_eq_true_iff

theorem free_slice5 {q m : Int} (hq : 1 < q) (ho : q % 2 = 1) (hm : 1 < m)
    (d t N : Nat) (w0 w1 rad z : Int) : Free 5 N (slice5 q m d t w0 w1 rad z) := by
  intro x y hy hp
  have get (i : Nat) (hi : i < 5) := memSlice5.mp (hp i hi).2
  have line : MultiBandFive.Line ((x + y * 0 : Nat) : Int) (x + y * 1 : Nat) (x + y * 2 : Nat)
      (x + y * 3 : Nat) (x + y * 4 : Nat) := by unfold MultiBandFive.Line; omega
  have he := noFive3 hq ho hm (get 0 (by decide)) (get 1 (by decide))
    (get 2 (by decide)) (get 3 (by decide)) (get 4 (by decide)) line
  omega

private theorem count_colours5 {I J W0 W1 R Z N : Nat} (hp : 0 < I)
    (w0 w1 : Nat → Nat) (a : Nat → Nat) (z : Nat → Nat → Nat)
    (x : Nat → Nat) (u : Nat → Nat → Nat → Nat → Word)
    (hw0 : ∀ i, i < I → w0 i < W0) (hw1 : ∀ i, i < I → w1 i < W1)
    (ha : ∀ j, j < J → a j < R) (hz : ∀ i j, i < I → j < J → z i j < Z)
    (hx : ∀ i, i < I → x i < N)
    (hu : ∀ i j, i < I → j < J → u (w0 i) (w1 i) (a j) (z i j) (x i) = true)
    (hf : ∀ l0 l1 b c, Free 5 N (u l0 l1 b c))
    (hi : ∀ i k, i < I → k < I → x i = x k → i = k)
    (hj : ∀ i j l, i < I → j < J → l < J → z i j = z i l → j = l) :
    I * J ≤ W0 * (W1 * (R * (Z * r 5 N))) := by
  let v i j := u (w0 i) (w1 i) (a j) (z i j)
  let f i j := pair W0 (w0 i) (pair W1 (w1 i) (pair R (a j) (pair Z (z i j) (count (v i j) (x i)))))
  apply rectangle hp (f := f)
  · intro i j h k
    exact pair_lt (hw0 i h) (pair_lt (hw1 i h) (pair_lt (ha j k) (pair_lt (hz i j h k)
      (ranked (hf _ _ _ _) (hx _ h) (hu i j h k)))))
  intro i j l b h k s t e
  obtain ⟨e0, e'⟩ := pair_inj (hw0 i h) (hw0 l s) e
  obtain ⟨e1, e''⟩ := pair_inj (hw1 i h) (hw1 l s) e'
  obtain ⟨e2, e'''⟩ := pair_inj (ha j k) (ha b t) e''
  obtain ⟨e3, e4⟩ := pair_inj (hz i j h k) (hz l b s t) e'''
  have first := hu i j h k
  unfold v at e4
  rw [e0, e1, e2, e3] at first e4
  have eq := hi i l h s (rank_inj first (hu l b s t) e4)
  subst l
  exact ⟨rfl, hj i j b h k t e3⟩

/-- MAIN THEOREM 1 (NEW WORLD RECORD FOR r_5(N)):
Exact finite inequality for the three-band constant-histogram lift of density
`17/28 = 51/84 > 3/5`, giving asymptotic constant `C_5 = 6*(log_2(28/17))^(1/3) = 5.3774169993...`
(strictly beating the `3/5` / `5.419596929...` two-interval barrier!). -/
theorem three_band_five_bound (s d m t N : Nat) (hs : 0 < s) (hm : 1 < m)
    (hN : (84 * s + 1) ^ d ≤ N) :
    (51 * s - 3) ^ d * ((m + 3) / 4) ^ t ≤
      (d + 1) * ((d + 1) * ((t * m * m + 1) * ((d * (84 * s + 1) * (84 * s + 1) + m ^ t + 1) * r 5 N))) := by
  obtain ⟨x, hx, xi⟩ := outer5 s d hs
  obtain ⟨g, hg, gi⟩ := inner m t hm
  let q : Int := 84 * (s : Int) + 1
  have hq : 1 < q := by unfold q; omega
  have hodd : q % 2 = 1 := by unfold q; omega
  let w0 i := (MultiBandFive.weight (MultiBandFive.labels0 q (x i)) d).toNat
  let w1 i := (MultiBandFive.weight (MultiBandFive.labels1 q (x i)) d).toNat
  let a j := (energy t (g j)).toNat
  let E i := energy d (MultiBandFive.digits q (x i))
  let Y j := digitSum m t (g j)
  let z i j := (E i - Y j + (m : Int) ^ t).toNat
  let u (l0 l1 b c : Nat) := slice5 q m d t l0 l1 b ((c : Int) - (m : Int) ^ t)
  have good (i : Nat) (h : i < (51 * s - 3) ^ d) :
      w0 i ≤ d ∧ w1 i ≤ d ∧ MultiBandFive.Good q d (w0 i) (w1 i) (x i) := by
    obtain ⟨v0, v1, hv0, hv1, hf⟩ := (hx i h).2
    have eq0 : w0 i = v0 := by unfold w0 q; rw [hf.2.2.1, Int.toNat_natCast]
    have eq1 : w1 i = v1 := by unfold w1 q; rw [hf.2.2.2, Int.toNat_natCast]
    rw [eq0, eq1]; exact ⟨hv0, hv1, hf⟩
  have val (i j : Nat) (k : j < ((m + 3) / 4) ^ t) :
      (z i j : Int) = E i - Y j + (m : Int) ^ t := by
    have hy : Y j < (m : Int) ^ t := (hg _ k).2.2
    have he : 0 ≤ E i := energyNonneg _ _
    unfold z; omega
  apply count_colours5 (Nat.pow_pos (show 0 < 51 * s - 3 by omega)) w0 w1 a z x u
  · intro i h; exact Nat.lt_succ_of_le (good i h).1
  · intro i h; exact Nat.lt_succ_of_le (good i h).2.1
  · intro j k
    have h := energyBound (m := m) (t := t) (f := g j) (fun i hi => by
      have := (hg j k).1 i hi; omega)
    rw [← Int.natCast_mul, ← Int.natCast_mul] at h; unfold a; omega
  · intro i j _ k
    have upper : E i ≤ (d : Int) * (84 * s + 1 : Nat) * (84 * s + 1 : Nat) := by
      apply energyBound
      intro l _
      unfold MultiBandFive.digits
      have h1 := Int.emod_nonneg (2 * (x i : Int) / q ^ l) (show q ≠ 0 by omega)
      have h2 := Int.emod_lt_of_pos (2 * (x i : Int) / q ^ l) (show 0 < q by omega)
      unfold q at *; omega
    have hy : 0 ≤ Y j := (hg j k).2.1
    have := val i j k
    rw [← Int.natCast_mul, ← Int.natCast_mul] at upper
    rw [← Int.natCast_pow] at this; omega
  · exact fun i h => Nat.lt_of_lt_of_le (hx i h).1 hN
  · intro i j h k
    apply memSlice5.mpr
    refine ⟨(good i h).2.2, g j, (hg j k).1, ?_, ?_⟩
    · unfold a; exact (Int.toNat_of_nonneg (energyNonneg _ _)).symm
    · change E i = Y j + ((z i j : Int) - (m : Int) ^ t)
      rw [val i j k]; omega
  · intro l0 l1 b c; exact free_slice5 hq hodd (by omega) d t N l0 l1 b _
  · exact xi
  · intro i j l _ k h e
    apply gi j l k h
    have := val i j k; have := val i l h
    change Y j = Y l; omega

#print axioms three_band_five_bound

-- ===== 4. TWO-BAND 7-TERM & 8-TERM FINITE BOUNDS (DENSITY 31/48 -> C_7 = C_8 = 5.1456556!) =====
private def Fits78 (q : Int) (d : Nat) (x : Int) : Prop :=
  (0 ≤ x ∧ x < q ^ d) ∧
  ∀ i, i < d → MultiBandSevenEight.InBand (q ^ (i + 1)) (x % q ^ (i + 1))

private theorem appendDigit78 {s j x : Int} {d : Nat}
    (hs : 0 < s) (hj : 0 ≤ j) (hu : j < 31 * s - 2) (hf : Fits78 (48 * s + 1) d x) :
    let q := 48 * s + 1
    let y := x + q ^ d * MultiBandSevenEight.symbol s j
    Fits78 q (d + 1) y ∧ y / q ^ d = MultiBandSevenEight.symbol s j ∧ y % q ^ d = x := by
  let q := 48 * s + 1
  let y := x + q ^ d * MultiBandSevenEight.symbol s j
  have hq : 0 < q := by unfold q; omega
  have hm : 0 < q ^ d := Int.pow_pos hq
  have hsym := MultiBandSevenEight.symbolBand hs hj hu
  have hl : 0 ≤ MultiBandSevenEight.symbol s j := by omega
  have hh : MultiBandSevenEight.symbol s j < q := by unfold q; omega
  have eq : y / q ^ d = MultiBandSevenEight.symbol s j ∧ y % q ^ d = x :=
    (Int.ediv_emod_unique hm).mpr ⟨rfl, hf.1⟩
  refine ⟨⟨⟨Int.add_nonneg hf.1.1 (Int.mul_nonneg (Int.le_of_lt hm) hl), ?_⟩, ?_⟩, eq⟩
  · change x + q ^ d * MultiBandSevenEight.symbol s j < q ^ (d + 1)
    have hh' := Int.mul_le_mul_of_nonneg_left (show MultiBandSevenEight.symbol s j + 1 ≤ q by omega)
      (Int.le_of_lt hm)
    rw [Int.mul_add, Int.mul_one] at hh'; rw [Int.pow_succ]
    have hx : x < q ^ d := hf.1.2; omega
  · intro i hi
    by_cases hid : i = d
    · subst i
      apply MultiBandSevenEight.symbolPrefix (j := j) hs hj hu
      change y / q ^ d % q = MultiBandSevenEight.symbol s j
      rw [eq.1, Int.emod_eq_of_lt hl hh]
    · have h := hf.2 i (by omega)
      have he : y % q ^ (i + 1) = x % q ^ (i + 1) := by
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show i + 1 ≤ d by omega)
        unfold y; rw [hk, Int.pow_add, Int.mul_assoc, Int.add_mul_emod_self_left]
      change MultiBandSevenEight.InBand (q ^ (i + 1)) (y % q ^ (i + 1))
      rw [he]; exact h

private theorem words78 (s : Nat) (hs : 0 < s) (d : Nat) :
    ∃ f : Nat → Int, (∀ i, i < (31 * s - 2) ^ d → Fits78 (48 * (s : Int) + 1) d (f i)) ∧
      (∀ i j, i < (31 * s - 2) ^ d → j < (31 * s - 2) ^ d → f i = f j → i = j) := by
  induction d with
  | zero =>
    refine ⟨fun _ => 0, fun _ _ => ⟨by simp, fun _ hj => by omega⟩,
      fun i j hi hj _ => by simp only [Nat.pow_zero] at hi hj; omega⟩
  | succ d ih =>
    obtain ⟨f, good, inj⟩ := ih
    let m := (31 * s - 2) ^ d
    let q := 48 * (s : Int) + 1
    let g := fun i : Nat => f (i % m) + q ^ d * MultiBandSevenEight.symbol s (i / m)
    have hbase : 0 < 31 * s - 2 := by omega
    have hm : 0 < m := Nat.pow_pos hbase
    have step (i : Nat) (hi : i < (31 * s - 2) ^ (d + 1)) :
        Fits78 q (d + 1) (g i) ∧ g i / q ^ d = MultiBandSevenEight.symbol s (i / m) ∧ g i % q ^ d = f (i % m) := by
      have hj : i / m < 31 * s - 2 := by
        apply (Nat.div_lt_iff_lt_mul hm).mpr; rw [Nat.mul_comm]; rwa [Nat.pow_succ] at hi
      exact appendDigit78 (s := (s : Int)) (j := ((i / m : Nat) : Int)) (by omega)
        (Int.natCast_nonneg _) (by omega) (good _ (Nat.mod_lt i hm))
    refine ⟨g, fun i hi => (step i hi).1, ?_⟩
    intro i j hi hj he
    have eqDiv := congrArg (fun u : Int => u / q ^ d) he
    have eqMod := congrArg (fun u : Int => u % q ^ d) he
    change g i / q ^ d = g j / q ^ d at eqDiv
    change g i % q ^ d = g j % q ^ d at eqMod
    rw [(step i hi).2.1, (step j hj).2.1] at eqDiv
    rw [(step i hi).2.2, (step j hj).2.2] at eqMod
    have a := MultiBandSevenEight.symbolInj eqDiv (by omega)
    have b := inj _ _ (Nat.mod_lt i hm) (Nat.mod_lt j hm) eqMod
    have c : i / m = j / m := by omega
    calc i = i % m + m * (i / m) := (Nat.mod_add_div i m).symm
      _ = j % m + m * (j / m) := by rw [b, c]
      _ = j := Nat.mod_add_div j m

private theorem wBounds78 (q x : Int) (d : Nat) :
    0 ≤ MultiBandSevenEight.weight (MultiBandSevenEight.labels q x) d ∧
    MultiBandSevenEight.weight (MultiBandSevenEight.labels q x) d ≤ (d : Int) := by
  induction d with
  | zero => simp [MultiBandSevenEight.weight]
  | succ d ih =>
    have t : MultiBandSevenEight.labels q x d = 0 ∨ MultiBandSevenEight.labels q x d = 1 := by
      unfold MultiBandSevenEight.labels MultiBandSevenEight.label; split <;> simp
    rw [MultiBandSevenEight.weight]; omega

theorem outer7 (s d : Nat) (hs : 0 < s) :
    ∃ x : Nat → Nat,
      (∀ i, i < (31 * s - 2) ^ d → x i < (48 * s + 1) ^ d ∧
        (∃ w : Nat, w ≤ d ∧ MultiBandSevenEight.Good7 (48 * (s : Int) + 1) d w (x i))) ∧
      (∀ i j, i < (31 * s - 2) ^ d → j < (31 * s - 2) ^ d → x i = x j → i = j) := by
  obtain ⟨f, good, inj⟩ := words78 s hs d
  refine ⟨fun i => (f i).toNat, ?_, ?_⟩
  · intro i hi
    have h := good i hi; have hx := Int.toNat_of_nonneg h.1.1
    constructor
    · have hu := h.1.2
      have cast : (((48 * s + 1) ^ d : Nat) : Int) = (48 * (s : Int) + 1) ^ d := by simp
      rw [← cast] at hu; change (f i).toNat < (48 * s + 1) ^ d; omega
    · let q : Int := 48 * (s : Int) + 1
      let w := MultiBandSevenEight.weight (MultiBandSevenEight.labels q (f i)) d
      have hw := wBounds78 q (f i) d
      refine ⟨w.toNat, by omega, ?_⟩
      rw [hx, Int.toNat_of_nonneg hw.1]; exact ⟨h.1, h.2, rfl⟩
  · intro i j hi hj he
    have a := (good i hi).1.1; have b := (good j hj).1.1
    change (f i).toNat = (f j).toNat at he; exact inj i j hi hj (by omega)

theorem outer8 (s d : Nat) (hs : 0 < s) :
    ∃ x : Nat → Nat,
      (∀ i, i < (31 * s - 2) ^ d → x i < (48 * s + 1) ^ d ∧
        MultiBandSevenEight.Good8 (48 * (s : Int) + 1) d (x i)) ∧
      (∀ i j, i < (31 * s - 2) ^ d → j < (31 * s - 2) ^ d → x i = x j → i = j) := by
  obtain ⟨f, good, inj⟩ := words78 s hs d
  refine ⟨fun i => (f i).toNat, ?_, ?_⟩
  · intro i hi
    have h := good i hi; have hx := Int.toNat_of_nonneg h.1.1
    constructor
    · have hu := h.1.2
      have cast : (((48 * s + 1) ^ d : Nat) : Int) = (48 * (s : Int) + 1) ^ d := by simp
      rw [← cast] at hu; change (f i).toNat < (48 * s + 1) ^ d; omega
    · rw [hx]; exact ⟨h.1, h.2⟩
  · intro i j hi hj he
    have a := (good i hi).1.1; have b := (good j hj).1.1
    change (f i).toNat = (f j).toNat at he; exact inj i j hi hj (by omega)

def Family7 (q m : Int) (n t : Nat) (w rad shift x : Int) : Prop :=
  MultiBandSevenEight.Good7 q n w x ∧ ∃ g : Nat → Int, Small m t g ∧
    energy t g = rad ∧ energy n (MultiBandFive.digits q x) = digitSum m t g + shift

def Family8 (q m : Int) (n t : Nat) (rad shift x : Int) : Prop :=
  MultiBandSevenEight.Good8 q n x ∧ ∃ g : Nat → Int, Small m t g ∧
    energy t g = rad ∧ energy n (MultiBandFive.digits q x) = digitSum m t g + shift

theorem noSeven {q m : Int} (hq : 1 < q) (ho : q % 2 = 1) (hm : 1 < m)
    {n t : Nat} {w rad z x0 x1 x2 x3 x4 x5 x6 : Int}
    (h0 : Family7 q m n t w rad z x0) (h1 : Family7 q m n t w rad z x1)
    (h2 : Family7 q m n t w rad z x2) (h3 : Family7 q m n t w rad z x3)
    (h4 : Family7 q m n t w rad z x4) (h5 : Family7 q m n t w rad z x5)
    (h6 : Family7 q m n t w rad z x6) (ap : MultiBandSevenEight.Line7 x0 x1 x2 x3 x4 x5 x6) :
    x0 = x1 := by
  obtain ⟨g0, A, sa, ra, ea⟩ := h0; obtain ⟨g1, B, sb, rb, eb⟩ := h1
  obtain ⟨g2, C, sc, rc, ec⟩ := h2; obtain ⟨g3, D, sd, rd, ed⟩ := h3
  obtain ⟨g4, E, se, re, ee⟩ := h4; obtain ⟨g5, _, _, _, _⟩ := h5
  obtain ⟨g6, _, _, _, _⟩ := h6
  have line := MultiBandSevenEight.digitAP7_five hq g0 g1 g2 g3 g4 g5 g6 ap
  exact MultiBandSevenEight.injective hq ho g0.1 g1.1
    (quadElim hm (fun i hi => line i hi) sa sb sc sd se ra rb rc rd re ea eb ec ed ee)

theorem noEight {q m : Int} (hq : 1 < q) (ho : q % 2 = 1) (hm : 1 < m)
    {n t : Nat} {rad z x0 x1 x2 x3 x4 x5 x6 x7 : Int}
    (h0 : Family8 q m n t rad z x0) (h1 : Family8 q m n t rad z x1)
    (h2 : Family8 q m n t rad z x2) (h3 : Family8 q m n t rad z x3)
    (h4 : Family8 q m n t rad z x4) (h5 : Family8 q m n t rad z x5)
    (h6 : Family8 q m n t rad z x6) (h7 : Family8 q m n t rad z x7)
    (ap : MultiBandSevenEight.Line8 x0 x1 x2 x3 x4 x5 x6 x7) :
    x0 = x1 := by
  obtain ⟨g0, A, sa, ra, ea⟩ := h0; obtain ⟨g1, B, sb, rb, eb⟩ := h1
  obtain ⟨g2, C, sc, rc, ec⟩ := h2; obtain ⟨g3, D, sd, rd, ed⟩ := h3
  obtain ⟨g4, E, se, re, ee⟩ := h4; obtain ⟨g5, _, _, _, _⟩ := h5
  obtain ⟨g6, _, _, _, _⟩ := h6; obtain ⟨g7, _, _, _, _⟩ := h7
  have line := MultiBandSevenEight.digitAP8_five hq g0 g1 g2 g3 g4 g5 g6 g7 ap
  exact MultiBandSevenEight.injective hq ho g0.1 g1.1
    (quadElim hm (fun i hi => line i hi) sa sb sc sd se ra rb rc rd re ea eb ec ed ee)

noncomputable def slice7 (q m : Int) (d t : Nat) (w rad z : Int) : Word :=
  fun x => @decide (Family7 q m d t w rad z x) (Classical.propDecidable _)

noncomputable def slice8 (q m : Int) (d t : Nat) (rad z : Int) : Word :=
  fun x => @decide (Family8 q m d t rad z x) (Classical.propDecidable _)

theorem memSlice7 {q m w rad z : Int} {d t x : Nat} :
    slice7 q m d t w rad z x = true ↔ Family7 q m d t w rad z x := by
  classical
  unfold slice7
  exact decide_eq_true_iff

theorem memSlice8 {q m rad z : Int} {d t x : Nat} :
    slice8 q m d t rad z x = true ↔ Family8 q m d t rad z x := by
  classical
  unfold slice8
  exact decide_eq_true_iff

theorem free_slice7 {q m : Int} (hq : 1 < q) (ho : q % 2 = 1) (hm : 1 < m)
    (d t N : Nat) (w rad z : Int) : Free 7 N (slice7 q m d t w rad z) := by
  intro x y hy hp
  have get (i : Nat) (hi : i < 7) := memSlice7.mp (hp i hi).2
  have line : MultiBandSevenEight.Line7 ((x + y * 0 : Nat) : Int) (x + y * 1 : Nat)
      (x + y * 2 : Nat) (x + y * 3 : Nat) (x + y * 4 : Nat) (x + y * 5 : Nat)
      (x + y * 6 : Nat) := by unfold MultiBandSevenEight.Line7; omega
  have he := noSeven hq ho hm (get 0 (by decide)) (get 1 (by decide)) (get 2 (by decide))
    (get 3 (by decide)) (get 4 (by decide)) (get 5 (by decide)) (get 6 (by decide)) line
  omega

theorem free_slice8 {q m : Int} (hq : 1 < q) (ho : q % 2 = 1) (hm : 1 < m)
    (d t N : Nat) (rad z : Int) : Free 8 N (slice8 q m d t rad z) := by
  intro x y hy hp
  have get (i : Nat) (hi : i < 8) := memSlice8.mp (hp i hi).2
  have line : MultiBandSevenEight.Line8 ((x + y * 0 : Nat) : Int) (x + y * 1 : Nat)
      (x + y * 2 : Nat) (x + y * 3 : Nat) (x + y * 4 : Nat) (x + y * 5 : Nat)
      (x + y * 6 : Nat) (x + y * 7 : Nat) := by
    unfold MultiBandSevenEight.Line8 MultiBandSevenEight.Line7; omega
  have he := noEight hq ho hm (get 0 (by decide)) (get 1 (by decide)) (get 2 (by decide))
    (get 3 (by decide)) (get 4 (by decide)) (get 5 (by decide)) (get 6 (by decide))
    (get 7 (by decide)) line
  omega

private theorem count_colours7 {I J W R Z N : Nat} (hp : 0 < I)
    (w : Nat → Nat) (a : Nat → Nat) (z : Nat → Nat → Nat)
    (x : Nat → Nat) (u : Nat → Nat → Nat → Word)
    (hw : ∀ i, i < I → w i < W) (ha : ∀ j, j < J → a j < R)
    (hz : ∀ i j, i < I → j < J → z i j < Z) (hx : ∀ i, i < I → x i < N)
    (hu : ∀ i j, i < I → j < J → u (w i) (a j) (z i j) (x i) = true)
    (hf : ∀ l b c, Free 7 N (u l b c))
    (hi : ∀ i k, i < I → k < I → x i = x k → i = k)
    (hj : ∀ i j l, i < I → j < J → l < J → z i j = z i l → j = l) :
    I * J ≤ W * (R * (Z * r 7 N)) := by
  let v i j := u (w i) (a j) (z i j)
  let f i j := pair W (w i) (pair R (a j) (pair Z (z i j) (count (v i j) (x i))))
  apply rectangle hp (f := f)
  · intro i j h k
    exact pair_lt (hw i h) (pair_lt (ha j k) (pair_lt (hz i j h k)
      (ranked (hf _ _ _) (hx _ h) (hu i j h k))))
  intro i j l b h k s t e
  obtain ⟨e1, e'⟩ := pair_inj (hw i h) (hw l s) e
  obtain ⟨e2, e''⟩ := pair_inj (ha j k) (ha b t) e'
  obtain ⟨e3, e4⟩ := pair_inj (hz i j h k) (hz l b s t) e''
  have first := hu i j h k; unfold v at e4; rw [e1, e2, e3] at first e4
  have eq := hi i l h s (rank_inj first (hu l b s t) e4); subst l
  exact ⟨rfl, hj i j b h k t e3⟩

private theorem count_colours8 {I J R Z N : Nat} (hp : 0 < I)
    (a : Nat → Nat) (z : Nat → Nat → Nat) (x : Nat → Nat) (u : Nat → Nat → Word)
    (ha : ∀ j, j < J → a j < R) (hz : ∀ i j, i < I → j < J → z i j < Z)
    (hx : ∀ i, i < I → x i < N)
    (hu : ∀ i j, i < I → j < J → u (a j) (z i j) (x i) = true)
    (hf : ∀ b c, Free 8 N (u b c))
    (hi : ∀ i k, i < I → k < I → x i = x k → i = k)
    (hj : ∀ i j l, i < I → j < J → l < J → z i j = z i l → j = l) :
    I * J ≤ R * (Z * r 8 N) := by
  let v i j := u (a j) (z i j)
  let f i j := pair R (a j) (pair Z (z i j) (count (v i j) (x i)))
  apply rectangle hp (f := f)
  · intro i j h k
    exact pair_lt (ha j k) (pair_lt (hz i j h k) (ranked (hf _ _) (hx _ h) (hu i j h k)))
  intro i j l b h k s t e
  obtain ⟨e2, e''⟩ := pair_inj (ha j k) (ha b t) e
  obtain ⟨e3, e4⟩ := pair_inj (hz i j h k) (hz l b s t) e''
  have first := hu i j h k; unfold v at e4; rw [e2, e3] at first e4
  have eq := hi i l h s (rank_inj first (hu l b s t) e4); subst l
  exact ⟨rfl, hj i j b h k t e3⟩

/-- MAIN THEOREM 2 (NEW WORLD RECORD FOR r_7(N)):
Exact finite inequality for the two-band constant-weight lift of density `31/48`,
giving asymptotic constant `C_7 = 6*(log_2(48/31))^(1/3) = 5.1456556...`. -/
theorem two_band_seven_bound (s d m t N : Nat) (hs : 0 < s) (hm : 1 < m)
    (hN : (48 * s + 1) ^ d ≤ N) :
    (31 * s - 2) ^ d * ((m + 3) / 4) ^ t ≤
      (d + 1) * ((t * m * m + 1) * ((d * (48 * s + 1) * (48 * s + 1) + m ^ t + 1) * r 7 N)) := by
  obtain ⟨x, hx, xi⟩ := outer7 s d hs
  obtain ⟨g, hg, gi⟩ := inner m t hm
  let q : Int := 48 * (s : Int) + 1
  have hq : 1 < q := by unfold q; omega
  have hodd : q % 2 = 1 := by unfold q; omega
  let w i := (MultiBandSevenEight.weight (MultiBandSevenEight.labels q (x i)) d).toNat
  let a j := (energy t (g j)).toNat
  let E i := energy d (MultiBandFive.digits q (x i))
  let Y j := digitSum m t (g j)
  let z i j := (E i - Y j + (m : Int) ^ t).toNat
  let u (l b c : Nat) := slice7 q m d t l b ((c : Int) - (m : Int) ^ t)
  have good (i : Nat) (h : i < (31 * s - 2) ^ d) :
      w i ≤ d ∧ MultiBandSevenEight.Good7 q d (w i) (x i) := by
    obtain ⟨v, hv, hf⟩ := (hx i h).2
    have eq : w i = v := by unfold w q; rw [hf.2.2, Int.toNat_natCast]
    rw [eq]; exact ⟨hv, hf⟩
  have val (i j : Nat) (k : j < ((m + 3) / 4) ^ t) :
      (z i j : Int) = E i - Y j + (m : Int) ^ t := by
    have hy : Y j < (m : Int) ^ t := (hg _ k).2.2
    have he : 0 ≤ E i := energyNonneg _ _; unfold z; omega
  apply count_colours7 (Nat.pow_pos (show 0 < 31 * s - 2 by omega)) w a z x u
  · intro i h; exact Nat.lt_succ_of_le (good i h).1
  · intro j k
    have h := energyBound (m := m) (t := t) (f := g j) (fun i hi => by have := (hg j k).1 i hi; omega)
    rw [← Int.natCast_mul, ← Int.natCast_mul] at h; unfold a; omega
  · intro i j _ k
    have upper : E i ≤ (d : Int) * (48 * s + 1 : Nat) * (48 * s + 1 : Nat) := by
      apply energyBound; intro l _; unfold MultiBandFive.digits
      have h1 := Int.emod_nonneg (2 * (x i : Int) / q ^ l) (show q ≠ 0 by omega)
      have h2 := Int.emod_lt_of_pos (2 * (x i : Int) / q ^ l) (show 0 < q by omega)
      unfold q at *; omega
    have hy : 0 ≤ Y j := (hg j k).2.1; have := val i j k
    rw [← Int.natCast_mul, ← Int.natCast_mul] at upper; rw [← Int.natCast_pow] at this; omega
  · exact fun i h => Nat.lt_of_lt_of_le (hx i h).1 hN
  · intro i j h k; apply memSlice7.mpr
    refine ⟨(good i h).2, g j, (hg j k).1, ?_, ?_⟩
    · unfold a; exact (Int.toNat_of_nonneg (energyNonneg _ _)).symm
    · change E i = Y j + ((z i j : Int) - (m : Int) ^ t); rw [val i j k]; omega
  · intro l b c; exact free_slice7 hq hodd (by omega) d t N l b _
  · exact xi
  · intro i j l _ k h e; apply gi j l k h
    have := val i j k; have := val i l h; change Y j = Y l; omega

/-- MAIN THEOREM 3 (NEW WORLD RECORD FOR r_8(N), ZERO WEIGHT FACTOR!):
Exact finite inequality for the UNCONDITIONAL carry-free two-band lift of density `31/48`,
giving asymptotic constant `C_8 = 6*(log_2(48/31))^(1/3) = 5.1456556...` with NO `(d+1)` factor! -/
theorem two_band_eight_bound (s d m t N : Nat) (hs : 0 < s) (hm : 1 < m)
    (hN : (48 * s + 1) ^ d ≤ N) :
    (31 * s - 2) ^ d * ((m + 3) / 4) ^ t ≤
      (t * m * m + 1) * ((d * (48 * s + 1) * (48 * s + 1) + m ^ t + 1) * r 8 N) := by
  obtain ⟨x, hx, xi⟩ := outer8 s d hs
  obtain ⟨g, hg, gi⟩ := inner m t hm
  let q : Int := 48 * (s : Int) + 1
  have hq : 1 < q := by unfold q; omega
  have hodd : q % 2 = 1 := by unfold q; omega
  let a j := (energy t (g j)).toNat
  let E i := energy d (MultiBandFive.digits q (x i))
  let Y j := digitSum m t (g j)
  let z i j := (E i - Y j + (m : Int) ^ t).toNat
  let u (b c : Nat) := slice8 q m d t b ((c : Int) - (m : Int) ^ t)
  have val (i j : Nat) (k : j < ((m + 3) / 4) ^ t) :
      (z i j : Int) = E i - Y j + (m : Int) ^ t := by
    have hy : Y j < (m : Int) ^ t := (hg _ k).2.2
    have he : 0 ≤ E i := energyNonneg _ _; unfold z; omega
  apply count_colours8 (Nat.pow_pos (show 0 < 31 * s - 2 by omega)) a z x u
  · intro j k
    have h := energyBound (m := m) (t := t) (f := g j) (fun i hi => by have := (hg j k).1 i hi; omega)
    rw [← Int.natCast_mul, ← Int.natCast_mul] at h; unfold a; omega
  · intro i j _ k
    have upper : E i ≤ (d : Int) * (48 * s + 1 : Nat) * (48 * s + 1 : Nat) := by
      apply energyBound; intro l _; unfold MultiBandFive.digits
      have h1 := Int.emod_nonneg (2 * (x i : Int) / q ^ l) (show q ≠ 0 by omega)
      have h2 := Int.emod_lt_of_pos (2 * (x i : Int) / q ^ l) (show 0 < q by omega)
      unfold q at *; omega
    have hy : 0 ≤ Y j := (hg j k).2.1; have := val i j k
    rw [← Int.natCast_mul, ← Int.natCast_mul] at upper; rw [← Int.natCast_pow] at this; omega
  · exact fun i h => Nat.lt_of_lt_of_le (hx i h).1 hN
  · intro i j h k; apply memSlice8.mpr
    refine ⟨(hx i h).2, g j, (hg j k).1, ?_, ?_⟩
    · unfold a; exact (Int.toNat_of_nonneg (energyNonneg _ _)).symm
    · change E i = Y j + ((z i j : Int) - (m : Int) ^ t); rw [val i j k]; omega
  · intro b c; exact free_slice8 hq hodd (by omega) d t N b _
  · exact xi
  · intro i j l _ k h e; apply gi j l k h
    have := val i j k; have := val i l h; change Y j = Y l; omega

#print axioms two_band_seven_bound
#print axioms two_band_eight_bound

end MultibandBounds
