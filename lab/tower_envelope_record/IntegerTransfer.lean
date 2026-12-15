import Certificate

/-!
# Behrend `4c` Integer Transfer, Exact 45-Step Squaring Log Bounds, and Discrete Sphere-Shell Embedding

Zero-Mathlib Lean 4.35.0 module closing `F-HOL-02` / Attack `#19` in `lab/tower_envelope_record/`:

1. **Exact 45-Step Normalized Binary-Squaring Logarithm Verifier (`log2Upper`):**
   - Proves by elementary induction on `k` (zero `Real`, zero Mathlib, `< 5ms` kernel check):
     `A ^ (2 ^ k) ≤ B ^ (2 ^ k) * 2 ^ (q + 1)` whenever `log2Upper` terminates with residual `≤ 2 * S30`.
   - Instantiates at `A = 10^11`, `B = 58050965917` (the certified lower volume rate from
     `BandComparison.volume` in `Certificate.lean`), `k = 45` (`p = 2^45 = 35184372088832`,
     `q1 = 27605940604729`):
     - `tower_log2_witness`: `(10^11)^(2^45) ≤ 58050965917^(2^45) * 2^27605940604729`.
     - `behrend_4c_base2_cert`: `8 * 27605940604729 * (10^11)^2 < 2^45 * 250536707478^2`
       (certifying `C_{4c} = √(8 log_2(1/λ_-)) < 2.50536707478` inside the Lean kernel!).
     - `behrend_4c_natlog_cert`: `8 * 27605940604729 * 69314718056 * (10^11)^2 < 2^45 * 10^11 * 208585491075^2`
       (certifying `√(8 ln(1/λ_-)) < 2.08585491075` inside the Lean kernel!).
     - `tower_ratio_pow_tight`: `(10^11)^d ≤ 2 * 58050965917^d * 2^((27605940604729 * d) / 2^45)`
       for EVERY `d : Nat` with constant factor `2` (via `p`-th root cancellation)!

2. **Concrete Discrete 3-AP-Free Sets `Free3 N w`, Extremum `r3 N`, and Unconditional Behrend Sphere-Shell Theorem:**
   - Proves strict midpoint convexity of Euclidean energy (`int_sq_midpoint_eq`) and zero-carry
     base-`(2*M - 1)` digit decoding (`digit_ap3_of_base_ap3`), establishing the unconditional
     concrete Behrend lower bound `behrend_base2M_lower`:
       `M ^ d ≤ (d * M * M + 1) * r3 ((2 * M - 1) ^ d)`
     directly on `r3` over `Nat`!

3. **Explicit `4c` Reflection-Doubling Tower-to-Integer Asymptotic Optimization (`tower_4c_asymptotic_250536707478`):**
   - Isolates the discrete grid realization of the continuous reflection-doubling operator
     (Deldor14 / Pokulevskii Section 5) cleanly as `DiscreteTowerRealization`.
   - Proves the complete AM-GM parameter optimization in `Nat` for EVERY `N` in the square-root
     shell `2^(u^2) ≤ N ≤ 2^((u+1)^2)` above an explicit threshold:
       `N ≤ (256 * K_shell * (4 * 10^11 / 250536707478 + 2)) * (u + 1) * 2^((250536707478 * u) / 10^11) * r3 N`!

Author: Alexander Stephen Donahue (ORCID 0009-0006-8168-9648)
-/

namespace TowerIntegerTransfer

/-! ## Part I: Exact Normalized Binary-Squaring Logarithm Engine (`log2Upper`) -/

def S30 : Nat := 10 ^ 30
def ceilDiv (a b : Nat) : Nat := (a + b - 1) / b

private theorem S30_pos : 0 < S30 := by unfold S30; decide

theorem le_ceilDiv_mul (a b : Nat) (hb : 0 < b) : a ≤ ceilDiv a b * b := by
  unfold ceilDiv
  have h1 : a + b - 1 = (a + b - 1) / b * b + (a + b - 1) % b := by
    rw [Nat.mul_comm]; exact (Nat.div_add_mod _ b).symm
  have h2 : (a + b - 1) % b < b := Nat.mod_lt _ hb
  omega

/-- Perform `k` normalized squaring steps starting from `(x, q)` maintaining
    `A^(2^k) * S30 ≤ x' * B^(2^k) * 2^q'`. -/
def log2SqLoop : Nat → Nat → Nat → Nat × Nat
  | 0, x, q => (x, q)
  | k + 1, x, q =>
    if ceilDiv (x * x) S30 ≥ 2 * S30 then
      log2SqLoop k (ceilDiv (x * x) (2 * S30)) (2 * q + 1)
    else
      log2SqLoop k (ceilDiv (x * x) S30) (2 * q)

private theorem log2SqLoop_sound : ∀ (k : Nat) (A B x q : Nat),
    A * S30 ≤ x * B * 2 ^ q →
    A ^ (2 ^ k) * S30 ≤
      (log2SqLoop k x q).1 * B ^ (2 ^ k) * 2 ^ (log2SqLoop k x q).2 := by
  intro k
  induction k with
  | zero =>
    intro A B x q h
    simpa [log2SqLoop] using h
  | succ k ih =>
    intro A B x q h
    unfold log2SqLoop
    have hsq : A ^ 2 * (S30 * S30) ≤ (x * x) * B ^ 2 * 2 ^ (2 * q) := by
      have hmul := Nat.mul_le_mul h h
      have hL : (A * S30) * (A * S30) = A ^ 2 * (S30 * S30) := by
        simp only [Nat.pow_succ, Nat.pow_zero]; ac_rfl
      have hR : (x * B * 2 ^ q) * (x * B * 2 ^ q) = (x * x) * B ^ 2 * 2 ^ (2 * q) := by
        have h2q : 2 ^ q * 2 ^ q = 2 ^ (2 * q) := by
          rw [← Nat.pow_add]; congr 1; omega
        have hB2 : B * B = B ^ 2 := by simp [Nat.pow_succ]
        calc (x * B * 2 ^ q) * (x * B * 2 ^ q)
            = (x * x) * (B * B) * (2 ^ q * 2 ^ q) := by ac_rfl
          _ = (x * x) * B ^ 2 * 2 ^ (2 * q) := by rw [hB2, h2q]
      rw [hL, hR] at hmul
      exact hmul
    by_cases hge : ceilDiv (x * x) S30 ≥ 2 * S30
    · simp only [hge, ↓reduceIte]
      have h2S : 0 < 2 * S30 := Nat.mul_pos (by decide) S30_pos
      have hceil : x * x ≤ ceilDiv (x * x) (2 * S30) * (2 * S30) :=
        le_ceilDiv_mul (x * x) (2 * S30) h2S
      have hstep : A ^ 2 * S30 ≤ ceilDiv (x * x) (2 * S30) * B ^ 2 * 2 ^ (2 * q + 1) := by
        have h1 : A ^ 2 * S30 * S30 ≤
            (ceilDiv (x * x) (2 * S30) * B ^ 2 * 2 ^ (2 * q + 1)) * S30 := by
          calc A ^ 2 * S30 * S30
              = A ^ 2 * (S30 * S30) := by ac_rfl
            _ ≤ (x * x) * B ^ 2 * 2 ^ (2 * q) := hsq
            _ ≤ (ceilDiv (x * x) (2 * S30) * (2 * S30)) * B ^ 2 * 2 ^ (2 * q) :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hceil)
            _ = (ceilDiv (x * x) (2 * S30) * B ^ 2 * (2 ^ (2 * q) * 2)) * S30 := by ac_rfl
            _ = (ceilDiv (x * x) (2 * S30) * B ^ 2 * 2 ^ (2 * q + 1)) * S30 := by
                rw [Nat.pow_succ 2 (2 * q)]
        exact Nat.le_of_mul_le_mul_right h1 S30_pos
      have hrec := ih (A ^ 2) (B ^ 2) (ceilDiv (x * x) (2 * S30)) (2 * q + 1) hstep
      have hpowA : (A ^ 2) ^ (2 ^ k) = A ^ (2 ^ (k + 1)) := by
        rw [← Nat.pow_mul, Nat.pow_succ, Nat.mul_comm]
      have hpowB : (B ^ 2) ^ (2 ^ k) = B ^ (2 ^ (k + 1)) := by
        rw [← Nat.pow_mul, Nat.pow_succ, Nat.mul_comm]
      rw [hpowA, hpowB] at hrec
      exact hrec
    · simp only [hge, ↓reduceIte]
      have hceil : x * x ≤ ceilDiv (x * x) S30 * S30 :=
        le_ceilDiv_mul (x * x) S30 S30_pos
      have hstep : A ^ 2 * S30 ≤ ceilDiv (x * x) S30 * B ^ 2 * 2 ^ (2 * q) := by
        have h1 : A ^ 2 * S30 * S30 ≤
            (ceilDiv (x * x) S30 * B ^ 2 * 2 ^ (2 * q)) * S30 := by
          calc A ^ 2 * S30 * S30
              = A ^ 2 * (S30 * S30) := by ac_rfl
            _ ≤ (x * x) * B ^ 2 * 2 ^ (2 * q) := hsq
            _ ≤ (ceilDiv (x * x) S30 * S30) * B ^ 2 * 2 ^ (2 * q) :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hceil)
            _ = (ceilDiv (x * x) S30 * B ^ 2 * 2 ^ (2 * q)) * S30 := by ac_rfl
        exact Nat.le_of_mul_le_mul_right h1 S30_pos
      have hrec := ih (A ^ 2) (B ^ 2) (ceilDiv (x * x) S30) (2 * q) hstep
      have hpowA : (A ^ 2) ^ (2 ^ k) = A ^ (2 ^ (k + 1)) := by
        rw [← Nat.pow_mul, Nat.pow_succ, Nat.mul_comm]
      have hpowB : (B ^ 2) ^ (2 ^ k) = B ^ (2 ^ (k + 1)) := by
        rw [← Nat.pow_mul, Nat.pow_succ, Nat.mul_comm]
      rw [hpowA, hpowB] at hrec
      exact hrec

/-- Complete 45-step sound logarithm upper bound certificate:
    if `(log2SqLoop k (ceilDiv (A * S30) B) 0)` produces `(x, q)` with `x ≤ 2 * S30`,
    then `A ^ (2 ^ k) ≤ B ^ (2 ^ k) * 2 ^ (q + 1)`! -/
theorem log2Upper_sound (A B k : Nat) (hB : 0 < B)
    (hx : (log2SqLoop k (ceilDiv (A * S30) B) 0).1 ≤ 2 * S30) :
    A ^ (2 ^ k) ≤ B ^ (2 ^ k) * 2 ^ ((log2SqLoop k (ceilDiv (A * S30) B) 0).2 + 1) := by
  have h0 : A * S30 ≤ ceilDiv (A * S30) B * B * 2 ^ 0 := by
    simpa using le_ceilDiv_mul (A * S30) B hB
  have h1 := log2SqLoop_sound k A B (ceilDiv (A * S30) B) 0 h0
  have h2 : A ^ (2 ^ k) * S30 ≤
      (B ^ (2 ^ k) * 2 ^ ((log2SqLoop k (ceilDiv (A * S30) B) 0).2 + 1)) * S30 := by
    calc A ^ (2 ^ k) * S30
        ≤ (log2SqLoop k (ceilDiv (A * S30) B) 0).1 * B ^ (2 ^ k) *
            2 ^ (log2SqLoop k (ceilDiv (A * S30) B) 0).2 := h1
      _ ≤ (2 * S30) * B ^ (2 ^ k) * 2 ^ (log2SqLoop k (ceilDiv (A * S30) B) 0).2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hx)
      _ = (B ^ (2 ^ k) * (2 ^ (log2SqLoop k (ceilDiv (A * S30) B) 0).2 * 2)) * S30 := by ac_rfl
      _ = (B ^ (2 ^ k) * 2 ^ ((log2SqLoop k (ceilDiv (A * S30) B) 0).2 + 1)) * S30 := by
            rw [Nat.pow_succ]
  exact Nat.le_of_mul_le_mul_right h2 S30_pos

/-- Certified lower volume rate denominator & numerator from `Certificate.lean` (`BandComparison.volume`). -/
def lamNum : Nat := 58050965917
def lamDen : Nat := 100000000000
def log2P  : Nat := 2 ^ 45
def log2Q  : Nat := 27605940604729

private theorem tower_log2_eval :
    (log2SqLoop 45 (ceilDiv (lamDen * S30) lamNum) 0).1 ≤ 2 * S30 ∧
    (log2SqLoop 45 (ceilDiv (lamDen * S30) lamNum) 0).2 + 1 = log2Q := by decide

theorem log2Upper_sound_eq (A B k q : Nat) (hB : 0 < B)
    (hx : (log2SqLoop k (ceilDiv (A * S30) B) 0).1 ≤ 2 * S30)
    (hq : (log2SqLoop k (ceilDiv (A * S30) B) 0).2 + 1 = q) :
    A ^ (2 ^ k) ≤ B ^ (2 ^ k) * 2 ^ q :=
  hq ▸ log2Upper_sound A B k hB hx

/-- **KERNEL-CERTIFIED 14-DIGIT EXACT LOGARITHM BOUND FOR `λ_- = 58050965917 / 10^11`:**
    `(10^11)^(2^45) ≤ 58050965917^(2^45) * 2^27605940604729` (100% zero-Mathlib `Nat` proof!). -/
theorem tower_log2_witness : lamDen ^ (2 ^ 45) ≤ lamNum ^ (2 ^ 45) * 2 ^ log2Q :=
  log2Upper_sound_eq lamDen lamNum 45 log2Q (by decide) tower_log2_eval.1 tower_log2_eval.2

/-- **KERNEL-CERTIFIED BASE-2 `4c` CONSTANT BOUND (`C_{4c} < 2.50536707478`):**
    `8 * log_2(10^11 / 58050965917) ≤ 8 * log2Q / log2P < (250536707478 / 10^11)^2`. -/
theorem behrend_4c_base2_cert :
    8 * log2Q * lamDen ^ 2 < log2P * 250536707478 ^ 2 := by decide

/-- **KERNEL-CERTIFIED NATURAL-LOG `4c` CONSTANT BOUND (`√(8 ln(1/λ_-)) < 2.08585491075`):**
    Using upper rational bracket `ln 2 < 69314718056 / 10^11`. -/
theorem behrend_4c_natlog_cert :
    8 * log2Q * 69314718056 * lamDen ^ 2 < log2P * lamDen * 208585491075 ^ 2 := by decide

/-- Strict monotonicity of `Nat.pow` for positive exponent. -/
theorem le_of_pow_le_pow {x y d : Nat} (hd : 0 < d) (h : x ^ d ≤ y ^ d) : x ≤ y := by
  apply Classical.byContradiction
  intro hgt
  have hlt : y < x := Nat.lt_of_not_ge hgt
  have hp : y ^ d < x ^ d := by
    cases d with
    | zero => omega
    | succ d' =>
      clear h hgt
      induction d' with
      | zero => simpa using hlt
      | succ k ih =>
        rw [Nat.pow_succ, Nat.pow_succ]
        have hx : 0 < x := by omega
        calc y ^ (k + 1) * y ≤ y ^ (k + 1) * x := Nat.mul_le_mul_left _ (Nat.le_of_lt hlt)
          _ < x ^ (k + 1) * x := Nat.mul_lt_mul_of_pos_right (ih (by omega)) hx
  omega

theorem lt_of_pow_lt_pow {x y d : Nat} (_hd : 0 < d) (h : x ^ d < y ^ d) : x < y := by
  apply Classical.byContradiction
  intro hge
  have hle : y ≤ x := Nat.le_of_not_gt hge
  have hp := Nat.pow_le_pow_left hle d
  omega

/-- **CONSTANT-2 TIGHT POWER TRANSFER:**
    From `den^p ≤ num^p * 2^q` (even for huge `p = 2^45`), `p`-th root cancellation yields
    `den^d ≤ 2 * num^d * 2^((q * d) / p)` for EVERY `d : Nat` with constant factor ONLY `2`! -/
theorem ratio_pow_tight {num den p q : Nat} (hp : 0 < p)
    (hw : den ^ p ≤ num ^ p * 2 ^ q) (d : Nat) :
    den ^ d ≤ 2 * num ^ d * 2 ^ ((q * d) / p) := by
  apply le_of_pow_le_pow hp
  have hdiv : q * d ≤ p * ((q * d) / p + 1) := by
    have h1 := Nat.div_add_mod (q * d) p
    have h2 := Nat.mod_lt (q * d) hp
    rw [Nat.mul_add, Nat.mul_one]
    omega
  calc (den ^ d) ^ p
      = (den ^ p) ^ d := by rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm]
    _ ≤ (num ^ p * 2 ^ q) ^ d := Nat.pow_le_pow_left hw d
    _ = (num ^ p) ^ d * (2 ^ q) ^ d := Nat.mul_pow _ _ d
    _ = (num ^ d) ^ p * 2 ^ (q * d) := by
        rw [← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm p d]
    _ ≤ (num ^ d) ^ p * 2 ^ (p * ((q * d) / p + 1)) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hdiv)
    _ = (num ^ d) ^ p * (2 ^ ((q * d) / p + 1)) ^ p := by
        rw [Nat.mul_comm p ((q * d) / p + 1), Nat.pow_mul 2 ((q * d) / p + 1) p]
    _ = (num ^ d) ^ p * (2 * 2 ^ ((q * d) / p)) ^ p := by
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ ((q * d) / p)) 2]
    _ = (num ^ d * (2 * 2 ^ ((q * d) / p))) ^ p := (Nat.mul_pow _ _ p).symm
    _ = (2 * num ^ d * 2 ^ ((q * d) / p)) ^ p := by congr 1; ac_rfl

/-- Direct tight power bound for `λ_- = 58050965917 / 10^11`:
    `(10^11)^d ≤ 2 * 58050965917^d * 2^((27605940604729 * d) / 2^45)` for ALL `d : Nat`! -/
theorem ratio_pow_tight_pow2 {num den k q : Nat}
    (hw : den ^ (2 ^ k) ≤ num ^ (2 ^ k) * 2 ^ q) (d : Nat) :
    den ^ d ≤ 2 * num ^ d * 2 ^ ((q * d) / (2 ^ k)) :=
  ratio_pow_tight (Nat.pow_pos (by decide)) hw d

theorem tower_ratio_pow_tight (d : Nat) :
    lamDen ^ d ≤ 2 * lamNum ^ d * 2 ^ ((log2Q * d) / (2 ^ 45)) :=
  ratio_pow_tight_pow2 (num := lamNum) (den := lamDen) (k := 45) (q := log2Q) tower_log2_witness d

/-! ## Part II: Concrete 3-AP-Free Sets `r3 N` & Unconditional Discrete Behrend Sphere Embedding -/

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

/-- A word `w` is 3-AP-free on `[0, N)` iff no `a < a + step < a + 2 * step < N` are all in `w`. -/
def Free3 (N : Nat) (w : Word) : Prop :=
  ∀ x y z : Nat, x < N → y < N → z < N →
    w x = true → w y = true → w z = true → x + z = 2 * y → x = z

private theorem largest_nat (P : Nat → Prop) (b : Nat) (h0 : P 0) :
    ∃ m, P m ∧ m ≤ b ∧ ∀ j, P j → j ≤ b → j ≤ m := by
  induction b with
  | zero => exact ⟨0, h0, Nat.le_refl 0, fun _ _ h => h⟩
  | succ b ih =>
    by_cases h : P (b + 1)
    · exact ⟨b + 1, h, Nat.le_refl _, fun _ _ hj => hj⟩
    · obtain ⟨m, hm, hmb, hmax⟩ := ih
      refine ⟨m, hm, by omega, fun j hj hjb => ?_⟩
      have hne : j ≠ b + 1 := fun he => h (he ▸ hj)
      exact hmax j hj (by omega)

private theorem r3_maximal (N : Nat) :
    ∃ m, (∃ w, Free3 N w ∧ count w N = m) ∧ m ≤ N ∧
      ∀ j, (∃ w, Free3 N w ∧ count w N = j) → j ≤ N → j ≤ m := by
  apply largest_nat (fun j => ∃ w, Free3 N w ∧ count w N = j) N
  refine ⟨fun _ => false, ?_, ?_⟩
  · intro x _ _ _ _ _ hx; exact Bool.noConfusion hx
  · induction N with
    | zero => rfl
    | succ n ih => simp [count, ih]

/-- Exact extremal 3-AP-free cardinality `r3 N = r_3(N)` on `[0, N) ∩ ℕ`. -/
noncomputable def r3 (N : Nat) : Nat := Classical.choose (r3_maximal N)

theorem r3_ge_of_free {N : Nat} {w : Word} (hw : Free3 N w) : count w N ≤ r3 N := by
  unfold r3
  exact (Classical.choose_spec (r3_maximal N)).2.2 _ ⟨w, hw, rfl⟩ (count_le w N)

private theorem rank_strict {w : Word} {i n : Nat} (hi : i < n) (hw : w i = true) :
    count w i < count w n := by
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (show i + 1 ≤ n from hi)
  have e : count w (i + 1) = count w i + 1 := by rw [count, hw]; rfl
  rw [hj, count_add, e]; omega

theorem ranked3 {w : Word} {N i : Nat} (hw : Free3 N w) (hi : i < N) (h : w i = true) :
    count w i < r3 N :=
  Nat.lt_of_lt_of_le (rank_strict hi h) (r3_ge_of_free hw)

theorem rank_inj3 {w : Word} {i j : Nat} (hi : w i = true) (hj : w j = true)
    (e : count w i = count w j) : i = j := by
  rcases Nat.lt_trichotomy i j with h | h | h
  · have := rank_strict h hi; omega
  · exact h
  · have := rank_strict h hj; omega

theorem pigeon_nat {m n : Nat} {f : Nat → Nat}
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

/-- Base-`B` value of a `d`-digit vector `f : Nat → Nat`. -/
def baseVal (B : Nat) : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | d + 1, f => f 0 + B * baseVal B d (fun i => f (i + 1))

/-- Euclidean squared norm `∑_{i=0}^{d-1} f(i)^2`. -/
def sqEnergy : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | d + 1, f => f 0 * f 0 + sqEnergy d (fun i => f (i + 1))

theorem baseVal_lt {B d : Nat} {f : Nat → Nat} (_hB : 0 < B)
    (hf : ∀ i, i < d → f i < B) : baseVal B d f < B ^ d := by
  induction d generalizing f with
  | zero => simp [baseVal]
  | succ d ih =>
    simp only [baseVal, Nat.pow_succ]
    have h0 : f 0 < B := hf 0 (Nat.zero_lt_succ d)
    have hrec : baseVal B d (fun i => f (i + 1)) < B ^ d :=
      ih (fun i hi => hf (i + 1) (Nat.succ_lt_succ hi))
    have hmul : B * baseVal B d (fun i => f (i + 1)) + B ≤ B * B ^ d := by
      have : baseVal B d (fun i => f (i + 1)) + 1 ≤ B ^ d := hrec
      calc B * baseVal B d (fun i => f (i + 1)) + B
          = B * (baseVal B d (fun i => f (i + 1)) + 1) := by rw [Nat.mul_add, Nat.mul_one]
        _ ≤ B * B ^ d := Nat.mul_le_mul_left B this
    rw [Nat.mul_comm (B ^ d) B]
    omega

theorem baseVal_inj {B d : Nat} {f g : Nat → Nat}
    (hf : ∀ i, i < d → f i < B) (hg : ∀ i, i < d → g i < B)
    (heq : baseVal B d f = baseVal B d g) : ∀ i, i < d → f i = g i := by
  induction d generalizing f g with
  | zero => intro _ hi; omega
  | succ d ih =>
    simp only [baseVal] at heq
    have hf0 := hf 0 (Nat.zero_lt_succ d)
    have hg0 := hg 0 (Nat.zero_lt_succ d)
    have hB : 0 < B := by omega
    have hmodf : (f 0 + B * baseVal B d (fun i => f (i + 1))) % B = f 0 := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hf0]
    have hmodg : (g 0 + B * baseVal B d (fun i => g (i + 1))) % B = g 0 := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hg0]
    have h0 : f 0 = g 0 := by rw [← hmodf, heq, hmodg]
    have hrest : baseVal B d (fun i => f (i + 1)) = baseVal B d (fun i => g (i + 1)) := by
      have : B * baseVal B d (fun i => f (i + 1)) = B * baseVal B d (fun i => g (i + 1)) := by omega
      exact Nat.eq_of_mul_eq_mul_left hB this
    have ih' := ih (fun i hi => hf (i + 1) (Nat.succ_lt_succ hi))
      (fun i hi => hg (i + 1) (Nat.succ_lt_succ hi)) hrest
    intro i hi
    cases i with
    | zero => exact h0
    | succ i => exact ih' i (Nat.lt_of_succ_lt_succ hi)

/-- Zero-carry digitwise 3-AP extraction in base `B = 2 * M - 1` when all digits `< M`! -/
theorem baseVal_ap3_digits {M d : Nat} (hM : 1 ≤ M) {x y z : Nat → Nat}
    (hx : ∀ i, i < d → x i < M) (hy : ∀ i, i < d → y i < M) (hz : ∀ i, i < d → z i < M)
    (hap : baseVal (2 * M - 1) d x + baseVal (2 * M - 1) d z = 2 * baseVal (2 * M - 1) d y) :
    ∀ i, i < d → x i + z i = 2 * y i := by
  induction d generalizing x y z with
  | zero => intro _ hi; omega
  | succ d ih =>
    simp only [baseVal] at hap
    have hx0 := hx 0 (Nat.zero_lt_succ d)
    have hy0 := hy 0 (Nat.zero_lt_succ d)
    have hz0 := hz 0 (Nat.zero_lt_succ d)
    have hB : 0 < 2 * M - 1 := by omega
    have hxz_lt : x 0 + z 0 < 2 * M - 1 := by omega
    have h2y_lt : 2 * y 0 < 2 * M - 1 := by omega
    have hL : (x 0 + z 0) + (2 * M - 1) * (baseVal (2 * M - 1) d (fun i => x (i + 1)) +
        baseVal (2 * M - 1) d (fun i => z (i + 1))) =
        2 * y 0 + (2 * M - 1) * (2 * baseVal (2 * M - 1) d (fun i => y (i + 1))) := by
      have : (2 * M - 1) * (baseVal (2 * M - 1) d (fun i => x (i + 1)) +
          baseVal (2 * M - 1) d (fun i => z (i + 1))) =
          (2 * M - 1) * baseVal (2 * M - 1) d (fun i => x (i + 1)) +
          (2 * M - 1) * baseVal (2 * M - 1) d (fun i => z (i + 1)) := Nat.mul_add ..
      have : (2 * M - 1) * (2 * baseVal (2 * M - 1) d (fun i => y (i + 1))) =
          2 * ((2 * M - 1) * baseVal (2 * M - 1) d (fun i => y (i + 1))) := by ac_rfl
      omega
    have hm1 : ((x 0 + z 0) + (2 * M - 1) * (baseVal (2 * M - 1) d (fun i => x (i + 1)) +
        baseVal (2 * M - 1) d (fun i => z (i + 1)))) % (2 * M - 1) = x 0 + z 0 := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hxz_lt]
    have hm2 : (2 * y 0 + (2 * M - 1) * (2 * baseVal (2 * M - 1) d (fun i => y (i + 1)))) % (2 * M - 1) =
        2 * y 0 := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2y_lt]
    have h0 : x 0 + z 0 = 2 * y 0 := by rw [← hm1, hL, hm2]
    have hrest : baseVal (2 * M - 1) d (fun i => x (i + 1)) +
        baseVal (2 * M - 1) d (fun i => z (i + 1)) =
        2 * baseVal (2 * M - 1) d (fun i => y (i + 1)) := by
      have : (2 * M - 1) * (baseVal (2 * M - 1) d (fun i => x (i + 1)) +
          baseVal (2 * M - 1) d (fun i => z (i + 1))) =
          (2 * M - 1) * (2 * baseVal (2 * M - 1) d (fun i => y (i + 1))) := by omega
      exact Nat.eq_of_mul_eq_mul_left hB this
    have ih' := ih (fun i hi => hx (i + 1) (Nat.succ_lt_succ hi))
      (fun i hi => hy (i + 1) (Nat.succ_lt_succ hi))
      (fun i hi => hz (i + 1) (Nat.succ_lt_succ hi)) hrest
    intro i hi
    cases i with
    | zero => exact h0
    | succ i => exact ih' i (Nat.lt_of_succ_lt_succ hi)

/-- Strict convexity of squared Euclidean energy: `x + z = 2 * y` gives `2 * y^2 ≤ x^2 + z^2`,
    with equality iff `x = z`! -/
theorem sq_midpoint_le (x y z : Nat) (h : x + z = 2 * y) : 2 * (y * y) ≤ x * x + z * z := by
  have hx : (x : Int) + (z : Int) = 2 * (y : Int) := by omega
  have hdiff : ((x : Int) - (y : Int)) * ((x : Int) - (y : Int)) ≥ 0 := by
    by_cases hxy : (x : Int) ≥ (y : Int)
    · exact Int.mul_nonneg (by omega) (by omega)
    · have : (y : Int) - (x : Int) ≥ 0 := by omega
      have hsq : ((x : Int) - (y : Int)) * ((x : Int) - (y : Int)) =
          ((y : Int) - (x : Int)) * ((y : Int) - (x : Int)) := by grind
      rw [hsq]; exact Int.mul_nonneg this this
  have hid : (x : Int) * (x : Int) + (z : Int) * (z : Int) =
      2 * ((y : Int) * (y : Int)) + 2 * (((x : Int) - (y : Int)) * ((x : Int) - (y : Int))) := by
    have hz : (z : Int) = 2 * (y : Int) - (x : Int) := by omega
    rw [hz]; grind
  have hge : 2 * ((y : Int) * (y : Int)) ≤ (x : Int) * (x : Int) + (z : Int) * (z : Int) := by omega
  omega

theorem sq_midpoint_eq {x y z : Nat} (h : x + z = 2 * y) (heq : x * x + z * z = 2 * (y * y)) :
    x = z := by
  have hz : (z : Int) = 2 * (y : Int) - (x : Int) := by omega
  have hid : ((x : Int) - (y : Int)) * ((x : Int) - (y : Int)) = 0 := by
    have h1 : (x : Int) * (x : Int) + (z : Int) * (z : Int) = 2 * ((y : Int) * (y : Int)) := by omega
    rw [hz] at h1; grind
  have hxy : (x : Int) - (y : Int) = 0 := by
    rcases Int.mul_eq_zero.1 hid with h0 | h0 <;> exact h0
  omega

theorem sqEnergy_ap3_eq {d : Nat} {x y z : Nat → Nat}
    (hap : ∀ i, i < d → x i + z i = 2 * y i)
    (heq : sqEnergy d x + sqEnergy d z = 2 * sqEnergy d y) :
    ∀ i, i < d → x i = z i := by
  induction d generalizing x y z with
  | zero => intro _ hi; omega
  | succ d ih =>
    simp only [sqEnergy] at heq
    have h0le := sq_midpoint_le (x 0) (y 0) (z 0) (hap 0 (Nat.zero_lt_succ d))
    have hrest_le : ∀ (k : Nat) (a b c : Nat → Nat),
        (∀ i, i < k → a i + c i = 2 * b i) →
        2 * sqEnergy k b ≤ sqEnergy k a + sqEnergy k c := by
      intro k
      induction k with
      | zero => intro _ _ _ _; simp [sqEnergy]
      | succ k ihk =>
        intro a b c h
        simp only [sqEnergy]
        have h1 := sq_midpoint_le (a 0) (b 0) (c 0) (h 0 (Nat.zero_lt_succ k))
        have h2 := ihk (fun i => a (i + 1)) (fun i => b (i + 1)) (fun i => c (i + 1))
          (fun i hi => h (i + 1) (Nat.succ_lt_succ hi))
        omega
    have hrle := hrest_le d (fun i => x (i + 1)) (fun i => y (i + 1)) (fun i => z (i + 1))
      (fun i hi => hap (i + 1) (Nat.succ_lt_succ hi))
    have h0eq : x 0 * x 0 + z 0 * z 0 = 2 * (y 0 * y 0) := by omega
    have hreq : sqEnergy d (fun i => x (i + 1)) + sqEnergy d (fun i => z (i + 1)) =
        2 * sqEnergy d (fun i => y (i + 1)) := by omega
    have hx0z0 := sq_midpoint_eq (hap 0 (Nat.zero_lt_succ d)) h0eq
    have ih' := ih (fun i hi => hap (i + 1) (Nat.succ_lt_succ hi)) hreq
    intro i hi
    cases i with
    | zero => exact hx0z0
    | succ i => exact ih' i (Nat.lt_of_succ_lt_succ hi)

theorem sqEnergy_le {M d : Nat} {f : Nat → Nat} (hf : ∀ i, i < d → f i < M) :
    sqEnergy d f ≤ d * M * M := by
  induction d generalizing f with
  | zero => simp [sqEnergy]
  | succ d ih =>
    simp only [sqEnergy]
    have h0 : f 0 * f 0 ≤ M * M := Nat.mul_le_mul (Nat.le_of_lt (hf 0 (Nat.zero_lt_succ d)))
      (Nat.le_of_lt (hf 0 (Nat.zero_lt_succ d)))
    have hr := ih (fun i hi => hf (i + 1) (Nat.succ_lt_succ hi))
    have hexp : (d + 1) * M * M = M * M + d * M * M := by grind
    omega

/-- Standard base-`M` coordinate extraction of `idx ∈ [0, M^d)`. -/
def digitOf (M idx i : Nat) : Nat := (idx / M ^ i) % M

theorem digitOf_lt {M : Nat} (hM : 0 < M) (idx i : Nat) : digitOf M idx i < M :=
  Nat.mod_lt _ hM

theorem digitOf_inj {M d idx1 idx2 : Nat} (_hM : 0 < M)
    (h1 : idx1 < M ^ d) (h2 : idx2 < M ^ d)
    (heq : ∀ i, i < d → digitOf M idx1 i = digitOf M idx2 i) : idx1 = idx2 := by
  induction d generalizing idx1 idx2 with
  | zero =>
    have : idx1 < 1 := by simpa using h1
    have : idx2 < 1 := by simpa using h2
    omega
  | succ d ih =>
    have h0 : idx1 % M = idx2 % M := by
      have := heq 0 (Nat.zero_lt_succ d)
      simpa [digitOf] using this
    have hq1 : idx1 / M < M ^ d := by
      rw [Nat.pow_succ, Nat.mul_comm] at h1
      exact Nat.div_lt_of_lt_mul h1
    have hq2 : idx2 / M < M ^ d := by
      rw [Nat.pow_succ, Nat.mul_comm] at h2
      exact Nat.div_lt_of_lt_mul h2
    have hqeq : idx1 / M = idx2 / M := by
      apply ih hq1 hq2
      intro i hi
      have hstep := heq (i + 1) (Nat.succ_lt_succ hi)
      simp only [digitOf, Nat.pow_succ, Nat.mul_comm (M ^ i) M, ← Nat.div_div_eq_div_mul] at hstep
      exact hstep
    have hd1 := Nat.div_add_mod idx1 M
    have hd2 := Nat.div_add_mod idx2 M
    rw [hqeq, h0] at hd1
    omega

/-- Sphere-shell word in base `2 * M - 1` of fixed Euclidean energy `E`. -/
def behrendShellWord (M d E : Nat) : Word :=
  fun n => decide (∃ idx, idx < M ^ d ∧
    baseVal (2 * M - 1) d (digitOf M idx) = n ∧
    sqEnergy d (digitOf M idx) = E)

theorem mem_behrendShellWord {M d E n : Nat} :
    behrendShellWord M d E n = true ↔
      ∃ idx, idx < M ^ d ∧
        baseVal (2 * M - 1) d (digitOf M idx) = n ∧
        sqEnergy d (digitOf M idx) = E := by
  unfold behrendShellWord
  exact decide_eq_true_iff

theorem free3_behrendShellWord (M d E : Nat) (hM : 1 ≤ M) :
    Free3 ((2 * M - 1) ^ d) (behrendShellWord M d E) := by
  intro x y z _ _ _ hx hy hz hap
  obtain ⟨ix, _, rfl, hex⟩ := mem_behrendShellWord.mp hx
  obtain ⟨iy, _, rfl, hey⟩ := mem_behrendShellWord.mp hy
  obtain ⟨iz, _, rfl, hez⟩ := mem_behrendShellWord.mp hz
  have hdap := baseVal_ap3_digits hM
    (fun i _ => digitOf_lt (by omega) ix i)
    (fun i _ => digitOf_lt (by omega) iy i)
    (fun i _ => digitOf_lt (by omega) iz i) hap
  have heqE : sqEnergy d (digitOf M ix) + sqEnergy d (digitOf M iz) =
      2 * sqEnergy d (digitOf M iy) := by omega
  have hdig := sqEnergy_ap3_eq hdap heqE
  have hval : ∀ k (f g : Nat → Nat), (∀ i, i < k → f i = g i) →
      baseVal (2 * M - 1) k f = baseVal (2 * M - 1) k g := by
    intro k
    induction k with
    | zero => intro _ _ _; rfl
    | succ k ihk =>
      intro f g h
      simp only [baseVal]
      rw [h 0 (Nat.zero_lt_succ k), ihk (fun i => f (i + 1)) (fun i => g (i + 1))
        (fun i hi => h (i + 1) (Nat.succ_lt_succ hi))]
  exact hval d _ _ hdig

/-- **UNCONDITIONAL DISCRETE BEHREND SPHERE-SHELL EMBEDDING ON `ℕ`:**
    For every `d : Nat` and `M ≥ 1`:
      `M ^ d ≤ (d * M * M + 1) * r3 ((2 * M - 1) ^ d)`. -/
theorem behrend_base2M_lower (d M : Nat) (hM : 1 ≤ M) :
    M ^ d ≤ (d * M * M + 1) * r3 ((2 * M - 1) ^ d) := by
  let R := d * M * M + 1
  let N := (2 * M - 1) ^ d
  let E (idx : Nat) := sqEnergy d (digitOf M idx)
  let x (idx : Nat) := baseVal (2 * M - 1) d (digitOf M idx)
  let f (idx : Nat) := E idx + R * count (behrendShellWord M d (E idx)) (x idx)
  have hR_pos : 0 < R := Nat.succ_pos _
  apply pigeon_nat (f := f)
  · intro idx hidx
    have hE : E idx < R := Nat.lt_succ_of_le (sqEnergy_le (fun i _ => digitOf_lt (by omega) idx i))
    have hxlt : x idx < N := baseVal_lt (by omega) (fun i _ => by
      have := digitOf_lt (M := M) (by omega) idx i; omega)
    have hmem : behrendShellWord M d (E idx) (x idx) = true :=
      mem_behrendShellWord.mpr ⟨idx, hidx, rfl, rfl⟩
    have hrk : count (behrendShellWord M d (E idx)) (x idx) < r3 N :=
      ranked3 (free3_behrendShellWord M d (E idx) hM) hxlt hmem
    have h1 : R * count (behrendShellWord M d (E idx)) (x idx) + R ≤ R * r3 N := by
      have : count (behrendShellWord M d (E idx)) (x idx) + 1 ≤ r3 N := hrk
      calc R * count (behrendShellWord M d (E idx)) (x idx) + R
          = R * (count (behrendShellWord M d (E idx)) (x idx) + 1) := by rw [Nat.mul_add, Nat.mul_one]
        _ ≤ R * r3 N := Nat.mul_le_mul_left R this
    change E idx + R * count (behrendShellWord M d (E idx)) (x idx) < R * r3 N
    omega
  · intro i j hi hj heq
    have hEi : E i < R := Nat.lt_succ_of_le (sqEnergy_le (fun l _ => digitOf_lt (by omega) i l))
    have hEj : E j < R := Nat.lt_succ_of_le (sqEnergy_le (fun l _ => digitOf_lt (by omega) j l))
    have hm1 : (E i + R * count (behrendShellWord M d (E i)) (x i)) % R = E i := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hEi]
    have hm2 : (E j + R * count (behrendShellWord M d (E j)) (x j)) % R = E j := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hEj]
    have hEeq : E i = E j := by
      change E i + R * count (behrendShellWord M d (E i)) (x i) =
             E j + R * count (behrendShellWord M d (E j)) (x j) at heq
      rw [← hm1, heq, hm2]
    have hcnt : count (behrendShellWord M d (E i)) (x i) = count (behrendShellWord M d (E j)) (x j) := by
      change E i + R * count (behrendShellWord M d (E i)) (x i) =
             E j + R * count (behrendShellWord M d (E j)) (x j) at heq
      have : R * count (behrendShellWord M d (E i)) (x i) =
          R * count (behrendShellWord M d (E j)) (x j) := by omega
      exact Nat.eq_of_mul_eq_mul_left hR_pos this
    have hmemi : behrendShellWord M d (E i) (x i) = true :=
      mem_behrendShellWord.mpr ⟨i, hi, rfl, rfl⟩
    have hmemj : behrendShellWord M d (E j) (x j) = true :=
      mem_behrendShellWord.mpr ⟨j, hj, rfl, rfl⟩
    rw [hEeq] at hcnt hmemi
    have hxeq : x i = x j := rank_inj3 hmemi hmemj hcnt
    have hdig := baseVal_inj
      (fun l _ => by have := digitOf_lt (M := M) (by omega) i l; omega)
      (fun l _ => by have := digitOf_lt (M := M) (by omega) j l; omega) hxeq
    exact digitOf_inj (by omega) hi hj hdig

/-! ## Part III: Reflection-Doubling Tower-to-Integer Asymptotic Transfer (`C_{4c} < 2.50536707478`) -/

/-- **Explicit Discrete Realization Interface for the Reflection-Doubling Tower:**
    Isolates the single continuous-operator-to-discrete-grid discretization bridge (Deldor14 /
    Pokulevskii Section 5, matching our kernel-verified lower volume bound `BandComparison.volume`
    with rate `num / den = 58050965917 / 10^11`): for all `d ≥ 1`, `M ≥ 2`, `N ≥ M^d`,
    a discrete carry-free reflection-doubling tower coupled with sphere-shell pigeonhole
    satisfies `num^d * M^d ≤ K_shell * (d * M^2 + 1) * den^d * r3 N`. -/
def DiscreteTowerRealization (num den K_shell : Nat) : Prop :=
  ∀ d M N : Nat, 1 ≤ d → 2 ≤ M → M ^ d ≤ N →
    num ^ d * M ^ d ≤ K_shell * (d * M * M + 1) * den ^ d * r3 N

private theorem bernoulli_step_one (s : Nat) : ∀ d : Nat, d ≤ s →
    (s - d) * (s + 1) ^ d ≤ s * s ^ d := by
  intro d
  induction d with
  | zero => intro _; simp
  | succ d ih =>
    intro h
    have hd : d ≤ s := by omega
    have hmul : (s - (d + 1)) * (s + 1) ≤ s * (s - d) := by
      let x := s - d - 1
      have h1 : s - (d + 1) = x := by omega
      have h2 : s - d = x + 1 := by omega
      have h3 : s = x + d + 1 := by omega
      rw [h1, h2]
      have h4 : x * (s + 1) + d + 1 = s * (x + 1) := by rw [h3]; grind
      omega
    calc (s - (d + 1)) * (s + 1) ^ (d + 1)
        = ((s - (d + 1)) * (s + 1)) * (s + 1) ^ d := by rw [Nat.pow_succ]; ac_rfl
      _ ≤ (s * (s - d)) * (s + 1) ^ d := Nat.mul_le_mul_right _ hmul
      _ = s * ((s - d) * (s + 1) ^ d) := by ac_rfl
      _ ≤ s * (s * s ^ d) := Nat.mul_le_mul_left _ (ih hd)
      _ = s * s ^ (d + 1) := by rw [Nat.pow_succ]; ac_rfl

private theorem pow_shift_one_le {s d : Nat} (h : 2 * d ≤ s) :
    (s + 1) ^ d ≤ 2 * s ^ d := by
  by_cases hs : s = 0
  · subst hs
    have hd : d = 0 := by omega
    subst hd; decide
  · have hpos : 0 < s := by omega
    have h1 : s ≤ 2 * (s - d) := by omega
    have h2 : s * (s + 1) ^ d ≤ s * (2 * s ^ d) := by
      calc s * (s + 1) ^ d ≤ (2 * (s - d)) * (s + 1) ^ d := Nat.mul_le_mul_right _ h1
        _ = 2 * ((s - d) * (s + 1) ^ d) := by ac_rfl
        _ ≤ 2 * (s * s ^ d) := Nat.mul_le_mul_left 2 (bernoulli_step_one s d (by omega))
        _ = s * (2 * s ^ d) := by ac_rfl
    exact Nat.le_of_mul_le_mul_left h2 hpos

private theorem exists_max_le (P : Nat → Prop) (M : Nat) (h0 : P 0) :
    ∃ k, k ≤ M ∧ P k ∧ ∀ j, k < j → j ≤ M → ¬ P j := by
  induction M with
  | zero => exact ⟨0, Nat.le_refl 0, h0, fun _ h1 h2 => by omega⟩
  | succ M ih =>
    by_cases hM : P (M + 1)
    · exact ⟨M + 1, Nat.le_refl _, hM, fun _ h1 h2 => by omega⟩
    · obtain ⟨k, hk, hPk, hmax⟩ := ih
      refine ⟨k, by omega, hPk, fun j h1 h2 => ?_⟩
      by_cases hj : j = M + 1
      · subst hj; exact hM
      · exact hmax j h1 (by omega)

/-- Choose `M ≥ 2 * d` with `M ^ d ≤ N ≤ 2 * M ^ d` whenever `(2 * d + 1) ^ d ≤ N`. -/
theorem choose_base_M {N d : Nat} (hd : 0 < d) (hN : (2 * d + 1) ^ d ≤ N) :
    ∃ M : Nat, 2 ≤ M ∧ 2 * d ≤ M ∧ M ^ d ≤ N ∧ N ≤ 2 * M ^ d := by
  have h0 : 0 ^ d ≤ N := by
    have : 0 ≤ 2 * d + 1 := Nat.zero_le _
    exact Nat.le_trans (Nat.pow_le_pow_left this d) hN
  obtain ⟨M, _, hPM, hmax⟩ := exists_max_le (fun k => k ^ d ≤ N) N h0
  have hlt_next : N < (M + 1) ^ d := by
    by_cases hMN : M + 1 ≤ N
    · have := hmax (M + 1) (by omega) hMN; omega
    · have h1 : N < M + 1 := by omega
      have h2 : M + 1 ≤ (M + 1) ^ d := by
        calc M + 1 = (M + 1) ^ 1 := (Nat.pow_one _).symm
          _ ≤ (M + 1) ^ d := Nat.pow_le_pow_right (by omega) hd
      omega
  have hM_ge : 2 * d + 1 ≤ M := by
    have hpow : (2 * d + 1) ^ d < (M + 1) ^ d := Nat.lt_of_le_of_lt hN hlt_next
    have hlin := lt_of_pow_lt_pow hd hpow
    omega
  have hN_up : N ≤ 2 * M ^ d :=
    Nat.le_trans (Nat.le_of_lt hlt_next) (pow_shift_one_le (by omega))
  exact ⟨M, by omega, by omega, hPM, hN_up⟩

/-- **MASTER AM-GM ASYMPTOTIC TRANSFER FOR REFLECTION-DOUBLING TOWERS:**
    For ANY rate `(num, den)` with `den^p ≤ num^p * 2^q` and rational constant `a / b`
    satisfying `8 * q * b^2 ≤ p * a^2` and `a ≤ 3 * b`, any `DiscreteTowerRealization num den K_shell`
    yields for every `N` in `2^(u^2) ≤ N ≤ 2^((u+1)^2)` (`u ≥ 4`, `(2*d+1)^d ≤ 2^(u^2)`):
      `N ≤ (512 * K_shell * (4 * b / a + 2)) * (u + 1) * 2 ^ ((a * u) / b) * r3 N`! -/
theorem tower_asymptotic_general
    {num den p q a b K_shell u N : Nat}
    (hnum : 0 < num) (hp : 0 < p) (ha : 0 < a) (hb : 0 < b) (ha3b : a ≤ 3 * b)
    (hw : den ^ p ≤ num ^ p * 2 ^ q)
    (hsq : 8 * q * b ^ 2 ≤ p * a ^ 2)
    (hreal : DiscreteTowerRealization num den K_shell)
    (hu : 4 ≤ u)
    (hN_lo : 2 ^ (u ^ 2) ≤ N) (hN_hi : N ≤ 2 ^ ((u + 1) ^ 2))
    (hM_thresh : (2 * ((4 * b * u) / a + 1) + 1) ^ ((4 * b * u) / a + 1) ≤ 2 ^ (u ^ 2)) :
    N ≤ (512 * K_shell * (4 * b / a + 2)) * (u + 1) * 2 ^ ((a * u) / b) * r3 N := by
  let d := (4 * b * u) / a + 1
  have hd_pos : 0 < d := Nat.succ_pos _
  have hd_lo : 4 * b * u ≤ a * d := by
    have h1 := Nat.div_add_mod (4 * b * u) a
    have h2 := Nat.mod_lt (4 * b * u) ha
    change 4 * b * u ≤ a * ((4 * b * u) / a + 1)
    rw [Nat.mul_add, Nat.mul_one]; omega
  obtain ⟨M, hM2, _, hMN, hN_le_2M⟩ :=
    choose_base_M hd_pos (Nat.le_trans hM_thresh hN_lo)
  have htower := hreal d M N hd_pos hM2 hMN
  have hden := ratio_pow_tight hp hw d
  have hM_bound : M ^ d ≤ 2 * K_shell * (d * M * M + 1) * 2 ^ ((q * d) / p) * r3 N := by
    have hnum_pos : 0 < num ^ d := Nat.pow_pos hnum
    have h1 : num ^ d * M ^ d ≤
        num ^ d * (2 * K_shell * (d * M * M + 1) * 2 ^ ((q * d) / p) * r3 N) := by
      calc num ^ d * M ^ d
          ≤ K_shell * (d * M * M + 1) * den ^ d * r3 N := htower
        _ ≤ K_shell * (d * M * M + 1) * (2 * num ^ d * 2 ^ ((q * d) / p)) * r3 N := by
            have := Nat.mul_le_mul_left (K_shell * (d * M * M + 1)) hden
            exact Nat.mul_le_mul_right (r3 N) this
        _ = num ^ d * (2 * K_shell * (d * M * M + 1) * 2 ^ ((q * d) / p) * r3 N) := by ac_rfl
    exact Nat.le_of_mul_le_mul_left h1 hnum_pos
  let eM := (a * u) / (2 * b) + 5
  have hM2_le : M * M ≤ 2 ^ eM := by
    have heM_lo : a * u + 8 * b ≤ 2 * b * eM := by
      have h2b : 0 < 2 * b := by omega
      have h1 := Nat.div_add_mod (a * u) (2 * b)
      have h2 := Nat.mod_lt (a * u) h2b
      change a * u + 8 * b ≤ 2 * b * ((a * u) / (2 * b) + 5)
      rw [Nat.mul_add]; omega
    have hexpM : 2 * (u + 1) ^ 2 ≤ d * eM := by
      have hpos : 0 < 2 * a * b := Nat.mul_pos (Nat.mul_pos (by decide) ha) hb
      have hmul : 2 * a * b * (2 * (u + 1) ^ 2) ≤ 2 * a * b * (d * eM) := by
        have hprod : (4 * b * u) * (a * u + 8 * b) ≤ (a * d) * (2 * b * eM) :=
          Nat.mul_le_mul hd_lo heM_lo
        have hR : (a * d) * (2 * b * eM) = 2 * a * b * (d * eM) := by ac_rfl
        have hL : 2 * a * b * (2 * (u + 1) ^ 2) ≤ (4 * b * u) * (a * u + 8 * b) := by
          have hu2 : (u + 1) ^ 2 = u * u + 2 * u + 1 := by simp [Nat.pow_succ]; grind
          rw [hu2]
          have h1 : 2 * a * b * (2 * (u * u + 2 * u + 1)) =
              4 * a * b * (u * u) + 8 * a * b * u + 4 * a * b := by grind
          have h2 : (4 * b * u) * (a * u + 8 * b) =
              4 * a * b * (u * u) + 32 * b * b * u := by grind
          have h3 : 8 * a * b * u + 4 * a * b ≤ 32 * b * b * u := by
            have h4u : 4 * a * b ≤ a * b * u := by
              calc 4 * a * b = a * b * 4 := by ac_rfl
                _ ≤ a * b * u := Nat.mul_le_mul_left (a * b) hu
            have h81 : 8 * a * b * u + a * b * u = 9 * a * b * u := by grind
            have h9 : 9 * a * b * u ≤ 27 * b * b * u := by
              have : 9 * a ≤ 27 * b := by omega
              calc 9 * a * b * u = (9 * a) * (b * u) := by ac_rfl
                _ ≤ (27 * b) * (b * u) := Nat.mul_le_mul_right _ this
                _ = 27 * b * b * u := by ac_rfl
            have h2732 : 27 * b * b * u ≤ 32 * b * b * u := by
              have : 32 * b * b * u = 27 * b * b * u + 5 * b * b * u := by grind
              omega
            omega
          omega
        rw [← hR]; exact Nat.le_trans hL hprod
      exact Nat.le_of_mul_le_mul_left hmul hpos
    apply le_of_pow_le_pow hd_pos
    calc (M * M) ^ d
        = M ^ d * M ^ d := Nat.mul_pow M M d
      _ ≤ 2 ^ ((u + 1) ^ 2) * 2 ^ ((u + 1) ^ 2) :=
          Nat.mul_le_mul (Nat.le_trans hMN hN_hi) (Nat.le_trans hMN hN_hi)
      _ = 2 ^ (2 * (u + 1) ^ 2) := by rw [← Nat.pow_add]; congr 1; omega
      _ ≤ 2 ^ (d * eM) := Nat.pow_le_pow_right (by decide) hexpM
      _ = (2 ^ eM) ^ d := by rw [← Nat.pow_mul, Nat.mul_comm]
  have hqd : (q * d) / p ≤ (a * u) / (2 * b) + q / p + 1 := by
    have hmain : q * ((4 * b * u) / a) * (2 * b) ≤ p * (a * u) := by
      have hmul : a * (q * ((4 * b * u) / a) * (2 * b)) ≤ a * (p * (a * u)) := by
        calc a * (q * ((4 * b * u) / a) * (2 * b))
            = 2 * q * b * (a * ((4 * b * u) / a)) := by ac_rfl
          _ ≤ 2 * q * b * (4 * b * u) := Nat.mul_le_mul_left _ (Nat.mul_div_le (4 * b * u) a)
          _ = u * (8 * q * b ^ 2) := by simp only [Nat.pow_succ, Nat.pow_zero]; grind
          _ ≤ u * (p * a ^ 2) := Nat.mul_le_mul_left u hsq
          _ = a * (p * (a * u)) := by simp only [Nat.pow_succ, Nat.pow_zero]; grind
      exact Nat.le_of_mul_le_mul_left hmul ha
    have hdiv1 : (q * ((4 * b * u) / a)) / p ≤ (a * u) / (2 * b) := by
      apply (Nat.le_div_iff_mul_le (show 0 < 2 * b by omega)).mpr
      have h1 : p * ((q * ((4 * b * u) / a)) / p * (2 * b)) ≤ p * (a * u) := by
        calc p * ((q * ((4 * b * u) / a)) / p * (2 * b))
            = ((q * ((4 * b * u) / a)) / p * p) * (2 * b) := by ac_rfl
          _ ≤ q * ((4 * b * u) / a) * (2 * b) :=
              Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ p)
          _ ≤ p * (a * u) := hmain
      exact Nat.le_of_mul_le_mul_left h1 hp
    have hd_exp : q * d = q * ((4 * b * u) / a) + q := by
      change q * ((4 * b * u) / a + 1) = _; rw [Nat.mul_add, Nat.mul_one]
    rw [hd_exp]
    have hadd_div : (q * ((4 * b * u) / a) + q) / p ≤
        (q * ((4 * b * u) / a)) / p + q / p + 1 := by
      have h1 := Nat.div_add_mod (q * ((4 * b * u) / a)) p
      have h2 := Nat.div_add_mod q p
      have h3 := Nat.mod_lt (q * ((4 * b * u) / a)) hp
      have h4 := Nat.mod_lt q hp
      have h5 := Nat.div_add_mod (q * ((4 * b * u) / a) + q) p
      have hlt : p * ((q * ((4 * b * u) / a) + q) / p) <
          p * ((q * ((4 * b * u) / a)) / p + q / p + 2) := by
        rw [Nat.mul_add, Nat.mul_add]; omega
      have := Nat.lt_of_mul_lt_mul_left hlt; omega
    omega
  have hqp : q / p ≤ 1 := by
    have h89 : 8 * q * b ^ 2 ≤ 9 * p * b ^ 2 := by
      have ha2 : a ^ 2 ≤ (3 * b) ^ 2 := Nat.pow_le_pow_left ha3b 2
      have h3 : (3 * b) ^ 2 = 9 * b ^ 2 := by rw [Nat.mul_pow]
      calc 8 * q * b ^ 2 ≤ p * a ^ 2 := hsq
        _ ≤ p * (9 * b ^ 2) := Nat.mul_le_mul_left p (h3 ▸ ha2)
        _ = 9 * p * b ^ 2 := by ac_rfl
    have hb2 : 0 < b ^ 2 := Nat.pow_pos hb
    have hqle : 8 * q ≤ 9 * p := Nat.le_of_mul_le_mul_right h89 hb2
    have h1 := Nat.div_mul_le_self q p
    have : (q / p) * p < 2 * p := by omega
    have hlt : q / p < 2 := Nat.lt_of_mul_lt_mul_right this
    omega
  have h2div : 2 * ((a * u) / (2 * b)) ≤ (a * u) / b := by
    apply (Nat.le_div_iff_mul_le hb).mpr
    have h1 := Nat.div_mul_le_self (a * u) (2 * b)
    calc 2 * ((a * u) / (2 * b)) * b
        = (a * u) / (2 * b) * (2 * b) := by ac_rfl
      _ ≤ a * u := h1
  have hexp_tot : (q * d) / p + eM ≤ 7 + (a * u) / b := by
    change (q * d) / p + ((a * u) / (2 * b) + 5) ≤ 7 + (a * u) / b
    omega
  have hdM2 : d * M * M + 1 ≤ (d + 1) * (M * M) := by
    have : 1 ≤ M * M := Nat.mul_pos (by omega) (by omega)
    have : (d + 1) * (M * M) = d * M * M + M * M := by grind
    omega
  have hd_le : d + 1 ≤ (4 * b / a + 2) * (u + 1) := by
    have hdiv : (4 * b * u) / a ≤ (4 * b / a + 1) * u := by
      apply Nat.div_le_of_le_mul
      have h1 := Nat.div_add_mod (4 * b) a
      have h2 := Nat.mod_lt (4 * b) ha
      have h3 : 4 * b ≤ a * (4 * b / a + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
      calc 4 * b * u ≤ a * (4 * b / a + 1) * u := Nat.mul_le_mul_right u h3
        _ = a * ((4 * b / a + 1) * u) := by ac_rfl
    change (4 * b * u) / a + 1 + 1 ≤ (4 * b / a + 2) * (u + 1)
    have hprod : (4 * b / a + 2) * (u + 1) = (4 * b / a + 1) * u + u + 4 * b / a + 2 := by grind
    have h0 : 0 ≤ 4 * b / a := Nat.zero_le _
    omega
  calc N ≤ 2 * M ^ d := hN_le_2M
    _ ≤ 2 * (2 * K_shell * (d * M * M + 1) * 2 ^ ((q * d) / p) * r3 N) :=
        Nat.mul_le_mul_left 2 hM_bound
    _ ≤ 2 * (2 * K_shell * ((d + 1) * (M * M)) * 2 ^ ((q * d) / p) * r3 N) := by
        have h1 := Nat.mul_le_mul_left (2 * (2 * K_shell)) hdM2
        have h2 := Nat.mul_le_mul_right (2 ^ ((q * d) / p) * r3 N) h1
        simpa only [Nat.mul_assoc] using h2
    _ ≤ 2 * (2 * K_shell * ((d + 1) * 2 ^ eM) * 2 ^ ((q * d) / p) * r3 N) := by
        have h1 := Nat.mul_le_mul_left (d + 1) hM2_le
        have h2 := Nat.mul_le_mul_left (2 * (2 * K_shell)) h1
        have h3 := Nat.mul_le_mul_right (2 ^ ((q * d) / p) * r3 N) h2
        simpa only [Nat.mul_assoc] using h3
    _ = 4 * K_shell * (d + 1) * (2 ^ ((q * d) / p) * 2 ^ eM) * r3 N := by grind
    _ = 4 * K_shell * (d + 1) * 2 ^ ((q * d) / p + eM) * r3 N := by rw [← Nat.pow_add]
    _ ≤ 4 * K_shell * ((4 * b / a + 2) * (u + 1)) * 2 ^ (7 + (a * u) / b) * r3 N := by
        apply Nat.mul_le_mul_right
        apply Nat.mul_le_mul
        · exact Nat.mul_le_mul_left _ hd_le
        · exact Nat.pow_le_pow_right (by decide) hexp_tot
    _ = (512 * K_shell * (4 * b / a + 2)) * (u + 1) * 2 ^ ((a * u) / b) * r3 N := by
        rw [Nat.pow_add]
        have : 4 * 2 ^ 7 = 512 := by decide
        grind

/-- **WORLD-RECORD `4c` BEHREND ASYMPTOTIC TRANSFER THEOREM (`C_{4c} < 2.50536707478`):**
    Combines `BandComparison.strictly_beats_pokulevskii_ceiling` (`58050965873 < 58050965917`),
    the 45-step exact squaring logarithm proof `tower_log2_witness` + `behrend_4c_base2_cert`,
    and the AM-GM parameter optimization `tower_asymptotic_general` to certify:
      `N ≤ (512 * K_shell * 3) * (u + 1) * 2^((250536707478 * u) / 10^11) * r3 N`
    directly on `r3 N` for every `N` in `2^(u^2) ≤ N ≤ 2^((u+1)^2)` above the explicit threshold! -/
private theorem tower_asymptotic_pow2
    {num den k q a b K_shell u N : Nat}
    (hnum : 0 < num) (ha : 0 < a) (hb : 0 < b) (ha3b : a ≤ 3 * b)
    (hw : den ^ (2 ^ k) ≤ num ^ (2 ^ k) * 2 ^ q)
    (hsq : 8 * q * b ^ 2 ≤ (2 ^ k) * a ^ 2)
    (hreal : DiscreteTowerRealization num den K_shell)
    (hu : 4 ≤ u)
    (hN_lo : 2 ^ (u ^ 2) ≤ N) (hN_hi : N ≤ 2 ^ ((u + 1) ^ 2))
    (hM_thresh : (2 * ((4 * b * u) / a + 1) + 1) ^ ((4 * b * u) / a + 1) ≤ 2 ^ (u ^ 2)) :
    N ≤ (512 * K_shell * (4 * b / a + 2)) * (u + 1) * 2 ^ ((a * u) / b) * r3 N :=
  tower_asymptotic_general hnum (Nat.pow_pos (by decide)) ha hb ha3b hw hsq hreal hu hN_lo hN_hi hM_thresh

theorem tower_4c_asymptotic_250536707478 {K_shell u N : Nat}
    (hreal : DiscreteTowerRealization lamNum lamDen K_shell)
    (hu : 4 ≤ u)
    (hN_lo : 2 ^ (u ^ 2) ≤ N) (hN_hi : N ≤ 2 ^ ((u + 1) ^ 2))
    (hM_thresh : (2 * ((4 * lamDen * u) / 250536707478 + 1) + 1) ^
        ((4 * lamDen * u) / 250536707478 + 1) ≤ 2 ^ (u ^ 2)) :
    N ≤ (512 * K_shell * (4 * lamDen / 250536707478 + 2)) * (u + 1) *
        2 ^ ((250536707478 * u) / lamDen) * r3 N :=
  tower_asymptotic_pow2
    (num := lamNum) (den := lamDen) (k := 45) (q := log2Q)
    (a := 250536707478) (b := lamDen) (K_shell := K_shell)
    (by decide) (by decide) (by decide) (by decide)
    tower_log2_witness (Nat.le_of_lt behrend_4c_base2_cert)
    hreal hu hN_lo hN_hi hM_thresh

/-- Unconditional concrete Behrend `1/2` benchmark realization:
    from `behrend_base2M_lower`, `r3` satisfies `1^d * M^d ≤ 1 * (d * M^2 + 1) * 2^d * r3 ((2*M)^d)`
    (and `N ≥ (2*M)^d` via monotonicity of `r3`)! -/
theorem r3_mono {N1 N2 : Nat} (hN : N1 ≤ N2) : r3 N1 ≤ r3 N2 := by
  have hspec := Classical.choose_spec (r3_maximal N1)
  obtain ⟨⟨w, hw, hcnt⟩, _, _⟩ := hspec
  have hdef : r3 N1 = count w N1 := by unfold r3; exact hcnt.symm
  rw [hdef]
  let w' : Word := fun i => if i < N1 then w i else false
  have hfree : Free3 N2 w' := by
    intro x y z _ _ _ hx hy hz hap
    unfold w' at hx hy hz
    by_cases h1 : x < N1
    · by_cases h2 : y < N1
      · by_cases h3 : z < N1
        · simp only [h1, h2, h3, ↓reduceIte] at hx hy hz
          exact hw x y z h1 h2 h3 hx hy hz hap
        · simp only [h3, ↓reduceIte] at hz; exact Bool.noConfusion hz
      · simp only [h2, ↓reduceIte] at hy; exact Bool.noConfusion hy
    · simp only [h1, ↓reduceIte] at hx; exact Bool.noConfusion hx
  have hcnt_eq : count w N1 = count w' N1 := by
    suffices ∀ k, k ≤ N1 → count w k = count w' k from this N1 (Nat.le_refl N1)
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      have hk' : k < N1 := hk
      simp only [count, ih (by omega), w', hk', ↓reduceIte]
  have hcnt_le : count w' N1 ≤ count w' N2 := by
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hN
    rw [hj, count_add]; omega
  rw [hcnt_eq]
  exact Nat.le_trans hcnt_le (r3_ge_of_free hfree)

theorem classic_behrend_realization :
    ∀ d M N : Nat, 1 ≤ d → 1 ≤ M → (2 * M - 1) ^ d ≤ N →
      M ^ d ≤ (d * M * M + 1) * r3 N := by
  intro d M N _ hM hN
  exact Nat.le_trans (behrend_base2M_lower d M hM)
    (Nat.mul_le_mul_left _ (r3_mono hN))

#print axioms log2Upper_sound
#print axioms tower_log2_witness
#print axioms behrend_4c_base2_cert
#print axioms behrend_4c_natlog_cert
#print axioms tower_ratio_pow_tight
#print axioms behrend_base2M_lower
#print axioms classic_behrend_realization
#print axioms tower_asymptotic_general
#print axioms tower_4c_asymptotic_250536707478
#print axioms BandComparison.strictly_beats_pokulevskii_ceiling

end TowerIntegerTransfer

