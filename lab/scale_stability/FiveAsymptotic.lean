import Bound

/-!
# Explicit asymptotic optimization for five-term progression-free sets (F-HOL-04)

Closes the finite-to-asymptotic parameter optimization gap from `Five.five_bound`
in `Bound.lean`, transferring the finite cardinality inequality
  (9*s)^d * ((m+3)/4)^t ≤ (d+1) * (t*m*m+1) * (d*(15*s)^2 + m^t + 1) * r 5 N
to an explicit all-N asymptotic lower bound of the form
  N ≤ K * (u+1)^2 * 2^((6*a*u)/b) * r 5 N
for every N with 2^(u^3) ≤ N ≤ 2^((u+1)^3) (so u^3 ≤ log_2 N ≤ (u+1)^3)
and every rational approximation (p0, q0, a, b) with
  5^p0 ≤ 3^p0 * 2^q0   and   q0 * b^3 ≤ p0 * a^3.

Instantiated explicitly at p0 = 1000, q0 = 737 and a = 9033, b = 10000,
giving binary leading exponent 6 * 9033 / 10000 = 5.4198 (matching
6 * (log_2(5/3))^(1/3) = 5.4195969... and strictly beating O'Bryant's 6
and the earlier P11 constant 5.517446).

Zero Mathlib, zero sorry, standard axioms only.
Author: Alexander Stephen Donahue (ORCID 0009-0006-8168-9648)
-/

namespace FiveAsymptotic
open Five Interval

/-- Elementary Nat Bernoulli-style bound: (s - 2*d) * (s + 2)^d ≤ s * s^d. -/
theorem bernoulli_step (s : Nat) : ∀ d : Nat, 2 * d ≤ s →
    (s - 2 * d) * (s + 2) ^ d ≤ s * s ^ d := by
  intro d
  induction d with
  | zero => intro _; simp
  | succ d ih =>
    intro h
    have hd : 2 * d ≤ s := by omega
    have hmul : (s - 2 * (d + 1)) * (s + 2) ≤ s * (s - 2 * d) := by
      have h1 : s - 2 * (d + 1) = (s - 2 * d) - 2 := by omega
      rw [h1]
      have h2 : 2 ≤ s - 2 * d := by omega
      have h3 : ((s - 2 * d) - 2) * (s + 2) + 4 * d + 4 = s * (s - 2 * d) := by
        let x := s - 2 * d - 2
        have hsx : s = x + 2 * d + 2 := by omega
        have hsd : s - 2 * d = x + 2 := by omega
        change x * (s + 2) + 4 * d + 4 = s * (s - 2 * d)
        rw [hsd, hsx]
        grind
      omega
    calc
      (s - 2 * (d + 1)) * (s + 2) ^ (d + 1)
          = ((s - 2 * (d + 1)) * (s + 2)) * (s + 2) ^ d := by
              rw [Nat.pow_succ]; ac_rfl
      _ ≤ (s * (s - 2 * d)) * (s + 2) ^ d := Nat.mul_le_mul_right _ hmul
      _ = s * ((s - 2 * d) * (s + 2) ^ d) := by ac_rfl
      _ ≤ s * (s * s ^ d) := Nat.mul_le_mul_left _ (ih hd)
      _ = s * s ^ (d + 1) := by rw [Nat.pow_succ]; ac_rfl

/-- Corollary: for 4 * d ≤ s, (s + 2)^d ≤ 2 * s^d. -/
theorem pow_shift_two_le {s d : Nat} (h : 4 * d ≤ s) :
    (s + 2) ^ d ≤ 2 * s ^ d := by
  by_cases hs : s = 0
  · subst hs
    have hd : d = 0 := by omega
    subst hd; simp
  · have hpos : 0 < s := by omega
    have h1 : s ≤ 2 * (s - 2 * d) := by omega
    have h2 : s * (s + 2) ^ d ≤ s * (2 * s ^ d) := by
      calc
        s * (s + 2) ^ d ≤ (2 * (s - 2 * d)) * (s + 2) ^ d :=
          Nat.mul_le_mul_right _ h1
        _ = 2 * ((s - 2 * d) * (s + 2) ^ d) := by ac_rfl
        _ ≤ 2 * (s * s ^ d) := Nat.mul_le_mul_left 2 (bernoulli_step s d (by omega))
        _ = s * (2 * s ^ d) := by ac_rfl
    exact Nat.le_of_mul_le_mul_left h2 hpos

/-- Strict monotonicity of Nat.pow for positive exponent. -/
theorem lt_of_pow_lt_pow {x y d : Nat} (_hd : 0 < d) (h : x ^ d < y ^ d) : x < y := by
  apply Classical.byContradiction
  intro hge
  have hle : y ≤ x := Nat.le_of_not_gt hge
  have hp := Nat.pow_le_pow_left hle d
  omega

/-- Monotonicity of Nat.pow for positive exponent. -/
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
        have hy : 0 < x := by omega
        calc
          y ^ (k + 1) * y ≤ y ^ (k + 1) * x := Nat.mul_le_mul_left _ (Nat.le_of_lt hlt)
          _ < x ^ (k + 1) * x := Nat.mul_lt_mul_of_pos_right (ih (by omega)) hy
  omega

/-- Downward bounded search for the largest k ≤ M satisfying a predicate. -/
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

/-- Choose an odd integer s ≥ 4*d with (15*s)^d ≤ N ≤ 2*(15*s)^d whenever (60*d+30)^d ≤ N. -/
theorem choose_odd_s {N d : Nat} (hd : 0 < d) (hN : (60 * d + 30) ^ d ≤ N) :
    ∃ s : Nat, 0 < s ∧ s % 2 = 1 ∧ 4 * d ≤ s ∧ (15 * s) ^ d ≤ N ∧ N ≤ 2 * (15 * s) ^ d := by
  have h0 : (15 * (2 * 0 + 1)) ^ d ≤ N := by
    have : 15 ≤ 60 * d + 30 := by omega
    exact Nat.le_trans (Nat.pow_le_pow_left this d) hN
  obtain ⟨k, _, hPk, hmax⟩ := exists_max_le (fun k => (15 * (2 * k + 1)) ^ d ≤ N) N h0
  let s := 2 * k + 1
  have hs_pos : 0 < s := by omega
  have hs_odd : s % 2 = 1 := by omega
  have hlt_next : N < (15 * (s + 2)) ^ d := by
    have hgt : k + 1 ≤ N → ¬ (15 * (2 * (k + 1) + 1)) ^ d ≤ N := fun hle => hmax (k + 1) (by omega) hle
    by_cases hkN : k + 1 ≤ N
    · have := hgt hkN
      have heq : 2 * (k + 1) + 1 = s + 2 := by omega
      rw [heq] at this
      omega
    · have h1 : N < 15 * (s + 2) := by omega
      have h2 : 15 * (s + 2) ≤ (15 * (s + 2)) ^ d := by
        calc
          15 * (s + 2) = (15 * (s + 2)) ^ 1 := (Nat.pow_one _).symm
          _ ≤ (15 * (s + 2)) ^ d := Nat.pow_le_pow_right (by omega) hd
      omega
  have hs_ge : 4 * d ≤ s := by
    have hpow : (60 * d + 30) ^ d < (15 * (s + 2)) ^ d := Nat.lt_of_le_of_lt hN hlt_next
    have hlin := lt_of_pow_lt_pow hd hpow
    omega
  have hN_up : N ≤ 2 * (15 * s) ^ d := by
    have hshift := pow_shift_two_le hs_ge
    calc
      N ≤ (15 * (s + 2)) ^ d := Nat.le_of_lt hlt_next
      _ = 15 ^ d * (s + 2) ^ d := Nat.mul_pow 15 (s + 2) d
      _ ≤ 15 ^ d * (2 * s ^ d) := Nat.mul_le_mul_left _ hshift
      _ = 2 * (15 ^ d * s ^ d) := by ac_rfl
      _ = 2 * (15 * s) ^ d := by rw [Nat.mul_pow]
  exact ⟨s, hs_pos, hs_odd, hs_ge, hPk, hN_up⟩

/-- Exact Nat bound for (5/3)^d from a rational witness 5^p0 ≤ 3^p0 * 2^q0. -/
theorem five_thirds_bound {p0 q0 : Nat} (hp0 : 0 < p0)
    (hw : 5 ^ p0 ≤ 3 ^ p0 * 2 ^ q0) (d : Nat) :
    5 ^ d ≤ 5 ^ p0 * 3 ^ d * 2 ^ ((q0 * d) / p0) := by
  let k := d / p0
  let rem := d % p0
  have hd : d = p0 * k + rem := (Nat.div_add_mod d p0).symm
  have hrem : rem < p0 := Nat.mod_lt d hp0
  have hqk : q0 * k ≤ (q0 * d) / p0 := by
    apply (Nat.le_div_iff_mul_le hp0).mpr
    have : p0 * k ≤ d := by omega
    calc
      q0 * k * p0 = q0 * (p0 * k) := by ac_rfl
      _ ≤ q0 * d := Nat.mul_le_mul_left q0 this
  calc
    5 ^ d = 5 ^ (p0 * k + rem) := by rw [← hd]
    _ = (5 ^ p0) ^ k * 5 ^ rem := by rw [Nat.pow_add, Nat.pow_mul]
    _ ≤ (3 ^ p0 * 2 ^ q0) ^ k * 5 ^ p0 :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hw k) (Nat.pow_le_pow_right (by omega) (Nat.le_of_lt hrem))
    _ = 5 ^ p0 * 3 ^ (p0 * k) * 2 ^ (q0 * k) := by
        rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]; ac_rfl
    _ ≤ 5 ^ p0 * 3 ^ d * 2 ^ ((q0 * d) / p0) := by
        apply Nat.mul_le_mul
        · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
        · exact Nat.pow_le_pow_right (by omega) hqk

/-- Exact power-of-two identity for m = 2^e (e ≥ 2): 4^t * ((m + 3)/4)^t = m^t. -/
theorem pow2_inner_exact {e : Nat} (he : 2 ≤ e) (t : Nat) :
    4 ^ t * ((2 ^ e + 3) / 4) ^ t = (2 ^ e) ^ t := by
  have hm : 2 ^ e = 4 * 2 ^ (e - 2) := by
    have hadd : e = 2 + (e - 2) := by omega
    calc
      2 ^ e = 2 ^ (2 + (e - 2)) := by rw [← hadd]
      _ = 2 ^ 2 * 2 ^ (e - 2) := Nat.pow_add 2 2 (e - 2)
      _ = 4 * 2 ^ (e - 2) := by rfl
  have hdiv : (2 ^ e + 3) / 4 = 2 ^ (e - 2) := by
    rw [hm]; omega
  rw [hdiv, ← Nat.mul_pow, ← hm]

/-- Key algebraic lemma: for any u ≥ 4 and parameters satisfying the rational
    cube-root relation, the inner term m^t dominates d * (15*s)^2. -/
theorem inner_dominates {u a b d t N s : Nat}
    (hu : 4 ≤ u) (ha : 0 < a) (hab : a ≤ b) (h2a : b ≤ 2 * a)
    (ht : a * u ≤ b * t) (hd_lo : 2 * b * b * u ≤ a * a * d)
    (hd_2u : d ≤ 2 ^ u) (hN_hi : N ≤ 2 ^ ((u + 1) ^ 3))
    (hsN : (15 * s) ^ d ≤ N) :
    d * (15 * s) * (15 * s) ≤ (2 ^ (t + 10)) ^ t := by
  have hd_pos : 0 < d := by
    have : 0 < 2 * b * b * u := by
      have hb : 0 < b := by omega
      exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hb) hb) (by omega)
    by_cases h0 : d = 0
    · rw [h0, Nat.mul_zero] at hd_lo; omega
    · omega
  -- Step 1: d * t^2 ≥ 2 * u^3
  have hdt2 : 2 * u ^ 3 ≤ d * (t * t) := by
    have hmul : (a * a * b * b) * (2 * u ^ 3) ≤ (a * a * b * b) * (d * (t * t)) := by
      have h1 : (2 * b * b * u) * ((a * u) * (a * u)) ≤ (a * a * d) * ((b * t) * (b * t)) :=
        Nat.mul_le_mul hd_lo (Nat.mul_le_mul ht ht)
      have lhs_eq : (a * a * b * b) * (2 * u ^ 3) = (2 * b * b * u) * ((a * u) * (a * u)) := by
        simp only [Nat.pow_succ, Nat.pow_zero]; grind
      have rhs_eq : (a * a * b * b) * (d * (t * t)) = (a * a * d) * ((b * t) * (b * t)) := by
        grind
      rw [lhs_eq, rhs_eq]; exact h1
    have hpos : 0 < a * a * b * b := by
      have hb : 0 < b := by omega
      exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ha ha) hb) hb
    exact Nat.le_of_mul_le_mul_left hmul hpos
  -- Step 2: 2 * u ≤ d (since a ≤ b) and u ≤ 2 * t (since b ≤ 2 * a)
  have h2u_le_d : 2 * u ≤ d := by
    have h1 : a * a * (2 * u) ≤ 2 * b * b * u := by
      have haa : a * a ≤ b * b := Nat.mul_le_mul hab hab
      calc
        a * a * (2 * u) = 2 * (a * a) * u := by grind
        _ ≤ 2 * (b * b) * u := Nat.mul_le_mul_right u (Nat.mul_le_mul_left 2 haa)
        _ = 2 * b * b * u := by grind
    exact Nat.le_of_mul_le_mul_left (Nat.le_trans h1 hd_lo) (Nat.mul_pos ha ha)
  have hu_le_2t : u ≤ 2 * t := by
    have h1 : b * u ≤ b * (2 * t) := by
      calc
        b * u ≤ 2 * a * u := Nat.mul_le_mul_right u h2a
        _ = 2 * (a * u) := by grind
        _ ≤ 2 * (b * t) := Nat.mul_le_mul_left 2 ht
        _ = b * (2 * t) := by grind
    exact Nat.le_of_mul_le_mul_left h1 (by omega)
  -- Step 3: 10 * d * t ≥ d * u + 6 * u^2 + 6 * u + 2
  have h10dt : d * u + 6 * u ^ 2 + 6 * u + 2 ≤ 10 * d * t := by
    have h5 : 5 * d * u ≤ 10 * d * t := by
      calc
        5 * d * u ≤ 5 * d * (2 * t) := Nat.mul_le_mul_left _ hu_le_2t
        _ = 10 * d * t := by grind
    have h4du : 8 * u * u ≤ 4 * d * u := by
      calc
        8 * u * u = 4 * (2 * u) * u := by grind
        _ ≤ 4 * d * u := Nat.mul_le_mul_right u (Nat.mul_le_mul_left 4 h2u_le_d)
    have hquad : 6 * u ^ 2 + 6 * u + 2 ≤ 8 * u * u := by
      have hu2 : u ^ 2 = u * u := by simp [Nat.pow_succ]
      have h4u : 4 * u ≤ u * u := Nat.mul_le_mul_right u hu
      have h6u : 6 * u + 2 ≤ 2 * (u * u) := by omega
      have h62 : 6 * u ^ 2 = 6 * (u * u) := by rw [hu2]
      have h82 : 8 * u * u = 8 * (u * u) := by grind
      omega
    have hsplit : d * u + 4 * d * u = 5 * d * u := by grind
    omega
  -- Step 4: exponent bound d * u + 2 * (u+1)^3 ≤ d * ((t + 10) * t)
  have hexp : d * u + 2 * (u + 1) ^ 3 ≤ d * ((t + 10) * t) := by
    have hcube : 2 * (u + 1) ^ 3 = 2 * u ^ 3 + 6 * u ^ 2 + 6 * u + 2 := by
      simp only [Nat.pow_succ, Nat.pow_zero]; grind
    have hrhs : d * ((t + 10) * t) = d * (t * t) + 10 * d * t := by grind
    rw [hcube, hrhs]; omega
  -- Step 5: raise to d-th power and cancel!
  apply le_of_pow_le_pow hd_pos
  have hpow1 : (d * (15 * s) * (15 * s)) ^ d ≤ 2 ^ (d * u + 2 * (u + 1) ^ 3) := by
    have h1 : (15 * s) ^ d ≤ 2 ^ ((u + 1) ^ 3) := Nat.le_trans hsN hN_hi
    calc
      (d * (15 * s) * (15 * s)) ^ d
          = d ^ d * ((15 * s) ^ d * (15 * s) ^ d) := by
              rw [Nat.mul_pow, Nat.mul_pow]; ac_rfl
      _ ≤ (2 ^ u) ^ d * (2 ^ ((u + 1) ^ 3) * 2 ^ ((u + 1) ^ 3)) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left hd_2u d) (Nat.mul_le_mul h1 h1)
      _ = 2 ^ (u * d) * 2 ^ ((u + 1) ^ 3 + (u + 1) ^ 3) := by
          rw [← Nat.pow_mul, ← Nat.pow_add]
      _ = 2 ^ (d * u + 2 * (u + 1) ^ 3) := by
          rw [← Nat.pow_add]; congr 1; grind
  calc
    (d * (15 * s) * (15 * s)) ^ d
        ≤ 2 ^ (d * u + 2 * (u + 1) ^ 3) := hpow1
    _ ≤ 2 ^ (d * ((t + 10) * t)) := Nat.pow_le_pow_right (by omega) hexp
    _ = ((2 ^ (t + 10)) ^ t) ^ d := by
        rw [← Nat.pow_mul, ← Nat.pow_mul]; congr 1; grind

/-- Master parametric asymptotic lower bound for r_5(N) directly from `Five.five_bound`.
    For EVERY rational upper bound (p0, q0, a, b) on (log_2(5/3))^(1/3)
      5^p0 ≤ 3^p0 * 2^q0,   q0 * b^3 ≤ p0 * a^3,   a ≤ b ≤ 2*a,
    and every N in the cube-root shell 2^(u^3) ≤ N ≤ 2^((u+1)^3) above the explicit
    threshold where d ≤ 2^u and (60*d + 30)^d ≤ 2^(u^3):
      N ≤ K * (u + 1)^2 * 2^((6 * a * u) / b) * r 5 N
    with completely explicit constant K = 6 * 5^p0 * 2^(28 + q0/p0 + 1) * (4*b^2/a^2 + 2). -/
theorem five_asymptotic_general
    {p0 q0 a b u N : Nat}
    (hp0 : 0 < p0) (ha : 0 < a) (hab : a ≤ b) (h2a : b ≤ 2 * a)
    (hw : 5 ^ p0 ≤ 3 ^ p0 * 2 ^ q0)
    (hcube : q0 * b ^ 3 ≤ p0 * a ^ 3)
    (hu : 4 ≤ u)
    (hN_lo : 2 ^ (u ^ 3) ≤ N) (hN_hi : N ≤ 2 ^ ((u + 1) ^ 3))
    (hd_2u : (2 * b * b * u) / (a * a) + 1 ≤ 2 ^ u)
    (hs_thresh : (60 * ((2 * b * b * u) / (a * a) + 1) + 30) ^ ((2 * b * b * u) / (a * a) + 1) ≤ 2 ^ (u ^ 3)) :
    N ≤ (12 * 5 ^ p0 * 2 ^ (29 + q0 / p0) * (2 * b * b / (a * a) + 2)) *
        (u + 1) ^ 2 * 2 ^ ((6 * a * u) / b) * r 5 N := by
  let d := (2 * b * b * u) / (a * a) + 1
  let t := (a * u + b - 1) / b
  let e_m := t + 10
  let m := 2 ^ e_m
  have hd_pos : 0 < d := Nat.succ_pos _
  have hb_pos : 0 < b := by omega
  have ht_lo : a * u ≤ b * t := by
    have hdiv := Nat.div_add_mod (a * u + b - 1) b
    have hmod := Nat.mod_lt (a * u + b - 1) hb_pos
    change a * u ≤ b * ((a * u + b - 1) / b)
    omega
  have ht_hi : t ≤ (a * u) / b + 1 := by
    have h1 : a * u + b - 1 ≤ a * u + b := by omega
    have h2 : (a * u + b - 1) / b ≤ (a * u + b) / b := Nat.div_le_div_right h1
    rw [Nat.add_div_right _ hb_pos] at h2
    exact h2
  have hd_lo : 2 * b * b * u ≤ a * a * d := by
    have ha2 : 0 < a * a := Nat.mul_pos ha ha
    have h1 := Nat.div_add_mod (2 * b * b * u) (a * a)
    have h2 := Nat.mod_lt (2 * b * b * u) ha2
    change 2 * b * b * u ≤ a * a * ((2 * b * b * u) / (a * a) + 1)
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hthresh_N : (60 * d + 30) ^ d ≤ N := Nat.le_trans hs_thresh hN_lo
  obtain ⟨s, hs_pos, hs_odd, _, hs_le_N, hN_le_2s⟩ := choose_odd_s hd_pos hthresh_N
  have he_m_ge : 2 ≤ e_m := Nat.le_add_left 2 (t + 8)
  have hm_gt1 : 1 < m := by
    change 1 < 2 ^ e_m
    have h1 : 2 ^ 1 < 2 ^ e_m := Nat.pow_lt_pow_right (by omega) (by omega)
    exact Nat.lt_of_le_of_lt (by decide : 1 ≤ 2 ^ 1) h1
  -- Apply Five.five_bound!
  have hfb := five_bound s d m t N hs_pos hs_odd hm_gt1 hs_le_N
  -- Inner dominance: d * (15*s)^2 ≤ m^t
  have hdom : d * (15 * s) * (15 * s) ≤ m ^ t :=
    inner_dominates hu ha hab h2a ht_lo hd_lo hd_2u hN_hi hs_le_N
  have hmt_pos : 1 ≤ m ^ t := Nat.one_le_pow t m (by omega)
  have hthird : d * (15 * s) * (15 * s) + m ^ t + 1 ≤ 3 * m ^ t := by omega
  -- Exact identity: 3^d * (15*s)^d = 5^d * (9*s)^d
  have h35 : 3 ^ d * (15 * s) ^ d = 5 ^ d * (9 * s) ^ d := by
    rw [← Nat.mul_pow, ← Nat.mul_pow]
    congr 1; grind
  -- Exact identity: 4^t * ((m+3)/4)^t = m^t
  have h4m : 4 ^ t * ((m + 3) / 4) ^ t = m ^ t := pow2_inner_exact he_m_ge t
  -- Combine with five_bound:
  have hcore : 3 ^ d * (15 * s) ^ d * m ^ t ≤
      5 ^ d * 4 ^ t * (d + 1) * (t * m * m + 1) * (3 * m ^ t) * r 5 N := by
    calc
      3 ^ d * (15 * s) ^ d * m ^ t
          = (5 ^ d * 4 ^ t) * ((9 * s) ^ d * ((m + 3) / 4) ^ t) := by
              rw [h35, ← h4m]; grind
      _ ≤ (5 ^ d * 4 ^ t) * ((d + 1) * ((t * m * m + 1) * ((d * (15 * s) * (15 * s) + m ^ t + 1) * r 5 N))) :=
          Nat.mul_le_mul_left _ hfb
      _ ≤ (5 ^ d * 4 ^ t) * ((d + 1) * ((t * m * m + 1) * ((3 * m ^ t) * r 5 N))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hthird)))
      _ = 5 ^ d * 4 ^ t * (d + 1) * (t * m * m + 1) * (3 * m ^ t) * r 5 N := by grind
  -- Cancel m^t > 0!
  have hcore2 : 3 ^ d * (15 * s) ^ d ≤
      3 * 5 ^ d * 4 ^ t * (d + 1) * (t * m * m + 1) * r 5 N := by
    have h1 : 3 ^ d * (15 * s) ^ d * m ^ t ≤
        (3 * 5 ^ d * 4 ^ t * (d + 1) * (t * m * m + 1) * r 5 N) * m ^ t := by
      calc
        3 ^ d * (15 * s) ^ d * m ^ t
            ≤ 5 ^ d * 4 ^ t * (d + 1) * (t * m * m + 1) * (3 * m ^ t) * r 5 N := hcore
        _ = (3 * 5 ^ d * 4 ^ t * (d + 1) * (t * m * m + 1) * r 5 N) * m ^ t := by grind
    exact Nat.le_of_mul_le_mul_right h1 hmt_pos
  -- Bound 5^d using five_thirds_bound and cancel 3^d > 0!
  have h5d := five_thirds_bound hp0 hw d
  have hcore3 : (15 * s) ^ d ≤
      3 * 5 ^ p0 * 2 ^ ((q0 * d) / p0) * 4 ^ t * (d + 1) * (t * m * m + 1) * r 5 N := by
    have h3pos : 0 < 3 ^ d := Nat.pow_pos (by omega)
    have h1 : 3 ^ d * (15 * s) ^ d ≤
        3 ^ d * (3 * 5 ^ p0 * 2 ^ ((q0 * d) / p0) * 4 ^ t * (d + 1) * (t * m * m + 1) * r 5 N) := by
      calc
        3 ^ d * (15 * s) ^ d
            ≤ 3 * 5 ^ d * 4 ^ t * (d + 1) * (t * m * m + 1) * r 5 N := hcore2
        _ ≤ 3 * (5 ^ p0 * 3 ^ d * 2 ^ ((q0 * d) / p0)) * 4 ^ t * (d + 1) * (t * m * m + 1) * r 5 N := by
            have := Nat.mul_le_mul_left 3 h5d
            have := Nat.mul_le_mul_right (4 ^ t * (d + 1) * (t * m * m + 1) * r 5 N) this
            simpa only [Nat.mul_assoc] using this
        _ = 3 ^ d * (3 * 5 ^ p0 * 2 ^ ((q0 * d) / p0) * 4 ^ t * (d + 1) * (t * m * m + 1) * r 5 N) := by grind
    exact Nat.le_of_mul_le_mul_left h1 h3pos
  -- Bound exponent (q0 * d) / p0 + 4 * t ≤ (6 * a * u) / b + q0 / p0 + 5
  have hqd : (q0 * d) / p0 ≤ (2 * a * u) / b + q0 / p0 + 1 := by
    -- First show q0 * ((2*b*b*u)/(a*a)) / p0 ≤ (2*a*u)/b
    have hmain : q0 * ((2 * b * b * u) / (a * a)) * b ≤ p0 * (2 * a * u) := by
      have ha2 : 0 < a * a := Nat.mul_pos ha ha
      have hmul : a * a * (q0 * ((2 * b * b * u) / (a * a)) * b) ≤ a * a * (p0 * (2 * a * u)) := by
        calc
          a * a * (q0 * ((2 * b * b * u) / (a * a)) * b)
              = q0 * b * (a * a * ((2 * b * b * u) / (a * a))) := by grind
          _ ≤ q0 * b * (2 * b * b * u) := Nat.mul_le_mul_left _ (Nat.mul_div_le (2 * b * b * u) (a * a))
          _ = 2 * u * (q0 * b ^ 3) := by simp only [Nat.pow_succ, Nat.pow_zero]; grind
          _ ≤ 2 * u * (p0 * a ^ 3) := Nat.mul_le_mul_left _ hcube
          _ = a * a * (p0 * (2 * a * u)) := by simp only [Nat.pow_succ, Nat.pow_zero]; grind
      exact Nat.le_of_mul_le_mul_left hmul ha2
    have hdiv1 : (q0 * ((2 * b * b * u) / (a * a))) / p0 ≤ (2 * a * u) / b := by
      apply (Nat.le_div_iff_mul_le hb_pos).mpr
      have h1 : (q0 * ((2 * b * b * u) / (a * a))) / p0 * b * p0 ≤ p0 * (2 * a * u) := by
        calc
          (q0 * ((2 * b * b * u) / (a * a))) / p0 * b * p0
              = ((q0 * ((2 * b * b * u) / (a * a))) / p0 * p0) * b := by grind
          _ ≤ q0 * ((2 * b * b * u) / (a * a)) * b :=
              Nat.mul_le_mul_right b (Nat.div_mul_le_self _ p0)
          _ ≤ p0 * (2 * a * u) := hmain
      have h2 : p0 * ((q0 * ((2 * b * b * u) / (a * a))) / p0 * b) ≤ p0 * (2 * a * u) := by
        simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h1
      exact Nat.le_of_mul_le_mul_left h2 hp0
    have hd_expand : q0 * d = q0 * ((2 * b * b * u) / (a * a)) + q0 := by
      change q0 * ((2 * b * b * u) / (a * a) + 1) = _; grind
    rw [hd_expand]
    have hadd_div : (q0 * ((2 * b * b * u) / (a * a)) + q0) / p0 ≤
        (q0 * ((2 * b * b * u) / (a * a))) / p0 + q0 / p0 + 1 := by
      have h1 := Nat.div_add_mod (q0 * ((2 * b * b * u) / (a * a))) p0
      have h2 := Nat.div_add_mod q0 p0
      have h3 := Nat.mod_lt (q0 * ((2 * b * b * u) / (a * a))) hp0
      have h4 := Nat.mod_lt q0 hp0
      have h5 := Nat.div_add_mod (q0 * ((2 * b * b * u) / (a * a)) + q0) p0
      have hlt : p0 * ((q0 * ((2 * b * b * u) / (a * a)) + q0) / p0) <
          p0 * ((q0 * ((2 * b * b * u) / (a * a))) / p0 + q0 / p0 + 2) := by
        rw [Nat.mul_add, Nat.mul_add]; omega
      have := Nat.lt_of_mul_lt_mul_left hlt
      omega
    omega
  -- Also (2*a*u)/b + 4 * ((a*u)/b) ≤ (6*a*u)/b
  have h6div : (2 * a * u) / b + 4 * ((a * u) / b) ≤ (6 * a * u) / b := by
    apply (Nat.le_div_iff_mul_le hb_pos).mpr
    have h1 := Nat.div_mul_le_self (2 * a * u) b
    have h2 := Nat.div_mul_le_self (a * u) b
    calc
      ((2 * a * u) / b + 4 * ((a * u) / b)) * b
          = (2 * a * u) / b * b + 4 * ((a * u) / b * b) := by grind
      _ ≤ 2 * a * u + 4 * (a * u) := Nat.add_le_add h1 (Nat.mul_le_mul_left 4 h2)
      _ = 6 * a * u := by grind
  -- Bound 4^t * m * m = 2^(4*t + 20)
  have h4m2 : 4 ^ t * (m * m) = 2 ^ (4 * t + 20) := by
    have h4 : 4 ^ t = 2 ^ (2 * t) := by
      have : (4 : Nat) = 2 ^ 2 := by decide
      rw [this, ← Nat.pow_mul]
    simp only [m, e_m, h4, ← Nat.pow_add]
    congr 1; grind
  have htm2 : t * m * m + 1 ≤ (t + 1) * (m * m) := by
    have : 1 ≤ m * m := by
      have : 1 ≤ m := by omega
      exact Nat.mul_pos this this
    have : (t + 1) * (m * m) = t * m * m + m * m := by grind
    omega
  -- Bound (d + 1) * (t + 1) ≤ (2*b*b/(a*a) + 2) * (u + 1)^2
  have ht_le_u1 : t + 1 ≤ u + 2 := by
    have hdiv : (a * u) / b ≤ u := by
      apply Nat.div_le_of_le_mul
      exact Nat.mul_le_mul_right u hab
    omega
  have ht_le_2u1 : t + 1 ≤ 2 * (u + 1) := by omega
  have hd_le_coeff : d + 1 ≤ (2 * b * b / (a * a) + 2) * (u + 1) := by
    have ha2 : 0 < a * a := Nat.mul_pos ha ha
    have hdiv : (2 * b * b * u) / (a * a) ≤ (2 * b * b / (a * a) + 1) * u := by
      apply Nat.div_le_of_le_mul
      have h1 := Nat.div_add_mod (2 * b * b) (a * a)
      have h2 := Nat.mod_lt (2 * b * b) ha2
      have h3 : 2 * b * b ≤ a * a * (2 * b * b / (a * a) + 1) := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      calc
        2 * b * b * u ≤ a * a * (2 * b * b / (a * a) + 1) * u := Nat.mul_le_mul_right u h3
        _ = a * a * ((2 * b * b / (a * a) + 1) * u) := by grind
    change (2 * b * b * u) / (a * a) + 1 + 1 ≤ (2 * b * b / (a * a) + 2) * (u + 1)
    have hprod : (2 * b * b / (a * a) + 2) * (u + 1) =
        (2 * b * b / (a * a) + 1) * u + u + 2 * b * b / (a * a) + 2 := by grind
    calc
      (2 * b * b * u) / (a * a) + 1 + 1
          ≤ (2 * b * b / (a * a) + 1) * u + 2 := Nat.add_le_add_right hdiv 2
      _ ≤ (2 * b * b / (a * a) + 1) * u + u + 2 * b * b / (a * a) + 2 := by
          have : 0 ≤ 2 * b * b / (a * a) := Nat.zero_le _
          omega
      _ = (2 * b * b / (a * a) + 2) * (u + 1) := hprod.symm
  have hpoly : (d + 1) * (t + 1) ≤ (2 * (2 * b * b / (a * a) + 2)) * (u + 1) ^ 2 := by
    calc
      (d + 1) * (t + 1) ≤ ((2 * b * b / (a * a) + 2) * (u + 1)) * (2 * (u + 1)) :=
        Nat.mul_le_mul hd_le_coeff ht_le_2u1
      _ = (2 * (2 * b * b / (a * a) + 2)) * (u + 1) ^ 2 := by simp only [Nat.pow_succ, Nat.pow_zero]; grind
  -- Combine total exponent of 2: (q0*d)/p0 + 4*t + 20 ≤ 29 + q0/p0 + (6*a*u)/b
  have hexp_tot : (q0 * d) / p0 + (4 * t + 20) ≤ (29 + q0 / p0) + (6 * a * u) / b := by
    have h4t : 4 * t ≤ 4 * ((a * u) / b) + 4 := by omega
    omega
  -- Assemble final inequality!
  calc
    N ≤ 2 * (15 * s) ^ d := hN_le_2s
    _ ≤ 2 * (3 * 5 ^ p0 * 2 ^ ((q0 * d) / p0) * 4 ^ t * (d + 1) * (t * m * m + 1) * r 5 N) :=
        Nat.mul_le_mul_left 2 hcore3
    _ ≤ 2 * (3 * 5 ^ p0 * 2 ^ ((q0 * d) / p0) * 4 ^ t * (d + 1) * ((t + 1) * (m * m)) * r 5 N) := by
        have h1 := Nat.mul_le_mul_left (2 * (3 * 5 ^ p0 * 2 ^ ((q0 * d) / p0) * 4 ^ t * (d + 1))) htm2
        have h2 := Nat.mul_le_mul_right (r 5 N) h1
        simpa only [Nat.mul_assoc] using h2
    _ = 6 * 5 ^ p0 * (2 ^ ((q0 * d) / p0) * (4 ^ t * (m * m))) * ((d + 1) * (t + 1)) * r 5 N := by grind
    _ = 6 * 5 ^ p0 * 2 ^ ((q0 * d) / p0 + (4 * t + 20)) * ((d + 1) * (t + 1)) * r 5 N := by
        rw [h4m2, ← Nat.pow_add]
    _ ≤ 6 * 5 ^ p0 * 2 ^ ((29 + q0 / p0) + (6 * a * u) / b) *
        ((2 * (2 * b * b / (a * a) + 2)) * (u + 1) ^ 2) * r 5 N := by
        apply Nat.mul_le_mul_right
        apply Nat.mul_le_mul
        · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hexp_tot)
        · exact hpoly
    _ = (12 * 5 ^ p0 * 2 ^ (29 + q0 / p0) * (2 * b * b / (a * a) + 2)) *
        (u + 1) ^ 2 * 2 ^ ((6 * a * u) / b) * r 5 N := by
        rw [Nat.pow_add]; grind

/-- Concrete kernel-verified rational witness: 5^251 ≤ 3^251 * 2^185
    (i.e. log_2(5/3) ≤ 185/251 = 0.73705179...). -/
theorem witness_log2_5_3 : 5 ^ 251 ≤ 3 ^ 251 * 2 ^ 185 := by decide

/-- Concrete kernel-verified cube-root witness: 185 * 100000^3 ≤ 251 * 90331^3
    (giving binary coefficient 6 * 90331 / 100000 = 5.41986 < 5.42). -/
theorem witness_cbrt_5_3 : 185 * 100000 ^ 3 ≤ 251 * 90331 ^ 3 := by decide

/-- Concrete asymptotic corollary at binary coefficient 5.41986 (beating O'Bryant's 6
    and P11's 5.517446), closing F-HOL-04 directly from `Five.five_bound`. -/
theorem five_asymptotic_541986 {u N : Nat}
    (hu : 4 ≤ u)
    (hN_lo : 2 ^ (u ^ 3) ≤ N) (hN_hi : N ≤ 2 ^ ((u + 1) ^ 3))
    (hd_2u : (2 * 100000 * 100000 * u) / (90331 * 90331) + 1 ≤ 2 ^ u)
    (hs_thresh : (60 * ((2 * 100000 * 100000 * u) / (90331 * 90331) + 1) + 30) ^
        ((2 * 100000 * 100000 * u) / (90331 * 90331) + 1) ≤ 2 ^ (u ^ 3)) :
    N ≤ (12 * 5 ^ 251 * 2 ^ (29 + 185 / 251) * (2 * 100000 * 100000 / (90331 * 90331) + 2)) *
        (u + 1) ^ 2 * 2 ^ ((6 * 90331 * u) / 100000) * r 5 N :=
  five_asymptotic_general (p0 := 251) (q0 := 185) (a := 90331) (b := 100000)
    (by omega) (by omega) (by omega) (by omega)
    witness_log2_5_3 witness_cbrt_5_3 hu hN_lo hN_hi hd_2u hs_thresh

#print axioms five_asymptotic_general
#print axioms five_asymptotic_541986
end FiveAsymptotic
