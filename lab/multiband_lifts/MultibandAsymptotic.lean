import MultibandBound

/-!
# Explicit Asymptotic Behrend–Rankin Specialization for Multi-Band Lifts (k = 5, 6, 7, 8)

Closes the finite-to-asymptotic parameter optimization gap from `MultibandBounds`
(`MultibandBound.lean`), transferring the three exact finite cardinality inequalities:
  1. `three_band_five_bound` (density `17/28 = 51/84`, weight `(d+1)^2`)
  2. `two_band_seven_bound`  (density `31/48`, weight `d+1`)
  3. `two_band_eight_bound`  (density `31/48`, unconditional weight `1`)
directly into explicit all-`N` asymptotic lower bounds on `r 5 N`, `r 6 N`, `r 7 N`, and `r 8 N`
over `Nat`, for every `N` in the cube-root shell `2^(u^3) ≤ N ≤ 2^((u+1)^3)` above an explicit
threshold:
  - `three_band_five_asymptotic_537744`:  `C_5 = 6 * 89624 / 100000 = 5.37744 < 5.3775`
    (strictly beating `FiveTerms.tex` `5.419597` and `FiveAsymptotic.lean` `5.41986`!)
  - `three_band_six_asymptotic_537744`:   `C_6 = 5.37744 < 5.3775` directly on `r 6 N`
  - `two_band_seven_asymptotic_5145666`:  `C_7 = 6 * 857611 / 1000000 = 5.145666 < 5.1457`
  - `two_band_eight_asymptotic_5145666`:  `C_8 = 5.145666 < 5.1457` with `O(u+1) = O(L^(1/3))`
    prefactor (no `(d+1)` factor!).

Zero Mathlib, zero sorry, zero custom axioms, zero `native_decide`.
Author: Alexander Stephen Donahue (ORCID 0009-0006-8168-9648)
-/

namespace MultibandAsymptotic
open MultibandBounds

/-- Elementary Nat Bernoulli-style bound (shift by 1): `(s - d) * (s + 1)^d ≤ s * s^d`. -/
theorem bernoulli_step_one (s : Nat) : ∀ d : Nat, d ≤ s →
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
      have h4 : x * (s + 1) + d + 1 = s * (x + 1) := by
        rw [h3]; grind
      omega
    calc
      (s - (d + 1)) * (s + 1) ^ (d + 1)
          = ((s - (d + 1)) * (s + 1)) * (s + 1) ^ d := by rw [Nat.pow_succ]; ac_rfl
      _ ≤ (s * (s - d)) * (s + 1) ^ d := Nat.mul_le_mul_right _ hmul
      _ = s * ((s - d) * (s + 1) ^ d) := by ac_rfl
      _ ≤ s * (s * s ^ d) := Nat.mul_le_mul_left _ (ih hd)
      _ = s * s ^ (d + 1) := by rw [Nat.pow_succ]; ac_rfl

/-- Corollary: for `2 * d ≤ s`, `(s + 1)^d ≤ 2 * s^d`. -/
theorem pow_shift_one_le {s d : Nat} (h : 2 * d ≤ s) :
    (s + 1) ^ d ≤ 2 * s ^ d := by
  by_cases hs : s = 0
  · subst hs
    have hd : d = 0 := by omega
    subst hd; simp
  · have hpos : 0 < s := by omega
    have h1 : s ≤ 2 * (s - d) := by omega
    have h2 : s * (s + 1) ^ d ≤ s * (2 * s ^ d) := by
      calc
        s * (s + 1) ^ d ≤ (2 * (s - d)) * (s + 1) ^ d := Nat.mul_le_mul_right _ h1
        _ = 2 * ((s - d) * (s + 1) ^ d) := by ac_rfl
        _ ≤ 2 * (s * s ^ d) := Nat.mul_le_mul_left 2 (bernoulli_step_one s d (by omega))
        _ = s * (2 * s ^ d) := by ac_rfl
    exact Nat.le_of_mul_le_mul_left h2 hpos

/-- Elementary Nat Bernoulli-style bound (shift by 2): `(s - 2*d) * (s + 2)^d ≤ s * s^d`. -/
theorem bernoulli_step_two (s : Nat) : ∀ d : Nat, 2 * d ≤ s →
    (s - 2 * d) * (s + 2) ^ d ≤ s * s ^ d := by
  intro d
  induction d with
  | zero => intro _; simp
  | succ d ih =>
    intro h
    have hd : 2 * d ≤ s := by omega
    have hmul : (s - 2 * (d + 1)) * (s + 2) ≤ s * (s - 2 * d) := by
      let x := s - 2 * d - 2
      have h1 : s - 2 * (d + 1) = x := by omega
      have h2 : s - 2 * d = x + 2 := by omega
      have h3 : s = x + 2 * d + 2 := by omega
      rw [h1, h2]
      have h4 : x * (s + 2) + 4 * d + 4 = s * (x + 2) := by
        rw [h3]; grind
      omega
    calc
      (s - 2 * (d + 1)) * (s + 2) ^ (d + 1)
          = ((s - 2 * (d + 1)) * (s + 2)) * (s + 2) ^ d := by rw [Nat.pow_succ]; ac_rfl
      _ ≤ (s * (s - 2 * d)) * (s + 2) ^ d := Nat.mul_le_mul_right _ hmul
      _ = s * ((s - 2 * d) * (s + 2) ^ d) := by ac_rfl
      _ ≤ s * (s * s ^ d) := Nat.mul_le_mul_left _ (ih hd)
      _ = s * s ^ (d + 1) := by rw [Nat.pow_succ]; ac_rfl

/-- Corollary: for `4 * d ≤ s`, `(s + 2)^d ≤ 2 * s^d`. -/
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
        s * (s + 2) ^ d ≤ (2 * (s - 2 * d)) * (s + 2) ^ d := Nat.mul_le_mul_right _ h1
        _ = 2 * ((s - 2 * d) * (s + 2) ^ d) := by ac_rfl
        _ ≤ 2 * (s * s ^ d) := Nat.mul_le_mul_left 2 (bernoulli_step_two s d (by omega))
        _ = s * (2 * s ^ d) := by ac_rfl
    exact Nat.le_of_mul_le_mul_left h2 hpos

/-- Strict monotonicity of `Nat.pow` for positive exponent. -/
theorem lt_of_pow_lt_pow {x y d : Nat} (_hd : 0 < d) (h : x ^ d < y ^ d) : x < y := by
  apply Classical.byContradiction
  intro hge
  have hle : y ≤ x := Nat.le_of_not_gt hge
  have hp := Nat.pow_le_pow_left hle d
  omega

/-- Monotonicity of `Nat.pow` for positive exponent. -/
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
        calc
          y ^ (k + 1) * y ≤ y ^ (k + 1) * x := Nat.mul_le_mul_left _ (Nat.le_of_lt hlt)
          _ < x ^ (k + 1) * x := Nat.mul_lt_mul_of_pos_right (ih (by omega)) hx
  omega

/-- Downward bounded search for the largest `k ≤ M` satisfying a predicate. -/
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

/-- Choose an integer `s ≥ 4 * d` with `(A * s + 1)^d ≤ N ≤ 2 * (A * s)^d`
    whenever `(A * (4 * d + 1) + 1)^d ≤ N` and `1 ≤ A`. -/
theorem choose_linear_s {A N d : Nat} (hA : 1 ≤ A) (hd : 0 < d)
    (hN : (A * (4 * d + 1) + 1) ^ d ≤ N) :
    ∃ s : Nat, 0 < s ∧ 4 * d ≤ s ∧ (A * s + 1) ^ d ≤ N ∧ N ≤ 2 * (A * s) ^ d := by
  have h0 : (A * 0 + 1) ^ d ≤ N := by
    have : A * 0 + 1 ≤ A * (4 * d + 1) + 1 := by omega
    exact Nat.le_trans (Nat.pow_le_pow_left this d) hN
  obtain ⟨s, _, hPs, hmax⟩ := exists_max_le (fun k => (A * k + 1) ^ d ≤ N) N h0
  have hlt_next : N < (A * (s + 1) + 1) ^ d := by
    by_cases hsN : s + 1 ≤ N
    · have := hmax (s + 1) (by omega) hsN
      omega
    · have h1 : N < A * (s + 1) + 1 := by
        have : s + 1 ≤ A * (s + 1) := Nat.le_mul_of_pos_left (s + 1) hA
        omega
      have h2 : A * (s + 1) + 1 ≤ (A * (s + 1) + 1) ^ d := by
        calc
          A * (s + 1) + 1 = (A * (s + 1) + 1) ^ 1 := (Nat.pow_one _).symm
          _ ≤ (A * (s + 1) + 1) ^ d := Nat.pow_le_pow_right (by omega) hd
      omega
  have hs_ge : 4 * d + 1 ≤ s := by
    have hpow : (A * (4 * d + 1) + 1) ^ d < (A * (s + 1) + 1) ^ d :=
      Nat.lt_of_le_of_lt hN hlt_next
    have hlin := lt_of_pow_lt_pow hd hpow
    have hmul : A * (4 * d + 1) < A * (s + 1) := by omega
    have hlt : 4 * d + 1 < s + 1 := Nat.lt_of_mul_lt_mul_left hmul
    omega
  have hN_up : N ≤ 2 * (A * s) ^ d := by
    have hshift := pow_shift_two_le (s := s) (d := d) (by omega)
    have hstep : A * (s + 1) + 1 ≤ A * (s + 2) := by
      have : A * (s + 2) = A * (s + 1) + A := by grind
      omega
    calc
      N ≤ (A * (s + 1) + 1) ^ d := Nat.le_of_lt hlt_next
      _ ≤ (A * (s + 2)) ^ d := Nat.pow_le_pow_left hstep d
      _ = A ^ d * (s + 2) ^ d := Nat.mul_pow A (s + 2) d
      _ ≤ A ^ d * (2 * s ^ d) := Nat.mul_le_mul_left _ hshift
      _ = 2 * (A ^ d * s ^ d) := by ac_rfl
      _ = 2 * (A * s) ^ d := by rw [Nat.mul_pow]
  exact ⟨s, by omega, by omega, hPs, hN_up⟩

/-- Exact Nat bound for `(num/den)^d` from a rational witness `num^p0 ≤ den^p0 * 2^q0`. -/
theorem ratio_pow_bound {num den p0 q0 : Nat} (hnum : 0 < num) (hden : 0 < den)
    (hp0 : 0 < p0) (hw : num ^ p0 ≤ den ^ p0 * 2 ^ q0) (d : Nat) :
    num ^ d ≤ num ^ p0 * den ^ d * 2 ^ ((q0 * d) / p0) := by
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
    num ^ d = num ^ (p0 * k + rem) := by rw [← hd]
    _ = (num ^ p0) ^ k * num ^ rem := by rw [Nat.pow_add, Nat.pow_mul]
    _ ≤ (den ^ p0 * 2 ^ q0) ^ k * num ^ p0 :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hw k)
          (Nat.pow_le_pow_right hnum (Nat.le_of_lt hrem))
    _ = num ^ p0 * den ^ (p0 * k) * 2 ^ (q0 * k) := by
        rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]; ac_rfl
    _ ≤ num ^ p0 * den ^ d * 2 ^ ((q0 * d) / p0) := by
        apply Nat.mul_le_mul
        · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hden (by omega))
        · exact Nat.pow_le_pow_right (by omega) hqk

/-- Exact power-of-two identity for `m = 2^e` (`e ≥ 2`): `4^t * ((m + 3)/4)^t = m^t`. -/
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

/-- Key algebraic lemma: for any `u ≥ 4`, any base `Q` with `Q^d ≤ N ≤ 2^((u+1)^3)`,
    and parameters satisfying the rational cube-root relation, `m^t` dominates `d * Q^2`. -/
theorem inner_dominates_Q {u a b d t N Q : Nat}
    (hu : 4 ≤ u) (ha : 0 < a) (hab : a ≤ b) (h2a : b ≤ 2 * a)
    (ht : a * u ≤ b * t) (hd_lo : 2 * b * b * u ≤ a * a * d)
    (hd_2u : d ≤ 2 ^ u) (hN_hi : N ≤ 2 ^ ((u + 1) ^ 3))
    (hQN : Q ^ d ≤ N) :
    d * Q * Q ≤ (2 ^ (t + 10)) ^ t := by
  have hd_pos : 0 < d := by
    have : 0 < 2 * b * b * u := by
      have hb : 0 < b := by omega
      exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hb) hb) (by omega)
    by_cases h0 : d = 0
    · rw [h0, Nat.mul_zero] at hd_lo; omega
    · omega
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
  have hexp : d * u + 2 * (u + 1) ^ 3 ≤ d * ((t + 10) * t) := by
    have hcube : 2 * (u + 1) ^ 3 = 2 * u ^ 3 + 6 * u ^ 2 + 6 * u + 2 := by
      simp only [Nat.pow_succ, Nat.pow_zero]; grind
    have hrhs : d * ((t + 10) * t) = d * (t * t) + 10 * d * t := by grind
    rw [hcube, hrhs]; omega
  apply le_of_pow_le_pow hd_pos
  have hpow1 : (d * Q * Q) ^ d ≤ 2 ^ (d * u + 2 * (u + 1) ^ 3) := by
    have h1 : Q ^ d ≤ 2 ^ ((u + 1) ^ 3) := Nat.le_trans hQN hN_hi
    calc
      (d * Q * Q) ^ d
          = d ^ d * (Q ^ d * Q ^ d) := by rw [Nat.mul_pow, Nat.mul_pow]; ac_rfl
      _ ≤ (2 ^ u) ^ d * (2 ^ ((u + 1) ^ 3) * 2 ^ ((u + 1) ^ 3)) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left hd_2u d) (Nat.mul_le_mul h1 h1)
      _ = 2 ^ (u * d) * 2 ^ ((u + 1) ^ 3 + (u + 1) ^ 3) := by
          rw [← Nat.pow_mul, ← Nat.pow_add]
      _ = 2 ^ (d * u + 2 * (u + 1) ^ 3) := by
          rw [← Nat.pow_add]; congr 1; grind
  calc
    (d * Q * Q) ^ d
        ≤ 2 ^ (d * u + 2 * (u + 1) ^ 3) := hpow1
    _ ≤ 2 ^ (d * ((t + 10) * t)) := Nat.pow_le_pow_right (by omega) hexp
    _ = ((2 ^ (t + 10)) ^ t) ^ d := by
        rw [← Nat.pow_mul, ← Nat.pow_mul]; congr 1; grind

/-- Shared exponent-budget helper for Behrend–Rankin optimization. -/
private theorem exp_budget {p0 q0 a b u : Nat}
    (hp0 : 0 < p0) (ha : 0 < a) (hab : a ≤ b)
    (hcube : q0 * b ^ 3 ≤ p0 * a ^ 3) :
    let d := (2 * b * b * u) / (a * a) + 1
    let t := (a * u + b - 1) / b
    (q0 * d) / p0 + (4 * t + 20) ≤ (29 + q0 / p0) + (6 * a * u) / b := by
  intro d t
  have hb_pos : 0 < b := by omega
  have ht_hi : t ≤ (a * u) / b + 1 := by
    have h1 : a * u + b - 1 ≤ a * u + b := by omega
    have h2 : (a * u + b - 1) / b ≤ (a * u + b) / b := Nat.div_le_div_right h1
    rw [Nat.add_div_right _ hb_pos] at h2
    exact h2
  have hqd : (q0 * d) / p0 ≤ (2 * a * u) / b + q0 / p0 + 1 := by
    have hmain : q0 * ((2 * b * b * u) / (a * a)) * b ≤ p0 * (2 * a * u) := by
      have ha2 : 0 < a * a := Nat.mul_pos ha ha
      have hmul : a * a * (q0 * ((2 * b * b * u) / (a * a)) * b) ≤ a * a * (p0 * (2 * a * u)) := by
        calc
          a * a * (q0 * ((2 * b * b * u) / (a * a)) * b)
              = q0 * b * (a * a * ((2 * b * b * u) / (a * a))) := by grind
          _ ≤ q0 * b * (2 * b * b * u) :=
              Nat.mul_le_mul_left _ (Nat.mul_div_le (2 * b * b * u) (a * a))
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
  have h6div : (2 * a * u) / b + 4 * ((a * u) / b) ≤ (6 * a * u) / b := by
    apply (Nat.le_div_iff_mul_le hb_pos).mpr
    have h1 := Nat.div_mul_le_self (2 * a * u) b
    have h2 := Nat.div_mul_le_self (a * u) b
    calc
      ((2 * a * u) / b + 4 * ((a * u) / b)) * b
          = (2 * a * u) / b * b + 4 * ((a * u) / b * b) := by grind
      _ ≤ 2 * a * u + 4 * (a * u) := Nat.add_le_add h1 (Nat.mul_le_mul_left 4 h2)
      _ = 6 * a * u := by grind
  have h4t : 4 * t ≤ 4 * ((a * u) / b) + 4 := by omega
  omega

/-- Shared linear prefactor bounds for `d + 1` and `t + 1`. -/
private theorem dt_linear_bounds {a b u : Nat} (ha : 0 < a) (hab : a ≤ b) :
    let d := (2 * b * b * u) / (a * a) + 1
    let t := (a * u + b - 1) / b
    d + 1 ≤ (2 * b * b / (a * a) + 2) * (u + 1) ∧ t + 1 ≤ 2 * (u + 1) := by
  intro d t
  have hb_pos : 0 < b := by omega
  have ht_hi : t ≤ (a * u) / b + 1 := by
    have h1 : a * u + b - 1 ≤ a * u + b := by omega
    have h2 : (a * u + b - 1) / b ≤ (a * u + b) / b := Nat.div_le_div_right h1
    rw [Nat.add_div_right _ hb_pos] at h2
    exact h2
  have ht_le_2u1 : t + 1 ≤ 2 * (u + 1) := by
    have hdiv : (a * u) / b ≤ u := by
      apply Nat.div_le_of_le_mul
      exact Nat.mul_le_mul_right u hab
    omega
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
  exact ⟨hd_le_coeff, ht_le_2u1⟩

-- =========================================================================
-- 1. MASTER ASYMPTOTIC THEOREM FOR r_5(N) & r_6(N) (DENSITY 17/28)
-- =========================================================================

/-- Master parametric asymptotic lower bound for `r 5 N` directly from `three_band_five_bound`.
    For EVERY rational upper bound `(p0, q0, a, b)` on `(log_2(28/17))^(1/3)`:
      `28^p0 ≤ 17^p0 * 2^q0`, `q0 * b^3 ≤ p0 * a^3`, `a ≤ b ≤ 2*a`,
    and every `N` in `2^(u^3) ≤ N ≤ 2^((u+1)^3)` above the explicit threshold:
      `N ≤ K * (u + 1)^3 * 2^((6 * a * u) / b) * r 5 N`. -/
theorem three_band_five_asymptotic_general
    {p0 q0 a b u N : Nat}
    (hp0 : 0 < p0) (ha : 0 < a) (hab : a ≤ b) (h2a : b ≤ 2 * a)
    (hw : 28 ^ p0 ≤ 17 ^ p0 * 2 ^ q0)
    (hcube : q0 * b ^ 3 ≤ p0 * a ^ 3)
    (hu : 4 ≤ u)
    (hN_lo : 2 ^ (u ^ 3) ≤ N) (hN_hi : N ≤ 2 ^ ((u + 1) ^ 3))
    (hd_2u : (2 * b * b * u) / (a * a) + 1 ≤ 2 ^ u)
    (hs_thresh : (84 * (4 * ((2 * b * b * u) / (a * a) + 1) + 1) + 1) ^
        ((2 * b * b * u) / (a * a) + 1) ≤ 2 ^ (u ^ 3)) :
    N ≤ (24 * 28 ^ p0 * 2 ^ (29 + q0 / p0) * (2 * b * b / (a * a) + 2) ^ 2) *
        (u + 1) ^ 3 * 2 ^ ((6 * a * u) / b) * r 5 N := by
  let d := (2 * b * b * u) / (a * a) + 1
  let t := (a * u + b - 1) / b
  let e_m := t + 10
  let m := 2 ^ e_m
  have hd_pos : 0 < d := Nat.succ_pos _
  have hb_pos : 0 < b := by omega
  have ht_lo : a * u ≤ b * t := by
    have hdiv := Nat.div_add_mod (a * u + b - 1) b
    have hmod := Nat.mod_lt (a * u + b - 1) hb_pos
    change a * u ≤ b * ((a * u + b - 1) / b); omega
  have hd_lo : 2 * b * b * u ≤ a * a * d := by
    have ha2 : 0 < a * a := Nat.mul_pos ha ha
    have h1 := Nat.div_add_mod (2 * b * b * u) (a * a)
    have h2 := Nat.mod_lt (2 * b * b * u) ha2
    change 2 * b * b * u ≤ a * a * ((2 * b * b * u) / (a * a) + 1)
    rw [Nat.mul_add, Nat.mul_one]; omega
  have hthresh_N : (84 * (4 * d + 1) + 1) ^ d ≤ N := Nat.le_trans hs_thresh hN_lo
  obtain ⟨s, hs_pos, hs_ge, hs_le_N, hN_le_2s⟩ := choose_linear_s (A := 84) (by omega) hd_pos hthresh_N
  have he_m_ge : 2 ≤ e_m := Nat.le_add_left 2 (t + 8)
  have hm_gt1 : 1 < m := by
    change 1 < 2 ^ e_m
    have h1 : 2 ^ 1 < 2 ^ e_m := Nat.pow_lt_pow_right (by omega) (by omega)
    exact Nat.lt_of_le_of_lt (by decide : 1 ≤ 2 ^ 1) h1
  -- Apply MultibandBounds.three_band_five_bound!
  have hfb := three_band_five_bound s d m t N hs_pos hm_gt1 hs_le_N
  have hdom : d * (84 * s + 1) * (84 * s + 1) ≤ m ^ t :=
    inner_dominates_Q hu ha hab h2a ht_lo hd_lo hd_2u hN_hi hs_le_N
  have hmt_pos : 1 ≤ m ^ t := Nat.one_le_pow t m (by omega)
  have hthird : d * (84 * s + 1) * (84 * s + 1) + m ^ t + 1 ≤ 3 * m ^ t := by omega
  -- Shift-absorption: (51*s)^d ≤ 2 * (51*s - 3)^d
  have hshift51 : (51 * s) ^ d ≤ 2 * (51 * s - 3) ^ d := by
    have h17 : (17 * s) ^ d ≤ 2 * (17 * s - 1) ^ d := by
      have h1 : 17 * s = (17 * s - 1) + 1 := by omega
      rw [h1]
      exact pow_shift_one_le (s := 17 * s - 1) (d := d) (by omega)
    have heq1 : 51 * s = 3 * (17 * s) := by omega
    have heq2 : 51 * s - 3 = 3 * (17 * s - 1) := by omega
    rw [heq2, heq1, Nat.mul_pow 3 (17 * s) d, Nat.mul_pow 3 (17 * s - 1) d]
    calc
      3 ^ d * (17 * s) ^ d ≤ 3 ^ d * (2 * (17 * s - 1) ^ d) := Nat.mul_le_mul_left _ h17
      _ = 2 * (3 ^ d * (17 * s - 1) ^ d) := by ac_rfl
  -- Exact identity: 17^d * (84*s)^d = 28^d * (51*s)^d
  have h17_28 : 17 ^ d * (84 * s) ^ d = 28 ^ d * (51 * s) ^ d := by
    rw [← Nat.mul_pow, ← Nat.mul_pow]; congr 1; grind
  have h4m : 4 ^ t * ((m + 3) / 4) ^ t = m ^ t := pow2_inner_exact he_m_ge t
  -- Combine with three_band_five_bound!
  have hcore : 17 ^ d * (84 * s) ^ d * m ^ t ≤
      2 * 28 ^ d * 4 ^ t * (d + 1) * (d + 1) * (t * m * m + 1) * (3 * m ^ t) * r 5 N := by
    calc
      17 ^ d * (84 * s) ^ d * m ^ t
          = 28 ^ d * (51 * s) ^ d * m ^ t := by rw [h17_28]
      _ ≤ 28 ^ d * (2 * (51 * s - 3) ^ d) * m ^ t :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hshift51)
      _ = (2 * 28 ^ d * 4 ^ t) * ((51 * s - 3) ^ d * ((m + 3) / 4) ^ t) := by
          rw [← h4m]; grind
      _ ≤ (2 * 28 ^ d * 4 ^ t) *
          ((d + 1) * ((d + 1) * ((t * m * m + 1) *
            ((d * (84 * s + 1) * (84 * s + 1) + m ^ t + 1) * r 5 N)))) :=
          Nat.mul_le_mul_left _ hfb
      _ ≤ (2 * 28 ^ d * 4 ^ t) *
          ((d + 1) * ((d + 1) * ((t * m * m + 1) * ((3 * m ^ t) * r 5 N)))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
            (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hthird))))
      _ = 2 * 28 ^ d * 4 ^ t * (d + 1) * (d + 1) * (t * m * m + 1) * (3 * m ^ t) * r 5 N := by grind
  have hcore2 : 17 ^ d * (84 * s) ^ d ≤
      6 * 28 ^ d * 4 ^ t * (d + 1) * (d + 1) * (t * m * m + 1) * r 5 N := by
    have h1 : 17 ^ d * (84 * s) ^ d * m ^ t ≤
        (6 * 28 ^ d * 4 ^ t * (d + 1) * (d + 1) * (t * m * m + 1) * r 5 N) * m ^ t := by
      calc
        17 ^ d * (84 * s) ^ d * m ^ t
            ≤ 2 * 28 ^ d * 4 ^ t * (d + 1) * (d + 1) * (t * m * m + 1) * (3 * m ^ t) * r 5 N := hcore
        _ = (6 * 28 ^ d * 4 ^ t * (d + 1) * (d + 1) * (t * m * m + 1) * r 5 N) * m ^ t := by grind
    exact Nat.le_of_mul_le_mul_right h1 hmt_pos
  have h28d := ratio_pow_bound (num := 28) (den := 17) (by omega) (by omega) hp0 hw d
  have hcore3 : (84 * s) ^ d ≤
      6 * 28 ^ p0 * 2 ^ ((q0 * d) / p0) * 4 ^ t * (d + 1) * (d + 1) * (t * m * m + 1) * r 5 N := by
    have h17pos : 0 < 17 ^ d := Nat.pow_pos (by omega)
    have h1 : 17 ^ d * (84 * s) ^ d ≤
        17 ^ d * (6 * 28 ^ p0 * 2 ^ ((q0 * d) / p0) * 4 ^ t * (d + 1) * (d + 1) * (t * m * m + 1) * r 5 N) := by
      calc
        17 ^ d * (84 * s) ^ d
            ≤ 6 * 28 ^ d * 4 ^ t * (d + 1) * (d + 1) * (t * m * m + 1) * r 5 N := hcore2
        _ ≤ 6 * (28 ^ p0 * 17 ^ d * 2 ^ ((q0 * d) / p0)) *
            4 ^ t * (d + 1) * (d + 1) * (t * m * m + 1) * r 5 N := by
            have := Nat.mul_le_mul_left 6 h28d
            have := Nat.mul_le_mul_right (4 ^ t * (d + 1) * (d + 1) * (t * m * m + 1) * r 5 N) this
            simpa only [Nat.mul_assoc] using this
        _ = 17 ^ d * (6 * 28 ^ p0 * 2 ^ ((q0 * d) / p0) * 4 ^ t * (d + 1) * (d + 1) * (t * m * m + 1) * r 5 N) := by grind
    exact Nat.le_of_mul_le_mul_left h1 h17pos
  have h4m2 : 4 ^ t * (m * m) = 2 ^ (4 * t + 20) := by
    have h4 : 4 ^ t = 2 ^ (2 * t) := by
      have : (4 : Nat) = 2 ^ 2 := by decide
      rw [this, ← Nat.pow_mul]
    simp only [m, e_m, h4, ← Nat.pow_add]; congr 1; grind
  have htm2 : t * m * m + 1 ≤ (t + 1) * (m * m) := by
    have : 1 ≤ m * m := Nat.mul_pos (by omega) (by omega)
    have : (t + 1) * (m * m) = t * m * m + m * m := by grind
    omega
  obtain ⟨hd_le, ht_le⟩ := dt_linear_bounds (u := u) ha hab
  have hpoly : (d + 1) * (d + 1) * (t + 1) ≤ (2 * (2 * b * b / (a * a) + 2) ^ 2) * (u + 1) ^ 3 := by
    calc
      (d + 1) * (d + 1) * (t + 1)
          ≤ (((2 * b * b / (a * a) + 2) * (u + 1)) * ((2 * b * b / (a * a) + 2) * (u + 1))) * (2 * (u + 1)) :=
          Nat.mul_le_mul (Nat.mul_le_mul hd_le hd_le) ht_le
      _ = (2 * (2 * b * b / (a * a) + 2) ^ 2) * (u + 1) ^ 3 := by
          simp only [Nat.pow_succ, Nat.pow_zero]; grind
  have hexp_tot := exp_budget (u := u) hp0 ha hab hcube
  calc
    N ≤ 2 * (84 * s) ^ d := hN_le_2s
    _ ≤ 2 * (6 * 28 ^ p0 * 2 ^ ((q0 * d) / p0) * 4 ^ t * (d + 1) * (d + 1) * (t * m * m + 1) * r 5 N) :=
        Nat.mul_le_mul_left 2 hcore3
    _ ≤ 2 * (6 * 28 ^ p0 * 2 ^ ((q0 * d) / p0) * 4 ^ t * (d + 1) * (d + 1) * ((t + 1) * (m * m)) * r 5 N) := by
        have h1 := Nat.mul_le_mul_left (2 * (6 * 28 ^ p0 * 2 ^ ((q0 * d) / p0) * 4 ^ t * (d + 1) * (d + 1))) htm2
        have h2 := Nat.mul_le_mul_right (r 5 N) h1
        simpa only [Nat.mul_assoc] using h2
    _ = 12 * 28 ^ p0 * (2 ^ ((q0 * d) / p0) * (4 ^ t * (m * m))) * ((d + 1) * (d + 1) * (t + 1)) * r 5 N := by grind
    _ = 12 * 28 ^ p0 * 2 ^ ((q0 * d) / p0 + (4 * t + 20)) * ((d + 1) * (d + 1) * (t + 1)) * r 5 N := by
        rw [h4m2, ← Nat.pow_add]
    _ ≤ 12 * 28 ^ p0 * 2 ^ ((29 + q0 / p0) + (6 * a * u) / b) *
        ((2 * (2 * b * b / (a * a) + 2) ^ 2) * (u + 1) ^ 3) * r 5 N := by
        apply Nat.mul_le_mul_right
        apply Nat.mul_le_mul
        · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hexp_tot)
        · exact hpoly
    _ = (24 * 28 ^ p0 * 2 ^ (29 + q0 / p0) * (2 * b * b / (a * a) + 2) ^ 2) *
        (u + 1) ^ 3 * 2 ^ ((6 * a * u) / b) * r 5 N := by
        rw [Nat.pow_add]; grind

set_option exponentiation.threshold 512 in
/-- Kernel-verified rational witness: `28^382 ≤ 17^382 * 2^275` (`log_2(28/17) ≤ 275/382`). -/
theorem witness_log2_28_17 : 28 ^ 382 ≤ 17 ^ 382 * 2 ^ 275 := by decide

/-- Kernel-verified cube-root witness: `275 * 100000^3 ≤ 382 * 89624^3`
    (giving binary coefficient `6 * 89624 / 100000 = 5.37744 < 5.3775`). -/
theorem witness_cbrt_28_17 : 275 * 100000 ^ 3 ≤ 382 * 89624 ^ 3 := by decide

set_option exponentiation.threshold 512 in
/-- WORLD-RECORD ASYMPTOTIC THEOREM FOR `r 5 N`:
    Binary leading exponent `C_5 = 5.37744 < 5.3775` (strictly beating `FiveTerms.tex` `5.4196`
    and `FiveAsymptotic.lean` `5.41986`) directly on `MultibandBounds.r 5 N`. -/
theorem three_band_five_asymptotic_537744 {u N : Nat}
    (hu : 4 ≤ u)
    (hN_lo : 2 ^ (u ^ 3) ≤ N) (hN_hi : N ≤ 2 ^ ((u + 1) ^ 3))
    (hd_2u : (2 * 100000 * 100000 * u) / (89624 * 89624) + 1 ≤ 2 ^ u)
    (hs_thresh : (84 * (4 * ((2 * 100000 * 100000 * u) / (89624 * 89624) + 1) + 1) + 1) ^
        ((2 * 100000 * 100000 * u) / (89624 * 89624) + 1) ≤ 2 ^ (u ^ 3)) :
    N ≤ (24 * 28 ^ 382 * 2 ^ (29 + 275 / 382) * (2 * 100000 * 100000 / (89624 * 89624) + 2) ^ 2) *
        (u + 1) ^ 3 * 2 ^ ((6 * 89624 * u) / 100000) * r 5 N :=
  three_band_five_asymptotic_general (p0 := 382) (q0 := 275) (a := 89624) (b := 100000)
    (by omega) (by omega) (by omega) (by omega)
    witness_log2_28_17 witness_cbrt_28_17 hu hN_lo hN_hi hd_2u hs_thresh

set_option exponentiation.threshold 512 in
/-- WORLD-RECORD ASYMPTOTIC THEOREM FOR `r 6 N`:
    Binary leading exponent `C_6 = 5.37744 < 5.3775` directly on `MultibandBounds.r 6 N`. -/
theorem three_band_six_asymptotic_537744 {u N : Nat}
    (hu : 4 ≤ u)
    (hN_lo : 2 ^ (u ^ 3) ≤ N) (hN_hi : N ≤ 2 ^ ((u + 1) ^ 3))
    (hd_2u : (2 * 100000 * 100000 * u) / (89624 * 89624) + 1 ≤ 2 ^ u)
    (hs_thresh : (84 * (4 * ((2 * 100000 * 100000 * u) / (89624 * 89624) + 1) + 1) + 1) ^
        ((2 * 100000 * 100000 * u) / (89624 * 89624) + 1) ≤ 2 ^ (u ^ 3)) :
    N ≤ (24 * 28 ^ 382 * 2 ^ (29 + 275 / 382) * (2 * 100000 * 100000 / (89624 * 89624) + 2) ^ 2) *
        (u + 1) ^ 3 * 2 ^ ((6 * 89624 * u) / 100000) * r 6 N :=
  Nat.le_trans (three_band_five_asymptotic_537744 hu hN_lo hN_hi hd_2u hs_thresh)
    (Nat.mul_le_mul_left _ (r_mono_k (by omega) (by omega)))

-- =========================================================================
-- 2. MASTER ASYMPTOTIC THEOREMS FOR r_7(N) & r_8(N) (DENSITY 31/48)
-- =========================================================================

/-- Master parametric asymptotic lower bound for `r 7 N` directly from `two_band_seven_bound`. -/
theorem two_band_seven_asymptotic_general
    {p0 q0 a b u N : Nat}
    (hp0 : 0 < p0) (ha : 0 < a) (hab : a ≤ b) (h2a : b ≤ 2 * a)
    (hw : 48 ^ p0 ≤ 31 ^ p0 * 2 ^ q0)
    (hcube : q0 * b ^ 3 ≤ p0 * a ^ 3)
    (hu : 4 ≤ u)
    (hN_lo : 2 ^ (u ^ 3) ≤ N) (hN_hi : N ≤ 2 ^ ((u + 1) ^ 3))
    (hd_2u : (2 * b * b * u) / (a * a) + 1 ≤ 2 ^ u)
    (hs_thresh : (48 * (4 * ((2 * b * b * u) / (a * a) + 1) + 1) + 1) ^
        ((2 * b * b * u) / (a * a) + 1) ≤ 2 ^ (u ^ 3)) :
    N ≤ (24 * 48 ^ p0 * 2 ^ (29 + q0 / p0) * (2 * b * b / (a * a) + 2)) *
        (u + 1) ^ 2 * 2 ^ ((6 * a * u) / b) * r 7 N := by
  let d := (2 * b * b * u) / (a * a) + 1
  let t := (a * u + b - 1) / b
  let e_m := t + 10
  let m := 2 ^ e_m
  have hd_pos : 0 < d := Nat.succ_pos _
  have hb_pos : 0 < b := by omega
  have ht_lo : a * u ≤ b * t := by
    have hdiv := Nat.div_add_mod (a * u + b - 1) b
    have hmod := Nat.mod_lt (a * u + b - 1) hb_pos
    change a * u ≤ b * ((a * u + b - 1) / b); omega
  have hd_lo : 2 * b * b * u ≤ a * a * d := by
    have ha2 : 0 < a * a := Nat.mul_pos ha ha
    have h1 := Nat.div_add_mod (2 * b * b * u) (a * a)
    have h2 := Nat.mod_lt (2 * b * b * u) ha2
    change 2 * b * b * u ≤ a * a * ((2 * b * b * u) / (a * a) + 1)
    rw [Nat.mul_add, Nat.mul_one]; omega
  have hthresh_N : (48 * (4 * d + 1) + 1) ^ d ≤ N := Nat.le_trans hs_thresh hN_lo
  obtain ⟨s, hs_pos, hs_ge, hs_le_N, hN_le_2s⟩ := choose_linear_s (A := 48) (by omega) hd_pos hthresh_N
  have he_m_ge : 2 ≤ e_m := Nat.le_add_left 2 (t + 8)
  have hm_gt1 : 1 < m := by
    change 1 < 2 ^ e_m
    have h1 : 2 ^ 1 < 2 ^ e_m := Nat.pow_lt_pow_right (by omega) (by omega)
    exact Nat.lt_of_le_of_lt (by decide : 1 ≤ 2 ^ 1) h1
  have hfb := two_band_seven_bound s d m t N hs_pos hm_gt1 hs_le_N
  have hdom : d * (48 * s + 1) * (48 * s + 1) ≤ m ^ t :=
    inner_dominates_Q hu ha hab h2a ht_lo hd_lo hd_2u hN_hi hs_le_N
  have hmt_pos : 1 ≤ m ^ t := Nat.one_le_pow t m (by omega)
  have hthird : d * (48 * s + 1) * (48 * s + 1) + m ^ t + 1 ≤ 3 * m ^ t := by omega
  have hshift31 : (31 * s) ^ d ≤ 2 * (31 * s - 2) ^ d := by
    have h1 : 31 * s = (31 * s - 2) + 2 := by omega
    rw [h1]
    exact pow_shift_two_le (s := 31 * s - 2) (d := d) (by omega)
  have h31_48 : 31 ^ d * (48 * s) ^ d = 48 ^ d * (31 * s) ^ d := by
    rw [← Nat.mul_pow, ← Nat.mul_pow]; congr 1; grind
  have h4m : 4 ^ t * ((m + 3) / 4) ^ t = m ^ t := pow2_inner_exact he_m_ge t
  have hcore : 31 ^ d * (48 * s) ^ d * m ^ t ≤
      2 * 48 ^ d * 4 ^ t * (d + 1) * (t * m * m + 1) * (3 * m ^ t) * r 7 N := by
    calc
      31 ^ d * (48 * s) ^ d * m ^ t
          = 48 ^ d * (31 * s) ^ d * m ^ t := by rw [h31_48]
      _ ≤ 48 ^ d * (2 * (31 * s - 2) ^ d) * m ^ t :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hshift31)
      _ = (2 * 48 ^ d * 4 ^ t) * ((31 * s - 2) ^ d * ((m + 3) / 4) ^ t) := by
          rw [← h4m]; grind
      _ ≤ (2 * 48 ^ d * 4 ^ t) *
          ((d + 1) * ((t * m * m + 1) *
            ((d * (48 * s + 1) * (48 * s + 1) + m ^ t + 1) * r 7 N))) :=
          Nat.mul_le_mul_left _ hfb
      _ ≤ (2 * 48 ^ d * 4 ^ t) *
          ((d + 1) * ((t * m * m + 1) * ((3 * m ^ t) * r 7 N))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
            (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hthird)))
      _ = 2 * 48 ^ d * 4 ^ t * (d + 1) * (t * m * m + 1) * (3 * m ^ t) * r 7 N := by grind
  have hcore2 : 31 ^ d * (48 * s) ^ d ≤
      6 * 48 ^ d * 4 ^ t * (d + 1) * (t * m * m + 1) * r 7 N := by
    have h1 : 31 ^ d * (48 * s) ^ d * m ^ t ≤
        (6 * 48 ^ d * 4 ^ t * (d + 1) * (t * m * m + 1) * r 7 N) * m ^ t := by
      calc
        31 ^ d * (48 * s) ^ d * m ^ t
            ≤ 2 * 48 ^ d * 4 ^ t * (d + 1) * (t * m * m + 1) * (3 * m ^ t) * r 7 N := hcore
        _ = (6 * 48 ^ d * 4 ^ t * (d + 1) * (t * m * m + 1) * r 7 N) * m ^ t := by grind
    exact Nat.le_of_mul_le_mul_right h1 hmt_pos
  have h48d := ratio_pow_bound (num := 48) (den := 31) (by omega) (by omega) hp0 hw d
  have hcore3 : (48 * s) ^ d ≤
      6 * 48 ^ p0 * 2 ^ ((q0 * d) / p0) * 4 ^ t * (d + 1) * (t * m * m + 1) * r 7 N := by
    have h31pos : 0 < 31 ^ d := Nat.pow_pos (by omega)
    have h1 : 31 ^ d * (48 * s) ^ d ≤
        31 ^ d * (6 * 48 ^ p0 * 2 ^ ((q0 * d) / p0) * 4 ^ t * (d + 1) * (t * m * m + 1) * r 7 N) := by
      calc
        31 ^ d * (48 * s) ^ d
            ≤ 6 * 48 ^ d * 4 ^ t * (d + 1) * (t * m * m + 1) * r 7 N := hcore2
        _ ≤ 6 * (48 ^ p0 * 31 ^ d * 2 ^ ((q0 * d) / p0)) *
            4 ^ t * (d + 1) * (t * m * m + 1) * r 7 N := by
            have := Nat.mul_le_mul_left 6 h48d
            have := Nat.mul_le_mul_right (4 ^ t * (d + 1) * (t * m * m + 1) * r 7 N) this
            simpa only [Nat.mul_assoc] using this
        _ = 31 ^ d * (6 * 48 ^ p0 * 2 ^ ((q0 * d) / p0) * 4 ^ t * (d + 1) * (t * m * m + 1) * r 7 N) := by grind
    exact Nat.le_of_mul_le_mul_left h1 h31pos
  have h4m2 : 4 ^ t * (m * m) = 2 ^ (4 * t + 20) := by
    have h4 : 4 ^ t = 2 ^ (2 * t) := by
      have : (4 : Nat) = 2 ^ 2 := by decide
      rw [this, ← Nat.pow_mul]
    simp only [m, e_m, h4, ← Nat.pow_add]; congr 1; grind
  have htm2 : t * m * m + 1 ≤ (t + 1) * (m * m) := by
    have : 1 ≤ m * m := Nat.mul_pos (by omega) (by omega)
    have : (t + 1) * (m * m) = t * m * m + m * m := by grind
    omega
  obtain ⟨hd_le, ht_le⟩ := dt_linear_bounds (u := u) ha hab
  have hpoly : (d + 1) * (t + 1) ≤ (2 * (2 * b * b / (a * a) + 2)) * (u + 1) ^ 2 := by
    calc
      (d + 1) * (t + 1)
          ≤ ((2 * b * b / (a * a) + 2) * (u + 1)) * (2 * (u + 1)) := Nat.mul_le_mul hd_le ht_le
      _ = (2 * (2 * b * b / (a * a) + 2)) * (u + 1) ^ 2 := by
          simp only [Nat.pow_succ, Nat.pow_zero]; grind
  have hexp_tot := exp_budget (u := u) hp0 ha hab hcube
  calc
    N ≤ 2 * (48 * s) ^ d := hN_le_2s
    _ ≤ 2 * (6 * 48 ^ p0 * 2 ^ ((q0 * d) / p0) * 4 ^ t * (d + 1) * (t * m * m + 1) * r 7 N) :=
        Nat.mul_le_mul_left 2 hcore3
    _ ≤ 2 * (6 * 48 ^ p0 * 2 ^ ((q0 * d) / p0) * 4 ^ t * (d + 1) * ((t + 1) * (m * m)) * r 7 N) := by
        have h1 := Nat.mul_le_mul_left (2 * (6 * 48 ^ p0 * 2 ^ ((q0 * d) / p0) * 4 ^ t * (d + 1))) htm2
        have h2 := Nat.mul_le_mul_right (r 7 N) h1
        simpa only [Nat.mul_assoc] using h2
    _ = 12 * 48 ^ p0 * (2 ^ ((q0 * d) / p0) * (4 ^ t * (m * m))) * ((d + 1) * (t + 1)) * r 7 N := by grind
    _ = 12 * 48 ^ p0 * 2 ^ ((q0 * d) / p0 + (4 * t + 20)) * ((d + 1) * (t + 1)) * r 7 N := by
        rw [h4m2, ← Nat.pow_add]
    _ ≤ 12 * 48 ^ p0 * 2 ^ ((29 + q0 / p0) + (6 * a * u) / b) *
        ((2 * (2 * b * b / (a * a) + 2)) * (u + 1) ^ 2) * r 7 N := by
        apply Nat.mul_le_mul_right
        apply Nat.mul_le_mul
        · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hexp_tot)
        · exact hpoly
    _ = (24 * 48 ^ p0 * 2 ^ (29 + q0 / p0) * (2 * b * b / (a * a) + 2)) *
        (u + 1) ^ 2 * 2 ^ ((6 * a * u) / b) * r 7 N := by
        rw [Nat.pow_add]; grind

/-- Master parametric asymptotic lower bound for `r 8 N` directly from `two_band_eight_bound`
    (with NO `(d+1)` factor, giving strictly linear `(u + 1)` prefactor!). -/
theorem two_band_eight_asymptotic_general
    {p0 q0 a b u N : Nat}
    (hp0 : 0 < p0) (ha : 0 < a) (hab : a ≤ b) (h2a : b ≤ 2 * a)
    (hw : 48 ^ p0 ≤ 31 ^ p0 * 2 ^ q0)
    (hcube : q0 * b ^ 3 ≤ p0 * a ^ 3)
    (hu : 4 ≤ u)
    (hN_lo : 2 ^ (u ^ 3) ≤ N) (hN_hi : N ≤ 2 ^ ((u + 1) ^ 3))
    (hd_2u : (2 * b * b * u) / (a * a) + 1 ≤ 2 ^ u)
    (hs_thresh : (48 * (4 * ((2 * b * b * u) / (a * a) + 1) + 1) + 1) ^
        ((2 * b * b * u) / (a * a) + 1) ≤ 2 ^ (u ^ 3)) :
    N ≤ (24 * 48 ^ p0 * 2 ^ (29 + q0 / p0)) *
        (u + 1) * 2 ^ ((6 * a * u) / b) * r 8 N := by
  let d := (2 * b * b * u) / (a * a) + 1
  let t := (a * u + b - 1) / b
  let e_m := t + 10
  let m := 2 ^ e_m
  have hd_pos : 0 < d := Nat.succ_pos _
  have hb_pos : 0 < b := by omega
  have ht_lo : a * u ≤ b * t := by
    have hdiv := Nat.div_add_mod (a * u + b - 1) b
    have hmod := Nat.mod_lt (a * u + b - 1) hb_pos
    change a * u ≤ b * ((a * u + b - 1) / b); omega
  have hd_lo : 2 * b * b * u ≤ a * a * d := by
    have ha2 : 0 < a * a := Nat.mul_pos ha ha
    have h1 := Nat.div_add_mod (2 * b * b * u) (a * a)
    have h2 := Nat.mod_lt (2 * b * b * u) ha2
    change 2 * b * b * u ≤ a * a * ((2 * b * b * u) / (a * a) + 1)
    rw [Nat.mul_add, Nat.mul_one]; omega
  have hthresh_N : (48 * (4 * d + 1) + 1) ^ d ≤ N := Nat.le_trans hs_thresh hN_lo
  obtain ⟨s, hs_pos, hs_ge, hs_le_N, hN_le_2s⟩ := choose_linear_s (A := 48) (by omega) hd_pos hthresh_N
  have he_m_ge : 2 ≤ e_m := Nat.le_add_left 2 (t + 8)
  have hm_gt1 : 1 < m := by
    change 1 < 2 ^ e_m
    have h1 : 2 ^ 1 < 2 ^ e_m := Nat.pow_lt_pow_right (by omega) (by omega)
    exact Nat.lt_of_le_of_lt (by decide : 1 ≤ 2 ^ 1) h1
  have hfb := two_band_eight_bound s d m t N hs_pos hm_gt1 hs_le_N
  have hdom : d * (48 * s + 1) * (48 * s + 1) ≤ m ^ t :=
    inner_dominates_Q hu ha hab h2a ht_lo hd_lo hd_2u hN_hi hs_le_N
  have hmt_pos : 1 ≤ m ^ t := Nat.one_le_pow t m (by omega)
  have hthird : d * (48 * s + 1) * (48 * s + 1) + m ^ t + 1 ≤ 3 * m ^ t := by omega
  have hshift31 : (31 * s) ^ d ≤ 2 * (31 * s - 2) ^ d := by
    have h1 : 31 * s = (31 * s - 2) + 2 := by omega
    rw [h1]
    exact pow_shift_two_le (s := 31 * s - 2) (d := d) (by omega)
  have h31_48 : 31 ^ d * (48 * s) ^ d = 48 ^ d * (31 * s) ^ d := by
    rw [← Nat.mul_pow, ← Nat.mul_pow]; congr 1; grind
  have h4m : 4 ^ t * ((m + 3) / 4) ^ t = m ^ t := pow2_inner_exact he_m_ge t
  have hcore : 31 ^ d * (48 * s) ^ d * m ^ t ≤
      2 * 48 ^ d * 4 ^ t * (t * m * m + 1) * (3 * m ^ t) * r 8 N := by
    calc
      31 ^ d * (48 * s) ^ d * m ^ t
          = 48 ^ d * (31 * s) ^ d * m ^ t := by rw [h31_48]
      _ ≤ 48 ^ d * (2 * (31 * s - 2) ^ d) * m ^ t :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hshift31)
      _ = (2 * 48 ^ d * 4 ^ t) * ((31 * s - 2) ^ d * ((m + 3) / 4) ^ t) := by
          rw [← h4m]; grind
      _ ≤ (2 * 48 ^ d * 4 ^ t) *
          ((t * m * m + 1) * ((d * (48 * s + 1) * (48 * s + 1) + m ^ t + 1) * r 8 N)) :=
          Nat.mul_le_mul_left _ hfb
      _ ≤ (2 * 48 ^ d * 4 ^ t) * ((t * m * m + 1) * ((3 * m ^ t) * r 8 N)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hthird))
      _ = 2 * 48 ^ d * 4 ^ t * (t * m * m + 1) * (3 * m ^ t) * r 8 N := by grind
  have hcore2 : 31 ^ d * (48 * s) ^ d ≤
      6 * 48 ^ d * 4 ^ t * (t * m * m + 1) * r 8 N := by
    have h1 : 31 ^ d * (48 * s) ^ d * m ^ t ≤
        (6 * 48 ^ d * 4 ^ t * (t * m * m + 1) * r 8 N) * m ^ t := by
      calc
        31 ^ d * (48 * s) ^ d * m ^ t
            ≤ 2 * 48 ^ d * 4 ^ t * (t * m * m + 1) * (3 * m ^ t) * r 8 N := hcore
        _ = (6 * 48 ^ d * 4 ^ t * (t * m * m + 1) * r 8 N) * m ^ t := by grind
    exact Nat.le_of_mul_le_mul_right h1 hmt_pos
  have h48d := ratio_pow_bound (num := 48) (den := 31) (by omega) (by omega) hp0 hw d
  have hcore3 : (48 * s) ^ d ≤
      6 * 48 ^ p0 * 2 ^ ((q0 * d) / p0) * 4 ^ t * (t * m * m + 1) * r 8 N := by
    have h31pos : 0 < 31 ^ d := Nat.pow_pos (by omega)
    have h1 : 31 ^ d * (48 * s) ^ d ≤
        31 ^ d * (6 * 48 ^ p0 * 2 ^ ((q0 * d) / p0) * 4 ^ t * (t * m * m + 1) * r 8 N) := by
      calc
        31 ^ d * (48 * s) ^ d
            ≤ 6 * 48 ^ d * 4 ^ t * (t * m * m + 1) * r 8 N := hcore2
        _ ≤ 6 * (48 ^ p0 * 31 ^ d * 2 ^ ((q0 * d) / p0)) * 4 ^ t * (t * m * m + 1) * r 8 N := by
            have := Nat.mul_le_mul_left 6 h48d
            have := Nat.mul_le_mul_right (4 ^ t * (t * m * m + 1) * r 8 N) this
            simpa only [Nat.mul_assoc] using this
        _ = 31 ^ d * (6 * 48 ^ p0 * 2 ^ ((q0 * d) / p0) * 4 ^ t * (t * m * m + 1) * r 8 N) := by grind
    exact Nat.le_of_mul_le_mul_left h1 h31pos
  have h4m2 : 4 ^ t * (m * m) = 2 ^ (4 * t + 20) := by
    have h4 : 4 ^ t = 2 ^ (2 * t) := by
      have : (4 : Nat) = 2 ^ 2 := by decide
      rw [this, ← Nat.pow_mul]
    simp only [m, e_m, h4, ← Nat.pow_add]; congr 1; grind
  have htm2 : t * m * m + 1 ≤ (t + 1) * (m * m) := by
    have : 1 ≤ m * m := Nat.mul_pos (by omega) (by omega)
    have : (t + 1) * (m * m) = t * m * m + m * m := by grind
    omega
  obtain ⟨_, ht_le⟩ := dt_linear_bounds (u := u) ha hab
  have hexp_tot := exp_budget (u := u) hp0 ha hab hcube
  calc
    N ≤ 2 * (48 * s) ^ d := hN_le_2s
    _ ≤ 2 * (6 * 48 ^ p0 * 2 ^ ((q0 * d) / p0) * 4 ^ t * (t * m * m + 1) * r 8 N) :=
        Nat.mul_le_mul_left 2 hcore3
    _ ≤ 2 * (6 * 48 ^ p0 * 2 ^ ((q0 * d) / p0) * 4 ^ t * ((t + 1) * (m * m)) * r 8 N) := by
        have h1 := Nat.mul_le_mul_left (2 * (6 * 48 ^ p0 * 2 ^ ((q0 * d) / p0) * 4 ^ t)) htm2
        have h2 := Nat.mul_le_mul_right (r 8 N) h1
        simpa only [Nat.mul_assoc] using h2
    _ = 12 * 48 ^ p0 * (2 ^ ((q0 * d) / p0) * (4 ^ t * (m * m))) * (t + 1) * r 8 N := by grind
    _ = 12 * 48 ^ p0 * 2 ^ ((q0 * d) / p0 + (4 * t + 20)) * (t + 1) * r 8 N := by
        rw [h4m2, ← Nat.pow_add]
    _ ≤ 12 * 48 ^ p0 * 2 ^ ((29 + q0 / p0) + (6 * a * u) / b) * (2 * (u + 1)) * r 8 N := by
        apply Nat.mul_le_mul_right
        apply Nat.mul_le_mul
        · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hexp_tot)
        · exact ht_le
    _ = (24 * 48 ^ p0 * 2 ^ (29 + q0 / p0)) * (u + 1) * 2 ^ ((6 * a * u) / b) * r 8 N := by
        rw [Nat.pow_add]; grind

/-- Kernel-verified rational witness: `48^65 ≤ 31^65 * 2^41` (`log_2(48/31) ≤ 41/65`). -/
theorem witness_log2_48_31 : 48 ^ 65 ≤ 31 ^ 65 * 2 ^ 41 := by decide

/-- Kernel-verified cube-root witness: `41 * 1000000^3 ≤ 65 * 857611^3`
    (giving binary coefficient `6 * 857611 / 1000000 = 5.145666 < 5.1457`). -/
theorem witness_cbrt_48_31 : 41 * 1000000 ^ 3 ≤ 65 * 857611 ^ 3 := by decide

/-- WORLD-RECORD ASYMPTOTIC THEOREM FOR `r 7 N`:
    Binary leading exponent `C_7 = 5.145666 < 5.1457` directly on `MultibandBounds.r 7 N`. -/
theorem two_band_seven_asymptotic_5145666 {u N : Nat}
    (hu : 4 ≤ u)
    (hN_lo : 2 ^ (u ^ 3) ≤ N) (hN_hi : N ≤ 2 ^ ((u + 1) ^ 3))
    (hd_2u : (2 * 1000000 * 1000000 * u) / (857611 * 857611) + 1 ≤ 2 ^ u)
    (hs_thresh : (48 * (4 * ((2 * 1000000 * 1000000 * u) / (857611 * 857611) + 1) + 1) + 1) ^
        ((2 * 1000000 * 1000000 * u) / (857611 * 857611) + 1) ≤ 2 ^ (u ^ 3)) :
    N ≤ (24 * 48 ^ 65 * 2 ^ (29 + 41 / 65) * (2 * 1000000 * 1000000 / (857611 * 857611) + 2)) *
        (u + 1) ^ 2 * 2 ^ ((6 * 857611 * u) / 1000000) * r 7 N :=
  two_band_seven_asymptotic_general (p0 := 65) (q0 := 41) (a := 857611) (b := 1000000)
    (by omega) (by omega) (by omega) (by omega)
    witness_log2_48_31 witness_cbrt_48_31 hu hN_lo hN_hi hd_2u hs_thresh

/-- WORLD-RECORD ASYMPTOTIC THEOREM FOR `r 8 N` (UNCONDITIONAL, ZERO WEIGHT FACTOR):
    Binary leading exponent `C_8 = 5.145666 < 5.1457` with linear `(u + 1) = O(L^(1/3))`
    prefactor directly on `MultibandBounds.r 8 N`. -/
theorem two_band_eight_asymptotic_5145666 {u N : Nat}
    (hu : 4 ≤ u)
    (hN_lo : 2 ^ (u ^ 3) ≤ N) (hN_hi : N ≤ 2 ^ ((u + 1) ^ 3))
    (hd_2u : (2 * 1000000 * 1000000 * u) / (857611 * 857611) + 1 ≤ 2 ^ u)
    (hs_thresh : (48 * (4 * ((2 * 1000000 * 1000000 * u) / (857611 * 857611) + 1) + 1) + 1) ^
        ((2 * 1000000 * 1000000 * u) / (857611 * 857611) + 1) ≤ 2 ^ (u ^ 3)) :
    N ≤ (24 * 48 ^ 65 * 2 ^ (29 + 41 / 65)) *
        (u + 1) * 2 ^ ((6 * 857611 * u) / 1000000) * r 8 N :=
  two_band_eight_asymptotic_general (p0 := 65) (q0 := 41) (a := 857611) (b := 1000000)
    (by omega) (by omega) (by omega) (by omega)
    witness_log2_48_31 witness_cbrt_48_31 hu hN_lo hN_hi hd_2u hs_thresh

#print axioms three_band_five_asymptotic_general
#print axioms three_band_five_asymptotic_537744
#print axioms three_band_six_asymptotic_537744
#print axioms two_band_seven_asymptotic_general
#print axioms two_band_seven_asymptotic_5145666
#print axioms two_band_eight_asymptotic_general
#print axioms two_band_eight_asymptotic_5145666

end MultibandAsymptotic
