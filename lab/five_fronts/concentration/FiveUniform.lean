import FiveAsymptotic

/-!
# Uniform shell bound for five-term progression-free sets

The input is the Atlas proof of Five.five_bound and the downstream elementary
rounding estimates in FiveAsymptotic. The argument below replaces the old
factor 5^p0 by 2. Thus p0 can grow with the shell index, at fixed cost.
The proof of uniform_parametric adapts the algebra of five_asymptotic_general
(Atlas 90a4e8de, lab/scale_stability/FiveAsymptotic.lean).
-/

namespace FiveUniform
open Five Interval FiveAsymptotic

/-- A rational logarithm witness incurs less than one binary digit of loss,
    independently of the denominator. -/
theorem uniform_log {p q : Nat} (hp : 0 < p) (hw : 5 ^ p ≤ 3 ^ p * 2 ^ q) (d : Nat) :
    5 ^ d ≤ 2 * 3 ^ d * 2 ^ ((q * d) / p) := by
  have hdiv : q * d ≤ ((q * d) / p + 1) * p := by
    have h := Nat.div_add_mod (q * d) p
    have hm := Nat.mod_lt (q * d) hp
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm _ p]
    omega
  apply le_of_pow_le_pow hp
  calc
    (5 ^ d) ^ p = (5 ^ p) ^ d := by rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm]
    _ ≤ (3 ^ p * 2 ^ q) ^ d := Nat.pow_le_pow_left hw d
    _ = (3 ^ d) ^ p * 2 ^ (q * d) := by
      rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm d p]
    _ ≤ (3 ^ d) ^ p * 2 ^ (((q * d) / p + 1) * p) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hdiv)
    _ = (2 * 3 ^ d * 2 ^ ((q * d) / p)) ^ p := by
      rw [Nat.pow_mul, Nat.pow_succ, ← Nat.mul_pow]
      congr 1
      ac_rfl

/-- The Atlas parametric estimate with a denominator-independent prefactor. -/
theorem uniform_parametric
    {p0 q0 a b u N : Nat}
    (hp0 : 0 < p0) (ha : 0 < a) (hab : a ≤ b) (h2a : b ≤ 2 * a)
    (hw : 5 ^ p0 ≤ 3 ^ p0 * 2 ^ q0)
    (hcube : q0 * b ^ 3 ≤ p0 * a ^ 3)
    (hu : 4 ≤ u)
    (hN_lo : 2 ^ (u ^ 3) ≤ N) (hN_hi : N ≤ 2 ^ ((u + 1) ^ 3))
    (hd_2u : (2 * b * b * u) / (a * a) + 1 ≤ 2 ^ u)
    (hs_thresh : (60 * ((2 * b * b * u) / (a * a) + 1) + 30) ^ ((2 * b * b * u) / (a * a) + 1) ≤ 2 ^ (u ^ 3)) :
    N ≤ (12 * 2 * 2 ^ (29 + q0 / p0) * (2 * b * b / (a * a) + 2)) *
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
  -- Bound 5^d using uniform_log and cancel 3^d > 0!
  have h5d := uniform_log hp0 hw d
  have hcore3 : (15 * s) ^ d ≤
      3 * 2 * 2 ^ ((q0 * d) / p0) * 4 ^ t * (d + 1) * (t * m * m + 1) * r 5 N := by
    have h3pos : 0 < 3 ^ d := Nat.pow_pos (by omega)
    have h1 : 3 ^ d * (15 * s) ^ d ≤
        3 ^ d * (3 * 2 * 2 ^ ((q0 * d) / p0) * 4 ^ t * (d + 1) * (t * m * m + 1) * r 5 N) := by
      calc
        3 ^ d * (15 * s) ^ d
            ≤ 3 * 5 ^ d * 4 ^ t * (d + 1) * (t * m * m + 1) * r 5 N := hcore2
        _ ≤ 3 * (2 * 3 ^ d * 2 ^ ((q0 * d) / p0)) * 4 ^ t * (d + 1) * (t * m * m + 1) * r 5 N := by
            have := Nat.mul_le_mul_left 3 h5d
            have := Nat.mul_le_mul_right (4 ^ t * (d + 1) * (t * m * m + 1) * r 5 N) this
            simpa only [Nat.mul_assoc] using this
        _ = 3 ^ d * (3 * 2 * 2 ^ ((q0 * d) / p0) * 4 ^ t * (d + 1) * (t * m * m + 1) * r 5 N) := by grind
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
    _ ≤ 2 * (3 * 2 * 2 ^ ((q0 * d) / p0) * 4 ^ t * (d + 1) * (t * m * m + 1) * r 5 N) :=
        Nat.mul_le_mul_left 2 hcore3
    _ ≤ 2 * (3 * 2 * 2 ^ ((q0 * d) / p0) * 4 ^ t * (d + 1) * ((t + 1) * (m * m)) * r 5 N) := by
        have h1 := Nat.mul_le_mul_left (2 * (3 * 2 * 2 ^ ((q0 * d) / p0) * 4 ^ t * (d + 1))) htm2
        have h2 := Nat.mul_le_mul_right (r 5 N) h1
        simpa only [Nat.mul_assoc] using h2
    _ = 6 * 2 * (2 ^ ((q0 * d) / p0) * (4 ^ t * (m * m))) * ((d + 1) * (t + 1)) * r 5 N := by grind
    _ = 6 * 2 * 2 ^ ((q0 * d) / p0 + (4 * t + 20)) * ((d + 1) * (t + 1)) * r 5 N := by
        rw [h4m2, ← Nat.pow_add]
    _ ≤ 6 * 2 * 2 ^ ((29 + q0 / p0) + (6 * a * u) / b) *
        ((2 * (2 * b * b / (a * a) + 2)) * (u + 1) ^ 2) * r 5 N := by
        apply Nat.mul_le_mul_right
        apply Nat.mul_le_mul
        · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hexp_tot)
        · exact hpoly
    _ = (12 * 2 * 2 ^ (29 + q0 / p0) * (2 * b * b / (a * a) + 2)) *
        (u + 1) ^ 2 * 2 ^ ((6 * a * u) / b) * r 5 N := by
        rw [Nat.pow_add]; grind


/-- Least witness on an inhabited finite initial segment. -/
private theorem choose_min (P : Nat → Prop) (M : Nat) (h : ∃ j, j ≤ M ∧ P j) :
    ∃ t, t ≤ M ∧ P t ∧ ∀ j, j < t → ¬ P j := by
  induction M with
  | zero =>
    obtain ⟨j,hj,hp⟩ := h
    exact ⟨j,hj,hp,fun k hk => by omega⟩
  | succ n ih =>
    by_cases h' : ∃ j, j ≤ n ∧ P j
    · obtain ⟨t,ht,hp,hmin⟩ := ih h'
      exact ⟨t,by omega,hp,hmin⟩
    · obtain ⟨j,hj,hp⟩ := h
      exact ⟨j,hj,hp,fun k hk hpk => h' ⟨k,by omega,hpk⟩⟩

/-- The witness inequality already forces u ≤ 2*t. -/
theorem shell_lower {u t : Nat} (hw : 5 ^ (u ^ 3) ≤ 3 ^ (u ^ 3) * 2 ^ (t ^ 3)) :
    u ≤ 2 * t := by
  let p := u ^ 3
  let q := t ^ 3
  have hpower : (3 ^ p) ^ 2 * 2 ^ p ≤ (3 ^ p) ^ 2 * 2 ^ (2 * q) := by
    calc
      (3 ^ p) ^ 2 * 2 ^ p = (3 ^ 2 * 2) ^ p := by
        rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm p 2]
      _ ≤ (5 ^ 2) ^ p := Nat.pow_le_pow_left (by decide) p
      _ = (5 ^ p) ^ 2 := by rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm]
      _ ≤ (3 ^ p * 2 ^ q) ^ 2 := Nat.pow_le_pow_left hw 2
      _ = (3 ^ p) ^ 2 * 2 ^ (2 * q) := by
        rw [Nat.mul_pow, ← Nat.pow_mul 2 q, Nat.mul_comm q 2]
  have hp : p ≤ 2 * q := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (Nat.le_of_mul_le_mul_left hpower (Nat.pow_pos (Nat.pow_pos (by decide))))
  apply le_of_pow_le_pow (d := 3) (by decide)
  rw [Nat.mul_pow]
  change p ≤ 8 * q
  omega

/-- Exponential growth absorbs the alphabet threshold on every shell from 16 on. -/
private theorem absorb (u : Nat) (hu : 16 ≤ u) : 480 * u + 90 ≤ 2 ^ u := by
  induction u with
  | zero => omega
  | succ n ih =>
    by_cases h : 16 ≤ n
    · have := ih h
      rw [Nat.pow_succ]
      omega
    · have hn : n = 15 := by omega
      subst n
      decide

theorem thresholds {u d : Nat} (hu : 16 ≤ u) (hd : d ≤ 8 * u + 1) :
    d ≤ 2 ^ u ∧ (60 * d + 30) ^ d ≤ 2 ^ (u ^ 3) := by
  have hexp := absorb u hu
  have hd' : d ≤ u ^ 2 := by
    have h := Nat.mul_le_mul_right u hu
    rw [Nat.pow_succ, Nat.pow_one]
    omega
  have hpow : u * d ≤ u ^ 3 := by
    calc
      u * d ≤ u * u ^ 2 := Nat.mul_le_mul_left u hd'
      _ = u ^ 3 := by rw [Nat.mul_comm, ← Nat.pow_succ]
  refine ⟨by omega, ?_⟩
  calc
    (60 * d + 30) ^ d ≤ (2 ^ u) ^ d := Nat.pow_le_pow_left (by omega) d
    _ = 2 ^ (u * d) := (Nat.pow_mul _ _ _).symm
    _ ≤ 2 ^ (u ^ 3) := Nat.pow_le_pow_right (by decide) hpow

/-- Uniform integer lower bound, with no rational-approximation hypotheses.
    The least t equals ceil(u * (log₂ (5/3))^(1/3)) by monotonicity. -/
theorem five_uniform {u N : Nat} (hu : 16 ≤ u)
    (hlo : 2 ^ (u ^ 3) ≤ N) (hhi : N ≤ 2 ^ ((u + 1) ^ 3)) :
    ∃ t : Nat, t ≤ u ∧ 5 ^ (u ^ 3) ≤ 3 ^ (u ^ 3) * 2 ^ (t ^ 3) ∧
      (∀ j : Nat, j < t → ¬ 5 ^ (u ^ 3) ≤ 3 ^ (u ^ 3) * 2 ^ (j ^ 3)) ∧
      N ≤ (12 * 2 * 2 ^ 30 * 10) * (u + 1) ^ 2 * 2 ^ (6 * t) * r 5 N := by
  have init : 5 ^ (u ^ 3) ≤ 3 ^ (u ^ 3) * 2 ^ (u ^ 3) := by
    rw [← Nat.mul_pow]
    exact Nat.pow_le_pow_left (by decide) _
  obtain ⟨t,htu,hw,hmin⟩ := choose_min
    (fun j => 5 ^ (u ^ 3) ≤ 3 ^ (u ^ 3) * 2 ^ (j ^ 3)) u ⟨u,Nat.le_refl _,init⟩
  refine ⟨t,htu,hw,hmin,?_⟩
  have hut := shell_lower hw
  have ht : 0 < t := by omega
  have hup : 0 < u := by omega
  have hratio : 2 * u * u ≤ t * t * 8 := by
    calc
      2 * u * u ≤ 2 * (2 * t) * (2 * t) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 2 hut) hut
      _ = t * t * 8 := by grind
  have hd : 2 * u * u * u / (t * t) + 1 ≤ 8 * u + 1 := by
    apply Nat.succ_le_succ
    apply Nat.div_le_of_le_mul
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right u hratio
  obtain ⟨hd1,hd2⟩ := thresholds hu hd
  have hmain := uniform_parametric (p0 := u ^ 3) (q0 := t ^ 3) (a := t) (b := u)
    (Nat.pow_pos hup) ht htu hut hw (Nat.le_of_eq (Nat.mul_comm _ _))
    (by omega) hlo hhi hd1 hd2
  rw [Nat.mul_div_cancel _ hup] at hmain
  have hquot : t ^ 3 / u ^ 3 ≤ 1 := by
    apply Nat.div_le_of_le_mul
    rw [Nat.mul_one]
    exact Nat.pow_le_pow_left htu 3
  have hcoeff : 2 * u * u / (t * t) ≤ 8 := Nat.div_le_of_le_mul hratio
  apply Nat.le_trans hmain
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul_right
  exact Nat.mul_le_mul
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))) (by omega)

#print axioms uniform_log
#print axioms uniform_parametric
#print axioms shell_lower
#print axioms thresholds
#print axioms five_uniform

end FiveUniform
