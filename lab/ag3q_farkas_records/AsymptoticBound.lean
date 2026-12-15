import Affine3DGeom

/-!
# AsymptoticBound.lean — Infinite-Family Asymptotic World Record for `AG(3, q)` (All `q`)

Zero-Mathlib Lean 4.35.0 formalization of a new infinite-family asymptotic upper bound on
line-free sets in `AG(3, q)` (equivalently, lower bound on line-blocking sets in `AG(3, q)`
whose affine planes satisfy Jamison–Brouwer–Schrijver `|P ∩ B| ≥ 2q - 1`):

- `no_blocker_7_12`:   for all `q ≥ 300`,   no `Affine3DBlocker q (2*q^2 + (7*q)/12)` exists.
- `no_blocker_059`:    for all `q ≥ 600`,   no `Affine3DBlocker q (2*q^2 + (59*q)/100)` exists.
- `no_blocker_0595`:   for all `q ≥ 15000`, no `Affine3DBlocker q (2*q^2 + (119*q)/200)` exists.

This improves the published linear coefficient `√2 - 1 ≈ 0.41421` of Elsholtz–Führer–Füredi–
Kovács–Pach–Simon–Velich (2025, *Period. Math. Hungar.*, `arXiv:2310.03382v2`, Theorem 1.5)
to `0.595` (`+43.65%`, approaching the exact quartic root `α* = 0.59590101...` of
`a^4 - 8a^3 + 2a^2 + 35a - 20 = 0`) across **all** prime powers `q` (even and odd), using
zero parity assumptions, zero search, zero `sorry`, zero custom axioms, and zero Mathlib.

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Affiliation: Independent Researcher, Spokane, Washington
-/

namespace AG3Q

/-! ## Section 1: Master Cubic Flag-Weight Contradiction (Arbitrary `q`, `b`, `den`, `D1n`, `dp1n`) -/

def nuCubic (q b den D1n dp1n : Int) (i s : Nat) : Int :=
  let si : Int := (s : Int)
  let ii : Int := (i : Int)
  let ds : Int := (q + 1) * si - b
  if i == 1 then
    12 * (ds - q) * dp1n
  else
    12 * ((ds - q * ii) * (D1n * ii - den * ii * ii) - den * q * (ii - 2) * (ii - 5) * (ii - 6))

def nuTilde (q b den D1n : Int) (i s : Nat) : Int :=
  let si : Int := (s : Int)
  let ii : Int := (i : Int)
  let ds : Int := (q + 1) * si - b
  12 * (60 * den * q + (ds * D1n - 52 * den * q) * ii +
        (-ds * den - q * D1n + 13 * den * q) * (ii * ii))

def numCubic (q b den D1n dp1n s : Int) : Int :=
  let ds := (q + 1) * s - b
  (ds - q) * (D1n - den - dp1n) + 20 * den * q

def Fplus12 (q b den D1n s : Int) : Int :=
  let ds := (q + 1) * s - b
  let cD1 := ds * (q + 1) * s - q * (s * s + q * s)
  let cW := 60 * q * q * (q + 1) - 52 * q * (q + 1) * s + (-ds + 13 * q) * (s * s + q * s)
  12 * (cD1 * D1n + cW * den)

def E4 (q s : Int) : Int :=
  s * (s - 1) - 8 * (q + 1) * s + 20 * q * (q + 1)

def Fminus12 (q b den D1n dp1n s : Int) : Int :=
  Fplus12 q b den D1n s - numCubic q b den D1n dp1n s * E4 q s

theorem int_cubic_slack_nonneg (ii : Int) (h2 : 2 ≤ ii) :
    0 ≤ (ii - 2) * (ii - 5) * (ii - 6) := by
  by_cases h5 : ii ≤ 5
  · have : ii = 2 ∨ ii = 3 ∨ ii = 4 ∨ ii = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> decide
  · by_cases h6 : ii = 6
    · subst h6; decide
    · exact Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)

theorem int_quad45_nonneg (ii : Int) : 0 ≤ (ii - 4) * (ii - 5) := by
  by_cases h4 : ii ≤ 4
  · have : (ii - 4) * (ii - 5) = (4 - ii) * (5 - ii) := by grind
    rw [this]; exact Int.mul_nonneg (by omega) (by omega)
  · exact Int.mul_nonneg (by omega) (by omega)

theorem nuCubic_eq_nuTilde (q b den D1n dp1n : Int) (i s : Nat) (hi : i ≠ 1) :
    nuCubic q b den D1n dp1n i s = nuTilde q b den D1n i s := by
  have hb : (i == 1) = false := by simp [hi]
  simp only [nuCubic, nuTilde, hb, Bool.false_eq_true, ↓reduceIte]
  grind

theorem nuTilde_sub_nuCubic_one (q b den D1n dp1n : Int) (s : Nat) :
    nuTilde q b den D1n 1 s - nuCubic q b den D1n dp1n 1 s =
    12 * numCubic q b den D1n dp1n (s : Int) := by
  simp only [nuTilde, nuCubic, numCubic, beq_self_eq_true, ↓reduceIte]
  grind

theorem sum_nuTilde_eq_Fplus12 {q b : Nat} (B : Affine3DBlocker q b) (den D1n : Int)
    (p : Nat × (Nat → Nat)) (hp : p ∈ B.planes) :
    sumInt ((List.range q).map (fun j => nuTilde q b den D1n (j + 1) p.1 * (p.2 (j + 1) : Int))) =
    Fplus12 q b den D1n (p.1 : Int) := by
  let qi : Int := (q : Int)
  let bi : Int := (b : Int)
  let si : Int := (p.1 : Int)
  let ds : Int := (qi + 1) * si - bi
  let A0 : Int := 60 * den * qi
  let A1 : Int := ds * D1n - 52 * den * qi
  let A2 : Int := -ds * den - qi * D1n + 13 * den * qi
  have hsplit : sumInt ((List.range q).map (fun j => nuTilde qi bi den D1n (j + 1) p.1 * (p.2 (j + 1) : Int))) =
      12 * (A0 * sumInt ((List.range q).map (fun j => (p.2 (j + 1) : Int))) +
            A1 * sumInt ((List.range q).map (fun j => ((j + 1 : Nat) : Int) * (p.2 (j + 1) : Int))) +
            A2 * sumInt ((List.range q).map (fun j => (((j + 1) * (j + 1) : Nat) : Int) * (p.2 (j + 1) : Int)))) := by
    rw [← sumInt_map_mul_left, ← sumInt_map_mul_left, ← sumInt_map_mul_left,
        ← sumInt_map_add, ← sumInt_map_add, ← sumInt_map_mul_left]
    apply sumInt_map_eq
    intro j _
    simp only [nuTilde]
    have hsq : (((j + 1) * (j + 1) : Nat) : Int) = ((j + 1 : Nat) : Int) * ((j + 1 : Nat) : Int) :=
      Int.natCast_mul (j + 1) (j + 1)
    rw [hsq]
    grind
  rw [hsplit, B.plane_t0 p hp, B.plane_t1 p hp, plane_t_sq B p hp]
  have hps : 1 ≤ p.1 := by have := (B.jbs p hp).1; have := B.q_ge_two; omega
  have hnat0 : ((q * (q + 1) : Nat) : Int) = qi * (qi + 1) := by
    rw [Int.natCast_mul]; simp only [Int.natCast_add]; rfl
  have hnat1 : (((q + 1) * p.1 : Nat) : Int) = (qi + 1) * si := by
    rw [Int.natCast_mul]; simp only [Int.natCast_add]; rfl
  have hnat2 : ((p.1 * (p.1 - 1) : Nat) : Int) = si * (si - 1) := by
    rw [Int.natCast_mul, Int.ofNat_sub hps]; rfl
  rw [hnat0, hnat1, hnat2]
  unfold Fplus12
  grind

theorem sum_quad45_eq_E4 {q b : Nat} (B : Affine3DBlocker q b)
    (p : Nat × (Nat → Nat)) (hp : p ∈ B.planes) :
    sumInt ((List.range q).map (fun j =>
      (((j + 1 : Nat) : Int) - 4) * (((j + 1 : Nat) : Int) - 5) * (p.2 (j + 1) : Int))) =
    E4 (q : Int) (p.1 : Int) := by
  have hsplit :
      sumInt ((List.range q).map (fun j =>
        (((j + 1 : Nat) : Int) - 4) * (((j + 1 : Nat) : Int) - 5) * (p.2 (j + 1) : Int))) =
      sumInt ((List.range q).map (fun j => (((j + 1) * j : Nat) : Int) * (p.2 (j + 1) : Int))) +
      (-8) * sumInt ((List.range q).map (fun j => ((j + 1 : Nat) : Int) * (p.2 (j + 1) : Int))) +
      20 * sumInt ((List.range q).map (fun j => (p.2 (j + 1) : Int))) := by
    rw [← sumInt_map_mul_left, ← sumInt_map_mul_left, ← sumInt_map_add, ← sumInt_map_add]
    apply sumInt_map_eq
    intro j _
    have hnat : (((j + 1) * j : Nat) : Int) = ((j + 1 : Nat) : Int) * (j : Int) :=
      Int.natCast_mul (j + 1) j
    rw [hnat]
    grind
  rw [hsplit, B.plane_t2 p hp, B.plane_t1 p hp, B.plane_t0 p hp]
  have hps : 1 ≤ p.1 := by have := (B.jbs p hp).1; have := B.q_ge_two; omega
  have hnat0 : ((q * (q + 1) : Nat) : Int) = (q : Int) * ((q : Int) + 1) := by
    rw [Int.natCast_mul]; simp only [Int.natCast_add]; rfl
  have hnat1 : (((q + 1) * p.1 : Nat) : Int) = ((q : Int) + 1) * (p.1 : Int) := by
    rw [Int.natCast_mul]; simp only [Int.natCast_add]; rfl
  have hnat2 : ((p.1 * (p.1 - 1) : Nat) : Int) = (p.1 : Int) * ((p.1 : Int) - 1) := by
    rw [Int.natCast_mul, Int.ofNat_sub hps]; rfl
  rw [hnat0, hnat1, hnat2]
  unfold E4
  grind

theorem total_nuCubic_nonpos {q b : Nat} (B : Affine3DBlocker q b) (den D1n dp1n : Int)
    (hden : 0 ≤ den) :
    sumInt (B.planes.map (fun p =>
      sumInt ((List.range q).map (fun j => nuCubic q b den D1n dp1n (j + 1) p.1 * (p.2 (j + 1) : Int))))) ≤ 0 := by
  rw [B.flag_coupling (nuCubic q b den D1n dp1n)]
  have hneg : 0 ≤ sumInt (B.lines.map (fun l => -(sumInt (l.2.map (fun s => nuCubic q b den D1n dp1n l.1 s))))) := by
    apply sumInt_map_nonneg
    intro l hl
    have hlen := B.line_pencil_len l hl
    have hsum := B.line_pencil_sum l hl
    have hocc := B.line_occ_range l hl
    have hcast : sumInt (l.2.map (fun (s : Nat) => (s : Int))) = (sumNat l.2 : Int) := by
      clear hlen hsum hocc hl
      induction l.2 with
      | nil => rfl
      | cons a xs ih => simp only [List.map_cons, sumInt_cons, sumNat_cons]; rw [ih]; omega
    have hzero : sumInt (l.2.map (fun (s : Nat) => ((q : Int) + 1) * (s : Int) - (b : Int) - (q : Int) * (l.1 : Int))) = 0 := by
      have hrw :
          sumInt (l.2.map (fun (s : Nat) => ((q : Int) + 1) * (s : Int) - (b : Int) - (q : Int) * (l.1 : Int))) =
          ((q : Int) + 1) * sumInt (l.2.map (fun (s : Nat) => (s : Int))) -
          sumInt (l.2.map (fun _ => (b : Int) + (q : Int) * (l.1 : Int))) := by
        rw [← sumInt_map_mul_left, ← sumInt_map_sub]
        apply sumInt_map_eq; intro s _; omega
      rw [hrw, hcast, sumInt_map_const, hlen, hsum]
      have hnat1 : ((q + 1 : Nat) : Int) = (q : Int) + 1 := by omega
      have hnat2 : ((b + q * l.1 : Nat) : Int) = (b : Int) + (q : Int) * (l.1 : Int) := by
        rw [Int.natCast_add, Int.natCast_mul]
      rw [hnat1, hnat2]; omega
    by_cases hi1 : l.1 = 1
    · have hlin : sumInt (l.2.map (fun s => nuCubic q b den D1n dp1n l.1 s)) =
          12 * dp1n * sumInt (l.2.map (fun (s : Nat) => ((q : Int) + 1) * (s : Int) - (b : Int) - (q : Int) * (l.1 : Int))) := by
        rw [← sumInt_map_mul_left]
        apply sumInt_map_eq; intro s _
        simp only [nuCubic, hi1, beq_self_eq_true, ↓reduceIte]
        grind
      rw [hlin, hzero]; grind
    · have hb : (l.1 == 1) = false := by simp [hi1]
      let ii : Int := (l.1 : Int)
      let W : Int := D1n * ii - den * ii * ii
      let sl : Int := den * (q : Int) * (ii - 2) * (ii - 5) * (ii - 6)
      have hlin : sumInt (l.2.map (fun s => nuCubic q b den D1n dp1n l.1 s)) =
          12 * W * sumInt (l.2.map (fun (s : Nat) => ((q : Int) + 1) * (s : Int) - (b : Int) - (q : Int) * ii)) -
          sumInt (l.2.map (fun _ => 12 * sl)) := by
        rw [← sumInt_map_mul_left, ← sumInt_map_sub]
        apply sumInt_map_eq; intro s _
        simp only [nuCubic, hb, Bool.false_eq_true, ↓reduceIte]
        grind
      rw [hlin, hzero, Int.mul_zero, Int.zero_sub, Int.neg_neg, sumInt_map_const]
      have hsl : 0 ≤ sl := by
        have hc : 0 ≤ (ii - 2) * (ii - 5) * (ii - 6) := int_cubic_slack_nonneg ii (by omega)
        have : sl = (den * (q : Int)) * ((ii - 2) * (ii - 5) * (ii - 6)) := by grind
        rw [this]
        exact Int.mul_nonneg (Int.mul_nonneg hden (by omega)) hc
      exact Int.mul_nonneg (by omega) (Int.mul_nonneg (by decide) hsl)
  have hsum_neg : sumInt (B.lines.map (fun l => -(sumInt (l.2.map (fun s => nuCubic q b den D1n dp1n l.1 s))))) =
      -(sumInt (B.lines.map (fun l => sumInt (l.2.map (fun s => nuCubic q b den D1n dp1n l.1 s))))) := by
    clear hneg
    induction B.lines with
    | nil => rfl
    | cons a xs ih => simp only [List.map_cons, sumInt_cons, ih]; omega
  omega

theorem plane_nuCubic_lower {q b : Nat} (B : Affine3DBlocker q b) (den D1n dp1n : Int)
    (p : Nat × (Nat → Nat)) (hp : p ∈ B.planes)
    (hnum_sm : numCubic q b den D1n dp1n (2 * (q : Int) - 1) ≤ 0)
    (hnum_2q : ∀ s : Int, 2 * (q : Int) ≤ s → s ≤ (b : Int) - (q : Int) * (2 * (q : Int) - 1) + (q : Int) →
      0 ≤ numCubic q b den D1n dp1n s) :
    let sc : Int := (b : Int) - (q : Int) * (2 * (q : Int) - 1) + (q : Int)
    let val := sumInt ((List.range q).map (fun j => nuCubic q b den D1n dp1n (j + 1) p.1 * (p.2 (j + 1) : Int)))
    if p.1 = 2 * q - 1 then
      Fplus12 q b den D1n (p.1 : Int) ≤ val
    else if (p.1 : Int) ≤ sc then
      Fminus12 q b den D1n dp1n (p.1 : Int) ≤ val
    else
      Fplus12 q b den D1n (p.1 : Int) ≤ val := by
  dsimp only
  by_cases hsm : p.1 = 2 * q - 1
  · simp only [hsm, ↓reduceIte]
    have hp1 : (p.1 : Int) = 2 * (q : Int) - 1 := by have := B.q_ge_two; omega
    have hsum := sum_nuTilde_eq_Fplus12 B den D1n p hp
    rw [hsm] at hsum
    rw [← hsum]
    apply sumInt_map_le
    intro j _
    by_cases hj : j + 1 = 1
    · rw [hj]
      have hdiff' := nuTilde_sub_nuCubic_one q b den D1n dp1n (2 * q - 1)
      have h2q1 : ((2 * q - 1 : Nat) : Int) = 2 * (q : Int) - 1 := by have := B.q_ge_two; omega
      rw [h2q1] at hdiff'
      have hmul := Int.mul_nonneg
        (by omega : 0 ≤ nuCubic q b den D1n dp1n 1 (2 * q - 1) - nuTilde q b den D1n 1 (2 * q - 1))
        (by omega : 0 ≤ (p.2 1 : Int))
      rw [Int.sub_mul] at hmul; omega
    · rw [nuCubic_eq_nuTilde q b den D1n dp1n (j + 1) (2 * q - 1) hj]
      exact Int.le_refl _
  · simp only [hsm, ↓reduceIte]
    by_cases hle_sc : (p.1 : Int) ≤ (b : Int) - (q : Int) * (2 * (q : Int) - 1) + (q : Int)
    · simp only [hle_sc, ↓reduceIte]
      have hge2q : 2 * (q : Int) ≤ (p.1 : Int) := by have := (B.jbs p hp).1; have := B.q_ge_two; omega
      have hnum0 : 0 ≤ numCubic q b den D1n dp1n (p.1 : Int) := hnum_2q (p.1 : Int) hge2q hle_sc
      unfold Fminus12
      rw [← sum_nuTilde_eq_Fplus12 B den D1n p hp, ← sum_quad45_eq_E4 B p hp]
      rw [← sumInt_map_mul_left, ← sumInt_map_sub]
      apply sumInt_map_le
      intro j _
      by_cases hj : j + 1 = 1
      · rw [hj]
        have hdiff := nuTilde_sub_nuCubic_one q b den D1n dp1n p.1
        have hq1 : (((1 : Nat) : Int) - 4) * (((1 : Nat) : Int) - 5) = 12 := by decide
        rw [hq1]
        have heq : nuTilde q b den D1n 1 p.1 * (p.2 1 : Int) -
            numCubic q b den D1n dp1n (p.1 : Int) * (12 * (p.2 1 : Int)) =
            nuCubic q b den D1n dp1n 1 p.1 * (p.2 1 : Int) := by
          have : nuTilde q b den D1n 1 p.1 = nuCubic q b den D1n dp1n 1 p.1 + 12 * numCubic q b den D1n dp1n (p.1 : Int) := by omega
          rw [this, Int.add_mul]
          have : 12 * numCubic q b den D1n dp1n (p.1 : Int) * (p.2 1 : Int) =
                 numCubic q b den D1n dp1n (p.1 : Int) * (12 * (p.2 1 : Int)) := by
            rw [Int.mul_comm 12, Int.mul_assoc]
          omega
        rw [heq]; exact Int.le_refl _
      · rw [nuCubic_eq_nuTilde q b den D1n dp1n (j + 1) p.1 hj]
        have hq45 := int_quad45_nonneg ((j + 1 : Nat) : Int)
        have hnn : 0 ≤ numCubic q b den D1n dp1n (p.1 : Int) *
            ((((j + 1 : Nat) : Int) - 4) * (((j + 1 : Nat) : Int) - 5) * (p.2 (j + 1) : Int)) :=
          Int.mul_nonneg hnum0 (Int.mul_nonneg hq45 (by omega))
        omega
    · simp only [hle_sc, ↓reduceIte]
      rw [← sum_nuTilde_eq_Fplus12 B den D1n p hp]
      apply sumInt_map_le
      intro j _
      by_cases hj : j + 1 = 1
      · rw [hj]
        have hlow : b + q * 1 < p.1 + q * (2 * q - 1) := by
          have := B.q_ge_two
          have hmul : (q : Int) * (2 * (q : Int) - 1) = ((q * (2 * q - 1) : Nat) : Int) := by
            rw [Int.natCast_mul, Int.ofNat_sub (by omega : 1 ≤ 2 * q)]
            simp only [Int.natCast_mul]; rfl
          omega
        have ht0 : p.2 1 = 0 := B.low_secant_zero p hp 1 (by omega) (by have := B.q_ge_two; omega) hlow
        rw [ht0]; simp
      · rw [nuCubic_eq_nuTilde q b den D1n dp1n (j + 1) p.1 hj]
        exact Int.le_refl _

theorem concave_cubic_nonneg (A0 A1 A2 A3 T t : Int)
    (hT : 0 < T) (ht0 : 0 ≤ t) (htT : t ≤ T)
    (hA2 : 0 ≤ A2) (hA3 : 0 ≤ A3)
    (hP0 : 0 ≤ A0)
    (hPT : 0 ≤ A0 + A1 * T - A2 * (T * T) - A3 * (T * T * T)) :
    0 ≤ A0 + A1 * t - A2 * (t * t) - A3 * (t * t * t) := by
  have hid :
      T * (A0 + A1 * t - A2 * (t * t) - A3 * (t * t * t)) =
      (T - t) * A0 + t * (A0 + A1 * T - A2 * (T * T) - A3 * (T * T * T)) +
      t * T * (T - t) * (A2 + A3 * (T + t)) := by grind
  have hrhs : 0 ≤ (T - t) * A0 + t * (A0 + A1 * T - A2 * (T * T) - A3 * (T * T * T)) +
      t * T * (T - t) * (A2 + A3 * (T + t)) := by
    have h1 : 0 ≤ (T - t) * A0 := Int.mul_nonneg (by omega) hP0
    have h2 : 0 ≤ t * (A0 + A1 * T - A2 * (T * T) - A3 * (T * T * T)) := Int.mul_nonneg ht0 hPT
    have hT0 : 0 ≤ T := by omega
    have hTt : 0 ≤ T - t := by omega
    have hA3t : 0 ≤ A3 * (T + t) := Int.mul_nonneg hA3 (by omega)
    have h3 : 0 ≤ t * T * (T - t) * (A2 + A3 * (T + t)) :=
      Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg ht0 hT0) hTt) (by omega)
    omega
  rw [← hid] at hrhs
  by_cases hge : 0 ≤ A0 + A1 * t - A2 * (t * t) - A3 * (t * t * t)
  · exact hge
  · have hneg := Int.mul_pos hT (by omega : 0 < -(A0 + A1 * t - A2 * (t * t) - A3 * (t * t * t)))
    rw [Int.mul_neg] at hneg; omega

theorem cubic_flag_contradiction {q b : Nat} (B : Affine3DBlocker q b)
    (den D1n dp1n : Int) (hden : 0 ≤ den)
    (hM_pos : 0 < (b : Int) - 2 * (q : Int) * (q : Int) + 1)
    (hnum_sm : numCubic q b den D1n dp1n (2 * (q : Int) - 1) ≤ 0)
    (hnum_2q : ∀ s : Int, 2 * (q : Int) ≤ s →
      s ≤ (b : Int) - (q : Int) * (2 * (q : Int) - 1) + (q : Int) →
      0 ≤ numCubic q b den D1n dp1n s)
    (hlo : ∀ s : Int, 2 * (q : Int) ≤ s →
      s ≤ (b : Int) - (q : Int) * (2 * (q : Int) - 1) + (q : Int) →
      let sm := 2 * (q : Int) - 1
      let sc := (b : Int) - (q : Int) * sm + (q : Int)
      let M := sc - sm
      let DC_M := Fplus12 q b den D1n sm - Fminus12 q b den D1n dp1n sc
      let AC_M := -DC_M * sm - M * Fplus12 q b den D1n sm
      0 ≤ AC_M + DC_M * s + M * Fminus12 q b den D1n dp1n s)
    (hhi : ∀ s : Int, (b : Int) - (q : Int) * (2 * (q : Int) - 1) + (q : Int) + 1 ≤ s →
      s ≤ (b : Int) - ((q : Int) - 1) * (2 * (q : Int) - 1) →
      let sm := 2 * (q : Int) - 1
      let sc := (b : Int) - (q : Int) * sm + (q : Int)
      let M := sc - sm
      let DC_M := Fplus12 q b den D1n sm - Fminus12 q b den D1n dp1n sc
      let AC_M := -DC_M * sm - M * Fplus12 q b den D1n sm
      0 ≤ AC_M + DC_M * s + M * Fplus12 q b den D1n s)
    (hobj :
      let sm := 2 * (q : Int) - 1
      let sc := (b : Int) - (q : Int) * sm + (q : Int)
      let M := sc - sm
      let DC_M := Fplus12 q b den D1n sm - Fminus12 q b den D1n dp1n sc
      let AC_M := -DC_M * sm - M * Fplus12 q b den D1n sm
      AC_M * (q : Int) + DC_M * (b : Int) < 0) : False := by
  let qi : Int := (q : Int)
  let bi : Int := (b : Int)
  let sm : Int := 2 * qi - 1
  let sc : Int := bi - qi * sm + qi
  let M : Int := sc - sm
  let DC_M : Int := Fplus12 qi bi den D1n sm - Fminus12 qi bi den D1n dp1n sc
  let AC_M : Int := -DC_M * sm - M * Fplus12 qi bi den D1n sm
  have hM : 0 < M := by
    have : M = (b : Int) - 2 * (q : Int) * (q : Int) + 1 := by dsimp only [M, sc, sm, qi, bi]; grind
    omega
  have hplane_nn : 0 ≤ sumInt (B.planes.map (fun p =>
      AC_M + DC_M * (p.1 : Int) +
      M * sumInt ((List.range q).map (fun j => nuCubic q b den D1n dp1n (j + 1) p.1 * (p.2 (j + 1) : Int))))) := by
    apply sumInt_map_nonneg
    intro p hp
    have hlow := plane_nuCubic_lower B den D1n dp1n p hp hnum_sm hnum_2q
    dsimp only at hlow
    have hq2 := B.q_ge_two
    by_cases hsm_eq : p.1 = 2 * q - 1
    · simp only [hsm_eq, ↓reduceIte] at hlow
      have hp1 : (p.1 : Int) = sm := by dsimp only [sm, qi]; omega
      have h2q1 : ((2 * q - 1 : Nat) : Int) = sm := by dsimp only [sm, qi]; omega
      rw [h2q1] at hlow
      have hlow' : Fplus12 q b den D1n sm ≤
          sumInt ((List.range q).map (fun j => nuCubic q b den D1n dp1n (j + 1) p.1 * (p.2 (j + 1) : Int))) := by
        rw [hsm_eq]; exact hlow
      have hMle := Int.mul_nonneg (by omega : 0 ≤ M) (by omega : 0 ≤
        sumInt ((List.range q).map (fun j => nuCubic q b den D1n dp1n (j + 1) p.1 * (p.2 (j + 1) : Int))) -
        Fplus12 q b den D1n sm)
      rw [Int.mul_sub] at hMle
      have hAC : AC_M + DC_M * sm + M * Fplus12 q b den D1n sm = 0 := by grind
      rw [hp1]; omega
    · simp only [hsm_eq, ↓reduceIte] at hlow
      by_cases hle_sc : (p.1 : Int) ≤ sc
      · have hle_sc' : (p.1 : Int) ≤ (b : Int) - (q : Int) * (2 * (q : Int) - 1) + (q : Int) := hle_sc
        simp only [hle_sc', ↓reduceIte] at hlow
        have hge2q : 2 * (q : Int) ≤ (p.1 : Int) := by have := (B.jbs p hp).1; omega
        have hbase : 0 ≤ AC_M + DC_M * (p.1 : Int) + M * Fminus12 q b den D1n dp1n (p.1 : Int) :=
          hlo (p.1 : Int) hge2q hle_sc'
        have hMle := Int.mul_nonneg (by omega : 0 ≤ M) (by omega : 0 ≤
          sumInt ((List.range q).map (fun j => nuCubic q b den D1n dp1n (j + 1) p.1 * (p.2 (j + 1) : Int))) -
          Fminus12 q b den D1n dp1n (p.1 : Int))
        rw [Int.mul_sub] at hMle; omega
      · have hle_sc' : ¬((p.1 : Int) ≤ (b : Int) - (q : Int) * (2 * (q : Int) - 1) + (q : Int)) := hle_sc
        simp only [hle_sc', ↓reduceIte] at hlow
        have hup : (p.1 : Int) ≤ (b : Int) - ((q : Int) - 1) * (2 * (q : Int) - 1) := by
          have h1 := B.plane_size_upper p hp
          have h2 : (((q - 1) * (2 * q - 1) : Nat) : Int) = ((q : Int) - 1) * (2 * (q : Int) - 1) := by
            rw [Int.natCast_mul, Int.ofNat_sub (by omega : 1 ≤ q), Int.ofNat_sub (by omega : 1 ≤ 2 * q)]
            simp only [Int.natCast_mul]; rfl
          omega
        have hbase : 0 ≤ AC_M + DC_M * (p.1 : Int) + M * Fplus12 q b den D1n (p.1 : Int) :=
          hhi (p.1 : Int) (by omega) hup
        have hMle := Int.mul_nonneg (by omega : 0 ≤ M) (by omega : 0 ≤
          sumInt ((List.range q).map (fun j => nuCubic q b den D1n dp1n (j + 1) p.1 * (p.2 (j + 1) : Int))) -
          Fplus12 q b den D1n (p.1 : Int))
        rw [Int.mul_sub] at hMle; omega
  have hsplit :
      sumInt (B.planes.map (fun p =>
        AC_M + DC_M * (p.1 : Int) +
        M * sumInt ((List.range q).map (fun j => nuCubic q b den D1n dp1n (j + 1) p.1 * (p.2 (j + 1) : Int))))) =
      sumInt (B.planes.map (fun _ => AC_M)) +
      DC_M * sumInt (B.planes.map (fun p => (p.1 : Int))) +
      M * sumInt (B.planes.map (fun p =>
        sumInt ((List.range q).map (fun j => nuCubic q b den D1n dp1n (j + 1) p.1 * (p.2 (j + 1) : Int))))) := by
    rw [← sumInt_map_mul_left, ← sumInt_map_mul_left, ← sumInt_map_add, ← sumInt_map_add]
  rw [hsplit, sumInt_map_const, B.planes_len, planes_m1 B] at hplane_nn
  have hflag := total_nuCubic_nonpos B den D1n dp1n hden
  have hMflag : M * sumInt (B.planes.map (fun p =>
      sumInt ((List.range q).map (fun j => nuCubic q b den D1n dp1n (j + 1) p.1 * (p.2 (j + 1) : Int))))) ≤ 0 := by
    have := Int.mul_nonneg (by omega : 0 ≤ M) (by omega : 0 ≤
      -(sumInt (B.planes.map (fun p =>
        sumInt ((List.range q).map (fun j => nuCubic q b den D1n dp1n (j + 1) p.1 * (p.2 (j + 1) : Int)))))))
    rw [Int.mul_neg] at this; omega
  let Q2 : Int := qi * qi + qi + 1
  have hQ2_pos : 0 < Q2 := by
    have : 0 ≤ qi * qi := Int.mul_nonneg (by omega) (by omega)
    omega
  have hlen_cast : ((q * (q * q + q + 1) : Nat) : Int) = qi * Q2 := by
    rw [Int.natCast_mul, Int.natCast_add, Int.natCast_add, Int.natCast_mul]; rfl
  have hm1_cast : (((q * q + q + 1) * b : Nat) : Int) = Q2 * bi := by
    rw [Int.natCast_mul, Int.natCast_add, Int.natCast_add, Int.natCast_mul]; rfl
  rw [hlen_cast, hm1_cast] at hplane_nn
  have hfact : qi * Q2 * AC_M + DC_M * (Q2 * bi) = Q2 * (AC_M * qi + DC_M * bi) := by grind
  have hneg : Q2 * (AC_M * qi + DC_M * bi) < 0 := by
    have hobj' : AC_M * qi + DC_M * bi < 0 := hobj
    have := Int.mul_pos hQ2_pos (by omega : 0 < -(AC_M * qi + DC_M * bi))
    rw [Int.mul_neg] at this; omega
  omega

/-! ## Section 2: Symbolic `PExpr` Reflection of the 10 All-`q` Bernstein Polynomials -/

section BernsteinCert

def peAdd (a b : PExpr) : PExpr := .add a b
def peSub (a b : PExpr) : PExpr := .sub a b
def peMul (a b : PExpr) : PExpr := .mul a b
def peC (n : Int) : PExpr := .const n

structure AsympParams where
  c_num : Int
  c_den : Int
  den   : Int
  D1n   : Int
  dp1n  : Int
  q0    : Int

def mkQ (p : AsympParams) : PExpr := peAdd (peC p.q0) .varU
def mkDeltaS (p : AsympParams) : PExpr := peSub (peMul (peC p.c_num) (mkQ p)) .varR
def mkBS (p : AsympParams) : PExpr :=
  let q := mkQ p
  peAdd (peMul (peC (2 * p.c_den)) (peMul q q)) (mkDeltaS p)
def mkMS (p : AsympParams) : PExpr := peAdd (mkDeltaS p) (peC p.c_den)

def peNumS (p : AsympParams) (sS : PExpr) : PExpr :=
  let q := mkQ p
  let S := peC p.c_den
  let dsS := peSub (peMul (peAdd q (peC 1)) sS) (mkBS p)
  peAdd
    (peMul (peSub dsS (peMul S q)) (peC (p.D1n - p.den - p.dp1n)))
    (peMul (peC (20 * p.den * p.c_den)) q)

def peFplusS3 (p : AsympParams) (sS : PExpr) : PExpr :=
  let q := mkQ p
  let q1 := peAdd q (peC 1)
  let S := peC p.c_den
  let S2 := peC (p.c_den * p.c_den)
  let S3 := peC (p.c_den * p.c_den * p.c_den)
  let dsS := peSub (peMul q1 sS) (mkBS p)
  let sqS2 := peAdd (peMul sS sS) (peMul (peMul S q) sS)
  let cD1S3 := peSub (peMul (peMul dsS q1) (peMul S sS)) (peMul (peMul S q) sqS2)
  let cWS3 :=
    peAdd
      (peSub (peMul (peMul (peC 60) S3) (peMul (peMul q q) q1))
             (peMul (peMul (peC 52) S2) (peMul (peMul q q1) sS)))
      (peMul (peAdd (PExpr.neg dsS) (peMul (peC (13 * p.c_den)) q)) sqS2)
  peMul (peC 12) (peAdd (peMul cD1S3 (peC p.D1n)) (peMul cWS3 (peC p.den)))

def peE4S2 (p : AsympParams) (sS : PExpr) : PExpr :=
  let q := mkQ p
  let q1 := peAdd q (peC 1)
  let S := peC p.c_den
  let S2 := peC (p.c_den * p.c_den)
  peAdd
    (peSub (peMul sS (peSub sS S)) (peMul (peC (8 * p.c_den)) (peMul q1 sS)))
    (peMul (peC 20) (peMul S2 (peMul q q1)))

def peFminusS3 (p : AsympParams) (sS : PExpr) : PExpr :=
  peSub (peFplusS3 p sS) (peMul (peNumS p sS) (peE4S2 p sS))

def peSmS (p : AsympParams) : PExpr := peSub (peMul (peC (2 * p.c_den)) (mkQ p)) (peC p.c_den)
def peScS (p : AsympParams) : PExpr := peAdd (peMul (peC (2 * p.c_den)) (mkQ p)) (mkDeltaS p)
def pe2qS (p : AsympParams) : PExpr := peMul (peC (2 * p.c_den)) (mkQ p)

def peDC_S3 (p : AsympParams) : PExpr :=
  peSub (peFplusS3 p (peSmS p)) (peFminusS3 p (peScS p))

def peAC_S4 (p : AsympParams) : PExpr :=
  peSub (peMul (PExpr.neg (peDC_S3 p)) (peSmS p)) (peMul (mkMS p) (peFplusS3 p (peSmS p)))

def peNegObjS4 (p : AsympParams) : PExpr :=
  PExpr.neg (peAdd (peMul (peAC_S4 p) (mkQ p)) (peMul (peDC_S3 p) (mkBS p)))

def pePLoS4 (p : AsympParams) (tS : PExpr) : PExpr :=
  let sS := peAdd (pe2qS p) tS
  peAdd (peAdd (peAC_S4 p) (peMul (peDC_S3 p) sS)) (peMul (mkMS p) (peFminusS3 p sS))

def pePHiS4 (p : AsympParams) (tS : PExpr) : PExpr :=
  let sS := peAdd (peAdd (peScS p) (peC p.c_den)) tS
  peAdd (peAdd (peAC_S4 p) (peMul (peDC_S3 p) sS)) (peMul (mkMS p) (peFplusS3 p sS))

def cubicCoeffs6 (p0 p1 p2 p3 : PExpr) : PExpr × PExpr × PExpr × PExpr :=
  let a0 := peMul (peC 6) p0
  let a3 := peSub (peAdd (peSub p3 (peMul (peC 3) p2)) (peMul (peC 3) p1)) p0
  let a2 := peAdd (peSub (peAdd (peMul (peC (-3)) p3) (peMul (peC 12) p2)) (peMul (peC 15) p1)) (peMul (peC 6) p0)
  let a1 := peSub (peAdd (peSub (peMul (peC 2) p3) (peMul (peC 9) p2)) (peMul (peC 18) p1)) (peMul (peC 11) p0)
  (a0, a1, a2, a3)

theorem cubic_recover (A0 A1 A2 A3 : Int) :
    let P := fun t : Int => A0 + A1 * t + A2 * (t * t) + A3 * (t * t * t)
    let p0 := P 0; let p1 := P 1; let p2 := P 2; let p3 := P 3
    6 * A0 = 6 * p0 ∧
    6 * A3 = p3 - 3 * p2 + 3 * p1 - p0 ∧
    6 * A2 = -3 * p3 + 12 * p2 - 15 * p1 + 6 * p0 ∧
    6 * A1 = 2 * p3 - 9 * p2 + 18 * p1 - 11 * p0 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem cubic_factor_at_root (A0 A1 A2 A3 d t : Int)
    (hroot : A0 + A1 * d + A2 * (d * d) + A3 * (d * d * d) = 0) :
    6 * (A0 + A1 * t + A2 * (t * t) + A3 * (t * t * t)) =
    (d - t) * ((-(6 * A1 + 6 * A2 * d + 6 * A3 * (d * d))) +
               (-(6 * A2 + 6 * A3 * d)) * t +
               (-(6 * A3)) * (t * t)) := by
  grind

theorem peNumS_eval (p : AsympParams) (u r rp s b : Int)
    (hb : p.c_den * b = 2 * p.c_den * ((p.q0 + u) * (p.q0 + u)) + (p.c_num * (p.q0 + u) - r)) :
    (peNumS p (peC (p.c_den * s))).eval u r rp = p.c_den * numCubic (p.q0 + u) b p.den p.D1n p.dp1n s := by
  dsimp only [peNumS, mkQ, mkBS, mkDeltaS, peAdd, peSub, peMul, peC, PExpr.eval, numCubic]
  grind

theorem peE4S2_eval (p : AsympParams) (u r rp s : Int) :
    (peE4S2 p (peC (p.c_den * s))).eval u r rp = (p.c_den * p.c_den) * E4 (p.q0 + u) s := by
  dsimp only [peE4S2, mkQ, peAdd, peSub, peMul, peC, PExpr.eval, E4]
  grind

theorem peFplusS3_eval (p : AsympParams) (u r rp s b : Int)
    (hb : p.c_den * b = 2 * p.c_den * ((p.q0 + u) * (p.q0 + u)) + (p.c_num * (p.q0 + u) - r)) :
    (peFplusS3 p (peC (p.c_den * s))).eval u r rp =
    (p.c_den * p.c_den * p.c_den) * Fplus12 (p.q0 + u) b p.den p.D1n s := by
  dsimp only [peFplusS3, mkQ, mkBS, mkDeltaS, peAdd, peSub, peMul, peC, PExpr.eval, Fplus12]
  grind

theorem peFminusS3_eval (p : AsympParams) (u r rp s b : Int)
    (hb : p.c_den * b = 2 * p.c_den * ((p.q0 + u) * (p.q0 + u)) + (p.c_num * (p.q0 + u) - r)) :
    (peFminusS3 p (peC (p.c_den * s))).eval u r rp =
    (p.c_den * p.c_den * p.c_den) * Fminus12 (p.q0 + u) b p.den p.D1n p.dp1n s := by
  dsimp only [peFminusS3, peSub, peMul, PExpr.eval, Fminus12]
  rw [peFplusS3_eval p u r rp s b hb, peNumS_eval p u r rp s b hb, peE4S2_eval p u r rp s]
  grind

theorem eval_PExpr_subst {p : AsympParams} {e1 e2 : PExpr} {u r rp : Int}
    (h : e1.eval u r rp = e2.eval u r rp) :
    (peFplusS3 p e1).eval u r rp = (peFplusS3 p e2).eval u r rp ∧
    (peFminusS3 p e1).eval u r rp = (peFminusS3 p e2).eval u r rp ∧
    (peNumS p e1).eval u r rp = (peNumS p e2).eval u r rp := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [peFplusS3, peAdd, peSub, peMul, peC, PExpr.eval]; rw [h]
  · dsimp only [peFminusS3, peFplusS3, peNumS, peE4S2, peAdd, peSub, peMul, peC, PExpr.eval]; rw [h]
  · dsimp only [peNumS, peAdd, peSub, peMul, peC, PExpr.eval]; rw [h]

def checkAsympCert (p : AsympParams) (dMax : Nat) : Bool :=
  let R := p.c_den - 1
  let chkNN (e : PExpr) : Bool :=
    let poly := e.toPoly
    poly.all (fun m => decide (m.2.2.1 ≤ dMax)) && polyAllNonneg (homogPolyR R dMax poly)
  let chkPos (e : PExpr) : Bool := chkNN (peSub e (peC 1))
  let S := peC p.c_den
  let dS := mkDeltaS p
  let e_num_sm := PExpr.neg (peNumS p (peSmS p))
  let e_num_2q := peNumS p (pe2qS p)
  let e_neg_obj := peNegObjS4 p
  let lo0 := pePLoS4 p (peC 0)
  let lo1 := pePLoS4 p S
  let lo2 := pePLoS4 p (peC (2 * p.c_den))
  let lo3 := pePLoS4 p (peC (3 * p.c_den))
  let (_, a1, a2, a3) := cubicCoeffs6 lo0 lo1 lo2 lo3
  let S2 := peC (p.c_den * p.c_den)
  let e_qlo_c0 := PExpr.neg (peAdd (peAdd (peMul S2 a1) (peMul (peMul S a2) dS)) (peMul a3 (peMul dS dS)))
  let e_qlo_c1 := PExpr.neg (peAdd (peMul S a2) (peMul a3 dS))
  let e_qlo_c2 := PExpr.neg a3
  let hi0 := pePHiS4 p (peC 0)
  let hi1 := pePHiS4 p S
  let hi2 := pePHiS4 p (peC (2 * p.c_den))
  let hi3 := pePHiS4 p (peC (3 * p.c_den))
  let (_, _, h2, h3) := cubicCoeffs6 hi0 hi1 hi2 hi3
  let hiEnd := pePHiS4 p (peMul S (peSub (mkQ p) (peC 2)))
  decide (0 < p.c_den) &&
  decide (0 < p.den) &&
  decide (0 < R) &&
  chkNN e_num_sm &&
  chkNN e_num_2q &&
  chkPos e_neg_obj &&
  chkNN e_qlo_c0 &&
  chkNN e_qlo_c1 &&
  chkNN e_qlo_c2 &&
  chkNN hi0 &&
  chkNN hiEnd &&
  chkNN (PExpr.neg h2) &&
  chkNN (PExpr.neg h3)

theorem checkAsympCert_sound (p : AsympParams) (dMax : Nat)
    (hcert : checkAsympCert p dMax = true)
    (q : Nat) (hq : p.q0 ≤ (q : Int)) (hq3 : 3 ≤ q) :
    let delta : Int := (p.c_num * (q : Int)) / p.c_den
    let bNat : Nat := (2 * (q : Int) * (q : Int) + delta).toNat
    0 ≤ delta → (bNat : Int) = 2 * (q : Int) * (q : Int) + delta →
    ¬ Nonempty (Affine3DBlocker q bNat) := by
  intro delta bNat hdelta_nn hbNat ⟨B⟩
  simp only [checkAsympCert, Bool.and_eq_true, decide_eq_true_eq] at hcert
  rcases hcert with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hSpos, hden_pos⟩, hRpos⟩, h_num_sm⟩, h_num_2q⟩, h_neg_obj⟩,
      h_qlo_c0⟩, h_qlo_c1⟩, h_qlo_c2⟩, h_hi0⟩, h_hiEnd⟩, h_nh2⟩, h_nh3⟩
  let S : Int := p.c_den
  let R : Int := S - 1
  let u : Int := (q : Int) - p.q0
  let r : Int := (p.c_num * (q : Int)) % S
  let rp : Int := R - r
  have hu : 0 ≤ u := by omega
  have hr : 0 ≤ r := Int.emod_nonneg _ (by omega)
  have hr_lt : r < S := Int.emod_lt_of_pos _ hSpos
  have hrp : 0 ≤ rp := by omega
  have hsum : r + rp = R := by omega
  have hqu : p.q0 + u = (q : Int) := by omega
  have hdiv : S * delta = p.c_num * (q : Int) - r := by
    have := Int.mul_ediv_add_emod (p.c_num * (q : Int)) S
    dsimp only [delta, r, S] at this ⊢
    omega
  let bi : Int := (bNat : Int)
  have hb_eq : S * bi = 2 * S * ((p.q0 + u) * (p.q0 + u)) + (p.c_num * (p.q0 + u) - r) := by
    have : bi = 2 * (q : Int) * (q : Int) + delta := hbNat
    grind
  have hS2 : 0 < S * S := Int.mul_pos hSpos hSpos
  have hS3 : 0 < S * S * S := Int.mul_pos hS2 hSpos
  have hS4 : 0 < S * S * S * S := Int.mul_pos hS3 hSpos

  have v_num_sm := PExpr.bernstein_nonneg R hRpos dMax _ h_num_sm.1 h_num_sm.2 hsum hu hr hrp
  have v_num_2q := PExpr.bernstein_nonneg R hRpos dMax _ h_num_2q.1 h_num_2q.2 hsum hu hr hrp
  have v_neg_obj := PExpr.bernstein_pos R hRpos dMax _ h_neg_obj.1 h_neg_obj.2 hsum hu hr hrp
  have v_qlo_c0 := PExpr.bernstein_nonneg R hRpos dMax _ h_qlo_c0.1 h_qlo_c0.2 hsum hu hr hrp
  have v_qlo_c1 := PExpr.bernstein_nonneg R hRpos dMax _ h_qlo_c1.1 h_qlo_c1.2 hsum hu hr hrp
  have v_qlo_c2 := PExpr.bernstein_nonneg R hRpos dMax _ h_qlo_c2.1 h_qlo_c2.2 hsum hu hr hrp
  have v_hi0    := PExpr.bernstein_nonneg R hRpos dMax _ h_hi0.1 h_hi0.2 hsum hu hr hrp
  have v_hiEnd  := PExpr.bernstein_nonneg R hRpos dMax _ h_hiEnd.1 h_hiEnd.2 hsum hu hr hrp
  have v_nh2    := PExpr.bernstein_nonneg R hRpos dMax _ h_nh2.1 h_nh2.2 hsum hu hr hrp
  have v_nh3    := PExpr.bernstein_nonneg R hRpos dMax _ h_nh3.1 h_nh3.2 hsum hu hr hrp

  let qi : Int := (q : Int)
  let sm : Int := 2 * qi - 1
  let sc : Int := bi - qi * sm + qi
  have hsc_eq : sc = 2 * qi + delta := by
    have : bi = 2 * qi * qi + delta := hbNat
    grind
  let M : Int := sc - sm
  have hM_eq : M = delta + 1 := by omega
  let DC_M : Int := Fplus12 qi bi p.den p.D1n sm - Fminus12 qi bi p.den p.D1n p.dp1n sc
  let AC_M : Int := -DC_M * sm - M * Fplus12 qi bi p.den p.D1n sm

  have hSmS : (peSmS p).eval u r rp = S * sm := by
    dsimp only [peSmS, mkQ, peAdd, peSub, peMul, peC, PExpr.eval]; grind
  have hScS : (peScS p).eval u r rp = S * sc := by
    dsimp only [peScS, mkQ, mkDeltaS, peAdd, peSub, peMul, peC, PExpr.eval]; grind
  have h2qS : (pe2qS p).eval u r rp = S * (2 * qi) := by
    dsimp only [pe2qS, mkQ, peAdd, peMul, peC, PExpr.eval]; grind
  have hMS : (mkMS p).eval u r rp = S * M := by
    dsimp only [mkMS, mkDeltaS, mkQ, peAdd, peSub, peMul, peC, PExpr.eval]; grind
  have hBS : (mkBS p).eval u r rp = S * bi := by
    dsimp only [mkBS, mkDeltaS, mkQ, peAdd, peSub, peMul, peC, PExpr.eval]; grind
  have hDeltaS : (mkDeltaS p).eval u r rp = S * delta := by
    dsimp only [mkDeltaS, mkQ, peAdd, peSub, peMul, peC, PExpr.eval]; grind

  have eval_Fplus_at : ∀ (e : PExpr) (s : Int), e.eval u r rp = S * s →
      (peFplusS3 p e).eval u r rp = (S * S * S) * Fplus12 qi bi p.den p.D1n s := by
    intro e s he
    have he' : e.eval u r rp = (peC (S * s)).eval u r rp := he
    have h1 := (eval_PExpr_subst (p := p) he').1
    rw [h1, peFplusS3_eval p u r rp s bi hb_eq, hqu]
  have eval_Fminus_at : ∀ (e : PExpr) (s : Int), e.eval u r rp = S * s →
      (peFminusS3 p e).eval u r rp = (S * S * S) * Fminus12 qi bi p.den p.D1n p.dp1n s := by
    intro e s he
    have he' : e.eval u r rp = (peC (S * s)).eval u r rp := he
    have h1 := (eval_PExpr_subst (p := p) he').2.1
    rw [h1, peFminusS3_eval p u r rp s bi hb_eq, hqu]
  have eval_Num_at : ∀ (e : PExpr) (s : Int), e.eval u r rp = S * s →
      (peNumS p e).eval u r rp = S * numCubic qi bi p.den p.D1n p.dp1n s := by
    intro e s he
    have he' : e.eval u r rp = (peC (S * s)).eval u r rp := he
    have h1 := (eval_PExpr_subst (p := p) he').2.2
    rw [h1, peNumS_eval p u r rp s bi hb_eq, hqu]

  have hDC_eval : (peDC_S3 p).eval u r rp = (S * S * S) * DC_M := by
    change (peFplusS3 p (peSmS p)).eval u r rp - (peFminusS3 p (peScS p)).eval u r rp = _
    rw [eval_Fplus_at _ sm hSmS, eval_Fminus_at _ sc hScS]; dsimp only [DC_M]; grind
  have hAC_eval : (peAC_S4 p).eval u r rp = (S * S * S * S) * AC_M := by
    change -(peDC_S3 p).eval u r rp * (peSmS p).eval u r rp - (mkMS p).eval u r rp * (peFplusS3 p (peSmS p)).eval u r rp = _
    rw [hDC_eval, hSmS, hMS, eval_Fplus_at _ sm hSmS]; dsimp only [AC_M]; grind
  have hPLo_eval : ∀ (t : Int),
      (pePLoS4 p (peC (S * t))).eval u r rp =
      (S * S * S * S) * (AC_M + DC_M * (2 * qi + t) + M * Fminus12 qi bi p.den p.D1n p.dp1n (2 * qi + t)) := by
    intro t
    have hs : (peAdd (pe2qS p) (peC (S * t))).eval u r rp = S * (2 * qi + t) := by
      change (pe2qS p).eval u r rp + S * t = _
      rw [h2qS]; grind
    change (peAC_S4 p).eval u r rp + (peDC_S3 p).eval u r rp * (peAdd (pe2qS p) (peC (S * t))).eval u r rp +
      (mkMS p).eval u r rp * (peFminusS3 p (peAdd (pe2qS p) (peC (S * t)))).eval u r rp = _
    rw [hAC_eval, hDC_eval, hMS, eval_Fminus_at _ (2 * qi + t) hs, hs]
    grind
  have hPHi_eval : ∀ (t : Int),
      (pePHiS4 p (peC (S * t))).eval u r rp =
      (S * S * S * S) * (AC_M + DC_M * (sc + 1 + t) + M * Fplus12 qi bi p.den p.D1n (sc + 1 + t)) := by
    intro t
    have hs : (peAdd (peAdd (peScS p) (peC S)) (peC (S * t))).eval u r rp = S * (sc + 1 + t) := by
      change (peScS p).eval u r rp + S + S * t = _
      rw [hScS]; grind
    change (peAC_S4 p).eval u r rp + (peDC_S3 p).eval u r rp * (peAdd (peAdd (peScS p) (peC S)) (peC (S * t))).eval u r rp +
      (mkMS p).eval u r rp * (peFplusS3 p (peAdd (peAdd (peScS p) (peC S)) (peC (S * t)))).eval u r rp = _
    rw [hAC_eval, hDC_eval, hMS, eval_Fplus_at _ (sc + 1 + t) hs, hs]
    grind

  have cancel_nn : ∀ {K x : Int}, 0 < K → 0 ≤ K * x → 0 ≤ x := by
    intro K x hK hKx
    by_cases hx : 0 ≤ x
    · exact hx
    · have := Int.mul_pos hK (by omega : 0 < -x); rw [Int.mul_neg] at this; omega
  have cancel_pos : ∀ {K x : Int}, 0 < K → 0 < K * x → 0 < x := by
    intro K x hK hKx
    by_cases hx : 0 < x
    · exact hx
    · have := Int.mul_nonneg (by omega : 0 ≤ K) (by omega : 0 ≤ -x); rw [Int.mul_neg] at this; omega

  have hnum_sm_ok : numCubic qi bi p.den p.D1n p.dp1n sm ≤ 0 := by
    dsimp only [PExpr.eval] at v_num_sm
    rw [eval_Num_at _ sm hSmS] at v_num_sm
    have := cancel_nn hSpos (by rw [Int.mul_neg]; exact v_num_sm); omega
  have hnum_2q_0 : 0 ≤ numCubic qi bi p.den p.D1n p.dp1n (2 * qi) := by
    rw [eval_Num_at _ (2 * qi) h2qS] at v_num_2q
    exact cancel_nn hSpos v_num_2q
  have hnum_2q_ok : ∀ s : Int, 2 * qi ≤ s → s ≤ sc → 0 ≤ numCubic qi bi p.den p.D1n p.dp1n s := by
    intro s hs1 _
    have hdiff_s : numCubic qi bi p.den p.D1n p.dp1n (2 * qi) - numCubic qi bi p.den p.D1n p.dp1n sm =
        (qi + 1) * (p.D1n - p.den - p.dp1n) := by
      dsimp only [numCubic, sm]; grind
    have hslope_nn : 0 ≤ p.D1n - p.den - p.dp1n := cancel_nn (by omega : 0 < qi + 1) (by omega)
    have hinc : numCubic qi bi p.den p.D1n p.dp1n s - numCubic qi bi p.den p.D1n p.dp1n (2 * qi) =
        (qi + 1) * (s - 2 * qi) * (p.D1n - p.den - p.dp1n) := by
      dsimp only [numCubic]; grind
    have hadd := Int.mul_nonneg (Int.mul_nonneg (by omega : 0 ≤ qi + 1) (by omega : 0 ≤ s - 2 * qi)) hslope_nn
    omega
  have hobj_ok : AC_M * qi + DC_M * bi < 0 := by
    dsimp only [peNegObjS4, peAdd, peMul, PExpr.eval] at v_neg_obj
    rw [hAC_eval, hDC_eval, hBS] at v_neg_obj
    have hq_eval : (mkQ p).eval u r rp = qi := by dsimp only [mkQ, peAdd, peC, PExpr.eval]; exact hqu
    rw [hq_eval] at v_neg_obj
    have hfact : -(S * S * S * S * AC_M * qi + S * S * S * DC_M * (S * bi)) =
        (S * S * S * S) * (-(AC_M * qi + DC_M * bi)) := by grind
    rw [hfact] at v_neg_obj
    have := cancel_pos hS4 v_neg_obj; omega
  have hlo_ok : ∀ s : Int, 2 * qi ≤ s → s ≤ sc →
      0 ≤ AC_M + DC_M * s + M * Fminus12 qi bi p.den p.D1n p.dp1n s := by
    intro s hs1 hs2
    let t : Int := s - 2 * qi
    have ht0 : 0 ≤ t := by omega
    have htd : t ≤ delta := by omega
    have hPlo_cubic : ∃ A0 A1 A2 A3 : Int, ∀ x : Int,
        AC_M + DC_M * (2 * qi + x) + M * Fminus12 qi bi p.den p.D1n p.dp1n (2 * qi + x) =
        A0 + A1 * x + A2 * (x * x) + A3 * (x * x * x) := by
      let c1 := p.D1n - p.den - p.dp1n
      let d0 := (qi + 1) * (2 * qi) - bi; let d1 := qi + 1
      let q0_s := 6 * qi * qi; let q1_s := 5 * qi
      let fD0 := d0 * (qi + 1) * (2 * qi) - qi * q0_s
      let fD1 := (d0 + d1 * (2 * qi)) * (qi + 1) - qi * q1_s
      let fD2 := d1 * (qi + 1) - qi
      let w0 := 13 * qi - d0
      let fW0 := 60 * qi * qi * (qi + 1) - 52 * qi * (qi + 1) * (2 * qi) + w0 * q0_s
      let fW1 := -52 * qi * (qi + 1) + w0 * q1_s - d1 * q0_s
      let fW2 := w0 - d1 * q1_s; let fW3 := -d1
      let n0 := (d0 - qi) * c1 + 20 * p.den * qi; let n1 := d1 * c1
      let e0 := (2 * qi) * (2 * qi - 1) - 8 * (qi + 1) * (2 * qi) + 20 * qi * (qi + 1)
      let e1 := 4 * qi - 1 - 8 * (qi + 1)
      refine ⟨AC_M + DC_M * (2 * qi) + M * (12 * (fD0 * p.D1n + fW0 * p.den) - n0 * e0),
              DC_M + M * (12 * (fD1 * p.D1n + fW1 * p.den) - (n0 * e1 + n1 * e0)),
              M * (12 * (fD2 * p.D1n + fW2 * p.den) - (n0 + n1 * e1)),
              M * (12 * (fW3 * p.den) - n1), ?_⟩
      intro x
      dsimp only [Fminus12, Fplus12, numCubic, E4]
      grind
    rcases hPlo_cubic with ⟨A0, A1, A2, A3, hA⟩
    have hroot : A0 + A1 * delta + A2 * (delta * delta) + A3 * (delta * delta * delta) = 0 := by
      rw [← hA delta, ← hsc_eq]; dsimp only [AC_M, DC_M, M]; grind
    have hrec := cubic_recover A0 A1 A2 A3
    have hfac := cubic_factor_at_root A0 A1 A2 A3 delta t hroot
    have hp0 : (pePLoS4 p (peC 0)).eval u r rp = (S * S * S * S) * (A0 + A1 * 0 + A2 * (0 * 0) + A3 * (0 * 0 * 0)) := by
      have h0 : peC 0 = peC (S * 0) := by simp [peC]
      rw [h0, hPLo_eval 0, hA 0]
    have hp1 : (pePLoS4 p (peC S)).eval u r rp = (S * S * S * S) * (A0 + A1 * 1 + A2 * (1 * 1) + A3 * (1 * 1 * 1)) := by
      have h1 : peC S = peC (S * 1) := by simp [peC]
      rw [h1, hPLo_eval 1, hA 1]
    have hp2 : (pePLoS4 p (peC (2 * S))).eval u r rp = (S * S * S * S) * (A0 + A1 * 2 + A2 * (2 * 2) + A3 * (2 * 2 * 2)) := by
      have h2 : peC (2 * S) = peC (S * 2) := by congr 1; omega
      rw [h2, hPLo_eval 2, hA 2]
    have hp3 : (pePLoS4 p (peC (3 * S))).eval u r rp = (S * S * S * S) * (A0 + A1 * 3 + A2 * (3 * 3) + A3 * (3 * 3 * 3)) := by
      have h3 : peC (3 * S) = peC (S * 3) := by congr 1; omega
      rw [h3, hPLo_eval 3, hA 3]
    have ha3_eval : (cubicCoeffs6 (pePLoS4 p (peC 0)) (pePLoS4 p (peC S))
        (pePLoS4 p (peC (2 * S))) (pePLoS4 p (peC (3 * S)))).2.2.2.eval u r rp =
        (S * S * S * S) * (6 * A3) := by
      change (pePLoS4 p (peC (3 * S))).eval u r rp - 3 * (pePLoS4 p (peC (2 * S))).eval u r rp +
             3 * (pePLoS4 p (peC S)).eval u r rp - (pePLoS4 p (peC 0)).eval u r rp = _
      rw [hp0, hp1, hp2, hp3, hrec.2.1]; grind
    have ha2_eval : (cubicCoeffs6 (pePLoS4 p (peC 0)) (pePLoS4 p (peC S))
        (pePLoS4 p (peC (2 * S))) (pePLoS4 p (peC (3 * S)))).2.2.1.eval u r rp =
        (S * S * S * S) * (6 * A2) := by
      change -3 * (pePLoS4 p (peC (3 * S))).eval u r rp + 12 * (pePLoS4 p (peC (2 * S))).eval u r rp -
             15 * (pePLoS4 p (peC S)).eval u r rp + 6 * (pePLoS4 p (peC 0)).eval u r rp = _
      rw [hp0, hp1, hp2, hp3, hrec.2.2.1]; grind
    have ha1_eval : (cubicCoeffs6 (pePLoS4 p (peC 0)) (pePLoS4 p (peC S))
        (pePLoS4 p (peC (2 * S))) (pePLoS4 p (peC (3 * S)))).2.1.eval u r rp =
        (S * S * S * S) * (6 * A1) := by
      change 2 * (pePLoS4 p (peC (3 * S))).eval u r rp - 9 * (pePLoS4 p (peC (2 * S))).eval u r rp +
             18 * (pePLoS4 p (peC S)).eval u r rp - 11 * (pePLoS4 p (peC 0)).eval u r rp = _
      rw [hp0, hp1, hp2, hp3, hrec.2.2.2]; grind
    have hc2_nn : 0 ≤ -(6 * A3) := by
      change 0 ≤ -((cubicCoeffs6 (pePLoS4 p (peC 0)) (pePLoS4 p (peC S))
        (pePLoS4 p (peC (2 * S))) (pePLoS4 p (peC (3 * S)))).2.2.2.eval u r rp) at v_qlo_c2
      rw [ha3_eval] at v_qlo_c2
      exact cancel_nn hS4 (by rw [Int.mul_neg]; exact v_qlo_c2)
    have hc1_nn : 0 ≤ -(6 * A2 + 6 * A3 * delta) := by
      change 0 ≤ -(S * (cubicCoeffs6 (pePLoS4 p (peC 0)) (pePLoS4 p (peC S))
          (pePLoS4 p (peC (2 * S))) (pePLoS4 p (peC (3 * S)))).2.2.1.eval u r rp +
          (cubicCoeffs6 (pePLoS4 p (peC 0)) (pePLoS4 p (peC S))
          (pePLoS4 p (peC (2 * S))) (pePLoS4 p (peC (3 * S)))).2.2.2.eval u r rp * (mkDeltaS p).eval u r rp) at v_qlo_c1
      rw [ha2_eval, ha3_eval, hDeltaS] at v_qlo_c1
      have hS5 : 0 < S * (S * S * S * S) := Int.mul_pos hSpos hS4
      have hf : -(S * (S * S * S * S * (6 * A2)) + S * S * S * S * (6 * A3) * (S * delta)) =
          (S * (S * S * S * S)) * (-(6 * A2 + 6 * A3 * delta)) := by grind
      rw [hf] at v_qlo_c1; exact cancel_nn hS5 v_qlo_c1
    have hc0_nn : 0 ≤ -(6 * A1 + 6 * A2 * delta + 6 * A3 * (delta * delta)) := by
      change 0 ≤ -((S * S) * (cubicCoeffs6 (pePLoS4 p (peC 0)) (pePLoS4 p (peC S))
          (pePLoS4 p (peC (2 * S))) (pePLoS4 p (peC (3 * S)))).2.1.eval u r rp +
          S * (cubicCoeffs6 (pePLoS4 p (peC 0)) (pePLoS4 p (peC S))
          (pePLoS4 p (peC (2 * S))) (pePLoS4 p (peC (3 * S)))).2.2.1.eval u r rp * (mkDeltaS p).eval u r rp +
          (cubicCoeffs6 (pePLoS4 p (peC 0)) (pePLoS4 p (peC S))
          (pePLoS4 p (peC (2 * S))) (pePLoS4 p (peC (3 * S)))).2.2.2.eval u r rp *
          ((mkDeltaS p).eval u r rp * (mkDeltaS p).eval u r rp)) at v_qlo_c0
      rw [ha1_eval, ha2_eval, ha3_eval, hDeltaS] at v_qlo_c0
      have hS6 : 0 < (S * S) * (S * S * S * S) := Int.mul_pos hS2 hS4
      have hf : -(S * S * (S * S * S * S * (6 * A1)) + S * (S * S * S * S * (6 * A2)) * (S * delta) +
            S * S * S * S * (6 * A3) * (S * delta * (S * delta))) =
          ((S * S) * (S * S * S * S)) * (-(6 * A1 + 6 * A2 * delta + 6 * A3 * (delta * delta))) := by grind
      rw [hf] at v_qlo_c0; exact cancel_nn hS6 v_qlo_c0
    have hq_nn : 0 ≤ (-(6 * A1 + 6 * A2 * delta + 6 * A3 * (delta * delta))) +
        (-(6 * A2 + 6 * A3 * delta)) * t + (-(6 * A3)) * (t * t) := by
      have h1 := Int.mul_nonneg hc1_nn ht0
      have h2 := Int.mul_nonneg hc2_nn (Int.mul_nonneg ht0 ht0)
      omega
    have h6_nn : 0 ≤ 6 * (A0 + A1 * t + A2 * (t * t) + A3 * (t * t * t)) := by
      rw [hfac]; exact Int.mul_nonneg (by omega : 0 ≤ delta - t) hq_nn
    have hs_eq : 2 * qi + t = s := by omega
    rw [← hs_eq, hA t]; omega
  have hhi_ok : ∀ s : Int, sc + 1 ≤ s → s ≤ bi - (qi - 1) * sm →
      0 ≤ AC_M + DC_M * s + M * Fplus12 qi bi p.den p.D1n s := by
    intro s hs1 hs2
    let t : Int := s - (sc + 1)
    let T : Int := qi - 2
    have hT_pos : 0 < T := by omega
    have ht0 : 0 ≤ t := by omega
    have htT : t ≤ T := by
      have : bi - (qi - 1) * sm - (sc + 1) = qi - 2 := by grind
      omega
    have hPhi_cubic : ∃ B0 B1 B2 B3 : Int, ∀ x : Int,
        AC_M + DC_M * (sc + 1 + x) + M * Fplus12 qi bi p.den p.D1n (sc + 1 + x) =
        B0 + B1 * x + B2 * (x * x) + B3 * (x * x * x) := by
      let s0 := sc + 1
      let d0 := (qi + 1) * s0 - bi; let d1 := qi + 1
      let q0_s := s0 * s0 + qi * s0; let q1_s := 2 * s0 + qi
      let fD0 := d0 * (qi + 1) * s0 - qi * q0_s
      let fD1 := (d0 + d1 * s0) * (qi + 1) - qi * q1_s
      let fD2 := d1 * (qi + 1) - qi
      let w0 := 13 * qi - d0
      let fW0 := 60 * qi * qi * (qi + 1) - 52 * qi * (qi + 1) * s0 + w0 * q0_s
      let fW1 := -52 * qi * (qi + 1) + w0 * q1_s - d1 * q0_s
      let fW2 := w0 - d1 * q1_s; let fW3 := -d1
      refine ⟨AC_M + DC_M * s0 + M * (12 * (fD0 * p.D1n + fW0 * p.den)),
              DC_M + M * (12 * (fD1 * p.D1n + fW1 * p.den)),
              M * (12 * (fD2 * p.D1n + fW2 * p.den)),
              M * (12 * (fW3 * p.den)), ?_⟩
      intro x
      dsimp only [Fplus12]
      grind
    rcases hPhi_cubic with ⟨B0, B1, B2, B3, hB⟩
    have hrec := cubic_recover B0 B1 B2 B3
    have hp0 : (pePHiS4 p (peC 0)).eval u r rp = (S * S * S * S) * (B0 + B1 * 0 + B2 * (0 * 0) + B3 * (0 * 0 * 0)) := by
      have h0 : peC 0 = peC (S * 0) := by simp [peC]
      rw [h0, hPHi_eval 0, hB 0]
    have hp1 : (pePHiS4 p (peC S)).eval u r rp = (S * S * S * S) * (B0 + B1 * 1 + B2 * (1 * 1) + B3 * (1 * 1 * 1)) := by
      have h1 : peC S = peC (S * 1) := by simp [peC]
      rw [h1, hPHi_eval 1, hB 1]
    have hp2 : (pePHiS4 p (peC (2 * S))).eval u r rp = (S * S * S * S) * (B0 + B1 * 2 + B2 * (2 * 2) + B3 * (2 * 2 * 2)) := by
      have h2 : peC (2 * S) = peC (S * 2) := by congr 1; omega
      rw [h2, hPHi_eval 2, hB 2]
    have hp3 : (pePHiS4 p (peC (3 * S))).eval u r rp = (S * S * S * S) * (B0 + B1 * 3 + B2 * (3 * 3) + B3 * (3 * 3 * 3)) := by
      have h3 : peC (3 * S) = peC (S * 3) := by congr 1; omega
      rw [h3, hPHi_eval 3, hB 3]
    have hB0_nn : 0 ≤ B0 := by
      rw [hp0] at v_hi0; have := cancel_nn hS4 v_hi0; omega
    have hBEnd_nn : 0 ≤ B0 + B1 * T + B2 * (T * T) + B3 * (T * T * T) := by
      have harg : (peMul (peC S) (peSub (mkQ p) (peC 2))).eval u r rp = S * T := by
        change S * ((p.q0 + u) - 2) = S * T
        rw [hqu]
      have hpe : (pePHiS4 p (peMul (peC S) (peSub (mkQ p) (peC 2)))).eval u r rp =
                 (pePHiS4 p (peC (S * T))).eval u r rp := by
        have hs1_eq : (peAdd (peAdd (peScS p) (peC S)) (peMul (peC S) (peSub (mkQ p) (peC 2)))).eval u r rp =
                      (peAdd (peAdd (peScS p) (peC S)) (peC (S * T))).eval u r rp := by
          change (peScS p).eval u r rp + S + (peMul (peC S) (peSub (mkQ p) (peC 2))).eval u r rp =
                 (peScS p).eval u r rp + S + S * T
          rw [harg]
        change (peAC_S4 p).eval u r rp +
            (peDC_S3 p).eval u r rp * (peAdd (peAdd (peScS p) (peC S)) (peMul (peC S) (peSub (mkQ p) (peC 2)))).eval u r rp +
            (mkMS p).eval u r rp * (peFplusS3 p (peAdd (peAdd (peScS p) (peC S)) (peMul (peC S) (peSub (mkQ p) (peC 2))))).eval u r rp =
            (peAC_S4 p).eval u r rp +
            (peDC_S3 p).eval u r rp * (peAdd (peAdd (peScS p) (peC S)) (peC (S * T))).eval u r rp +
            (mkMS p).eval u r rp * (peFplusS3 p (peAdd (peAdd (peScS p) (peC S)) (peC (S * T)))).eval u r rp
        rw [hs1_eq, (eval_PExpr_subst (p := p) hs1_eq).1]
      rw [hpe, hPHi_eval T, hB T] at v_hiEnd
      exact cancel_nn hS4 v_hiEnd
    have hB2_np : 0 ≤ -B2 := by
      change 0 ≤ -(-3 * (pePHiS4 p (peC (3 * S))).eval u r rp + 12 * (pePHiS4 p (peC (2 * S))).eval u r rp -
                   15 * (pePHiS4 p (peC S)).eval u r rp + 6 * (pePHiS4 p (peC 0)).eval u r rp) at v_nh2
      rw [hp0, hp1, hp2, hp3] at v_nh2
      have h6 : 0 ≤ (S * S * S * S) * (-(6 * B2)) := by grind
      have := cancel_nn hS4 h6; omega
    have hB3_np : 0 ≤ -B3 := by
      change 0 ≤ -((pePHiS4 p (peC (3 * S))).eval u r rp - 3 * (pePHiS4 p (peC (2 * S))).eval u r rp +
                   3 * (pePHiS4 p (peC S)).eval u r rp - (pePHiS4 p (peC 0)).eval u r rp) at v_nh3
      rw [hp0, hp1, hp2, hp3] at v_nh3
      have h6 : 0 ≤ (S * S * S * S) * (-(6 * B3)) := by grind
      have := cancel_nn hS4 h6; omega
    have hcc := concave_cubic_nonneg B0 B1 (-B2) (-B3) T t hT_pos ht0 htT hB2_np hB3_np hB0_nn
      (by simp only [Int.neg_mul]; omega)
    have hs_eq : sc + 1 + t = s := by omega
    rw [← hs_eq, hB t]
    simp only [Int.neg_mul] at hcc; omega
  exact cubic_flag_contradiction B p.den p.D1n p.dp1n (by omega) (by omega)
    hnum_sm_ok hnum_2q_ok hlo_ok hhi_ok hobj_ok

end BernsteinCert

/-! ## Section 3: Kernel-Verified Infinite-Family Asymptotic World Records (All `q`) -/

def params_7_12 : AsympParams :=
  { c_num := 7, c_den := 12, den := 3, D1n := -30, dp1n := -136, q0 := 300 }

def params_059 : AsympParams :=
  { c_num := 59, c_den := 100, den := 4, D1n := -39, dp1n := -179, q0 := 600 }

def params_0595 : AsympParams :=
  { c_num := 119, c_den := 200, den := 20, D1n := -191, dp1n := -884, q0 := 15000 }

theorem cert_7_12_ok : checkAsympCert params_7_12 4 = true := by decide
theorem cert_059_ok : checkAsympCert params_059 4 = true := by decide
theorem cert_0595_ok : checkAsympCert params_0595 4 = true := by decide

/-- **Infinite-Family Theorem 1 (`c = 7/12 ≈ 0.58333`, all `q ≥ 300`, even and odd):**
No `Affine3DBlocker q (2*q^2 + (7*q)/12)` exists for any `q ≥ 300`. -/
theorem no_blocker_7_12 (q : Nat) (hq : 300 ≤ q) :
    ¬ Nonempty (Affine3DBlocker q (2 * q * q + (7 * q) / 12)) := by
  have h := checkAsympCert_sound params_7_12 4 cert_7_12_ok q (by dsimp [params_7_12]; omega) (by omega)
  dsimp only [params_7_12] at h
  have hdiv : (7 * (q : Int)) / 12 = (((7 * q) / 12 : Nat) : Int) := by omega
  have hnn : 0 ≤ (7 * (q : Int)) / 12 := by omega
  have hnat : ((2 * q * q + (7 * q) / 12 : Nat) : Int) =
      2 * (q : Int) * (q : Int) + (7 * (q : Int)) / 12 := by
    rw [Int.natCast_add, Int.natCast_mul, Int.natCast_mul, hdiv]; rfl
  have hto : (2 * (q : Int) * (q : Int) + (7 * (q : Int)) / 12).toNat = 2 * q * q + (7 * q) / 12 := by
    omega
  rw [hto] at h
  exact h hnn hnat

/-- **Infinite-Family Theorem 2 (`c = 59/100 = 0.59`, all `q ≥ 600`, even and odd):**
No `Affine3DBlocker q (2*q^2 + (59*q)/100)` exists for any `q ≥ 600`. -/
theorem no_blocker_059 (q : Nat) (hq : 600 ≤ q) :
    ¬ Nonempty (Affine3DBlocker q (2 * q * q + (59 * q) / 100)) := by
  have h := checkAsympCert_sound params_059 4 cert_059_ok q (by dsimp [params_059]; omega) (by omega)
  dsimp only [params_059] at h
  have hdiv : (59 * (q : Int)) / 100 = (((59 * q) / 100 : Nat) : Int) := by omega
  have hnn : 0 ≤ (59 * (q : Int)) / 100 := by omega
  have hnat : ((2 * q * q + (59 * q) / 100 : Nat) : Int) =
      2 * (q : Int) * (q : Int) + (59 * (q : Int)) / 100 := by
    rw [Int.natCast_add, Int.natCast_mul, Int.natCast_mul, hdiv]; rfl
  have hto : (2 * (q : Int) * (q : Int) + (59 * (q : Int)) / 100).toNat = 2 * q * q + (59 * q) / 100 := by
    omega
  rw [hto] at h
  exact h hnn hnat

/-- **Infinite-Family Theorem 3 (`c = 119/200 = 0.595`, all `q ≥ 15000`, even and odd):**
No `Affine3DBlocker q (2*q^2 + (119*q)/200)` exists for any `q ≥ 15000`.
Improves Elsholtz–Führer–Füredi–Kovács–Pach–Simon–Velich (2025, `√2 - 1 ≈ 0.41421`)
by `+43.65%` in the linear term for all sufficiently large prime powers `q`! -/
theorem no_blocker_0595 (q : Nat) (hq : 15000 ≤ q) :
    ¬ Nonempty (Affine3DBlocker q (2 * q * q + (119 * q) / 200)) := by
  have h := checkAsympCert_sound params_0595 4 cert_0595_ok q (by dsimp [params_0595]; omega) (by omega)
  dsimp only [params_0595] at h
  have hdiv : (119 * (q : Int)) / 200 = (((119 * q) / 200 : Nat) : Int) := by omega
  have hnn : 0 ≤ (119 * (q : Int)) / 200 := by omega
  have hnat : ((2 * q * q + (119 * q) / 200 : Nat) : Int) =
      2 * (q : Int) * (q : Int) + (119 * (q : Int)) / 200 := by
    rw [Int.natCast_add, Int.natCast_mul, Int.natCast_mul, hdiv]; rfl
  have hto : (2 * (q : Int) * (q : Int) + (119 * (q : Int)) / 200).toNat = 2 * q * q + (119 * q) / 200 := by
    omega
  rw [hto] at h
  exact h hnn hnat

end AG3Q
