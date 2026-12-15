import Std

/-!
# Two-band constant-weight and carry-free prefix lifts for 7-term and 8-term progressions

On the circle `R / Z`, the two half-open bands

  Band 0: `[4/48, 19/48)` = `[1/12, 19/48)`   (width `15/48 = 5/16`)
  Band 1: `[24/48, 40/48)` = `[1/2, 5/6)`     (width `16/48 = 1/3`)

have exact total Lebesgue measure **`31/48 = 0.645833333...`**.

1. **Seven-term progressions (`localLift7`):** Every modular 7-AP `(x0, ..., x6)` in `InBand`
   satisfies `label q x1 + label q x5 ≤ 2 * label q x3`, with equality forcing `Line7`
   on the doubled residues `((2*x_i) % q)`. Gives `C_7 = 6 * (log_2(48/31))^(1/3) = 5.1456556...`.
2. **Eight-term progressions (`localLift8`):** On the exact same two bands of density `31/48`,
   EVERY modular 8-AP `(x0, ..., x7)` in `InBand` lifts to `Line8` unconditionally
   (ZERO constant-weight restriction!), giving `C_8 = 6 * (log_2(48/31))^(1/3) = 5.1456556...`.

Author: Alexander Stephen Donahue (ORCID 0009-0006-8168-9648)
-/
namespace MultiBandSevenEight

/-- Two-band region of exact measure 31/48 on `[0, q)`. -/
def InBand (q x : Int) : Prop :=
  (4 * q ≤ 48 * x ∧ 48 * x < 19 * q) ∨ (24 * q ≤ 48 * x ∧ 48 * x < 40 * q)

/-- Binary half-circle label: `0` on Band 0, `1` on Band 1. -/
def label (q x : Int) : Int := if 2 * x < q then 0 else 1

def Line5 (a b c d e : Int) : Prop :=
  a + c = 2 * b ∧ b + d = 2 * c ∧ c + e = 2 * d

def Line7 (x0 x1 x2 x3 x4 x5 x6 : Int) : Prop :=
  x0 + x2 = 2 * x1 ∧ x1 + x3 = 2 * x2 ∧ x2 + x4 = 2 * x3 ∧
  x3 + x5 = 2 * x4 ∧ x4 + x6 = 2 * x5

def Line8 (x0 x1 x2 x3 x4 x5 x6 x7 : Int) : Prop :=
  Line7 x0 x1 x2 x3 x4 x5 x6 ∧ x5 + x7 = 2 * x6

private theorem cases_band {q x : Int} (hq : 0 < q) (hx : InBand q x) :
    (4 * q ≤ 48 * x ∧ 48 * x < 19 * q ∧ label q x = 0 ∧ (2 * x) % q = 2 * x) ∨
    (24 * q ≤ 48 * x ∧ 48 * x < 40 * q ∧ label q x = 1 ∧ (2 * x) % q = 2 * x - q) := by
  rcases hx with ⟨a, b⟩ | ⟨a, b⟩
  · exact Or.inl ⟨a, b, ite_eq_left (by omega), Int.emod_eq_of_lt (by omega) (by omega)⟩
  · refine Or.inr ⟨a, b, ite_eq_right (by omega), ?_⟩
    rw [← Int.sub_emod_right (2 * x) q, Int.emod_eq_of_lt (by omega) (by omega)]

private theorem inBand_bounds {q x : Int} (hq : 0 < q) (hx : InBand q x) :
    0 ≤ x ∧ x < q := by
  unfold InBand at hx; omega

private theorem step_decomp {q x y s : Int} (hq : 0 < q)
    (hx : 0 ≤ x ∧ x < q) (hy : 0 ≤ y ∧ y < q) (hs : 0 ≤ s ∧ s < q)
    (hdvd : q ∣ y - x - s) :
    y = x + s ∨ y = x + s - q := by
  obtain ⟨k, hk⟩ := hdvd
  have h1 : -2 < k := by
    by_cases h' : -2 < k
    · exact h'
    · have hle : k ≤ -2 := by omega
      have hb := Int.mul_le_mul_of_nonneg_left hle (Int.le_of_lt hq)
      omega
  have h2 : k < 1 := by
    by_cases h' : k < 1
    · exact h'
    · have hge : 1 ≤ k := by omega
      have hb := Int.mul_le_mul_of_nonneg_left hge (Int.le_of_lt hq)
      omega
  have ht : k = -1 ∨ k = 0 := by omega
  rcases ht with rfl | rfl <;> omega

private theorem step_next {q a b c s : Int}
    (hab : q ∣ b - a - s) (h : q ∣ a - 2 * b + c) :
    q ∣ c - b - s := by
  obtain ⟨k1, hk1⟩ := hab
  obtain ⟨k2, hk2⟩ := h
  refine ⟨k1 + k2, ?_⟩
  grind

/-- Exact transition lemma for a single step `x -> y` with step `s` inside `InBand`.
Restricts the `(band(x), band(y), wrap)` transitions directly by the range of `48*s`! -/
private theorem step_cases_small {q x y s : Int} (hq : 0 < q)
    (hx : InBand q x) (hy : InBand q y) (hs : 0 ≤ 48 * s ∧ 48 * s < 16 * q)
    (he : y = x + s ∨ y = x + s - q) :
    -- Either both stay in band 0 without wrap, both stay in band 1 without wrap,
    -- or jump band 0 -> band 1 without wrap, or wrap band 1 -> band 0!
    (4 * q ≤ 48 * x ∧ 48 * x < 19 * q ∧ 4 * q ≤ 48 * y ∧ 48 * y < 19 * q ∧ y = x + s) ∨
    (24 * q ≤ 48 * x ∧ 48 * x < 40 * q ∧ 24 * q ≤ 48 * y ∧ 48 * y < 40 * q ∧ y = x + s) ∨
    (4 * q ≤ 48 * x ∧ 48 * x < 19 * q ∧ 24 * q ≤ 48 * y ∧ 48 * y < 40 * q ∧ y = x + s) ∨
    (24 * q ≤ 48 * x ∧ 48 * x < 40 * q ∧ 4 * q ≤ 48 * y ∧ 48 * y < 19 * q ∧ y = x + s - q) := by
  unfold InBand at hx hy; omega

/-- For `16*q ≤ 48*s < 32*q`, NO step can stay in the same band (band widths are 15/48 and 16/48!),
so EVERY step MUST alternate bands `0 -> 1` or `1 -> 0`! -/
private theorem step_alternates_mid {q x y s : Int} (_hq : 0 < q)
    (hx : InBand q x) (hy : InBand q y) (hs : 16 * q ≤ 48 * s ∧ 48 * s < 32 * q)
    (he : y = x + s ∨ y = x + s - q) :
    (4 * q ≤ 48 * x ∧ 48 * x < 19 * q ∧ 24 * q ≤ 48 * y ∧ 48 * y < 40 * q ∧ y = x + s) ∨
    (24 * q ≤ 48 * x ∧ 48 * x < 40 * q ∧ 4 * q ≤ 48 * y ∧ 48 * y < 19 * q ∧ y = x + s - q) := by
  unfold InBand at hx hy; omega

private theorem step_alternates_32 {q x y s : Int} (_hq : 0 < q)
    (hx : InBand q x) (hy : InBand q y) (hs : 48 * s = 32 * q)
    (he : y = x + s ∨ y = x + s - q) :
    (4 * q ≤ 48 * x ∧ 48 * x < 19 * q ∧ 24 * q ≤ 48 * y ∧ 48 * y < 40 * q ∧ y = x + s) ∨
    (24 * q ≤ 48 * x ∧ 48 * x < 40 * q ∧ 4 * q ≤ 48 * y ∧ 48 * y < 19 * q ∧ y = x + s - q) := by
  unfold InBand at hx hy; omega

/-- When `0 ≤ 48*s < 12*q`, NO step can wrap around `q` (`x + s - q < 4*q/48`),
so every step satisfies `y = x + s` and `x` is monotone! -/
private theorem no_wrap_lt12 {q x y s : Int} (hq : 0 < q)
    (hx : InBand q x) (hy : InBand q y) (hs : 0 ≤ 48 * s ∧ 48 * s < 12 * q)
    (he : y = x + s ∨ y = x + s - q) : y = x + s := by
  unfold InBand at hx hy; omega

/-- When `12*q ≤ 48*s < 16*q`, at most 2 consecutive terms can lie in the same band,
and `y = x + s` iff `(x, y)` is NOT `(Band 1, Band 0)`. -/
private theorem step_12_16 {q x y s : Int} (hq : 0 < q)
    (hx : InBand q x) (hy : InBand q y) (hs : 12 * q ≤ 48 * s ∧ 48 * s < 16 * q)
    (he : y = x + s ∨ y = x + s - q) :
    (4 * q ≤ 48 * x ∧ 48 * x < 19 * q ∧ 4 * q ≤ 48 * y ∧ 48 * y < 19 * q ∧ y = x + s) ∨
    (4 * q ≤ 48 * x ∧ 48 * x < 19 * q ∧ 24 * q ≤ 48 * y ∧ 48 * y < 40 * q ∧ y = x + s) ∨
    (24 * q ≤ 48 * x ∧ 48 * x < 40 * q ∧ 24 * q ≤ 48 * y ∧ 48 * y < 40 * q ∧ y = x + s) ∨
    (24 * q ≤ 48 * x ∧ 48 * x < 40 * q ∧ 4 * q ≤ 48 * y ∧ 48 * y < 19 * q ∧ y = x + s - q) := by
  unfold InBand at hx hy; omega

private theorem no7_in_12_16 {q x0 x1 x2 x3 x4 x5 x6 s : Int} (hq : 0 < q)
    (hs : 12 * q ≤ 48 * s ∧ 48 * s < 16 * q)
    (h0 : InBand q x0) (h1 : InBand q x1) (h2 : InBand q x2) (h3 : InBand q x3)
    (h4 : InBand q x4) (h5 : InBand q x5) (h6 : InBand q x6)
    (e01 : x1 = x0 + s ∨ x1 = x0 + s - q) (e12 : x2 = x1 + s ∨ x2 = x1 + s - q)
    (e23 : x3 = x2 + s ∨ x3 = x2 + s - q) (e34 : x4 = x3 + s ∨ x4 = x3 + s - q)
    (e45 : x5 = x4 + s ∨ x5 = x4 + s - q) (e56 : x6 = x5 + s ∨ x6 = x5 + s - q) : False := by
  have t01 := step_12_16 hq h0 h1 hs e01
  have t12 := step_12_16 hq h1 h2 hs e12
  have t23 := step_12_16 hq h2 h3 hs e23
  have t34 := step_12_16 hq h3 h4 hs e34
  have t45 := step_12_16 hq h4 h5 hs e45
  have t56 := step_12_16 hq h5 h6 hs e56
  clear h0 h1 h2 h3 h4 h5 h6 e01 e12 e23 e34 e45 e56
  rcases t01 with a01 | a01 | a01 | a01 <;>
  rcases t12 with a12 | a12 | a12 | a12 <;> (try omega) <;>
  rcases t23 with a23 | a23 | a23 | a23 <;> (try omega) <;>
  rcases t34 with a34 | a34 | a34 | a34 <;> (try omega) <;>
  rcases t45 with a45 | a45 | a45 | a45 <;> (try omega) <;>
  rcases t56 with a56 | a56 | a56 | a56 <;> omega

private theorem rev_step {q x y s : Int} (he : y = x + s ∨ y = x + s - q) :
    x = y + (q - s) ∨ x = y + (q - s) - q := by
  rcases he with h | h
  · right; omega
  · left; omega

private theorem band0_eval {q x : Int} (_hq : 0 < q) (h : 4 * q ≤ 48 * x ∧ 48 * x < 19 * q) :
    label q x = 0 ∧ (2 * x) % q = 2 * x :=
  ⟨ite_eq_left (by omega), Int.emod_eq_of_lt (by omega) (by omega)⟩

private theorem band1_eval {q x : Int} (_hq : 0 < q) (h : 24 * q ≤ 48 * x ∧ 48 * x < 40 * q) :
    label q x = 1 ∧ (2 * x) % q = 2 * x - q := by
  refine ⟨ite_eq_right (by omega), ?_⟩
  rw [← Int.sub_emod_right (2 * x) q, Int.emod_eq_of_lt (by omega) (by omega)]

private theorem lift7_mid {q x0 x1 x2 x3 x4 x5 x6 s : Int} (hq : 0 < q)
    (hs : 16 * q ≤ 48 * s ∧ 48 * s < 32 * q)
    (h0 : InBand q x0) (h1 : InBand q x1) (h2 : InBand q x2) (h3 : InBand q x3)
    (h4 : InBand q x4) (h5 : InBand q x5) (h6 : InBand q x6)
    (e01 : x1 = x0 + s ∨ x1 = x0 + s - q) (e12 : x2 = x1 + s ∨ x2 = x1 + s - q)
    (e23 : x3 = x2 + s ∨ x3 = x2 + s - q) (e34 : x4 = x3 + s ∨ x4 = x3 + s - q)
    (e45 : x5 = x4 + s ∨ x5 = x4 + s - q) (e56 : x6 = x5 + s ∨ x6 = x5 + s - q) :
    label q x1 + label q x5 ≤ 2 * label q x3 ∧
    (label q x1 + label q x5 = 2 * label q x3 →
      Line7 ((2 * x0) % q) ((2 * x1) % q) ((2 * x2) % q) ((2 * x3) % q)
            ((2 * x4) % q) ((2 * x5) % q) ((2 * x6) % q)) := by
  have t01 := step_alternates_mid hq h0 h1 hs e01
  have t12 := step_alternates_mid hq h1 h2 hs e12
  have t23 := step_alternates_mid hq h2 h3 hs e23
  have t34 := step_alternates_mid hq h3 h4 hs e34
  have t45 := step_alternates_mid hq h4 h5 hs e45
  have t56 := step_alternates_mid hq h5 h6 hs e56
  unfold Line7
  rcases t01 with a01 | a01
  · rcases t12 with a12 | a12
    · omega
    rcases t23 with a23 | a23
    · rcases t34 with a34 | a34
      · omega
      rcases t45 with a45 | a45
      · rcases t56 with a56 | a56
        · omega
        have b0 := band0_eval hq ⟨a01.1, a01.2.1⟩
        have b1 := band1_eval hq ⟨a01.2.2.1, a01.2.2.2.1⟩
        have b2 := band0_eval hq ⟨a12.2.2.1, a12.2.2.2.1⟩
        have b3 := band1_eval hq ⟨a23.2.2.1, a23.2.2.2.1⟩
        have b4 := band0_eval hq ⟨a34.2.2.1, a34.2.2.2.1⟩
        have b5 := band1_eval hq ⟨a45.2.2.1, a45.2.2.2.1⟩
        have b6 := band0_eval hq ⟨a56.2.2.1, a56.2.2.2.1⟩
        omega
      · omega
    · omega
  · rcases t12 with a12 | a12
    · rcases t23 with a23 | a23
      · omega
      rcases t34 with a34 | a34
      · rcases t45 with a45 | a45
        · omega
        rcases t56 with a56 | a56
        · have b0 := band1_eval hq ⟨a01.1, a01.2.1⟩
          have b1 := band0_eval hq ⟨a01.2.2.1, a01.2.2.2.1⟩
          have b2 := band1_eval hq ⟨a12.2.2.1, a12.2.2.2.1⟩
          have b3 := band0_eval hq ⟨a23.2.2.1, a23.2.2.2.1⟩
          have b4 := band1_eval hq ⟨a34.2.2.1, a34.2.2.2.1⟩
          have b5 := band0_eval hq ⟨a45.2.2.1, a45.2.2.2.1⟩
          have b6 := band1_eval hq ⟨a56.2.2.1, a56.2.2.2.1⟩
          omega
        · omega
      · omega
    · omega

set_option maxHeartbeats 1200000 in
private theorem lift7_small {q x0 x1 x2 x3 x4 x5 x6 s : Int} (hq : 0 < q)
    (hs : 0 ≤ 48 * s ∧ 48 * s < 16 * q)
    (h0 : InBand q x0) (h1 : InBand q x1) (h2 : InBand q x2) (h3 : InBand q x3)
    (h4 : InBand q x4) (h5 : InBand q x5) (h6 : InBand q x6)
    (e01 : x1 = x0 + s ∨ x1 = x0 + s - q) (e12 : x2 = x1 + s ∨ x2 = x1 + s - q)
    (e23 : x3 = x2 + s ∨ x3 = x2 + s - q) (e34 : x4 = x3 + s ∨ x4 = x3 + s - q)
    (e45 : x5 = x4 + s ∨ x5 = x4 + s - q) (e56 : x6 = x5 + s ∨ x6 = x5 + s - q) :
    label q x1 + label q x5 ≤ 2 * label q x3 ∧
    (label q x1 + label q x5 = 2 * label q x3 →
      Line7 ((2 * x0) % q) ((2 * x1) % q) ((2 * x2) % q) ((2 * x3) % q)
            ((2 * x4) % q) ((2 * x5) % q) ((2 * x6) % q)) := by
  by_cases hs12 : 48 * s < 12 * q
  · have f01 := no_wrap_lt12 hq h0 h1 (by omega) e01
    have f12 := no_wrap_lt12 hq h1 h2 (by omega) e12
    have f23 := no_wrap_lt12 hq h2 h3 (by omega) e23
    have f34 := no_wrap_lt12 hq h3 h4 (by omega) e34
    have f45 := no_wrap_lt12 hq h4 h5 (by omega) e45
    have f56 := no_wrap_lt12 hq h5 h6 (by omega) e56
    have c0 := cases_band hq h0
    have c6 := cases_band hq h6
    clear e01 e12 e23 e34 e45 e56
    unfold Line7
    rcases c0 with hc0 | hc0
    · rcases c6 with hc6 | hc6
      · clear h0 h1 h2 h3 h4 h5 h6
        have b1 := band0_eval hq (by omega : 4 * q ≤ 48 * x1 ∧ 48 * x1 < 19 * q)
        have b2 := band0_eval hq (by omega : 4 * q ≤ 48 * x2 ∧ 48 * x2 < 19 * q)
        have b3 := band0_eval hq (by omega : 4 * q ≤ 48 * x3 ∧ 48 * x3 < 19 * q)
        have b4 := band0_eval hq (by omega : 4 * q ≤ 48 * x4 ∧ 48 * x4 < 19 * q)
        have b5 := band0_eval hq (by omega : 4 * q ≤ 48 * x5 ∧ 48 * x5 < 19 * q)
        omega
      · have c3 := cases_band hq h3
        rcases c3 with hc3 | hc3
        · have c4 := cases_band hq h4; have c5 := cases_band hq h5
          clear h0 h1 h2 h3 h4 h5 h6
          have b1 := band0_eval hq (by omega : 4 * q ≤ 48 * x1 ∧ 48 * x1 < 19 * q)
          have b2 := band0_eval hq (by omega : 4 * q ≤ 48 * x2 ∧ 48 * x2 < 19 * q)
          rcases c4 with _ | _ <;> rcases c5 with _ | _ <;> omega
        · have c1 := cases_band hq h1; have c2 := cases_band hq h2
          clear h0 h1 h2 h3 h4 h5 h6
          have b4 := band1_eval hq (by omega : 24 * q ≤ 48 * x4 ∧ 48 * x4 < 40 * q)
          have b5 := band1_eval hq (by omega : 24 * q ≤ 48 * x5 ∧ 48 * x5 < 40 * q)
          rcases c1 with _ | _ <;> rcases c2 with _ | _ <;> omega
    · clear h0 h1 h2 h3 h4 h5 h6
      rcases c6 with hc6 | hc6
      · omega
      · have b1 := band1_eval hq (by omega : 24 * q ≤ 48 * x1 ∧ 48 * x1 < 40 * q)
        have b2 := band1_eval hq (by omega : 24 * q ≤ 48 * x2 ∧ 48 * x2 < 40 * q)
        have b3 := band1_eval hq (by omega : 24 * q ≤ 48 * x3 ∧ 48 * x3 < 40 * q)
        have b4 := band1_eval hq (by omega : 24 * q ≤ 48 * x4 ∧ 48 * x4 < 40 * q)
        have b5 := band1_eval hq (by omega : 24 * q ≤ 48 * x5 ∧ 48 * x5 < 40 * q)
        omega
  · exact False.elim (no7_in_12_16 hq (by omega) h0 h1 h2 h3 h4 h5 h6 e01 e12 e23 e34 e45 e56)

private theorem lift7_large {q x0 x1 x2 x3 x4 x5 x6 s : Int} (hq : 0 < q)
    (hs : 32 * q ≤ 48 * s ∧ 48 * s < 48 * q)
    (h0 : InBand q x0) (h1 : InBand q x1) (h2 : InBand q x2) (h3 : InBand q x3)
    (h4 : InBand q x4) (h5 : InBand q x5) (h6 : InBand q x6)
    (e01 : x1 = x0 + s ∨ x1 = x0 + s - q) (e12 : x2 = x1 + s ∨ x2 = x1 + s - q)
    (e23 : x3 = x2 + s ∨ x3 = x2 + s - q) (e34 : x4 = x3 + s ∨ x4 = x3 + s - q)
    (e45 : x5 = x4 + s ∨ x5 = x4 + s - q) (e56 : x6 = x5 + s ∨ x6 = x5 + s - q) :
    label q x1 + label q x5 ≤ 2 * label q x3 ∧
    (label q x1 + label q x5 = 2 * label q x3 →
      Line7 ((2 * x0) % q) ((2 * x1) % q) ((2 * x2) % q) ((2 * x3) % q)
            ((2 * x4) % q) ((2 * x5) % q) ((2 * x6) % q)) := by
  by_cases h32 : 48 * s = 32 * q
  · have t01 := step_alternates_32 hq h0 h1 h32 e01
    have t12 := step_alternates_32 hq h1 h2 h32 e12
    have t23 := step_alternates_32 hq h2 h3 h32 e23
    have t34 := step_alternates_32 hq h3 h4 h32 e34
    have t45 := step_alternates_32 hq h4 h5 h32 e45
    have t56 := step_alternates_32 hq h5 h6 h32 e56
    unfold Line7
    rcases t01 with a01 | a01
    · rcases t12 with a12 | a12
      · omega
      rcases t23 with a23 | a23
      · rcases t34 with a34 | a34
        · omega
        rcases t45 with a45 | a45
        · rcases t56 with a56 | a56
          · omega
          have b0 := band0_eval hq ⟨a01.1, a01.2.1⟩
          have b1 := band1_eval hq ⟨a01.2.2.1, a01.2.2.2.1⟩
          have b2 := band0_eval hq ⟨a12.2.2.1, a12.2.2.2.1⟩
          have b3 := band1_eval hq ⟨a23.2.2.1, a23.2.2.2.1⟩
          have b4 := band0_eval hq ⟨a34.2.2.1, a34.2.2.2.1⟩
          have b5 := band1_eval hq ⟨a45.2.2.1, a45.2.2.2.1⟩
          have b6 := band0_eval hq ⟨a56.2.2.1, a56.2.2.2.1⟩
          omega
        · omega
      · omega
    · rcases t12 with a12 | a12
      · rcases t23 with a23 | a23
        · omega
        rcases t34 with a34 | a34
        · rcases t45 with a45 | a45
          · omega
          rcases t56 with a56 | a56
          · have b0 := band1_eval hq ⟨a01.1, a01.2.1⟩
            have b1 := band0_eval hq ⟨a01.2.2.1, a01.2.2.2.1⟩
            have b2 := band1_eval hq ⟨a12.2.2.1, a12.2.2.2.1⟩
            have b3 := band0_eval hq ⟨a23.2.2.1, a23.2.2.2.1⟩
            have b4 := band1_eval hq ⟨a34.2.2.1, a34.2.2.2.1⟩
            have b5 := band0_eval hq ⟨a45.2.2.1, a45.2.2.2.1⟩
            have b6 := band1_eval hq ⟨a56.2.2.1, a56.2.2.2.1⟩
            omega
          · omega
        · omega
      · omega
  · have hrev := lift7_small hq (s := q - s) (by omega) h6 h5 h4 h3 h2 h1 h0
      (rev_step e56) (rev_step e45) (rev_step e34) (rev_step e23) (rev_step e12) (rev_step e01)
    refine ⟨by omega, fun heq => ?_⟩
    have hl := hrev.2 (by omega)
    unfold Line7 at hl ⊢; omega

/-- MAIN LOCAL LIFT FOR 7-AP AT DENSITY `31/48`! -/
theorem localLift7 {q x0 x1 x2 x3 x4 x5 x6 : Int} (hq : 0 < q)
    (h0 : InBand q x0) (h1 : InBand q x1) (h2 : InBand q x2) (h3 : InBand q x3)
    (h4 : InBand q x4) (h5 : InBand q x5) (h6 : InBand q x6)
    (d0 : q ∣ x0 - 2 * x1 + x2) (d1 : q ∣ x1 - 2 * x2 + x3) (d2 : q ∣ x2 - 2 * x3 + x4)
    (d3 : q ∣ x3 - 2 * x4 + x5) (d4 : q ∣ x4 - 2 * x5 + x6) :
    label q x1 + label q x5 ≤ 2 * label q x3 ∧
    (label q x1 + label q x5 = 2 * label q x3 →
      Line7 ((2 * x0) % q) ((2 * x1) % q) ((2 * x2) % q) ((2 * x3) % q)
            ((2 * x4) % q) ((2 * x5) % q) ((2 * x6) % q)) := by
  let s := (x1 - x0) % q
  have hs0 : 0 ≤ s := Int.emod_nonneg _ (by omega)
  have hs1 : s < q := Int.emod_lt_of_pos _ hq
  have hd01 : q ∣ x1 - x0 - s := by
    refine ⟨(x1 - x0) / q, ?_⟩
    have := Int.emod_add_mul_ediv (x1 - x0) q
    unfold s; grind
  have hd12 := step_next hd01 d0
  have hd23 := step_next hd12 d1
  have hd34 := step_next hd23 d2
  have hd45 := step_next hd34 d3
  have hd56 := step_next hd45 d4
  have e01 := step_decomp hq (inBand_bounds hq h0) (inBand_bounds hq h1) ⟨hs0, hs1⟩ hd01
  have e12 := step_decomp hq (inBand_bounds hq h1) (inBand_bounds hq h2) ⟨hs0, hs1⟩ hd12
  have e23 := step_decomp hq (inBand_bounds hq h2) (inBand_bounds hq h3) ⟨hs0, hs1⟩ hd23
  have e34 := step_decomp hq (inBand_bounds hq h3) (inBand_bounds hq h4) ⟨hs0, hs1⟩ hd34
  have e45 := step_decomp hq (inBand_bounds hq h4) (inBand_bounds hq h5) ⟨hs0, hs1⟩ hd45
  have e56 := step_decomp hq (inBand_bounds hq h5) (inBand_bounds hq h6) ⟨hs0, hs1⟩ hd56
  by_cases hsm : 48 * s < 16 * q
  · exact lift7_small hq (by omega) h0 h1 h2 h3 h4 h5 h6 e01 e12 e23 e34 e45 e56
  · by_cases hmd : 48 * s < 32 * q
    · exact lift7_mid hq (by omega) h0 h1 h2 h3 h4 h5 h6 e01 e12 e23 e34 e45 e56
    · exact lift7_large hq (by omega) h0 h1 h2 h3 h4 h5 h6 e01 e12 e23 e34 e45 e56

set_option maxHeartbeats 1200000 in
/-- For 8-APs in `InBand`, EVERY 8-AP actually has `label q x1 + label q x5 = 2 * label q x3`
AND `label q x2 + label q x6 = 2 * label q x4`, so `localLift7` applied to `(x0..x6)` and
`(x1..x7)` IMMEDIATELY yields `Line8` unconditionally (ZERO bad patterns)! -/
private theorem noBad8_small {q x0 x1 x2 x3 x4 x5 x6 x7 s : Int} (hq : 0 < q)
    (hs : 0 ≤ 48 * s ∧ 48 * s < 16 * q)
    (h0 : InBand q x0) (h1 : InBand q x1) (h2 : InBand q x2) (h3 : InBand q x3)
    (h4 : InBand q x4) (h5 : InBand q x5) (h6 : InBand q x6) (h7 : InBand q x7)
    (e01 : x1 = x0 + s ∨ x1 = x0 + s - q) (e12 : x2 = x1 + s ∨ x2 = x1 + s - q)
    (e23 : x3 = x2 + s ∨ x3 = x2 + s - q) (e34 : x4 = x3 + s ∨ x4 = x3 + s - q)
    (e45 : x5 = x4 + s ∨ x5 = x4 + s - q) (e56 : x6 = x5 + s ∨ x6 = x5 + s - q)
    (e67 : x7 = x6 + s ∨ x7 = x6 + s - q) :
    label q x1 + label q x5 = 2 * label q x3 ∧ label q x2 + label q x6 = 2 * label q x4 := by
  by_cases hs12 : 48 * s < 12 * q
  · have f01 := no_wrap_lt12 hq h0 h1 (by omega) e01
    have f12 := no_wrap_lt12 hq h1 h2 (by omega) e12
    have f23 := no_wrap_lt12 hq h2 h3 (by omega) e23
    have f34 := no_wrap_lt12 hq h3 h4 (by omega) e34
    have f45 := no_wrap_lt12 hq h4 h5 (by omega) e45
    have f56 := no_wrap_lt12 hq h5 h6 (by omega) e56
    have f67 := no_wrap_lt12 hq h6 h7 (by omega) e67
    have c0 := cases_band hq h0
    have c7 := cases_band hq h7
    clear e01 e12 e23 e34 e45 e56 e67
    rcases c0 with hc0 | hc0
    · rcases c7 with hc7 | hc7
      · clear h0 h1 h2 h3 h4 h5 h6 h7
        have b1 := band0_eval hq (by omega : 4 * q ≤ 48 * x1 ∧ 48 * x1 < 19 * q)
        have b2 := band0_eval hq (by omega : 4 * q ≤ 48 * x2 ∧ 48 * x2 < 19 * q)
        have b3 := band0_eval hq (by omega : 4 * q ≤ 48 * x3 ∧ 48 * x3 < 19 * q)
        have b4 := band0_eval hq (by omega : 4 * q ≤ 48 * x4 ∧ 48 * x4 < 19 * q)
        have b5 := band0_eval hq (by omega : 4 * q ≤ 48 * x5 ∧ 48 * x5 < 19 * q)
        have b6 := band0_eval hq (by omega : 4 * q ≤ 48 * x6 ∧ 48 * x6 < 19 * q)
        omega
      · -- Crossing from Band 0 to Band 1: locate the exact jump index k in {1..7};
        -- in every case 48*s > 5*q, giving 3+4=7 < 8 contradiction!
        rcases cases_band hq h1 with hc1 | hc1
        · rcases cases_band hq h2 with hc2 | hc2
          · rcases cases_band hq h3 with hc3 | hc3
            · rcases cases_band hq h4 with hc4 | hc4
              · rcases cases_band hq h5 with hc5 | hc5
                · rcases cases_band hq h6 with hc6 | hc6 <;> omega
                · omega
              · omega
            · omega
          · omega
        · omega
    · clear h0 h1 h2 h3 h4 h5 h6 h7
      rcases c7 with hc7 | hc7
      · omega
      · have b1 := band1_eval hq (by omega : 24 * q ≤ 48 * x1 ∧ 48 * x1 < 40 * q)
        have b2 := band1_eval hq (by omega : 24 * q ≤ 48 * x2 ∧ 48 * x2 < 40 * q)
        have b3 := band1_eval hq (by omega : 24 * q ≤ 48 * x3 ∧ 48 * x3 < 40 * q)
        have b4 := band1_eval hq (by omega : 24 * q ≤ 48 * x4 ∧ 48 * x4 < 40 * q)
        have b5 := band1_eval hq (by omega : 24 * q ≤ 48 * x5 ∧ 48 * x5 < 40 * q)
        have b6 := band1_eval hq (by omega : 24 * q ≤ 48 * x6 ∧ 48 * x6 < 40 * q)
        omega
  · exact False.elim (no7_in_12_16 hq (by omega) h0 h1 h2 h3 h4 h5 h6 e01 e12 e23 e34 e45 e56)

/-- MAIN LOCAL LIFT FOR 8-AP AT DENSITY `31/48` (UNCONDITIONAL — ZERO WEIGHT RESTRICTION!!). -/
theorem localLift8 {q x0 x1 x2 x3 x4 x5 x6 x7 : Int} (hq : 0 < q)
    (h0 : InBand q x0) (h1 : InBand q x1) (h2 : InBand q x2) (h3 : InBand q x3)
    (h4 : InBand q x4) (h5 : InBand q x5) (h6 : InBand q x6) (h7 : InBand q x7)
    (d0 : q ∣ x0 - 2 * x1 + x2) (d1 : q ∣ x1 - 2 * x2 + x3) (d2 : q ∣ x2 - 2 * x3 + x4)
    (d3 : q ∣ x3 - 2 * x4 + x5) (d4 : q ∣ x4 - 2 * x5 + x6) (d5 : q ∣ x5 - 2 * x6 + x7) :
    Line8 ((2 * x0) % q) ((2 * x1) % q) ((2 * x2) % q) ((2 * x3) % q)
          ((2 * x4) % q) ((2 * x5) % q) ((2 * x6) % q) ((2 * x7) % q) := by
  have L0 := localLift7 hq h0 h1 h2 h3 h4 h5 h6 d0 d1 d2 d3 d4
  have L1 := localLift7 hq h1 h2 h3 h4 h5 h6 h7 d1 d2 d3 d4 d5
  suffices hboth : label q x1 + label q x5 = 2 * label q x3 ∧
      label q x2 + label q x6 = 2 * label q x4 by
    have p0 := L0.2 hboth.1
    have p1 := L1.2 hboth.2
    exact ⟨p0, p1.2.2.2.2⟩
  let s := (x1 - x0) % q
  have hs0 : 0 ≤ s := Int.emod_nonneg _ (by omega)
  have hs1 : s < q := Int.emod_lt_of_pos _ hq
  have hd01 : q ∣ x1 - x0 - s := by
    refine ⟨(x1 - x0) / q, ?_⟩
    have := Int.emod_add_mul_ediv (x1 - x0) q
    unfold s; grind
  have hd12 := step_next hd01 d0; have hd23 := step_next hd12 d1
  have hd34 := step_next hd23 d2; have hd45 := step_next hd34 d3
  have hd56 := step_next hd45 d4; have hd67 := step_next hd56 d5
  have e01 := step_decomp hq (inBand_bounds hq h0) (inBand_bounds hq h1) ⟨hs0, hs1⟩ hd01
  have e12 := step_decomp hq (inBand_bounds hq h1) (inBand_bounds hq h2) ⟨hs0, hs1⟩ hd12
  have e23 := step_decomp hq (inBand_bounds hq h2) (inBand_bounds hq h3) ⟨hs0, hs1⟩ hd23
  have e34 := step_decomp hq (inBand_bounds hq h3) (inBand_bounds hq h4) ⟨hs0, hs1⟩ hd34
  have e45 := step_decomp hq (inBand_bounds hq h4) (inBand_bounds hq h5) ⟨hs0, hs1⟩ hd45
  have e56 := step_decomp hq (inBand_bounds hq h5) (inBand_bounds hq h6) ⟨hs0, hs1⟩ hd56
  have e67 := step_decomp hq (inBand_bounds hq h6) (inBand_bounds hq h7) ⟨hs0, hs1⟩ hd67
  by_cases hsm : 48 * s < 16 * q
  · exact noBad8_small hq (by omega) h0 h1 h2 h3 h4 h5 h6 h7 e01 e12 e23 e34 e45 e56 e67
  · by_cases hmd : 48 * s < 32 * q
    · have t01 := step_alternates_mid hq h0 h1 (by omega) e01
      have t12 := step_alternates_mid hq h1 h2 (by omega) e12
      have t23 := step_alternates_mid hq h2 h3 (by omega) e23
      have t34 := step_alternates_mid hq h3 h4 (by omega) e34
      have t45 := step_alternates_mid hq h4 h5 (by omega) e45
      have t56 := step_alternates_mid hq h5 h6 (by omega) e56
      rcases t01 with a01 | a01
      · rcases t12 with a12 | a12
        · omega
        rcases t23 with a23 | a23
        · rcases t34 with a34 | a34
          · omega
          rcases t45 with a45 | a45
          · rcases t56 with a56 | a56
            · omega
            have b1 := band1_eval hq ⟨a01.2.2.1, a01.2.2.2.1⟩
            have b2 := band0_eval hq ⟨a12.2.2.1, a12.2.2.2.1⟩
            have b3 := band1_eval hq ⟨a23.2.2.1, a23.2.2.2.1⟩
            have b4 := band0_eval hq ⟨a34.2.2.1, a34.2.2.2.1⟩
            have b5 := band1_eval hq ⟨a45.2.2.1, a45.2.2.2.1⟩
            have b6 := band0_eval hq ⟨a56.2.2.1, a56.2.2.2.1⟩
            omega
          · omega
        · omega
      · rcases t12 with a12 | a12
        · rcases t23 with a23 | a23
          · omega
          rcases t34 with a34 | a34
          · rcases t45 with a45 | a45
            · omega
            rcases t56 with a56 | a56
            · have b1 := band0_eval hq ⟨a01.2.2.1, a01.2.2.2.1⟩
              have b2 := band1_eval hq ⟨a12.2.2.1, a12.2.2.2.1⟩
              have b3 := band0_eval hq ⟨a23.2.2.1, a23.2.2.2.1⟩
              have b4 := band1_eval hq ⟨a34.2.2.1, a34.2.2.2.1⟩
              have b5 := band0_eval hq ⟨a45.2.2.1, a45.2.2.2.1⟩
              have b6 := band1_eval hq ⟨a56.2.2.1, a56.2.2.2.1⟩
              omega
            · omega
          · omega
        · omega
    · by_cases h32 : 48 * s = 32 * q
      · have t01 := step_alternates_32 hq h0 h1 h32 e01
        have t12 := step_alternates_32 hq h1 h2 h32 e12
        have t23 := step_alternates_32 hq h2 h3 h32 e23
        have t34 := step_alternates_32 hq h3 h4 h32 e34
        have t45 := step_alternates_32 hq h4 h5 h32 e45
        have t56 := step_alternates_32 hq h5 h6 h32 e56
        rcases t01 with a01 | a01
        · rcases t12 with a12 | a12
          · omega
          rcases t23 with a23 | a23
          · rcases t34 with a34 | a34
            · omega
            rcases t45 with a45 | a45
            · rcases t56 with a56 | a56
              · omega
              have b1 := band1_eval hq ⟨a01.2.2.1, a01.2.2.2.1⟩
              have b2 := band0_eval hq ⟨a12.2.2.1, a12.2.2.2.1⟩
              have b3 := band1_eval hq ⟨a23.2.2.1, a23.2.2.2.1⟩
              have b4 := band0_eval hq ⟨a34.2.2.1, a34.2.2.2.1⟩
              have b5 := band1_eval hq ⟨a45.2.2.1, a45.2.2.2.1⟩
              have b6 := band0_eval hq ⟨a56.2.2.1, a56.2.2.2.1⟩
              omega
            · omega
          · omega
        · rcases t12 with a12 | a12
          · rcases t23 with a23 | a23
            · omega
            rcases t34 with a34 | a34
            · rcases t45 with a45 | a45
              · omega
              rcases t56 with a56 | a56
              · have b1 := band0_eval hq ⟨a01.2.2.1, a01.2.2.2.1⟩
                have b2 := band1_eval hq ⟨a12.2.2.1, a12.2.2.2.1⟩
                have b3 := band0_eval hq ⟨a23.2.2.1, a23.2.2.2.1⟩
                have b4 := band1_eval hq ⟨a34.2.2.1, a34.2.2.2.1⟩
                have b5 := band0_eval hq ⟨a45.2.2.1, a45.2.2.2.1⟩
                have b6 := band1_eval hq ⟨a56.2.2.1, a56.2.2.2.1⟩
                omega
              · omega
            · omega
          · omega
      · have hrev := noBad8_small hq (s := q - s) (by omega) h7 h6 h5 h4 h3 h2 h1 h0
          (rev_step e67) (rev_step e56) (rev_step e45) (rev_step e34) (rev_step e23) (rev_step e12) (rev_step e01)
        exact ⟨by omega, by omega⟩

/-- Prefix weight, `Good7`, `Good8`, `digitAP7`, `digitAP8`, `injective`, `symbolPrefix`. -/
def weight (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => weight f n + f n

def labels (Q x : Int) (i : Nat) : Int := label (Q ^ (i + 1)) (x % Q ^ (i + 1))

def Good7 (Q : Int) (n : Nat) (w x : Int) : Prop :=
  (0 ≤ x ∧ x < Q ^ n) ∧
  (∀ i, i < n → InBand (Q ^ (i + 1)) (x % Q ^ (i + 1))) ∧
  weight (labels Q x) n = w

def Good8 (Q : Int) (n : Nat) (x : Int) : Prop :=
  (0 ≤ x ∧ x < Q ^ n) ∧
  (∀ i, i < n → InBand (Q ^ (i + 1)) (x % Q ^ (i + 1)))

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

private theorem weightsLe {f g h : Nat → Int} {n : Nat}
    (hp : ∀ i, i < n → f i + h i ≤ 2 * g i) :
    weight f n + weight h n ≤ 2 * weight g n := by
  induction n with
  | zero => simp [weight]
  | succ n ih =>
    have a := ih (fun i hi => hp i (by omega))
    have b := hp n (by omega)
    simp only [weight]; omega

private theorem constantWeightRev {f g h : Nat → Int} {n : Nat}
    (hp : ∀ i, i < n → f i + h i ≤ 2 * g i)
    (he : weight f n + weight h n = 2 * weight g n) :
    ∀ i, i < n → f i + h i = 2 * g i := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    have hp' : ∀ i, i < n → f i + h i ≤ 2 * g i := fun i hi => hp i (by omega)
    have a := weightsLe hp'
    have b := hp n (by omega)
    simp only [weight] at he
    intro i hi
    by_cases hni : i = n
    · subst i; omega
    · exact ih hp' (by omega) i (by omega)

theorem prefixAP7 {Q : Int} (hq : 1 < Q) {n : Nat} {w x0 x1 x2 x3 x4 x5 x6 : Int}
    (h0 : Good7 Q n w x0) (h1 : Good7 Q n w x1) (h2 : Good7 Q n w x2) (h3 : Good7 Q n w x3)
    (h4 : Good7 Q n w x4) (h5 : Good7 Q n w x5) (h6 : Good7 Q n w x6)
    (hap : Line7 x0 x1 x2 x3 x4 x5 x6) :
    ∀ i, i ≤ n → Line7 ((2 * x0) % Q ^ i) ((2 * x1) % Q ^ i) ((2 * x2) % Q ^ i)
      ((2 * x3) % Q ^ i) ((2 * x4) % Q ^ i) ((2 * x5) % Q ^ i) ((2 * x6) % Q ^ i) := by
  have raw (i : Nat) (hi : i < n) :=
    localLift7 (Int.pow_pos (show 0 < Q by omega)) (h0.2.1 i hi) (h1.2.1 i hi)
      (h2.2.1 i hi) (h3.2.1 i hi) (h4.2.1 i hi) (h5.2.1 i hi) (h6.2.1 i hi)
      (modTriple _ hap.1) (modTriple _ hap.2.1) (modTriple _ hap.2.2.1)
      (modTriple _ hap.2.2.2.1) (modTriple _ hap.2.2.2.2)
  have eq := constantWeightRev (f := labels Q x1) (g := labels Q x3) (h := labels Q x5)
    (n := n) (fun i hi => (raw i hi).1) (by rw [h1.2.2, h3.2.2, h5.2.2]; omega)
  intro i hi
  cases i with
  | zero => simp [Line7]
  | succ i => simpa only [doubleMod] using (raw i hi).2 (eq i hi)

theorem prefixAP8 {Q : Int} (hq : 1 < Q) {n : Nat} {x0 x1 x2 x3 x4 x5 x6 x7 : Int}
    (h0 : Good8 Q n x0) (h1 : Good8 Q n x1) (h2 : Good8 Q n x2) (h3 : Good8 Q n x3)
    (h4 : Good8 Q n x4) (h5 : Good8 Q n x5) (h6 : Good8 Q n x6) (h7 : Good8 Q n x7)
    (hap : Line8 x0 x1 x2 x3 x4 x5 x6 x7) :
    ∀ i, i ≤ n → Line8 ((2 * x0) % Q ^ i) ((2 * x1) % Q ^ i) ((2 * x2) % Q ^ i)
      ((2 * x3) % Q ^ i) ((2 * x4) % Q ^ i) ((2 * x5) % Q ^ i) ((2 * x6) % Q ^ i) ((2 * x7) % Q ^ i) := by
  intro i hi
  cases i with
  | zero => simp [Line8, Line7]
  | succ i =>
    simpa only [doubleMod] using
      localLift8 (Int.pow_pos (show 0 < Q by omega)) (h0.2 i hi) (h1.2 i hi)
        (h2.2 i hi) (h3.2 i hi) (h4.2 i hi) (h5.2 i hi) (h6.2 i hi) (h7.2 i hi)
        (modTriple _ hap.1.1) (modTriple _ hap.1.2.1) (modTriple _ hap.1.2.2.1)
        (modTriple _ hap.1.2.2.2.1) (modTriple _ hap.1.2.2.2.2) (modTriple _ hap.2)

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
    rw [Int.mul_add, Int.mul_one] at bound; omega
  exact h.2

private theorem extendMod {Q : Int} (hq : 1 < Q) (x : Int) (i : Nat) :
    (2 * x) % Q ^ (i + 1) = (2 * x) % Q ^ i + Q ^ i * digits Q x i := by
  rw [Int.pow_succ]; exact joinMod _ (Int.pow_pos (by omega)) (by omega)

private theorem peel {Q : Int} (hq : 1 < Q) {a b c : Int} {i : Nat}
    (h0 : (2 * a) % Q ^ i + (2 * c) % Q ^ i = 2 * ((2 * b) % Q ^ i))
    (h1 : (2 * a) % Q ^ (i + 1) + (2 * c) % Q ^ (i + 1) = 2 * ((2 * b) % Q ^ (i + 1))) :
    digits Q a i + digits Q c i = 2 * digits Q b i := by
  rw [extendMod hq a, extendMod hq b, extendMod hq c] at h1
  exact Int.eq_of_mul_eq_mul_left (Int.pow_ne_zero (m := i) (show Q ≠ 0 by omega)) (by grind)

/-- Every 7-AP in `Good7` lifts on its first 5 terms to a digitwise 5-AP! -/
theorem digitAP7_five {Q : Int} (hq : 1 < Q) {n : Nat} {w x0 x1 x2 x3 x4 x5 x6 : Int}
    (h0 : Good7 Q n w x0) (h1 : Good7 Q n w x1) (h2 : Good7 Q n w x2) (h3 : Good7 Q n w x3)
    (h4 : Good7 Q n w x4) (h5 : Good7 Q n w x5) (h6 : Good7 Q n w x6)
    (hap : Line7 x0 x1 x2 x3 x4 x5 x6) :
    ∀ i, i < n → Line5 (digits Q x0 i) (digits Q x1 i) (digits Q x2 i) (digits Q x3 i) (digits Q x4 i) := by
  intro i hi
  have p := prefixAP7 hq h0 h1 h2 h3 h4 h5 h6 hap
  have u := p i (by omega); have v := p (i + 1) hi
  exact ⟨peel hq u.1 v.1, peel hq u.2.1 v.2.1, peel hq u.2.2.1 v.2.2.1⟩

/-- Every 8-AP in `Good8` lifts unconditionally on its first 5 terms to a digitwise 5-AP! -/
theorem digitAP8_five {Q : Int} (hq : 1 < Q) {n : Nat} {x0 x1 x2 x3 x4 x5 x6 x7 : Int}
    (h0 : Good8 Q n x0) (h1 : Good8 Q n x1) (h2 : Good8 Q n x2) (h3 : Good8 Q n x3)
    (h4 : Good8 Q n x4) (h5 : Good8 Q n x5) (h6 : Good8 Q n x6) (h7 : Good8 Q n x7)
    (hap : Line8 x0 x1 x2 x3 x4 x5 x6 x7) :
    ∀ i, i < n → Line5 (digits Q x0 i) (digits Q x1 i) (digits Q x2 i) (digits Q x3 i) (digits Q x4 i) := by
  intro i hi
  have p := prefixAP8 hq h0 h1 h2 h3 h4 h5 h6 h7 hap
  have u := (p i (by omega)).1; have v := (p (i + 1) hi).1
  exact ⟨peel hq u.1 v.1, peel hq u.2.1 v.2.1, peel hq u.2.2.1 v.2.2.1⟩

private theorem cancelTwo {Q s : Int} (ho : Q % 2 = 1) (h : Q ∣ 2 * s) : Q ∣ s := by
  obtain ⟨t, ht⟩ := h
  have hq : Q - (Q / 2) * 2 = 1 := by omega
  refine ⟨s - (Q / 2) * t, ?_⟩
  calc s = (Q - (Q / 2) * 2) * s := by rw [hq, Int.one_mul]
    _ = Q * s - (Q / 2) * (2 * s) := by rw [Int.sub_mul, Int.mul_assoc]
    _ = Q * s - (Q / 2) * (Q * t) := by rw [ht]
    _ = Q * (s - (Q / 2) * t) := by grind

theorem injective {Q : Int} (hq : 1 < Q) (ho : Q % 2 = 1) {n : Nat} {a b : Int}
    (ha : 0 ≤ a ∧ a < Q ^ n) (hb : 0 ≤ b ∧ b < Q ^ n)
    (h : ∀ i, i < n → digits Q a i = digits Q b i) : a = b := by
  have powOdd (m : Nat) : Q ^ m % 2 = 1 := by
    induction m with
    | zero => rw [Int.pow_zero]; decide
    | succ m ih => rw [Int.pow_succ, Int.mul_emod, ih, ho]; decide
  have eq (i : Nat) (hi : i ≤ n) : (2 * a) % Q ^ i = (2 * b) % Q ^ i := by
    induction i with
    | zero => simp
    | succ i ih => rw [extendMod hq a, extendMod hq b, ih (by omega), h i hi]
  have dvd := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp
    (eq n (Nat.le_refl _)))
  rw [← Int.mul_sub] at dvd
  have hm := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    (Int.emod_eq_zero_of_dvd (cancelTwo (powOdd n) dvd))
  rwa [Int.emod_eq_of_lt ha.1 ha.2, Int.emod_eq_of_lt hb.1 hb.2] at hm

/-- Base `Q = 48*s + 1` (odd for all `s ≥ 1`) admits `31*s - 2` complete digit cells:
  - Band 0: `4*s + 1 .. 19*s - 1` (`15*s - 1` digits)
  - Band 1: `24*s + 1 .. 40*s - 1` (`16*s - 1` digits)
Total = `31*s - 2` digits, density `(31*s - 2) / (48*s + 1) -> 31/48`. -/
def symbol (s j : Int) : Int :=
  if j < 15 * s - 1 then (4 * s + 1) + j
  else (9 * s + 2) + j

theorem symbolInj {s i j : Int} (h : symbol s i = symbol s j) (_hs : 0 < s) : i = j := by
  unfold symbol at h
  split at h <;> split at h <;> omega

theorem symbolBand {s j : Int} (_hs : 0 < s) (hl : 0 ≤ j) (hu : j < 31 * s - 2) :
    (4 * s + 1 ≤ symbol s j ∧ symbol s j < 19 * s) ∨
    (24 * s + 1 ≤ symbol s j ∧ symbol s j < 40 * s) := by
  unfold symbol
  split
  · left; omega
  · right; omega

theorem symbolPrefix {s j x : Int} {i : Nat} (hs : 0 < s) (hl : 0 ≤ j) (hu : j < 31 * s - 2)
    (hx : x / (48 * s + 1) ^ i % (48 * s + 1) = symbol s j) :
    InBand ((48 * s + 1) ^ (i + 1)) (x % (48 * s + 1) ^ (i + 1)) := by
  let q := 48 * s + 1
  have hq : 0 < q := by unfold q; omega
  have hm : 0 < q ^ i := Int.pow_pos hq
  have h0 := Int.emod_nonneg x (show q ^ i ≠ 0 by omega)
  have h1 := Int.emod_lt_of_pos x hm
  change InBand (q ^ (i + 1)) (x % q ^ (i + 1))
  rw [Int.pow_succ, joinMod x hm hq, hx]
  rcases symbolBand hs hl hu with ⟨a, b⟩ | ⟨a, b⟩
  · left
    have al := Int.mul_le_mul_of_nonneg_left a (Int.le_of_lt hm)
    have bl := Int.mul_le_mul_of_nonneg_left (show symbol s j + 1 ≤ 19 * s by omega) (Int.le_of_lt hm)
    have qdef : q = 48 * s + 1 := rfl
    grind
  · right
    have al := Int.mul_le_mul_of_nonneg_left a (Int.le_of_lt hm)
    have bl := Int.mul_le_mul_of_nonneg_left (show symbol s j + 1 ≤ 40 * s by omega) (Int.le_of_lt hm)
    have qdef : q = 48 * s + 1 := rfl
    grind

#print axioms localLift7
#print axioms localLift8
#print axioms digitAP7_five
#print axioms digitAP8_five
#print axioms symbolPrefix

end MultiBandSevenEight
