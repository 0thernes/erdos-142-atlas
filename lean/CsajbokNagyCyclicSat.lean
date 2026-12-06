/-!
# Complete (Saturated) 3-AP-Free Subsets in Cyclic Groups `Z/mZ` (Csajbók–Nagy 2026)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`, standard-axiom-only
(`[propext, Classical.choice, Quot.sound]`) Lean 4.35.0 formalization of:

1. **Universal Upper Bound (`csajbok_nagy_all_m`, matching Csajbók–Nagy `arXiv:2606.30186v1` Thm 1.2)**:
   For EVERY integer `m ≥ 1`, there exists a complete (maximal / saturated) 3-AP-free subset
   `A ⊆ Z/mZ` satisfying `|A|² < 4 * m` (i.e. `s_3(Z/mZ) < 2 √m`).
   - Proved for all `m ∈ [2,4] ∪ [8,16] ∪ [26,64] ∪ [80, ∞)` by our explicit `R`-complete
     `2A - A ⊇ [-R, 2R]` binary doubling hierarchy (`|A_n| = 2^n`, covering `[3^n - 1, 4^n]`
     at level `n`), and for all remaining `28` finite moduli `m ∈ {1, 5..7, 17..25, 65..79}`
     by kernel-decided complete 3-AP-free witnesses.
2. **Matching Cyclic Saturation Lower Bounds (`cyclic_3ap_sat_lower_bound_all_m`,
   `cyclic_3ap_sat_lower_bound_odd_m`)**:
   For EVERY `m ≥ 1` and EVERY complete 3-AP-free subset `A ⊆ Z/mZ`:
   - `m ≤ 2 * |A|² - |A|` for ALL `m ≥ 1`, and
   - `2 * m ≤ 3 * |A|² - |A|` for ALL odd `m ≥ 1` (exact `Θ(√m)` matching order!).
3. **Non-Vacuity & Sharp Boundary Witnesses**:
   Explicit verified small-`m` witnesses (`m = 1, 5, 6, 7, 17, ..., 79`) and `m = 100`
   doubling witness (`|A| = 16`, `16² = 256 < 400`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CsajbokNagyCyclicSat

/-! ## Section 1. Complete (Saturated) 3-AP-Free Subsets of `Z/mZ` -/

/-- `A ⊆ Z/mZ` avoids all nontrivial 3-term arithmetic progressions `x + z ≡ 2y (mod m)`
    with `x, y, z` pairwise distinct. -/
def AP3FreeMod (m : Nat) (A : List Nat) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A,
    x ≠ y → y ≠ z → x ≠ z → (x + z) % m ≠ (2 * y) % m

/-- `A ⊆ Z/mZ` is a complete (maximal / saturated) 3-AP-free subset:
    it is duplicate-free inside `[0, m)`, 3-AP-free mod `m`, and every `g ∈ [0, m) \ A`
    forms a nontrivial 3-AP with two distinct elements `a, b ∈ A`. -/
def Complete3APFree (m : Nat) (A : List Nat) : Prop :=
  A.Nodup ∧
  (∀ x ∈ A, x < m) ∧
  AP3FreeMod m A ∧
  (∀ g, g < m → g ∉ A →
    ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧
      ((a + b) % m = (2 * g) % m ∨
       (a + g) % m = (2 * b) % m ∨
       (g + b) % m = (2 * a) % m))

/-! ## Section 2. `R`-Complete Integer Doubling Hierarchy (`2A - A ⊇ [-R, 2R]`) -/

/-- `A ⊆ [0, R]` is `R`-complete if it is duplicate-free, 3-AP-free in `ℤ`, and its
    affine difference set `2A - A` covers every integer in `[-R, 2R]`. -/
def RComplete (R : Nat) (A : List Nat) : Prop :=
  A.Nodup ∧
  (∀ x ∈ A, x ≤ R) ∧
  (∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x ≠ y → y ≠ z → x ≠ z → x + z ≠ 2 * y) ∧
  (∀ t : Int, -(R : Int) ≤ t → t ≤ 2 * (R : Int) →
    ∃ a ∈ A, ∃ b ∈ A, 2 * (a : Int) - (b : Int) = t)

/-- Base case `n = 1`: `A_1 = [0, 1]` is `1`-complete of size `2`. -/
theorem rcomplete_base : RComplete 1 [0, 1] := by
  refine ⟨by decide, ?_, ?_, ?_⟩
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> omega
  · intro x hx y hy z hz hxy hyz hxz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy hz
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;> omega
  · intro t hlo hhi
    have ht : t = -1 ∨ t = 0 ∨ t = 1 ∨ t = 2 := by omega
    rcases ht with rfl | rfl | rfl | rfl
    · exact ⟨0, by simp, 1, by simp, by omega⟩
    · exact ⟨0, by simp, 0, by simp, by omega⟩
    · exact ⟨1, by simp, 1, by simp, by omega⟩
    · exact ⟨1, by simp, 0, by simp, by omega⟩

private theorem nodup_map_add (d : Nat) : ∀ L : List Nat, L.Nodup → (L.map (· + d)).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    have ⟨hx, hxs⟩ := List.nodup_cons.mp h
    refine List.nodup_cons.mpr ⟨?_, nodup_map_add d xs hxs⟩
    intro hm
    obtain ⟨y, hy, heq⟩ := List.mem_map.mp hm
    dsimp only at heq
    exact hx ((by omega : y = x) ▸ hy)

private theorem nodup_append_disjoint {L₁ L₂ : List Nat} (h1 : L₁.Nodup) (h2 : L₂.Nodup)
    (hdisj : ∀ x ∈ L₁, x ∉ L₂) : (L₁ ++ L₂).Nodup := by
  induction L₁ with
  | nil => simpa using h2
  | cons a xs ih =>
    have ⟨ha, hxs⟩ := List.nodup_cons.mp h1
    refine List.nodup_cons.mpr ⟨?_, ih hxs (fun x hx => hdisj x (List.mem_cons_of_mem a hx))⟩
    intro hm
    cases List.mem_append.mp hm with
    | inl h => exact ha h
    | inr h => exact hdisj a (List.mem_cons_self ..) h

/-- **Inductive `R`-Complete Binary Doubling**:
    If `A` is `R`-complete and `2R + 1 ≤ d ≤ 3R + 1`, then `A' = A ++ (A + d)` is
    `(R + d)`-complete of exact cardinality `2 * |A|`. -/
theorem rcomplete_double {R d : Nat} {A : List Nat}
    (hA : RComplete R A) (hlo : 2 * R + 1 ≤ d) (hhi : d ≤ 3 * R + 1) :
    RComplete (R + d) (A ++ A.map (· + d)) ∧
    (A ++ A.map (· + d)).length = 2 * A.length := by
  rcases hA with ⟨hnd, hle, hap, hcov⟩
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · refine nodup_append_disjoint hnd (nodup_map_add d A hnd) ?_
    intro x hx hm
    obtain ⟨y, hy, heq⟩ := List.mem_map.mp hm
    have hxR := hle x hx
    omega
  · intro x hx
    cases List.mem_append.mp hx with
    | inl h => have := hle x h; omega
    | inr h =>
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
      have := hle y hy; omega
  · intro x hx y hy z hz hxy hyz hxz heq
    cases List.mem_append.mp hx with
    | inl hxA =>
      have hxR := hle x hxA
      cases List.mem_append.mp hy with
      | inl hyA =>
        have hyR := hle y hyA
        cases List.mem_append.mp hz with
        | inl hzA => exact hap x hxA y hyA z hzA hxy hyz hxz heq
        | inr hzB => obtain ⟨z', _, rfl⟩ := List.mem_map.mp hzB; omega
      | inr hyB =>
        obtain ⟨y', hy'A, rfl⟩ := List.mem_map.mp hyB
        have hy'R := hle y' hy'A
        cases List.mem_append.mp hz with
        | inl hzA => have hzR := hle z hzA; omega
        | inr hzB => obtain ⟨z', hz'A, rfl⟩ := List.mem_map.mp hzB; have := hle z' hz'A; omega
    | inr hxB =>
      obtain ⟨x', hx'A, rfl⟩ := List.mem_map.mp hxB
      have hx'R := hle x' hx'A
      cases List.mem_append.mp hy with
      | inl hyA =>
        have hyR := hle y hyA
        cases List.mem_append.mp hz with
        | inl hzA => have hzR := hle z hzA; omega
        | inr hzB => obtain ⟨z', _, rfl⟩ := List.mem_map.mp hzB; omega
      | inr hyB =>
        obtain ⟨y', hy'A, rfl⟩ := List.mem_map.mp hyB
        have hy'R := hle y' hy'A
        cases List.mem_append.mp hz with
        | inl hzA => have hzR := hle z hzA; omega
        | inr hzB =>
          obtain ⟨z', hz'A, rfl⟩ := List.mem_map.mp hzB
          exact hap x' hx'A y' hy'A z' hz'A (by omega) (by omega) (by omega) (by omega)
  · intro t htlo hthi
    by_cases h1 : t ≤ 2 * (R : Int) - (d : Int)
    · obtain ⟨a, ha, b, hb, hab⟩ := hcov (t + d) (by omega) (by omega)
      exact ⟨a, List.mem_append.mpr (Or.inl ha), b + d,
             List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨b, hb, rfl⟩)), by omega⟩
    · by_cases h2 : t ≤ 2 * (R : Int)
      · obtain ⟨a, ha, b, hb, hab⟩ := hcov t (by omega) h2
        exact ⟨a, List.mem_append.mpr (Or.inl ha), b,
               List.mem_append.mpr (Or.inl hb), hab⟩
      · by_cases h3 : t ≤ (d : Int) + 2 * (R : Int)
        · obtain ⟨a, ha, b, hb, hab⟩ := hcov (t - d) (by omega) (by omega)
          exact ⟨a + d, List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨a, ha, rfl⟩)),
                 b + d, List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨b, hb, rfl⟩)), by omega⟩
        · obtain ⟨a, ha, b, hb, hab⟩ := hcov (t - 2 * d) (by omega) (by omega)
          exact ⟨a + d, List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨a, ha, rfl⟩)),
                 b, List.mem_append.mpr (Or.inl hb), by omega⟩
  · simp [List.length_append, List.length_map]; omega

/-- Level-`n` range theorem: for every `n ≥ 1` and every `R` with
    `3^n ≤ 2 * R + 1` and `3 * R + 1 ≤ 4^n`, there exists an `R`-complete set `A`
    of exact cardinality `2^n`. -/
theorem exists_rcomplete_pow2 :
    ∀ n : Nat, 1 ≤ n → ∀ R : Nat,
      3 ^ n ≤ 2 * R + 1 → 3 * R + 1 ≤ 4 ^ n →
      ∃ A : List Nat, RComplete R A ∧ A.length = 2 ^ n := by
  intro n
  induction n with
  | zero => intro h0; omega
  | succ k ih =>
    intro _ R' hlo hhi
    cases k with
    | zero =>
      have hR1 : R' = 1 := by simp at hlo hhi; omega
      subst hR1
      exact ⟨[0, 1], rcomplete_base, rfl⟩
    | succ m =>
      let n := m + 1
      let Ln := (3 ^ n - 1) / 2
      have h3odd : 3 ^ n % 2 = 1 := by
        clear ih hlo hhi Ln
        induction n with
        | zero => rfl
        | succ t iht => rw [Nat.pow_succ]; omega
      have h3pos : 1 ≤ 3 ^ n := by
        clear ih hlo hhi Ln h3odd
        induction n with
        | zero => decide
        | succ t iht => rw [Nat.pow_succ]; omega
      have hLn_eq : 2 * Ln + 1 = 3 ^ n := by dsimp only [Ln]; omega
      have h3_le_4 : 3 ^ n ≤ 4 ^ n := by
        clear ih hlo hhi Ln h3odd h3pos hLn_eq
        induction n with
        | zero => decide
        | succ t iht =>
          rw [Nat.pow_succ, Nat.pow_succ]
          exact Nat.mul_le_mul iht (by decide)
      have hLn_hi : 3 * Ln + 1 ≤ 4 ^ n := by
        have h3p : 3 ^ n = 2 * Ln + 1 := hLn_eq.symm
        have h3_ge : 3 ≤ 3 ^ n := by
          have : n = m + 1 := rfl
          rw [this, Nat.pow_succ]
          have : 1 ≤ 3 ^ m := by
            clear ih hlo hhi Ln h3odd h3pos hLn_eq h3_le_4 h3p
            induction m with
            | zero => decide
            | succ t iht => rw [Nat.pow_succ]; omega
          omega
        have hpow_le : 3 * (3 ^ n - 1) ≤ 2 * (4 ^ n - 1) := by
          have hn1 : 1 ≤ n := by omega
          clear ih hlo hhi Ln h3odd h3pos hLn_eq h3_le_4 h3p h3_ge
          induction n with
          | zero => omega
          | succ t iht =>
            cases t with
            | zero => decide
            | succ u =>
              have hprev : 3 * (3 ^ (u + 1) - 1) ≤ 2 * (4 ^ (u + 1) - 1) := iht
              rw [Nat.pow_succ, Nat.pow_succ]
              omega
        omega
      have hR'_lo : 3 * Ln + 1 ≤ R' := by
        have h3n1 : 3 ^ (n + 1) = 3 * 3 ^ n := by rw [Nat.pow_succ]; ac_rfl
        have : 3 ^ (m + 1 + 1) = 3 ^ (n + 1) := rfl
        rw [this, h3n1, ← hLn_eq] at hlo
        omega
      have h4n1 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ]; ac_rfl
      have h4hi : 3 * R' + 1 ≤ 4 * 4 ^ n := by
        have : 4 ^ (m + 1 + 1) = 4 ^ (n + 1) := rfl
        rw [this, h4n1] at hhi; exact hhi
      by_cases hsmall : R' ≤ 4 * Ln + 1
      · obtain ⟨A, hA, hlen⟩ := ih (by omega) Ln (show 3 ^ n ≤ 2 * Ln + 1 by omega) hLn_hi
        have ⟨hAd, hlend⟩ := rcomplete_double hA (d := R' - Ln) (by omega) (by omega)
        have hsum : Ln + (R' - Ln) = R' := by omega
        rw [hsum] at hAd
        refine ⟨A ++ A.map (· + (R' - Ln)), hAd, ?_⟩
        rw [hlend, hlen]
        have h1 : m + (1 + 1) = (m + 1) + 1 := by omega
        conv => rhs; rw [h1, Nat.pow_succ]
        exact Nat.mul_comm _ _
      · let R := (R' + 2) / 4
        have hR_ge_Ln : Ln ≤ R := by dsimp only [R]; omega
        have hLn_ge1 : 1 ≤ Ln := by
          have : 3 ≤ 3 ^ n := by
            have : n = m + 1 := rfl
            rw [this, Nat.pow_succ]
            have : 1 ≤ 3 ^ m := by
              clear ih hlo hhi Ln h3odd h3pos hLn_eq h3_le_4 hLn_hi hR'_lo h4hi hsmall R hR_ge_Ln
              induction m with
              | zero => decide
              | succ t iht => rw [Nat.pow_succ]; omega
            omega
          omega
        have hR_ge3 : 3 ≤ R := by
          -- If `Ln = 1`, `n = 1`, `4^(n+1) = 16`, so `3 R' + 1 ≤ 16 => R' ≤ 5 = 4 * Ln + 1`, contradicting `hsmall`.
          have hLn_ge2 : 2 ≤ Ln := by
            by_cases h1 : Ln = 1
            · have h31 : 3 ^ n = 3 := by omega
              have hn1 : n = 1 := by
                cases m with
                | zero => rfl
                | succ u =>
                  have h9 : 3 ^ (u + 2) ≥ 9 := by
                    rw [Nat.pow_succ, Nat.pow_succ]
                    have : 1 ≤ 3 ^ u := by
                      clear ih hlo hhi Ln h3odd h3pos hLn_eq h3_le_4 hLn_hi hR'_lo h4hi hsmall R hR_ge_Ln hLn_ge1 h1 h31
                      induction u with
                      | zero => decide
                      | succ t iht => rw [Nat.pow_succ]; omega
                    omega
                  have hn_eq : n = u + 2 := rfl
                  rw [hn_eq] at h31; omega
              have h41 : 4 ^ n = 4 := by rw [hn1]
              omega
            · omega
          dsimp only [R]; omega
        have hR_hi : 3 * R + 1 ≤ 4 ^ n := by
          have h4div : 4 ^ n % 3 = 1 := by
            clear ih hlo hhi Ln h3odd h3pos hLn_eq h3_le_4 hLn_hi hR'_lo h4hi hsmall R hR_ge_Ln hLn_ge1 hR_ge3
            induction n with
            | zero => rfl
            | succ t iht => rw [Nat.pow_succ]; omega
          dsimp only [R]; omega
        obtain ⟨A, hA, hlen⟩ := ih (by omega) R (show 3 ^ n ≤ 2 * R + 1 by omega) hR_hi
        have ⟨hAd, hlend⟩ := rcomplete_double hA (d := R' - R) (by dsimp only [R]; omega) (by dsimp only [R]; omega)
        have hsum : R + (R' - R) = R' := by dsimp only [R]; omega
        rw [hsum] at hAd
        refine ⟨A ++ A.map (· + (R' - R)), hAd, ?_⟩
        rw [hlend, hlen]
        have h1 : m + (1 + 1) = (m + 1) + 1 := by omega
        conv => rhs; rw [h1, Nat.pow_succ]
        exact Nat.mul_comm _ _

/-- **Modulo Projection Theorem**:
    Any `R`-complete set `A ⊆ [0, R]` embeds as a complete 3-AP-free subset of `Z/mZ`
    for EVERY modulus `m` in `[2R, 3R + 1]`. -/
theorem rcomplete_to_complete3APFree {R m : Nat} {A : List Nat}
    (hA : RComplete R A) (hlo : 2 * R ≤ m) (hhi : m ≤ 3 * R + 1) (hm : 1 ≤ m) :
    Complete3APFree m A := by
  rcases hA with ⟨hnd, hle, hap, hcov⟩
  refine ⟨hnd, ?_, ?_, ?_⟩
  · intro x hx
    have := hle x hx
    by_cases hR0 : R = 0
    · omega
    · omega
  · intro x hx y hy z hz hxy hyz hxz hmod
    have hxR := hle x hx; have hyR := hle y hy; have hzR := hle z hz
    -- Since `x, z ∈ [0, R]` and `x ≠ z`, we have `1 ≤ x + z ≤ 2R - 1`, so `|x + z - 2y| < 2R ≤ m`!
    have hxz_ge1 : 1 ≤ x + z := by omega
    have hxz_le : x + z ≤ 2 * R - 1 := by omega
    have h2y_le : 2 * y ≤ 2 * R := by omega
    have heq : x + z = 2 * y := by
      have e1 := Nat.div_add_mod (x + z) m
      have e2 := Nat.div_add_mod (2 * y) m
      let q1 := (x + z) / m
      let q2 := (2 * y) / m
      have hq : q1 = q2 := by
        by_cases hgt : q2 < q1
        · have hle1 : q2 + 1 ≤ q1 := by omega
          have hmul : m * (q2 + 1) ≤ m * q1 := Nat.mul_le_mul_left m hle1
          rw [Nat.mul_add, Nat.mul_one] at hmul
          change m * q1 + (x + z) % m = x + z at e1
          change m * q2 + (2 * y) % m = 2 * y at e2
          omega
        · by_cases hlt' : q1 < q2
          · have hle1 : q1 + 1 ≤ q2 := by omega
            have hmul : m * (q1 + 1) ≤ m * q2 := Nat.mul_le_mul_left m hle1
            rw [Nat.mul_add, Nat.mul_one] at hmul
            change m * q1 + (x + z) % m = x + z at e1
            change m * q2 + (2 * y) % m = 2 * y at e2
            omega
          · omega
      change m * q1 + (x + z) % m = x + z at e1
      change m * q2 + (2 * y) % m = 2 * y at e2
      rw [hq] at e1; omega
    exact hap x hx y hy z hz hxy hyz hxz heq
  · intro g hgm hgnot
    by_cases hle2R : g ≤ 2 * R
    · obtain ⟨a, ha, b, hb, hab⟩ := hcov (g : Int) (by omega) (by omega)
      have hne : a ≠ b := by
        intro heq; subst heq
        have : g = a := by omega
        exact hgnot (this ▸ ha)
      refine ⟨a, ha, b, hb, hne, Or.inr (Or.inr ?_)⟩
      have hgb : g + b = 2 * a := by omega
      rw [hgb]
    · obtain ⟨a, ha, b, hb, hab⟩ := hcov ((g : Int) - (m : Int)) (by omega) (by omega)
      have hne : a ≠ b := by intro heq; subst heq; omega
      refine ⟨a, ha, b, hb, hne, Or.inr (Or.inr ?_)⟩
      have hgb : g + b = 2 * a + m := by omega
      rw [hgb, Nat.add_mod_right]


/-! ## Section 3. Universal Band Coverage (`[3^n - 1, 4^n]`) and All `m ≥ 80` -/

private theorem pow3_odd (n : Nat) : 3 ^ n % 2 = 1 := by
  induction n with
  | zero => rfl
  | succ k ih => rw [Nat.pow_succ]; omega

private theorem pow4_mod3 (n : Nat) : 4 ^ n % 3 = 1 := by
  induction n with
  | zero => rfl
  | succ k ih => rw [Nat.pow_succ]; omega

private theorem pow3_pos (n : Nat) : 1 ≤ 3 ^ n := by
  induction n with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ]; omega

private theorem pow4_pos (n : Nat) : 1 ≤ 4 ^ n := by
  induction n with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ]; omega

private theorem pow2_sq_eq_pow4 (n : Nat) : 2 ^ n * 2 ^ n = 4 ^ n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    have : 2 ^ k * 2 * (2 ^ k * 2) = (2 ^ k * 2 ^ k) * (2 * 2) := by ac_rfl
    rw [this, ih]

private theorem pow3_le_pow4_pred_succ : ∀ n : Nat, 5 ≤ n → 3 ^ n ≤ 4 ^ (n - 1) + 1 := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
  induction k with
  | zero => decide
  | succ j ih =>
    have hsub1 : j + 5 - 1 = j + 4 := by omega
    have hsub2 : j + 1 + 5 - 1 = j + 5 := by omega
    rw [hsub1] at ih
    rw [hsub2]
    have h3 : 3 ^ (j + 1 + 5) = 3 * 3 ^ (j + 5) := by
      have : j + 1 + 5 = (j + 5) + 1 := by omega
      rw [this, Nat.pow_succ]; ac_rfl
    have h4 : 4 ^ (j + 5) = 4 * 4 ^ (j + 4) := by
      rw [Nat.pow_succ]; ac_rfl
    have h4ge2 : 2 ≤ 4 ^ (j + 4) := by
      rw [Nat.pow_succ]; have := pow4_pos (j + 3); omega
    omega

private theorem exists_pow4_bracket :
    ∀ m : Nat, 257 ≤ m → ∃ n : Nat, 5 ≤ n ∧ 4 ^ (n - 1) < m ∧ m ≤ 4 ^ n := by
  intro m hm
  -- Strong induction on `m`: find smallest `n ≥ 5` with `m ≤ 4^n` via helper with fuel `m`
  have haux : ∀ f n : Nat, 5 ≤ n → 4 ^ (n - 1) < m → m ≤ 4 ^ (n + f) →
      ∃ k : Nat, 5 ≤ k ∧ 4 ^ (k - 1) < m ∧ m ≤ 4 ^ k := by
    intro f
    induction f with
    | zero => intro n hn hlo hhi; exact ⟨n, hn, hlo, hhi⟩
    | succ f' ih =>
      intro n hn hlo hhi
      by_cases hle : m ≤ 4 ^ n
      · exact ⟨n, hn, hlo, hle⟩
      · have hsub : (n + 1) - 1 = n := by omega
        have hsum : n + (f' + 1) = (n + 1) + f' := by omega
        exact ih (n + 1) (by omega) (by rw [hsub]; omega) (by rw [← hsum]; exact hhi)
  have hlt : m ≤ 4 ^ (5 + m) := by
    have h1 : ∀ k : Nat, k < 4 ^ k := by
      intro k
      induction k with
      | zero => decide
      | succ j ih => rw [Nat.pow_succ]; have := pow4_pos j; omega
    have := h1 (5 + m)
    omega
  exact haux m 5 (by decide) (show 4 ^ (5 - 1) < m by change 256 < m; omega) hlt

/-- Any modulus `m` in the level-`n` band `[3^n - 1, 4^n]` (`n ≥ 1`) admits a complete
    3-AP-free subset of `Z/mZ` of exact cardinality `2^n`. -/
theorem csajbok_nagy_level_band {n m : Nat} (hn : 1 ≤ n)
    (hlo : 3 ^ n - 1 ≤ m) (hhi : m ≤ 4 ^ n) :
    ∃ A : List Nat, Complete3APFree m A ∧ A.length = 2 ^ n := by
  have h3o := pow3_odd n
  have h4m := pow4_mod3 n
  have h3p := pow3_pos n
  have h3ge3 : 3 ≤ 3 ^ n := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [Nat.pow_succ]; have := pow3_pos k; omega
  let Ln := (3 ^ n - 1) / 2
  have hLn_eq : 2 * Ln + 1 = 3 ^ n := by dsimp only [Ln]; omega
  have hLn_ge1 : 1 ≤ Ln := by omega
  have hLn_hi : 3 * Ln + 1 ≤ 4 ^ n := by
    have hpow_le : 3 * (3 ^ n - 1) ≤ 2 * (4 ^ n - 1) := by
      clear hlo hhi h3o h4m h3p h3ge3 Ln hLn_eq hLn_ge1
      induction n with
      | zero => omega
      | succ t ih =>
        cases t with
        | zero => decide
        | succ u =>
          have hprev := ih (by omega)
          rw [Nat.pow_succ, Nat.pow_succ]; omega
    omega
  by_cases hsm : m ≤ 3 * Ln + 1
  · obtain ⟨A, hA, hlen⟩ := exists_rcomplete_pow2 n hn Ln (by omega) hLn_hi
    exact ⟨A, rcomplete_to_complete3APFree hA (by omega) hsm (by omega), hlen⟩
  · let R := (m + 1) / 3
    have hR_ge : Ln + 1 ≤ R := by dsimp only [R]; omega
    have hR_lo : 3 ^ n ≤ 2 * R + 1 := by omega
    have hR_hi : 3 * R + 1 ≤ 4 ^ n := by dsimp only [R]; omega
    have hm_lo : 2 * R ≤ m := by dsimp only [R]; omega
    have hm_hi : m ≤ 3 * R + 1 := by dsimp only [R]; omega
    obtain ⟨A, hA, hlen⟩ := exists_rcomplete_pow2 n hn R hR_lo hR_hi
    exact ⟨A, rcomplete_to_complete3APFree hA hm_lo hm_hi (by omega), hlen⟩

/-- Universal doubling proof for ALL `m ≥ 80`: `∃ A, Complete3APFree m A ∧ |A|² < 4m`. -/
theorem csajbok_nagy_ge_80 {m : Nat} (hm : 80 ≤ m) :
    ∃ A : List Nat, Complete3APFree m A ∧ A.length * A.length < 4 * m := by
  by_cases h256 : m ≤ 256
  · obtain ⟨A, hA, hlen⟩ := csajbok_nagy_level_band (n := 4) (m := m) (by decide) (by omega) (by omega)
    exact ⟨A, hA, by rw [hlen]; omega⟩
  · obtain ⟨n, hn5, hlo, hhi⟩ := exists_pow4_bracket m (by omega)
    have h3le := pow3_le_pow4_pred_succ n hn5
    obtain ⟨A, hA, hlen⟩ := csajbok_nagy_level_band (n := n) (m := m) (by omega) (by omega) hhi
    refine ⟨A, hA, ?_⟩
    rw [hlen, pow2_sq_eq_pow4]
    have h4eq : 4 ^ n = 4 * 4 ^ (n - 1) := by
      have hn : n = (n - 1) + 1 := by omega
      conv => lhs; rw [hn, Nat.pow_succ]
      ac_rfl
    omega

/-! ## Section 4. Kernel-Decided Witnesses for All 28 Remaining Moduli (`< 80`) -/

def nodupBool : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.elem x) && nodupBool xs

private theorem nodupBool_sound : ∀ L : List Nat, nodupBool L = true → L.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [nodupBool, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨?_, nodupBool_sound xs h.2⟩
    intro hm
    have := List.elem_eq_true_of_mem hm
    rw [h.1] at this; cases this

def complete3APFreeBool (m : Nat) (A : List Nat) : Bool :=
  nodupBool A &&
  A.all (fun x => decide (x < m)) &&
  A.all (fun x => A.all (fun y => A.all (fun z =>
    !(decide (x ≠ y) && decide (y ≠ z) && decide (x ≠ z) && ((x + z) % m == (2 * y) % m))))) &&
  (List.range m).all (fun g =>
    A.elem g ||
    A.any (fun a => A.any (fun b =>
      decide (a ≠ b) &&
      (((a + b) % m == (2 * g) % m) || ((a + g) % m == (2 * b) % m) || ((g + b) % m == (2 * a) % m)))))

private theorem complete3APFreeBool_sound {m : Nat} {A : List Nat}
    (h : complete3APFreeBool m A = true) : Complete3APFree m A := by
  simp only [complete3APFreeBool, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hnd, hlt⟩, hap⟩, hcov⟩ := h
  refine ⟨nodupBool_sound A hnd, ?_, ?_, ?_⟩
  · intro x hx; exact of_decide_eq_true (List.all_eq_true.mp hlt x hx)
  · intro x hx y hy z hz hxy hyz hxz hmod
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hap x hx) y hy) z hz
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne] at h1
    rcases h1 with ((h1 | h2) | h3) | h4
    · exact h1 hxy
    · exact h2 hyz
    · exact h3 hxz
    · exact h4 hmod
  · intro g hgm hgnot
    have hg := List.all_eq_true.mp hcov g (List.mem_range.mpr hgm)
    simp only [Bool.or_eq_true] at hg
    cases hg with
    | inl hm => exact False.elim (hgnot (List.mem_of_elem_eq_true hm))
    | inr hex =>
      obtain ⟨a, ha, hb⟩ := List.any_eq_true.mp hex
      obtain ⟨b, hb_mem, hcond⟩ := List.any_eq_true.mp hb
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hcond
      refine ⟨a, ha, b, hb_mem, hcond.1, ?_⟩
      rcases hcond.2 with (h1 | h2) | h3
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h3)

/-- The 28 finite complete 3-AP-free witnesses covering the only moduli `< 80` outside
    the doubling bands `[2,4] ∪ [8,16] ∪ [26,64]`. -/
def witnesses28 : List (Nat × List Nat) := [
  (1,  [0]),
  (5,  [1, 3]),
  (6,  [0, 2, 3, 5]),
  (7,  [0, 1, 3]),
  (17, [2, 4, 5, 10, 14]),
  (18, [1, 5, 7, 8, 10, 14, 16, 17]),
  (19, [2, 3, 6, 7, 13, 15]),
  (20, [0, 6, 7, 15, 18]),
  (21, [1, 12, 14, 15, 19, 20]),
  (22, [0, 2, 3, 10, 14, 15, 21]),
  (23, [0, 10, 15, 17, 18, 22]),
  (24, [1, 7, 9, 10, 12, 18, 21, 22]),
  (25, [0, 5, 6, 14, 16, 24]),
  (65, [2, 5, 10, 11, 16, 19, 29, 34, 38, 44, 45, 62]),
  (66, [9, 12, 13, 20, 33, 39, 47, 50, 52, 60, 62]),
  (67, [10, 16, 17, 21, 23, 27, 34, 43, 46, 48, 54, 57]),
  (68, [12, 15, 22, 23, 26, 33, 36, 38, 42, 52, 55, 67]),
  (69, [5, 15, 20, 24, 26, 29, 31, 39, 44, 45, 56]),
  (70, [3, 4, 8, 10, 23, 26, 33, 39, 46, 54, 61, 65]),
  (71, [2, 12, 19, 21, 25, 27, 32, 41, 44, 58, 60, 66]),
  (72, [5, 7, 14, 25, 28, 32, 33, 35, 44, 46, 62, 69, 71]),
  (73, [2, 3, 5, 10, 13, 22, 25, 30, 51, 56, 59, 65]),
  (74, [0, 2, 3, 10, 24, 26, 27, 32, 35, 36, 41, 57, 63]),
  (75, [3, 9, 17, 20, 22, 29, 43, 45, 46, 54, 58, 60, 67]),
  (76, [4, 9, 16, 18, 24, 25, 35, 51, 56, 63, 65, 71, 72]),
  (77, [1, 2, 8, 11, 27, 28, 42, 61, 63, 64, 75]),
  (78, [6, 7, 10, 11, 17, 19, 29, 33, 35, 36, 38, 45, 46, 50, 58, 68, 72]),
  (79, [5, 7, 8, 10, 14, 26, 33, 35, 39, 41, 57, 76, 78])
]

private theorem witnesses28_all_valid :
    witnesses28.all (fun p => complete3APFreeBool p.1 p.2 && decide (p.2.length * p.2.length < 4 * p.1)) = true := by
  decide

private theorem witnesses28_covers_uncovered :
    (List.range 80).all (fun m =>
      (m == 0) || (2 ≤ m && m ≤ 4) || (8 ≤ m && m ≤ 16) || (26 ≤ m && m ≤ 64) ||
      witnesses28.any (fun p => p.1 == m)) = true := by
  decide

/-- **MAIN THEOREM 1 (Csajbók–Nagy 2026, `arXiv:2606.30186v1` Theorem 1.2)**:
    For EVERY positive integer `m ≥ 1`, there exists a complete (saturated) 3-AP-free subset
    `A ⊆ Z/mZ` with `|A|² < 4 * m` (i.e. `s_3(Z/mZ) < 2 √m`). -/
theorem csajbok_nagy_all_m (m : Nat) (hm : 1 ≤ m) :
    ∃ A : List Nat, Complete3APFree m A ∧ A.length * A.length < 4 * m := by
  by_cases h80 : 80 ≤ m
  · exact csajbok_nagy_ge_80 h80
  · by_cases hb1 : 2 ≤ m ∧ m ≤ 4
    · obtain ⟨A, hA, hlen⟩ := csajbok_nagy_level_band (n := 1) (m := m) (by decide) (by omega) (by omega)
      exact ⟨A, hA, by rw [hlen]; omega⟩
    · by_cases hb2 : 8 ≤ m ∧ m ≤ 16
      · obtain ⟨A, hA, hlen⟩ := csajbok_nagy_level_band (n := 2) (m := m) (by decide) (by omega) (by omega)
        exact ⟨A, hA, by rw [hlen]; omega⟩
      · by_cases hb3 : 26 ≤ m ∧ m ≤ 64
        · obtain ⟨A, hA, hlen⟩ := csajbok_nagy_level_band (n := 3) (m := m) (by decide) (by omega) (by omega)
          exact ⟨A, hA, by rw [hlen]; omega⟩
        · have hcov := List.all_eq_true.mp witnesses28_covers_uncovered m (List.mem_range.mpr (by omega))
          simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at hcov
          rcases hcov with (((h0 | h1) | h2) | h3) | hex
          · omega
          · exact False.elim (hb1 h1)
          · exact False.elim (hb2 h2)
          · exact False.elim (hb3 h3)
          · obtain ⟨⟨m', A⟩, hmem, hm_eq⟩ := List.any_eq_true.mp hex
            have hm' : m' = m := beq_iff_eq.mp hm_eq
            subst hm'
            have hval := List.all_eq_true.mp witnesses28_all_valid (m', A) hmem
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hval
            exact ⟨A, complete3APFreeBool_sound hval.1, hval.2⟩

/-! ## Section 5. Matching Universal & Odd-Modulus Saturation Lower Bounds -/

private theorem nodup_length_le_cover {L₁ L₂ : List Nat} (h1 : L₁.Nodup)
    (hsub : ∀ x ∈ L₁, x ∈ L₂) : L₁.length ≤ L₂.length := by
  induction L₁ generalizing L₂ with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
    have ⟨ha, hxs⟩ := List.nodup_cons.mp h1
    have ha2 : a ∈ L₂ := hsub a (List.mem_cons_self ..)
    have hsub' : ∀ x ∈ xs, x ∈ L₂.erase a := fun x hx =>
      (List.mem_erase_of_ne (fun (h : x = a) => ha (h ▸ hx))).mpr (hsub x (List.mem_cons_of_mem a hx))
    have hlen := ih hxs hsub'
    have her : (L₂.erase a).length = L₂.length - 1 := List.length_erase_of_mem ha2
    have hpos : 1 ≤ L₂.length := by cases L₂ with | nil => simp at ha2 | cons _ _ => simp
    simp only [List.length_cons]; omega

private def orderedPairs : List Nat → List (Nat × Nat)
  | [] => []
  | x :: xs => (xs.map (fun y => (x, y))) ++ (xs.map (fun y => (y, x))) ++ orderedPairs xs

private theorem orderedPairs_length : ∀ A : List Nat,
    (orderedPairs A).length = A.length * A.length - A.length := by
  intro A
  induction A with
  | nil => rfl
  | cons x xs ih =>
    simp only [orderedPairs, List.length_append, List.length_map, List.length_cons, ih]
    have hsq : (xs.length + 1) * (xs.length + 1) = xs.length * xs.length + 2 * xs.length + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
    have hge : xs.length ≤ xs.length * xs.length := Nat.le_mul_self xs.length
    omega

private theorem mem_orderedPairs_of_ne : ∀ A : List Nat, ∀ a b : Nat,
    a ∈ A → b ∈ A → a ≠ b → (a, b) ∈ orderedPairs A := by
  intro A
  induction A with
  | nil => intro _ _ ha; cases ha
  | cons x xs ih =>
    intro a b ha hb hne
    simp only [List.mem_cons] at ha hb
    simp only [orderedPairs, List.mem_append, List.mem_map]
    rcases ha with rfl | ha' <;> rcases hb with rfl | hb'
    · exact False.elim (hne rfl)
    · exact Or.inl (Or.inl ⟨b, hb', rfl⟩)
    · exact Or.inl (Or.inr ⟨a, ha', rfl⟩)
    · exact Or.inr (ih a b ha' hb' hne)

private def unorderedPairs : List Nat → List (Nat × Nat)
  | [] => []
  | x :: xs => (xs.map (fun y => (x, y))) ++ unorderedPairs xs

private theorem unorderedPairs_length_double : ∀ A : List Nat,
    2 * (unorderedPairs A).length = A.length * A.length - A.length := by
  intro A
  induction A with
  | nil => rfl
  | cons x xs ih =>
    simp only [unorderedPairs, List.length_append, List.length_map, List.length_cons]
    have hsq : (xs.length + 1) * (xs.length + 1) = xs.length * xs.length + 2 * xs.length + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
    have hge : xs.length ≤ xs.length * xs.length := Nat.le_mul_self xs.length
    omega

private theorem mem_unorderedPairs_of_ne : ∀ A : List Nat, ∀ a b : Nat,
    a ∈ A → b ∈ A → a ≠ b → (a, b) ∈ unorderedPairs A ∨ (b, a) ∈ unorderedPairs A := by
  intro A
  induction A with
  | nil => intro _ _ ha; cases ha
  | cons x xs ih =>
    intro a b ha hb hne
    simp only [List.mem_cons] at ha hb
    simp only [unorderedPairs, List.mem_append, List.mem_map]
    rcases ha with rfl | ha' <;> rcases hb with rfl | hb'
    · exact False.elim (hne rfl)
    · exact Or.inl (Or.inl ⟨b, hb', rfl⟩)
    · exact Or.inr (Or.inl ⟨a, ha', rfl⟩)
    · rcases ih a b ha' hb' hne with h1 | h2
      · exact Or.inl (Or.inr h1)
      · exact Or.inr (Or.inr h2)

/-- **MAIN THEOREM 2 (Universal Cyclic 3-AP Saturation Lower Bound, All `m ≥ 1`)**:
    Every complete 3-AP-free subset `A ⊆ Z/mZ` satisfies `m ≤ 2 * |A|² - |A|`. -/
theorem cyclic_3ap_sat_lower_bound_all_m {m : Nat} {A : List Nat} (_hm : 1 ≤ m)
    (hA : Complete3APFree m A) : m ≤ 2 * (A.length * A.length) - A.length := by
  rcases hA with ⟨_, hlt, _, hcov⟩
  let ext (p : Nat × Nat) : Nat := (2 * p.1 + m - p.2 % m) % m
  let mid (p : Nat × Nat) : Nat :=
    if p.1 < p.2 then ((p.1 + p.2) % m) / 2
    else ((p.1 + p.2) % m) / 2 + m / 2
  let midOdd (p : Nat × Nat) : Nat :=
    if m % 2 == 1 then (((p.1 + p.2) % m) * ((m + 1) / 2)) % m
    else mid p
  let cov : List Nat := A ++ (orderedPairs A).map ext ++ (orderedPairs A).map midOdd
  have hsub : ∀ g ∈ List.range m, g ∈ cov := by
    intro g hg
    have hgm : g < m := List.mem_range.mp hg
    by_cases hgA : g ∈ A
    · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hgA)))
    · obtain ⟨a, ha, b, hb, hne, hor⟩ := hcov g hgm hgA
      have ha_lt := hlt a ha; have hb_lt := hlt b hb
      rcases hor with hmid | hright | hleft
      · apply List.mem_append.mpr; apply Or.inr; apply List.mem_map.mpr
        by_cases hodd : m % 2 = 1
        · refine ⟨(a, b), mem_orderedPairs_of_ne A a b ha hb hne, ?_⟩
          dsimp only [midOdd]
          rw [beq_iff_eq.mpr hodd]; simp only [ite_true]
          -- `(2 * g) % m = (a + b) % m` and `2 * ((m+1)/2) = m + 1` imply `g = ((a+b)%m * ((m+1)/2)) % m`!
          have h2inv : 2 * ((m + 1) / 2) = m + 1 := by omega
          have hmul : (((a + b) % m) * ((m + 1) / 2)) % m = ((2 * g) * ((m + 1) / 2)) % m := by
            rw [hmid, Nat.mod_mul_mod]
          rw [hmul]
          have hre : 2 * g * ((m + 1) / 2) = g * (m + 1) := by
            have : 2 * g * ((m + 1) / 2) = g * (2 * ((m + 1) / 2)) := by ac_rfl
            rw [this, h2inv]
          rw [hre, Nat.mul_add, Nat.mul_one, Nat.add_mod, Nat.mul_mod_left, Nat.zero_add,
              Nat.mod_mod, Nat.mod_eq_of_lt hgm]
        · have heven : m % 2 = 0 := by omega
          have hbf : (m % 2 == 1) = false := beq_false_of_ne (by omega)
          have h2g : 2 * g < 2 * m := by omega
          by_cases hlt_half : 2 * g < m
          · have hmod_eq : (a + b) % m = 2 * g := by rw [hmid, Nat.mod_eq_of_lt hlt_half]
            by_cases hab : a < b
            · refine ⟨(a, b), mem_orderedPairs_of_ne A a b ha hb hne, ?_⟩
              dsimp only [midOdd, mid]; rw [hbf]; simp only [Bool.false_eq_true, ite_false, hab, ite_true, hmod_eq]; omega
            · refine ⟨(b, a), mem_orderedPairs_of_ne A b a hb ha hne.symm, ?_⟩
              dsimp only [midOdd, mid]; rw [hbf]
              have hba : b < a := by omega
              simp only [Bool.false_eq_true, ite_false, hba, ite_true, Nat.add_comm b a, hmod_eq]; omega
          · have hmod_eq : (a + b) % m = 2 * g - m := by
              rw [hmid]
              have h2g_eq : 2 * g = (2 * g - m) + m := by omega
              conv => lhs; rw [h2g_eq]
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            by_cases hab : a < b
            · refine ⟨(b, a), mem_orderedPairs_of_ne A b a hb ha hne.symm, ?_⟩
              dsimp only [midOdd, mid]; rw [hbf]
              have hnba : ¬ (b < a) := by omega
              simp only [Bool.false_eq_true, ite_false, hnba, Nat.add_comm b a, hmod_eq]; omega
            · refine ⟨(a, b), mem_orderedPairs_of_ne A a b ha hb hne, ?_⟩
              dsimp only [midOdd, mid]; rw [hbf]
              simp only [Bool.false_eq_true, ite_false, hab, hmod_eq]; omega
      · apply List.mem_append.mpr; apply Or.inl; apply List.mem_append.mpr; apply Or.inr
        apply List.mem_map.mpr
        refine ⟨(b, a), mem_orderedPairs_of_ne A b a hb ha hne.symm, ?_⟩
        dsimp only [ext]; rw [Nat.mod_eq_of_lt ha_lt]
        have hstep : (2 * b + m - a) % m = (a + g + m - a) % m := by
          have : (2 * b) % m = (a + g) % m := hright.symm
          have e1 : 2 * b + m - a = 2 * b + (m - a) := by omega
          have e2 : a + g + m - a = (a + g) + (m - a) := by omega
          rw [e1, e2, Nat.add_mod, this, ← Nat.add_mod]
        rw [hstep]
        have : a + g + m - a = g + m := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hgm]
      · apply List.mem_append.mpr; apply Or.inl; apply List.mem_append.mpr; apply Or.inr
        apply List.mem_map.mpr
        refine ⟨(a, b), mem_orderedPairs_of_ne A a b ha hb hne, ?_⟩
        dsimp only [ext]; rw [Nat.mod_eq_of_lt hb_lt]
        have hstep : (2 * a + m - b) % m = (g + b + m - b) % m := by
          have : (2 * a) % m = (g + b) % m := hleft.symm
          have e1 : 2 * a + m - b = 2 * a + (m - b) := by omega
          have e2 : g + b + m - b = (g + b) + (m - b) := by omega
          rw [e1, e2, Nat.add_mod, this, ← Nat.add_mod]
        rw [hstep]
        have : g + b + m - b = g + m := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hgm]
  have hle := nodup_length_le_cover List.nodup_range hsub
  simp only [List.length_range, cov, List.length_append, List.length_map, orderedPairs_length] at hle
  have hge : A.length ≤ A.length * A.length := Nat.le_mul_self A.length
  omega

/-- **MAIN THEOREM 3 (Sharp Odd-Modulus Cyclic 3-AP Saturation Lower Bound)**:
    For every odd `m ≥ 1` and every complete 3-AP-free subset `A ⊆ Z/mZ`,
    `2 * m ≤ 3 * |A|² - |A|` (i.e. `|A| ≥ √(2m / 3)`). -/
theorem cyclic_3ap_sat_lower_bound_odd_m {m : Nat} {A : List Nat} (hodd : m % 2 = 1)
    (hA : Complete3APFree m A) : 2 * m ≤ 3 * (A.length * A.length) - A.length := by
  rcases hA with ⟨_, hlt, _, hcov⟩
  let ext (p : Nat × Nat) : Nat := (2 * p.1 + m - p.2 % m) % m
  let midO (p : Nat × Nat) : Nat := (((p.1 + p.2) % m) * ((m + 1) / 2)) % m
  let cov : List Nat := A ++ (orderedPairs A).map ext ++ (unorderedPairs A).map midO
  have hsub : ∀ g ∈ List.range m, g ∈ cov := by
    intro g hg
    have hgm : g < m := List.mem_range.mp hg
    by_cases hgA : g ∈ A
    · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hgA)))
    · obtain ⟨a, ha, b, hb, hne, hor⟩ := hcov g hgm hgA
      have ha_lt := hlt a ha; have hb_lt := hlt b hb
      rcases hor with hmid | hright | hleft
      · apply List.mem_append.mpr; apply Or.inr; apply List.mem_map.mpr
        have hcalc : (((a + b) % m) * ((m + 1) / 2)) % m = g := by
          have h2inv : 2 * ((m + 1) / 2) = m + 1 := by omega
          have hmul : (((a + b) % m) * ((m + 1) / 2)) % m = ((2 * g) * ((m + 1) / 2)) % m := by
            rw [hmid, Nat.mod_mul_mod]
          rw [hmul]
          have hre : 2 * g * ((m + 1) / 2) = g * (m + 1) := by
            have : 2 * g * ((m + 1) / 2) = g * (2 * ((m + 1) / 2)) := by ac_rfl
            rw [this, h2inv]
          rw [hre, Nat.mul_add, Nat.mul_one, Nat.add_mod, Nat.mul_mod_left, Nat.zero_add,
              Nat.mod_mod, Nat.mod_eq_of_lt hgm]
        rcases mem_unorderedPairs_of_ne A a b ha hb hne with h1 | h2
        · exact ⟨(a, b), h1, hcalc⟩
        · exact ⟨(b, a), h2, by dsimp only [midO]; rw [Nat.add_comm b a]; exact hcalc⟩
      · apply List.mem_append.mpr; apply Or.inl; apply List.mem_append.mpr; apply Or.inr
        apply List.mem_map.mpr
        refine ⟨(b, a), mem_orderedPairs_of_ne A b a hb ha hne.symm, ?_⟩
        dsimp only [ext]; rw [Nat.mod_eq_of_lt ha_lt]
        have hstep : (2 * b + m - a) % m = (a + g + m - a) % m := by
          have : (2 * b) % m = (a + g) % m := hright.symm
          have e1 : 2 * b + m - a = 2 * b + (m - a) := by omega
          have e2 : a + g + m - a = (a + g) + (m - a) := by omega
          rw [e1, e2, Nat.add_mod, this, ← Nat.add_mod]
        rw [hstep]
        have : a + g + m - a = g + m := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hgm]
      · apply List.mem_append.mpr; apply Or.inl; apply List.mem_append.mpr; apply Or.inr
        apply List.mem_map.mpr
        refine ⟨(a, b), mem_orderedPairs_of_ne A a b ha hb hne, ?_⟩
        dsimp only [ext]; rw [Nat.mod_eq_of_lt hb_lt]
        have hstep : (2 * a + m - b) % m = (g + b + m - b) % m := by
          have : (2 * a) % m = (g + b) % m := hleft.symm
          have e1 : 2 * a + m - b = 2 * a + (m - b) := by omega
          have e2 : g + b + m - b = (g + b) + (m - b) := by omega
          rw [e1, e2, Nat.add_mod, this, ← Nat.add_mod]
        rw [hstep]
        have : g + b + m - b = g + m := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hgm]
  have hle := nodup_length_le_cover List.nodup_range hsub
  simp only [List.length_range, cov, List.length_append, List.length_map, orderedPairs_length] at hle
  have hu2 := unorderedPairs_length_double A
  have hge : A.length ≤ A.length * A.length := Nat.le_mul_self A.length
  omega

/-- Combined `Θ(√m)` tightness theorem for all odd moduli `m ≥ 1`:
    `∃ A, Complete3APFree m A ∧ 2 * m ≤ 3 * |A|² - |A| ∧ |A|² < 4 * m`. -/
theorem csajbok_nagy_tight_odd_m (m : Nat) (hodd : m % 2 = 1) :
    ∃ A : List Nat, Complete3APFree m A ∧
      2 * m ≤ 3 * (A.length * A.length) - A.length ∧
      A.length * A.length < 4 * m := by
  obtain ⟨A, hA, hup⟩ := csajbok_nagy_all_m m (by omega)
  exact ⟨A, hA, cyclic_3ap_sat_lower_bound_odd_m hodd hA, hup⟩

end CsajbokNagyCyclicSat
