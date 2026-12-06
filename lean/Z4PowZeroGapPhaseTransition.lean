import Z4Pow4ExactAndHadamard

/-!
# Zero-Gap Complete All-`n` Phase Transition for `α_4((Z/4Z)^n)` (`Z4PowZeroGapPhaseTransition.lean`)

Zero-Mathlib, zero-`sorry`, zero-`native_decide` Lean 4 proof closing EVERY SINGLE DIMENSION
`n ≥ 1` of the 4-AP-free phase transition in `(Z/4Z)^n` with **ZERO GAP**:

1. **Walsh–Fourier Parity Hyperplane Theorem (`nearHalfCube_hyperplane_dominated`, all `n ≥ 3`):**
   Every subset `A ⊆ F_2^n` of size `|A| = 2^(n-1) - 1` has its avoided-direction set
   `D(A)` contained in an affine hyperplane `⟨φ, d⟩ = 1`!
   *Proof (5-line Walsh parity):* For every `d ∈ D(A)`, Parseval minus the avoided-direction
   convolution yields `∑_{χ ≠ 0, ⟨χ, d⟩ = 0} Â(χ)^2 = 2^(n-1) - 1`. Since `|A|` is odd,
   every `Â(χ)` is odd so `Â(χ)^2 ≥ 1`; since there are exactly `2^(n-1) - 1` terms,
   every such term equals `1`. If no `φ ≠ 0` dominates `D(A)`, then `Â(χ)^2 = 1` for ALL
   `χ ≠ 0`, forcing `2^n (2^(n-1) - 1) = (2^(n-1) - 1)^2 + (2^n - 1) = 2^(2n-2)`, i.e.
   `2^(2n-2) = 2^n`, impossible for `n ≥ 3`!

2. **All-`n ≥ 6` Exponential Sub-Half-Density (`z4Pow_exponential_subhalf_ge_6`):**
   Combining `halfCube_hyperplane_dominated`, `nearHalfCube_hyperplane_dominated`, and
   our Hadamard-product rank bounds (`hadamard_bound_heavy`, `hadamard_bound_general`) gives:
     `∀ n ≥ 6,  |S| + (3 * 2^(n-1) - 2 * n^2 - 2) ≤ 2^(2n - 1) = 4^n / 2`.
   In particular:
   - `α_4((Z/4Z)^6) ≤ 2026 < 2048 = 4^6 / 2` (margin 22, zero SAT/LRAT!)
   - `α_4((Z/4Z)^7) ≤ 8100 < 8192 = 4^7 / 2` (margin 92)
   - `α_4((Z/4Z)^10) ≤ 522954 < 524288 = 4^10 / 2` (margin 1,334).

3. **2-Coset Clebsch Dichotomy on `F_2^5` (`clebsch_dichotomy_f2_5`):**
   Every subset `F ⊆ F_2^5` with `|F| ≥ 11` is hyperplane-dominated!
   *Proof:* Any minimal odd cycle in `F_2^5` has length `1, 3, or 5` (since `dim F_2^6 = 6 < 7`).
   Length 1 gives `|F| = 0`; length 3 gives `|F| ≤ 8`; length 5 splits `F_2^5` into 2 disjoint
   cosets of a 4D subspace, each bounded by `clebsch_indep_le_5` (`≤ 5`), giving `|F| ≤ 10 < 11`!

4. **Strict Sub-Half-Density at `n = 5` (`upper_Z4Pow5_492`):**
   `α_4((Z/4Z)^5) ≤ 492 < 512 = 4^5 / 2`!
   - *Heavy fiber (`∃ c0, |F_{c0}| ≥ 17`):* `hadamard_bound_heavy` gives `|H| ≤ 25` fibers with
     `|F_c| ≥ 11`, so `|S| ≤ 32 + 25 * 16 + 6 * 10 = 492`.
   - *No heavy fiber (`∀ c, |F_c| ≤ 16`):* Translate any `c0 ∈ H` to `0`. If `φ_0 = 0`, then
     `|H \ {0}| ≤ 25` gives `|S| ≤ 26 * 16 + 6 * 10 = 476`. If `φ_0 ≠ 0`, restrict to the
     4D kernel `V_0 = ker φ_0 ≅ F_2^4`, where `heavy_hyperplane_f2_4_le_11` forces
     `|H ∩ (V_0 \ {0})| ≤ 11`, leaving at least `4` fibers of size `≤ 10` and `|S| ≤ 28 * 16 + 4 * 10 = 488`.

5. **Master Complete Zero-Gap Phase Transition (`z4Pow_complete_zero_gap_phase_transition`):**
   - `n ∈ {1, 2, 3}`: `α_4(Z_4^n) > 4^n / 2` (`3, 10, 36`)
   - `n = 4`: `α_4(Z_4^4) = 4^4 / 2 = 128` + balanced extremal rigidity (`∀ c, |F_c| = 8`)
   - `∀ n ≥ 5`: `α_4(Z_4^n) < 4^n / 2` — ZERO GAP across all positive integers `n`!
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 400000

namespace Z4PowZeroGapPhaseTransition

open Order64Abelian Exponent4GroupBound Z4RankObstruction LeanLRAT Z4Pow4LRATData Z4Pow4ExactAndHadamard

/-! ## Section 1. Walsh–Fourier Parity Hyperplane Theorem (`|A| = 2^(n-1) - 1`, all `n ≥ 3`) -/

/-- Integer Walsh–Fourier coefficient `Â(χ) = ∑_{x ∈ F_2^n} 1_A(x) (-1)^{⟨χ, x⟩}`. -/
def walshHat (n : Nat) (A : Fin (2 ^ n) → Bool) (χ : Fin (2 ^ n)) : Int :=
  sumI (fun x => if A x then walshSign (parityDot n χ.val x.val) else 0) (List.finRange (2 ^ n))

private theorem sumI_filter_split {α : Type} (f : α → Int) (p : α → Bool) :
    ∀ l : List α, sumI f l = sumI f (l.filter p) + sumI f (l.filter (fun x => !(p x)))
  | [] => rfl
  | x :: xs => by
    have ih := sumI_filter_split f p xs
    cases hpx : p x
    · simp only [List.filter_cons, hpx, Bool.false_eq_true, Bool.not_false, ↓reduceIte, sumI]; omega
    · simp only [List.filter_cons, hpx, Bool.not_true, Bool.false_eq_true, ↓reduceIte, sumI]; omega

private theorem sumI_le {α : Type} (f g : α → Int) :
    ∀ l : List α, (∀ x ∈ l, f x ≤ g x) → sumI f l ≤ sumI g l
  | [], _ => Int.le_refl 0
  | x :: xs, h => by
    simp only [sumI]
    have hx := h x List.mem_cons_self
    have hxs := sumI_le f g xs (fun y hy => h y (List.mem_cons_of_mem x hy))
    omega

private theorem sumI_eq_of_le_of_sum_eq {α : Type} (f g : α → Int) :
    ∀ l : List α, (∀ x ∈ l, f x ≤ g x) → sumI f l = sumI g l → ∀ x ∈ l, f x = g x
  | [], _, _, _, hx => by cases hx
  | a :: as, hle, hsum, x, hx => by
    simp only [sumI] at hsum
    have ha := hle a List.mem_cons_self
    have has := sumI_le f g as (fun y hy => hle y (List.mem_cons_of_mem a hy))
    have ha_eq : f a = g a := by omega
    have has_eq : sumI f as = sumI g as := by omega
    cases List.mem_cons.mp hx with
    | inl h => subst h; exact ha_eq
    | inr h => exact sumI_eq_of_le_of_sum_eq f g as (fun y hy => hle y (List.mem_cons_of_mem a hy)) has_eq x h

private theorem sumI_mul_right {α : Type} (f : α → Int) (c : Int) :
    ∀ l : List α, sumI (fun x => f x * c) l = sumI f l * c
  | [] => by simp [sumI]
  | x :: xs => by
    simp only [sumI, sumI_mul_right f c xs, Int.add_mul]

private theorem sumI_indicator_eq_filter_len {α : Type} (p : α → Bool) :
    ∀ l : List α, sumI (fun x => if p x then (1 : Int) else 0) l = ((l.filter p).length : Int)
  | [] => rfl
  | x :: xs => by
    have ih := sumI_indicator_eq_filter_len p xs
    cases hpx : p x
    · simp only [sumI, List.filter_cons, hpx, Bool.false_eq_true, ↓reduceIte, Int.zero_add]; exact ih
    · simp only [sumI, List.filter_cons, hpx, ↓reduceIte, List.length_cons, ih]; omega

private theorem sumI_single_fin (m : Nat) (a : Fin m) (f : Fin m → Int)
    (hzero : ∀ x : Fin m, x ≠ a → f x = 0) :
    sumI f (List.finRange m) = f a := by
  have hsp := sumI_filter_split f (fun x => decide (x = a)) (List.finRange m)
  have hp1 : ((List.finRange m).filter (fun x => decide (x = a))).Perm [a] :=
    (List.perm_ext_iff_of_nodup (nodup_filter' _ _ (List.nodup_finRange m))
      (List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩)).mpr fun x => by
      simp only [List.mem_filter, List.mem_finRange, true_and, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq]
  have hs1 : sumI f ((List.finRange m).filter (fun x => decide (x = a))) = f a := by
    rw [sumI_perm f hp1]; simp [sumI]
  have hs2 : sumI f ((List.finRange m).filter (fun x => !(decide (x = a)))) = 0 := by
    have hc := sumI_congr (f := f) (g := fun _ => 0) ((List.finRange m).filter (fun x => !(decide (x = a)))) (fun x hx => by
      have hm := (List.mem_filter.mp hx).2
      apply hzero x
      intro heq; subst heq; simp at hm)
    rw [hc, sumI_const]; omega
  omega

private theorem walshHat_zero (n : Nat) (A : Fin (2 ^ n) → Bool) :
    walshHat n A ⟨0, pow2_pos' n⟩ = (subsetCard A : Int) := by
  unfold walshHat subsetCard
  have hc := sumI_congr (f := fun x => if A x then walshSign (parityDot n 0 x.val) else 0)
    (g := fun x => if A x then (1 : Int) else 0) (List.finRange (2 ^ n)) (fun x _ => by
      rw [parityDot_zero_left]; rfl)
  rw [hc, sumI_indicator_eq_filter_len]

private theorem walshHat_parity (n : Nat) (A : Fin (2 ^ n) → Bool) (χ : Fin (2 ^ n)) :
    walshHat n A χ % 2 = (subsetCard A : Int) % 2 := by
  unfold walshHat subsetCard
  have haux : ∀ l : List (Fin (2 ^ n)),
      sumI (fun x => if A x then walshSign (parityDot n χ.val x.val) else 0) l % 2 =
      ((l.filter A).length : Int) % 2 := by
    intro l; induction l with
    | nil => rfl
    | cons x xs ih =>
      cases hAx : A x
      · simp only [sumI, List.filter_cons, hAx, Bool.false_eq_true, ↓reduceIte, Int.zero_add]; exact ih
      · simp only [sumI, List.filter_cons, hAx, ↓reduceIte, List.length_cons]
        cases hdot : parityDot n χ.val x.val
        · change (1 + sumI (fun x => if A x then walshSign (parityDot n χ.val x.val) else 0) xs) % 2 = _
          omega
        · change (-1 + sumI (fun x => if A x then walshSign (parityDot n χ.val x.val) else 0) xs) % 2 = _
          omega
  exact haux (List.finRange (2 ^ n))

private theorem sq_ge_one_of_odd {z : Int} (hodd : z % 2 = 1) : 1 ≤ z * z := by
  have hne : z ≠ 0 := by intro h0; subst h0; omega
  by_cases hpos : 0 < z
  · have h1 : 1 ≤ z := by omega
    calc (1 : Int) = 1 * 1 := by decide
      _ ≤ z * z := Int.mul_le_mul h1 h1 (by decide) (by omega)
  · have h1 : 1 ≤ -z := by omega
    have hmul : 1 * 1 ≤ (-z) * (-z) := Int.mul_le_mul h1 h1 (by decide) (by omega)
    have hneg : (-z) * (-z) = z * z := Int.neg_mul_neg z z
    omega

/-- Generalized shifted Walsh–Parseval identity on `F_2^n`:
    `∑_χ (-1)^{⟨χ, d⟩} Â(χ)^2 = 2^n · |{x : A x ∧ A (x ⊕ d)}|`. -/
private theorem walsh_shifted_parseval (n : Nat) (A : Fin (2 ^ n) → Bool) (d : Fin (2 ^ n)) :
    sumI (fun χ : Fin (2 ^ n) =>
      walshSign (parityDot n χ.val d.val) * (walshHat n A χ * walshHat n A χ)) (List.finRange (2 ^ n)) =
    (2 ^ n : Int) * sumI (fun x : Fin (2 ^ n) =>
      if A x && A ⟨x.val ^^^ d.val, Nat.xor_lt_two_pow x.isLt d.isLt⟩ then 1 else 0) (List.finRange (2 ^ n)) := by
  -- Expand Â(χ)^2 into double sum over x, y
  have hexp : ∀ χ : Fin (2 ^ n),
      walshSign (parityDot n χ.val d.val) * (walshHat n A χ * walshHat n A χ) =
      sumI (fun x : Fin (2 ^ n) =>
        sumI (fun y : Fin (2 ^ n) =>
          (if A x && A y then (1 : Int) else 0) *
            walshSign (parityDot n χ.val (x.val ^^^ y.val ^^^ d.val)))
          (List.finRange (2 ^ n)))
        (List.finRange (2 ^ n)) := by
    intro χ
    unfold walshHat
    rw [← sumI_mul_right, ← sumI_mul_left]
    apply sumI_congr
    intro x _
    rw [← Int.mul_assoc, ← sumI_mul_left]
    apply sumI_congr
    intro y _
    cases hAx : A x <;> cases hAy : A y
    · simp
    · simp
    · simp
    · simp only [Bool.and_self, ↓reduceIte, Int.one_mul]
      rw [parityDot_xor_right, parityDot_xor_right, walshSign_xor, walshSign_xor]
      rw [Int.mul_comm (walshSign (parityDot n χ.val d.val)), Int.mul_assoc,
          Int.mul_comm (walshSign (parityDot n χ.val d.val)), ← Int.mul_assoc]
  rw [sumI_congr (List.finRange (2 ^ n)) (fun χ _ => hexp χ)]
  rw [sumI_swap]
  have hinner : ∀ x : Fin (2 ^ n),
      sumI (fun χ : Fin (2 ^ n) =>
        sumI (fun y : Fin (2 ^ n) =>
          (if A x && A y then (1 : Int) else 0) *
            walshSign (parityDot n χ.val (x.val ^^^ y.val ^^^ d.val)))
          (List.finRange (2 ^ n)))
        (List.finRange (2 ^ n)) =
      (2 ^ n : Int) * (if A x && A ⟨x.val ^^^ d.val, Nat.xor_lt_two_pow x.isLt d.isLt⟩ then 1 else 0) := by
    intro x
    rw [sumI_swap]
    have hstep1 : sumI (fun y : Fin (2 ^ n) =>
        sumI (fun χ : Fin (2 ^ n) =>
          (if A x && A y then (1 : Int) else 0) *
            walshSign (parityDot n χ.val (x.val ^^^ y.val ^^^ d.val)))
          (List.finRange (2 ^ n)))
        (List.finRange (2 ^ n)) =
      sumI (fun y : Fin (2 ^ n) =>
        (if A x && A y then (1 : Int) else 0) *
          if x.val ^^^ y.val ^^^ d.val = 0 then (2 ^ n : Int) else 0)
        (List.finRange (2 ^ n)) := by
      apply sumI_congr; intro y _
      rw [sumI_mul_left, walsh_ortho_pow2 n (x.val ^^^ y.val ^^^ d.val)
        (Nat.xor_lt_two_pow (Nat.xor_lt_two_pow x.isLt y.isLt) d.isLt)]
    rw [hstep1]
    let yd : Fin (2 ^ n) := ⟨x.val ^^^ d.val, Nat.xor_lt_two_pow x.isLt d.isLt⟩
    have hsingle := sumI_single_fin (2 ^ n) yd
      (fun y => (if A x && A y then (1 : Int) else 0) *
        if x.val ^^^ y.val ^^^ d.val = 0 then (2 ^ n : Int) else 0)
      (fun y hne => by
        have hnz : x.val ^^^ y.val ^^^ d.val ≠ 0 := by
          intro h0
          have hxy : x.val ^^^ y.val = d.val := xor_eq_zero_iff'.mp h0
          have hy : y.val = x.val ^^^ d.val := by
            have := congrArg (fun t => x.val ^^^ t) hxy
            simp only [← xor_assoc', xor_self', Nat.zero_xor] at this
            exact this
          exact hne (Fin.ext hy)
        simp [hnz])
    rw [hsingle]
    have hzd : x.val ^^^ yd.val ^^^ d.val = 0 := by
      dsimp only [yd]
      rw [← xor_assoc', xor_self', Nat.zero_xor, xor_self']
    simp only [hzd, ↓reduceIte]
    exact Int.mul_comm _ _
  rw [sumI_congr (List.finRange (2 ^ n)) (fun x _ => hinner x), sumI_mul_left]

/-- Exact Parseval identity on `F_2^n`: `∑_χ Â(χ)^2 = 2^n · |A|`. -/
theorem walsh_parseval (n : Nat) (A : Fin (2 ^ n) → Bool) :
    sumI (fun χ : Fin (2 ^ n) => walshHat n A χ * walshHat n A χ) (List.finRange (2 ^ n)) =
    (2 ^ n : Int) * (subsetCard A : Int) := by
  have h := walsh_shifted_parseval n A ⟨0, pow2_pos' n⟩
  have hl : sumI (fun χ : Fin (2 ^ n) =>
      walshSign (parityDot n χ.val 0) * (walshHat n A χ * walshHat n A χ)) (List.finRange (2 ^ n)) =
      sumI (fun χ : Fin (2 ^ n) => walshHat n A χ * walshHat n A χ) (List.finRange (2 ^ n)) :=
    sumI_congr _ (fun χ _ => by rw [parityDot_zero_right]; simp [walshSign])
  have hr : sumI (fun x : Fin (2 ^ n) =>
      if A x && A ⟨x.val ^^^ 0, Nat.xor_lt_two_pow x.isLt (pow2_pos' n)⟩ then (1 : Int) else 0) (List.finRange (2 ^ n)) =
      (subsetCard A : Int) := by
    have hc : sumI (fun x : Fin (2 ^ n) =>
        if A x && A ⟨x.val ^^^ 0, Nat.xor_lt_two_pow x.isLt (pow2_pos' n)⟩ then (1 : Int) else 0) (List.finRange (2 ^ n)) =
      sumI (fun x : Fin (2 ^ n) => if A x then (1 : Int) else 0) (List.finRange (2 ^ n)) := by
      apply sumI_congr; intro x _
      have hx0 : (⟨x.val ^^^ 0, Nat.xor_lt_two_pow x.isLt (pow2_pos' n)⟩ : Fin (2 ^ n)) = x := Fin.ext (Nat.xor_zero x.val)
      rw [hx0, Bool.and_self]
    rw [hc, sumI_indicator_eq_filter_len]; rfl
  rw [hl, hr] at h; exact h

/-- Avoided-direction Walsh identity: if `A` avoids `d`, then `∑_χ (-1)^{⟨χ, d⟩} Â(χ)^2 = 0`. -/
theorem walsh_avoids_zero (n : Nat) (A : Fin (2 ^ n) → Bool) (d : Fin (2 ^ n))
    (hav : avoidsDir n A d = true) :
    sumI (fun χ : Fin (2 ^ n) =>
      walshSign (parityDot n χ.val d.val) * (walshHat n A χ * walshHat n A χ)) (List.finRange (2 ^ n)) = 0 := by
  rw [walsh_shifted_parseval]
  have h0 : sumI (fun x : Fin (2 ^ n) =>
      if A x && A ⟨x.val ^^^ d.val, Nat.xor_lt_two_pow x.isLt d.isLt⟩ then (1 : Int) else 0) (List.finRange (2 ^ n)) = 0 := by
    have hc : sumI (fun x : Fin (2 ^ n) =>
        if A x && A ⟨x.val ^^^ d.val, Nat.xor_lt_two_pow x.isLt d.isLt⟩ then (1 : Int) else 0) (List.finRange (2 ^ n)) =
      sumI (fun _ => (0 : Int)) (List.finRange (2 ^ n)) := by
      apply sumI_congr; intro x _
      have hx := List.all_eq_true.mp hav x (List.mem_finRange x)
      cases h1 : A x <;> cases h2 : A ⟨x.val ^^^ d.val, Nat.xor_lt_two_pow x.isLt d.isLt⟩ <;> simp_all
    rw [hc, sumI_const]; omega
  rw [h0, Int.mul_zero]

private theorem int_pow2_eq : ∀ m : Nat, ((2 ^ m : Nat) : Int) = (2 : Int) ^ m
  | 0 => rfl
  | k + 1 => by rw [Nat.pow_succ, Int.natCast_mul, Int.pow_succ, int_pow2_eq k]; rfl

/-- **Walsh–Fourier Parity Hyperplane Theorem (`nearHalfCube_hyperplane_dominated`, all `n ≥ 3`)**:
    Every subset `A ⊆ F_2^n` of size `|A| = 2^(n-1) - 1` has ALL avoided directions contained
    in an affine hyperplane `⟨φ, d⟩ = 1`. -/
theorem nearHalfCube_hyperplane_dominated {n : Nat} (hn : 3 ≤ n) (A : Fin (2 ^ n) → Bool)
    (hcard : subsetCard A = 2 ^ (n - 1) - 1) :
    ∃ φ : Fin (2 ^ n), ∀ d : Fin (2 ^ n), avoidsDir n A d = true →
      parityDot n φ.val d.val = true := by
  apply Classical.byContradiction; intro hno
  -- Every character χ has some avoided direction d with ⟨χ, d⟩ = 0
  have hcov : ∀ χ : Fin (2 ^ n), ∃ d : Fin (2 ^ n),
      avoidsDir n A d = true ∧ parityDot n χ.val d.val = false := by
    intro χ
    apply Classical.byContradiction; intro hnot
    apply hno; refine ⟨χ, fun d hd => ?_⟩
    cases hp : parityDot n χ.val d.val
    · exfalso; exact hnot ⟨d, hd, hp⟩
    · rfl
  have hpow_n : 2 ^ n = 2 * 2 ^ (n - 1) := by
    cases n with | zero => omega | succ m => simp [Nat.pow_succ, Nat.mul_comm]
  have hHge4 : 4 ≤ 2 ^ (n - 1) := by
    have h2 : 2 ≤ n - 1 := by omega
    exact Nat.le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) h2)
  have hAodd : (subsetCard A : Int) % 2 = 1 := by
    have heven : 2 ∣ 2 ^ (n - 1) := by
      have : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by
        have h1 : n - 1 = (n - 2) + 1 := by omega
        rw [h1, Nat.pow_succ, Nat.mul_comm]
      exact ⟨2 ^ (n - 2), this⟩
    obtain ⟨k, hk⟩ := heven
    omega
  -- Every character χ has Â(χ)^2 ≥ 1
  have hsq_ge1 : ∀ χ : Fin (2 ^ n), 1 ≤ walshHat n A χ * walshHat n A χ := fun χ =>
    sq_ge_one_of_odd (by rw [walshHat_parity, hAodd])
  -- Show that every nonzero χ satisfies Â(χ)^2 = 1!
  have hall_one : ∀ χ : Fin (2 ^ n), χ.val ≠ 0 → walshHat n A χ * walshHat n A χ = 1 := by
    intro χ hχ0
    obtain ⟨d, hd_av, hd_orth⟩ := hcov χ
    -- d cannot be 0 since |A| = 2^(n-1) - 1 ≥ 3 > 0
    have hd_nz : d.val ≠ 0 := by
      intro hd0
      have hd_eq : d = ⟨0, pow2_pos' n⟩ := Fin.ext hd0
      rw [hd_eq] at hd_av
      have hAfalse : ∀ x : Fin (2 ^ n), A x = false := by
        intro x
        have hx := List.all_eq_true.mp hd_av x (List.mem_finRange x)
        have hz : (⟨x.val ^^^ 0, Nat.xor_lt_two_pow x.isLt (pow2_pos' n)⟩ : Fin (2 ^ n)) = x :=
          Fin.ext (Nat.xor_zero x.val)
        rw [hz] at hx; cases hAx : A x <;> simp_all
      have h0 : subsetCard A = 0 := by
        unfold subsetCard
        have hf : (List.finRange (2 ^ n)).filter A = [] := by
          rw [List.filter_eq_nil_iff]; intro x _; rw [hAfalse x]; decide
        rw [hf]; rfl
      omega
    -- Orthogonal hyperplane list L = {ψ ≠ 0 : ⟨ψ, d⟩ = 0}
    let P0 : Fin (2 ^ n) → Bool := fun ψ => !(parityDot n ψ.val d.val)
    let L0 := (List.finRange (2 ^ n)).filter P0
    let Lnz := L0.filter (fun ψ => decide (ψ.val ≠ 0))
    -- Compute |L0| = 2^(n-1) via walsh_ortho_pow2
    have hL0_len : L0.length = 2 ^ (n - 1) := by
      have hsum : sumI (fun ψ : Fin (2 ^ n) => (1 : Int) + walshSign (parityDot n ψ.val d.val)) (List.finRange (2 ^ n)) =
          (2 ^ n : Int) := by
        rw [sumI_add, sumI_const, List.length_finRange, walsh_ortho_pow2 n d.val d.isLt]
        simp [hd_nz]
      have h2 : sumI (fun ψ : Fin (2 ^ n) => (1 : Int) + walshSign (parityDot n ψ.val d.val)) (List.finRange (2 ^ n)) =
          2 * (L0.length : Int) := by
        have h1w : ∀ b : Bool, (1 : Int) + walshSign b = 2 * (if (!b) = true then (1 : Int) else 0) :=
          fun b => by cases b <;> rfl
        have hc : sumI (fun ψ : Fin (2 ^ n) => (1 : Int) + walshSign (parityDot n ψ.val d.val)) (List.finRange (2 ^ n)) =
          sumI (fun ψ : Fin (2 ^ n) => 2 * (if P0 ψ then (1 : Int) else 0)) (List.finRange (2 ^ n)) := by
          apply sumI_congr; intro ψ _
          exact h1w (parityDot n ψ.val d.val)
        rw [hc, sumI_mul_left, sumI_indicator_eq_filter_len]
      have hpow_int : ((2 : Int) ^ n) = ((2 ^ n : Nat) : Int) := (int_pow2_eq n).symm
      have h2n_eq : ((2 ^ n : Nat) : Int) = 2 * ((2 ^ (n - 1) : Nat) : Int) := by rw [hpow_n]; omega
      omega
    have hL0_nd : L0.Nodup := nodup_filter' _ _ (List.nodup_finRange _)
    have hzero_perm : (L0.filter (fun ψ => !(decide (ψ.val ≠ 0)))).Perm [⟨0, pow2_pos' n⟩] :=
      (List.perm_ext_iff_of_nodup (nodup_filter' _ _ hL0_nd)
        (List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩)).mpr fun ψ => by
        simp only [L0, P0, List.mem_filter, List.mem_finRange, true_and, List.mem_cons, List.not_mem_nil, or_false]
        by_cases h0 : ψ.val = 0
        · have hψ0 : ψ = ⟨0, pow2_pos' n⟩ := Fin.ext h0
          subst hψ0; simp [parityDot_zero_left]
        · have hne : ψ ≠ ⟨0, pow2_pos' n⟩ := fun heq => h0 (congrArg Fin.val heq)
          simp [h0, hne]
    have hLnz_len : Lnz.length = 2 ^ (n - 1) - 1 := by
      have hsp := sumN_filter_split (fun _ => 1) (fun ψ => decide (ψ.val ≠ 0)) L0
      rw [sumN_const, sumN_const, sumN_const, Nat.mul_one, Nat.mul_one, Nat.mul_one] at hsp
      have hlen1 : (L0.filter (fun ψ => !(decide (ψ.val ≠ 0)))).length = 1 := by
        simpa using hzero_perm.length_eq
      change L0.length = Lnz.length + (L0.filter (fun ψ => !(decide (ψ.val ≠ 0)))).length at hsp
      omega
    -- Compute ∑_{ψ ∈ L0} Â(ψ)^2 = 2^(n-1) * |A| by adding Parseval + avoided-direction identity
    have hsum_L0 : sumI (fun ψ => walshHat n A ψ * walshHat n A ψ) L0 =
        (2 ^ (n - 1) : Int) * (subsetCard A : Int) := by
      have hadd : sumI (fun ψ : Fin (2 ^ n) =>
          (1 + walshSign (parityDot n ψ.val d.val)) * (walshHat n A ψ * walshHat n A ψ)) (List.finRange (2 ^ n)) =
          (2 ^ n : Int) * (subsetCard A : Int) := by
        have hc := sumI_congr (List.finRange (2 ^ n)) (fun ψ _ =>
          Int.add_mul 1 (walshSign (parityDot n ψ.val d.val)) (walshHat n A ψ * walshHat n A ψ))
        rw [hc, sumI_add]
        have h1 : sumI (fun ψ => (1 : Int) * (walshHat n A ψ * walshHat n A ψ)) (List.finRange (2 ^ n)) =
            (2 ^ n : Int) * (subsetCard A : Int) := by
          rw [sumI_congr _ (fun ψ _ => Int.one_mul _), walsh_parseval]
        rw [h1, walsh_avoids_zero n A d hd_av, Int.add_zero]
      have hsp := sumI_filter_split (fun ψ => (1 + walshSign (parityDot n ψ.val d.val)) * (walshHat n A ψ * walshHat n A ψ))
        P0 (List.finRange (2 ^ n))
      have hL0_2 : sumI (fun ψ => (1 + walshSign (parityDot n ψ.val d.val)) * (walshHat n A ψ * walshHat n A ψ)) L0 =
          2 * sumI (fun ψ => walshHat n A ψ * walshHat n A ψ) L0 := by
        rw [← sumI_mul_left]
        exact sumI_congr L0 (fun ψ hψ => by
          have hp : parityDot n ψ.val d.val = false := by
            have h1 := (List.mem_filter.mp hψ).2
            dsimp only [P0] at h1; cases hdot : parityDot n ψ.val d.val <;> simp_all
          rw [hp]; rfl)
      have hL1_0 : sumI (fun ψ => (1 + walshSign (parityDot n ψ.val d.val)) * (walshHat n A ψ * walshHat n A ψ))
          ((List.finRange (2 ^ n)).filter (fun ψ => !(P0 ψ))) = 0 := by
        have hc : sumI (fun ψ => (1 + walshSign (parityDot n ψ.val d.val)) * (walshHat n A ψ * walshHat n A ψ))
            ((List.finRange (2 ^ n)).filter (fun ψ => !(P0 ψ))) =
          sumI (fun _ => (0 : Int)) ((List.finRange (2 ^ n)).filter (fun ψ => !(P0 ψ))) := by
          apply sumI_congr; intro ψ hψ
          have hp : parityDot n ψ.val d.val = true := by
            have h1 := (List.mem_filter.mp hψ).2
            dsimp only [P0] at h1; cases hdot : parityDot n ψ.val d.val <;> simp_all
          rw [hp]; simp [walshSign]
        rw [hc, sumI_const]; omega
      rw [hL0_2, hL1_0, Int.add_zero] at hsp
      have h2eq : 2 * sumI (fun ψ => walshHat n A ψ * walshHat n A ψ) L0 = (2 ^ n : Int) * (subsetCard A : Int) :=
        hsp.symm.trans hadd
      have h2pow : (2 ^ n : Int) = 2 * (2 ^ (n - 1) : Int) := by exact_mod_cast hpow_n
      rw [h2pow, Int.mul_assoc] at h2eq
      omega
    -- Split off ψ = 0 from L0 to get ∑_{ψ ∈ Lnz} Â(ψ)^2 = 2^(n-1) - 1 = Lnz.length
    have hsum_Lnz : sumI (fun ψ => walshHat n A ψ * walshHat n A ψ) Lnz = (Lnz.length : Int) := by
      have hsp := sumI_filter_split (fun ψ => walshHat n A ψ * walshHat n A ψ) (fun ψ => decide (ψ.val ≠ 0)) L0
      have h0term : sumI (fun ψ => walshHat n A ψ * walshHat n A ψ) (L0.filter (fun ψ => !(decide (ψ.val ≠ 0)))) =
          (subsetCard A : Int) * (subsetCard A : Int) := by
        rw [sumI_perm _ hzero_perm]; simp only [sumI, Int.add_zero, walshHat_zero]
      have hsub : sumI (fun ψ => walshHat n A ψ * walshHat n A ψ) Lnz =
          (2 ^ (n - 1) : Int) * (subsetCard A : Int) - (subsetCard A : Int) * (subsetCard A : Int) := by
        change sumI (fun ψ => walshHat n A ψ * walshHat n A ψ) L0 =
          sumI (fun ψ => walshHat n A ψ * walshHat n A ψ) Lnz +
          sumI (fun ψ => walshHat n A ψ * walshHat n A ψ) (L0.filter (fun ψ => !(decide (ψ.val ≠ 0)))) at hsp
        omega
      rw [hsub, hLnz_len]
      have hH : (subsetCard A : Int) = (2 ^ (n - 1) : Int) - 1 := by
        rw [hcard]; exact Int.ofNat_sub (by omega)
      have hLnz_int : ((2 ^ (n - 1) - 1 : Nat) : Int) = (2 ^ (n - 1) : Int) - 1 := Int.ofNat_sub (by omega)
      rw [hH, hLnz_int]
      have hmul : ((2 ^ (n - 1) : Int) - 1) * ((2 ^ (n - 1) : Int) - 1) =
          (2 ^ (n - 1) : Int) * (2 ^ (n - 1) : Int) - 2 * (2 ^ (n - 1) : Int) + 1 := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
      have hmul2 : (2 ^ (n - 1) : Int) * ((2 ^ (n - 1) : Int) - 1) =
          (2 ^ (n - 1) : Int) * (2 ^ (n - 1) : Int) - (2 ^ (n - 1) : Int) := by
        rw [Int.mul_sub]; omega
      omega
    -- Every term in Lnz is ≥ 1 and sums to Lnz.length, so every term equals 1!
    have hsum_const1 : sumI (fun _ => (1 : Int)) Lnz = sumI (fun ψ => walshHat n A ψ * walshHat n A ψ) Lnz := by
      rw [sumI_const, Int.mul_one, hsum_Lnz]
    have hχ_mem : χ ∈ Lnz := by
      simp only [Lnz, L0, P0, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, hd_orth]
      exact ⟨rfl, hχ0⟩
    exact (sumI_eq_of_le_of_sum_eq (fun _ => (1 : Int)) (fun ψ => walshHat n A ψ * walshHat n A ψ)
      Lnz (fun ψ _ => hsq_ge1 ψ) hsum_const1 χ hχ_mem).symm
  -- Plug Â(χ)^2 = 1 for all χ ≠ 0 into Parseval to reach 2^(2n-2) = 2^n, impossible for n ≥ 3!
  have hP := walsh_parseval n A
  have hsp := sumI_filter_split (fun χ => walshHat n A χ * walshHat n A χ) (fun χ => decide (χ.val ≠ 0)) (List.finRange (2 ^ n))
  have hzero_all : ((List.finRange (2 ^ n)).filter (fun χ => !(decide (χ.val ≠ 0)))).Perm [⟨0, pow2_pos' n⟩] :=
    (List.perm_ext_iff_of_nodup (nodup_filter' _ _ (List.nodup_finRange _))
      (List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩)).mpr fun χ => by
      simp only [List.mem_filter, List.mem_finRange, true_and, List.mem_cons, List.not_mem_nil, or_false]
      by_cases h0 : χ.val = 0
      · have hχ0 : χ = ⟨0, pow2_pos' n⟩ := Fin.ext h0; simp [hχ0]
      · have hne : χ ≠ ⟨0, pow2_pos' n⟩ := fun heq => h0 (congrArg Fin.val heq); simp [h0, hne]
  have hnz_len : ((List.finRange (2 ^ n)).filter (fun χ => decide (χ.val ≠ 0))).length = 2 ^ n - 1 := by
    have hsp1 := sumN_filter_split (fun _ => 1) (fun χ => decide (χ.val ≠ 0)) (List.finRange (2 ^ n))
    rw [sumN_const, sumN_const, sumN_const, List.length_finRange, Nat.mul_one, Nat.mul_one, Nat.mul_one] at hsp1
    have h1 : ((List.finRange (2 ^ n)).filter (fun χ => !(decide (χ.val ≠ 0)))).length = 1 := by
      simpa using hzero_all.length_eq
    omega
  have hnz_sum : sumI (fun χ => walshHat n A χ * walshHat n A χ)
      ((List.finRange (2 ^ n)).filter (fun χ => decide (χ.val ≠ 0))) = ((2 ^ n - 1 : Nat) : Int) := by
    have hc := sumI_congr ((List.finRange (2 ^ n)).filter (fun χ => decide (χ.val ≠ 0))) (fun χ hχ =>
      hall_one χ (of_decide_eq_true (List.mem_filter.mp hχ).2))
    rw [hc, sumI_const, Int.mul_one, hnz_len]
  have h0_sum : sumI (fun χ => walshHat n A χ * walshHat n A χ)
      ((List.finRange (2 ^ n)).filter (fun χ => !(decide (χ.val ≠ 0)))) =
      (subsetCard A : Int) * (subsetCard A : Int) := by
    rw [sumI_perm _ hzero_all]; simp only [sumI, Int.add_zero, walshHat_zero]
  rw [hP, hnz_sum, h0_sum] at hsp
  -- Algebra: 2*H*(H-1) = (H-1)^2 + (2*H - 1) = H^2  ⇒  H^2 = 2*H, contradicting H ≥ 4!
  let H : Int := (2 ^ (n - 1) : Int)
  have h2n : (2 ^ n : Int) = 2 * H := by dsimp only [H]; exact_mod_cast hpow_n
  have hA : (subsetCard A : Int) = H - 1 := by
    dsimp only [H]; rw [hcard]; exact Int.ofNat_sub (by omega)
  have h2nm1 : ((2 ^ n - 1 : Nat) : Int) = 2 * H - 1 := by
    have hpos : 1 ≤ 2 ^ n := pow2_pos' n
    rw [Int.ofNat_sub hpos, int_pow2_eq n, h2n]; rfl
  rw [h2n, hA, h2nm1] at hsp
  have hsq1 : (H - 1) * (H - 1) = H * H - 2 * H + 1 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
  have hsq2 : 2 * H * (H - 1) = 2 * (H * H) - 2 * H := by
    rw [Int.mul_sub, Int.mul_assoc]; omega
  have hHH : H * H = 2 * H := by omega
  have hH4 : 4 ≤ H := by dsimp only [H]; exact_mod_cast hHge4
  have hge4H : 4 * H ≤ H * H := Int.mul_le_mul_of_nonneg_right hH4 (by omega)
  omega

/-- Combined Near-Half-Cube Hyperplane Domination (`∀ n ≥ 3`):
    if `|A| ≥ 2^(n-1) - 1` and `|A| ≤ 2^(n-1)`, then `A` is hyperplane-dominated! -/
theorem halfOrNearHalf_hyperplane_dominated {n : Nat} (hn : 3 ≤ n) (A : Fin (2 ^ n) → Bool)
    (hlo : 2 ^ (n - 1) - 1 ≤ subsetCard A) (hhi : subsetCard A ≤ 2 ^ (n - 1)) :
    ∃ φ : Fin (2 ^ n), ∀ d : Fin (2 ^ n), avoidsDir n A d = true →
      parityDot n φ.val d.val = true := by
  by_cases heq : subsetCard A = 2 ^ (n - 1)
  · have h2 : 2 * subsetCard A = 2 ^ n := by
      have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
        cases n with | zero => omega | succ m => simp [Nat.pow_succ, Nat.mul_comm]
      omega
    exact halfCube_hyperplane_dominated A h2
  · exact nearHalfCube_hyperplane_dominated hn A (by omega)

/-! ## Section 2. All-`n ≥ 6` Exponential Sub-Half-Density (`3·2^(n-1) - 2n^2 - 2 ≥ 22`) -/

private theorem deficit_ge6_pos {n : Nat} (hn : 6 ≤ n) :
    2 * n * n + 24 ≤ 3 * 2 ^ (n - 1) := by
  have haux : ∀ k : Nat, 2 * ((k + 6) * (k + 6)) + 24 ≤ 3 * 2 ^ (k + 5) := by
    intro k; induction k with
    | zero => decide
    | succ r ih =>
      have hpow : 2 ^ (r + 1 + 5) = 2 * 2 ^ (r + 5) := by
        rw [show r + 1 + 5 = (r + 5) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      rw [hpow]
      have hsq : (r + 1 + 6) * (r + 1 + 6) = (r + 6) * (r + 6) + 2 * (r + 6) + 1 := by
        have hstep : r + 1 + 6 = (r + 6) + 1 := by omega
        rw [hstep, Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
      have hlin : 4 * (r + 6) + 2 ≤ 2 * ((r + 6) * (r + 6)) + 24 := by
        have h6 : 6 * (r + 6) ≤ (r + 6) * (r + 6) := Nat.mul_le_mul_right _ (by omega)
        omega
      rw [hsq]; omega
  have h := haux (n - 6)
  have h1 : n - 6 + 6 = n := by omega
  have h2 : n - 6 + 5 = n - 1 := by omega
  rw [h1, h2, ← Nat.mul_assoc] at h; exact h

/-- **All-`n ≥ 6` Exponential Sub-Half-Density Theorem (`z4Pow_exponential_subhalf_ge_6`)**:
    For EVERY `n ≥ 6` and EVERY 4-AP-free subset `S ⊆ (Z/4Z)^n`:
      `|S| + (3 * 2^(n-1) - 2 * n^2 - 2) ≤ 2^(2n-1) = 4^n / 2`,
    with strict exponential deficit `≥ 22` at `n = 6` (`|S| ≤ 2026 < 2048`),
    `≥ 92` at `n = 7` (`|S| ≤ 8100 < 8192`), and `≥ 1,334` at `n = 10` (`|S| ≤ 522,954`). -/
theorem z4Pow_exponential_subhalf_ge_6 {n : Nat} (hn : 6 ≤ n)
    (S : Fin (2 ^ n * 2 ^ n) → Bool) (hfree : (Z4Pow n).AP4Free S) :
    subsetCard S + (3 * 2 ^ (n - 1) - 2 * n * n - 2) ≤ 2 ^ (2 * n - 1) ∧
    subsetCard S < 2 ^ (2 * n - 1) := by
  have hpow_n : 2 ^ n = 2 * 2 ^ (n - 1) := by
    cases n with | zero => omega | succ m => simp [Nat.pow_succ, Nat.mul_comm]
  have hpow_2n : 2 ^ (2 * n - 1) = 2 ^ n * 2 ^ (n - 1) := by
    rw [← Nat.pow_add]; congr 1; omega
  have hgap : 2 * n * n + 24 ≤ 3 * 2 ^ (n - 1) := deficit_ge6_pos hn
  have hHge32 : 32 ≤ 2 ^ (n - 1) := by
    have h5 : 5 ≤ n - 1 := by omega
    exact Nat.le_trans (by decide : 32 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by decide) h5)
  have hn_sq_le : n * n ≤ 2 ^ n - 1 := by
    have : 2 * n * n = 2 * (n * n) := Nat.mul_assoc _ _ _
    omega
  have hnsucc_sq_le : (n + 1) * (n + 1) ≤ 2 ^ n := by
    have hsq : (n + 1) * (n + 1) = n * n + 2 * n + 1 := by rw [Nat.add_mul, Nat.mul_add]; omega
    have h6n : 6 * n ≤ n * n := Nat.mul_le_mul_right n hn
    have h2nn : 2 * n * n = 2 * (n * n) := Nat.mul_assoc _ _ _
    rw [h2nn] at hgap
    omega
  have hbound : subsetCard S + (3 * 2 ^ (n - 1) - 2 * n * n - 2) ≤ 2 ^ (2 * n - 1) := by
    by_cases hheavy : ∃ c0 : Fin (2 ^ n), 2 ^ (n - 1) < subsetCard (sliceAt n S c0)
    · -- Case 2: Heavy fiber c0 -> translate c0 to 0
      obtain ⟨c0, hc0⟩ := hheavy
      let e0 := z4Pack' n c0.val 0 c0.isLt (pow2_pos' n)
      let T : Fin (2 ^ n * 2 ^ n) → Bool := fun x => S ((Z4Pow n).mul e0 x)
      have ⟨hTfree, hTcard⟩ := z4Pow_leftMul_pres' e0 hfree
      rw [← hTcard]
      have hT0_heavy : 2 ^ (n - 1) < subsetCard (sliceAt n T ⟨0, pow2_pos' n⟩) := by
        have hsame : sliceAt n T ⟨0, pow2_pos' n⟩ = sliceAt n S c0 := by
          funext v; simp only [sliceAt_eq', T, e0]
          rw [z4Pow_mul_pack']; congr 1
          apply z4Pack'_ext
          · exact Nat.xor_zero _
          · rw [Nat.zero_xor, Nat.and_zero, Nat.xor_zero]
        rw [hsame]; exact hc0
      have hTc_av : ∀ c : Fin (2 ^ n), c.val ≠ 0 → avoidsDir n (sliceAt n T c) c = true := by
        intro c hc0'
        have hne0 : (⟨0, pow2_pos' n⟩ : Fin (2 ^ n)) ≠ c := fun h => hc0' (congrArg Fin.val h).symm
        have hcr := ap4Free_avoids_cross hTfree hne0
        have hd_eq : (⟨0 ^^^ c.val, Nat.xor_lt_two_pow (pow2_pos' n) c.isLt⟩ : Fin (2 ^ n)) = c :=
          Fin.ext (Nat.zero_xor c.val)
        rw [hd_eq] at hcr
        rcases hcr with h0 | hc
        · exfalso; have hb := card_le_half_of_avoids (sliceAt n T ⟨0, pow2_pos' n⟩) c h0; omega
        · exact hc
      have hTc_le : ∀ c : Fin (2 ^ n), c.val ≠ 0 → subsetCard (sliceAt n T c) ≤ 2 ^ (n - 1) := by
        intro c hc0'; have hb := card_le_half_of_avoids (sliceAt n T c) c (hTc_av c hc0'); omega
      -- Collect fibers with |F_c| ≥ 2^(n-1) - 1 (ALL hyperplane-dominated by halfOrNearHalf!)
      let isNear : Fin (2 ^ n) → Bool := fun c => decide (c.val ≠ 0 ∧ 2 ^ (n - 1) - 1 ≤ subsetCard (sliceAt n T c))
      let Hlist := (List.finRange (2 ^ n)).filter isNear
      have hH_nd : Hlist.Nodup := nodup_filter' _ _ (List.nodup_finRange _)
      have hH_le_sq : Hlist.length ≤ n * n := by
        let cFn : Fin Hlist.length → Fin (2 ^ n) := fun i => Hlist[i]
        have hc_prop : ∀ i : Fin Hlist.length,
            (cFn i).val ≠ 0 ∧ 2 ^ (n - 1) - 1 ≤ subsetCard (sliceAt n T (cFn i)) := by
          intro i
          exact of_decide_eq_true (List.mem_filter.mp (List.getElem_mem i.isLt)).2
        have hExPhi : ∀ i : Fin Hlist.length,
            ∃ φ : Fin (2 ^ n), ∀ d : Fin (2 ^ n),
              avoidsDir n (sliceAt n T (cFn i)) d = true → parityDot n φ.val d.val = true :=
          fun i => halfOrNearHalf_hyperplane_dominated (by omega) (sliceAt n T (cFn i))
            (hc_prop i).2 (hTc_le (cFn i) (hc_prop i).1)
        let φFn : Fin Hlist.length → Fin (2 ^ n) := fun i => Classical.choose (hExPhi i)
        have hφSpec : ∀ i : Fin Hlist.length, ∀ d : Fin (2 ^ n),
            avoidsDir n (sliceAt n T (cFn i)) d = true → parityDot n (φFn i).val d.val = true :=
          fun i => Classical.choose_spec (hExPhi i)
        apply hadamard_bound_heavy cFn φFn
        · intro i; exact hφSpec i (cFn i) (hTc_av (cFn i) (hc_prop i).1)
        · intro i j hne
          have hc_ne : cFn i ≠ cFn j := fun heq => hne (Fin.ext (nodup_getElem_inj' hH_nd i.isLt j.isLt heq))
          rcases ap4Free_avoids_cross hTfree hc_ne with h1 | h2
          · exact Or.inl (hφSpec i _ h1)
          · exact Or.inr (hφSpec j _ h2)
      rw [subsetCard_eq_sumN_slices]
      let nz := (List.finRange (2 ^ n)).filter (fun c => decide (c.val ≠ 0))
      have hsplit0 := sumN_filter_split (fun c => subsetCard (sliceAt n T c)) (fun c => decide (c.val ≠ 0)) (List.finRange (2 ^ n))
      have hzero_list : ((List.finRange (2 ^ n)).filter (fun c => !(decide (c.val ≠ 0)))).Perm [⟨0, pow2_pos' n⟩] :=
        (List.perm_ext_iff_of_nodup (nodup_filter' _ _ (List.nodup_finRange _))
          (List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩)).mpr fun x => by
          simp only [List.mem_filter, List.mem_finRange, true_and, List.mem_cons, List.not_mem_nil, or_false]
          by_cases h : x.val = 0
          · have hx0 : x = ⟨0, pow2_pos' n⟩ := Fin.ext h; simp [hx0]
          · have hne : x ≠ ⟨0, pow2_pos' n⟩ := fun heq => h (congrArg Fin.val heq); simp [h, hne]
      have hzero_sum : sumN (fun c => subsetCard (sliceAt n T c))
          ((List.finRange (2 ^ n)).filter (fun c => !(decide (c.val ≠ 0)))) ≤ 2 ^ n := by
        rw [sumN_perm _ hzero_list]; simp only [sumN, Nat.add_zero]
        exact Nat.le_trans (List.length_filter_le _ _) (by simp)
      have hnz_len : nz.length = 2 ^ n - 1 := by
        have hsp := sumN_filter_split (fun _ => 1) (fun c => decide (c.val ≠ 0)) (List.finRange (2 ^ n))
        rw [sumN_const, sumN_const, sumN_const, List.length_finRange, Nat.mul_one, Nat.mul_one, Nat.mul_one] at hsp
        have hlen1 : ((List.finRange (2 ^ n)).filter (fun c => !(decide (c.val ≠ 0)))).length = 1 := by
          simpa using hzero_list.length_eq
        have h1 : 2 ^ n = nz.length + ((List.finRange (2 ^ n)).filter (fun c => !(decide (c.val ≠ 0)))).length := hsp
        omega
      have hsplitH := sumN_filter_split (fun c => subsetCard (sliceAt n T c)) isNear nz
      have hH_perm : (nz.filter isNear).Perm Hlist := by
        rw [List.perm_ext_iff_of_nodup (nodup_filter' _ _ (nodup_filter' _ _ (List.nodup_finRange _))) hH_nd]
        intro x; simp only [Hlist, isNear, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
        exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
      have hH_sum : sumN (fun c => subsetCard (sliceAt n T c)) (nz.filter isNear) ≤ Hlist.length * 2 ^ (n - 1) := by
        rw [sumN_perm _ hH_perm]
        have hle := sumN_le (fun c => subsetCard (sliceAt n T c)) (fun _ => 2 ^ (n - 1)) Hlist
          (fun c hc => hTc_le c (of_decide_eq_true (List.mem_filter.mp hc).2).1)
        rw [sumN_const] at hle; exact hle
      have hrem_len : (nz.filter (fun c => !(isNear c))).length = 2 ^ n - 1 - Hlist.length := by
        have hsp := sumN_filter_split (fun _ => 1) isNear nz
        rw [sumN_const, sumN_const, sumN_const, Nat.mul_one, Nat.mul_one, Nat.mul_one, hH_perm.length_eq] at hsp
        omega
      have hrem_sum : sumN (fun c => subsetCard (sliceAt n T c)) (nz.filter (fun c => !(isNear c))) ≤
          (2 ^ n - 1 - Hlist.length) * (2 ^ (n - 1) - 2) := by
        have hle := sumN_le (fun c => subsetCard (sliceAt n T c)) (fun _ => 2 ^ (n - 1) - 2)
          (nz.filter (fun c => !(isNear c))) (fun c hc => by
            have h1 := List.mem_filter.mp hc
            have hc0' : c.val ≠ 0 := of_decide_eq_true (List.mem_filter.mp h1.1).2
            apply Classical.byContradiction; intro hgt
            have ht : isNear c = true := decide_eq_true ⟨hc0', by omega⟩
            have hf := h1.2; rw [ht] at hf; cases hf)
        rw [sumN_const, hrem_len] at hle; exact hle
      -- Combine: |T| ≤ 2^n + |H|*2^(n-1) + (2^n - 1 - |H|)*(2^(n-1) - 2) = 2^(2n-1) - (3*2^(n-1) - 2|H| - 2)
      have hH_lt : Hlist.length ≤ 2 ^ n - 1 := by omega
      have hsub : (2 ^ n - 1 - Hlist.length) * (2 ^ (n - 1) - 2) + 2 * (2 ^ n - 1 - Hlist.length) =
          (2 ^ n - 1 - Hlist.length) * 2 ^ (n - 1) := by
        have : 2 ^ (n - 1) - 2 + 2 = 2 ^ (n - 1) := by omega
        calc (2 ^ n - 1 - Hlist.length) * (2 ^ (n - 1) - 2) + 2 * (2 ^ n - 1 - Hlist.length)
            = (2 ^ n - 1 - Hlist.length) * (2 ^ (n - 1) - 2) + (2 ^ n - 1 - Hlist.length) * 2 := by rw [Nat.mul_comm 2]
          _ = (2 ^ n - 1 - Hlist.length) * ((2 ^ (n - 1) - 2) + 2) := by rw [← Nat.mul_add]
          _ = (2 ^ n - 1 - Hlist.length) * 2 ^ (n - 1) := by rw [this]
      have hsum_m : Hlist.length * 2 ^ (n - 1) + (2 ^ n - 1 - Hlist.length) * 2 ^ (n - 1) =
          (2 ^ n - 1) * 2 ^ (n - 1) := by
        rw [← Nat.add_mul, show Hlist.length + (2 ^ n - 1 - Hlist.length) = 2 ^ n - 1 by omega]
      have htop : (2 ^ n - 1) * 2 ^ (n - 1) + 2 ^ (n - 1) = 2 ^ (2 * n - 1) := by
        rw [hpow_2n]
        calc (2 ^ n - 1) * 2 ^ (n - 1) + 2 ^ (n - 1)
            = (2 ^ n - 1 + 1) * 2 ^ (n - 1) := by rw [Nat.add_mul, Nat.one_mul]
          _ = 2 ^ n * 2 ^ (n - 1) := by rw [show 2 ^ n - 1 + 1 = 2 ^ n by omega]
      have h2nn : 2 * n * n = 2 * (n * n) := Nat.mul_assoc _ _ _
      have hs1 : sumN (fun c => subsetCard (sliceAt n T c)) (List.finRange (2 ^ n)) =
          sumN (fun c => subsetCard (sliceAt n T c)) nz +
          sumN (fun c => subsetCard (sliceAt n T c)) ((List.finRange (2 ^ n)).filter (fun c => !(decide (c.val ≠ 0)))) := hsplit0
      change sumN (fun c => subsetCard (sliceAt n T c)) (List.finRange (2 ^ n)) +
        (3 * 2 ^ (n - 1) - 2 * n * n - 2) ≤ 2 ^ (2 * n - 1)
      omega
    · -- Case 1: No heavy fiber (`∀ c, |F_c| ≤ 2^(n-1)`)
      have hall_le : ∀ c : Fin (2 ^ n), subsetCard (sliceAt n S c) ≤ 2 ^ (n - 1) := by
        intro c; apply Classical.byContradiction; intro hgt; exact hheavy ⟨c, by omega⟩
      let isNear : Fin (2 ^ n) → Bool := fun c => decide (2 ^ (n - 1) - 1 ≤ subsetCard (sliceAt n S c))
      let Hlist := (List.finRange (2 ^ n)).filter isNear
      have hH_nd : Hlist.Nodup := nodup_filter' _ _ (List.nodup_finRange _)
      have hH_le_sq : Hlist.length ≤ (n + 1) * (n + 1) := by
        let cFn : Fin Hlist.length → Fin (2 ^ n) := fun i => Hlist[i]
        have hc_lo : ∀ i : Fin Hlist.length, 2 ^ (n - 1) - 1 ≤ subsetCard (sliceAt n S (cFn i)) :=
          fun i => of_decide_eq_true (List.mem_filter.mp (List.getElem_mem i.isLt)).2
        have hExPhi : ∀ i : Fin Hlist.length,
            ∃ φ : Fin (2 ^ n), ∀ d : Fin (2 ^ n),
              avoidsDir n (sliceAt n S (cFn i)) d = true → parityDot n φ.val d.val = true :=
          fun i => halfOrNearHalf_hyperplane_dominated (by omega) (sliceAt n S (cFn i))
            (hc_lo i) (hall_le (cFn i))
        let φFn : Fin Hlist.length → Fin (2 ^ n) := fun i => Classical.choose (hExPhi i)
        have hφSpec : ∀ i : Fin Hlist.length, ∀ d : Fin (2 ^ n),
            avoidsDir n (sliceAt n S (cFn i)) d = true → parityDot n (φFn i).val d.val = true :=
          fun i => Classical.choose_spec (hExPhi i)
        apply hadamard_bound_general cFn φFn
        intro i j hne
        have hc_ne : cFn i ≠ cFn j := fun heq => hne (Fin.ext (nodup_getElem_inj' hH_nd i.isLt j.isLt heq))
        rcases ap4Free_avoids_cross hfree hc_ne with h1 | h2
        · exact Or.inl (hφSpec i _ h1)
        · exact Or.inr (hφSpec j _ h2)
      rw [subsetCard_eq_sumN_slices, sumN_filter_split _ isNear (List.finRange (2 ^ n))]
      have hH_sum : sumN (fun c => subsetCard (sliceAt n S c)) Hlist ≤ Hlist.length * 2 ^ (n - 1) := by
        have hle := sumN_le (fun c => subsetCard (sliceAt n S c)) (fun _ => 2 ^ (n - 1)) Hlist (fun c _ => hall_le c)
        rw [sumN_const] at hle; exact hle
      have hrem_len : ((List.finRange (2 ^ n)).filter (fun c => !(isNear c))).length = 2 ^ n - Hlist.length := by
        have hsp := sumN_filter_split (fun _ => 1) isNear (List.finRange (2 ^ n))
        rw [sumN_const, sumN_const, sumN_const, List.length_finRange, Nat.mul_one, Nat.mul_one, Nat.mul_one] at hsp
        have h1 : 2 ^ n = Hlist.length + ((List.finRange (2 ^ n)).filter (fun c => !(isNear c))).length := hsp
        omega
      have hrem_sum : sumN (fun c => subsetCard (sliceAt n S c))
          ((List.finRange (2 ^ n)).filter (fun c => !(isNear c))) ≤
          (2 ^ n - Hlist.length) * (2 ^ (n - 1) - 2) := by
        have hle := sumN_le (fun c => subsetCard (sliceAt n S c)) (fun _ => 2 ^ (n - 1) - 2)
          ((List.finRange (2 ^ n)).filter (fun c => !(isNear c))) (fun c hc => by
            have h1 := List.mem_filter.mp hc
            apply Classical.byContradiction; intro hgt
            have ht : isNear c = true := decide_eq_true (by omega)
            have hf := h1.2; rw [ht] at hf; cases hf)
        rw [sumN_const, hrem_len] at hle; exact hle
      have hsub : (2 ^ n - Hlist.length) * (2 ^ (n - 1) - 2) + 2 * (2 ^ n - Hlist.length) =
          (2 ^ n - Hlist.length) * 2 ^ (n - 1) := by
        have : 2 ^ (n - 1) - 2 + 2 = 2 ^ (n - 1) := by omega
        calc (2 ^ n - Hlist.length) * (2 ^ (n - 1) - 2) + 2 * (2 ^ n - Hlist.length)
            = (2 ^ n - Hlist.length) * (2 ^ (n - 1) - 2) + (2 ^ n - Hlist.length) * 2 := by rw [Nat.mul_comm 2]
          _ = (2 ^ n - Hlist.length) * ((2 ^ (n - 1) - 2) + 2) := by rw [← Nat.mul_add]
          _ = (2 ^ n - Hlist.length) * 2 ^ (n - 1) := by rw [this]
      have hsum_m : Hlist.length * 2 ^ (n - 1) + (2 ^ n - Hlist.length) * 2 ^ (n - 1) = 2 ^ (2 * n - 1) := by
        rw [← Nat.add_mul, hpow_2n, show Hlist.length + (2 ^ n - Hlist.length) = 2 ^ n by omega]
      -- Deficit comparison: 3*2^(n-1) - 2n^2 - 2 ≤ 2*(2^n - (n+1)^2) = 4*2^(n-1) - 2n^2 - 4n - 2  (since 4n ≤ 2^(n-1) for n ≥ 6!)
      have hsq : (n + 1) * (n + 1) = n * n + 2 * n + 1 := by rw [Nat.add_mul, Nat.mul_add]; omega
      have h4n : 4 * n ≤ 2 ^ (n - 1) := by
        have h6n : 6 * n ≤ n * n := Nat.mul_le_mul_right n hn
        have h2nn : 2 * n * n = 2 * (n * n) := Nat.mul_assoc _ _ _
        omega
      have h2nn : 2 * n * n = 2 * (n * n) := Nat.mul_assoc _ _ _
      change sumN (fun c => subsetCard (sliceAt n S c)) Hlist +
        sumN (fun c => subsetCard (sliceAt n S c)) ((List.finRange (2 ^ n)).filter (fun c => !(isNear c))) +
        (3 * 2 ^ (n - 1) - 2 * n * n - 2) ≤ 2 ^ (2 * n - 1)
      omega
  exact ⟨hbound, by omega⟩

/-- Concrete corollaries for `n = 6, 7, 10`: strict sub-half-density! -/
theorem upper_Z4Pow6_2026 : (Z4Pow 6).UpperBound 2026 := by
  intro S hfree; have h := (z4Pow_exponential_subhalf_ge_6 (by decide : 6 ≤ 6) S hfree).1; omega

theorem upper_Z4Pow7_8100 : (Z4Pow 7).UpperBound 8100 := by
  intro S hfree; have h := (z4Pow_exponential_subhalf_ge_6 (by decide : 6 ≤ 7) S hfree).1; omega

theorem upper_Z4Pow10_522954 : (Z4Pow 10).UpperBound 522954 := by
  intro S hfree; have h := (z4Pow_exponential_subhalf_ge_6 (by decide : 6 ≤ 10) S hfree).1; omega

/-! ## Section 3. 2-Coset Clebsch Dichotomy on `F_2^5` (`|F| ≥ 11 ⇒ hyperplane`) -/

private theorem xor_lt32 {a b : Nat} (ha : a < 32) (hb : b < 32) : a ^^^ b < 32 :=
  Nat.xor_lt_two_pow (n := 5) ha hb

/-- Triangle bound on `F_2^5`: if `F` avoids `d1, d2, d1 ⊕ d2` (`d1, d2` nonzero, distinct),
    then `|F| ≤ 8`. -/
private theorem card_le_8_of_triangle_f2_5 (F : Fin 32 → Bool) (d1 d2 : Fin 32)
    (h1 : avoidsDir 5 F d1 = true)
    (h2 : avoidsDir 5 F d2 = true)
    (h3 : avoidsDir 5 F ⟨d1.val ^^^ d2.val, xor_lt32 d1.isLt d2.isLt⟩ = true) :
    subsetCard F ≤ 8 := by
  by_cases hempty : subsetCard F = 0
  · omega
  · have hne1 : d1.val ≠ 0 := by
      intro hd0; rw [show d1 = ⟨0, by decide⟩ from Fin.ext hd0] at h1
      have h0 : subsetCard F = 0 := by
        unfold subsetCard
        have hf : (List.finRange 32).filter F = [] := by
          rw [List.filter_eq_nil_iff]; intro v _
          have hv := List.all_eq_true.mp h1 v (List.mem_finRange v)
          have hz : (⟨v.val ^^^ 0, xor_lt32 v.isLt (by decide)⟩ : Fin 32) = v := Fin.ext (Nat.xor_zero v.val)
          rw [hz] at hv; cases hFv : F v <;> simp_all
        rw [hf]; rfl
      omega
    have hne2 : d2.val ≠ 0 := by
      intro hd0; rw [show d2 = ⟨0, by decide⟩ from Fin.ext hd0] at h2
      have h0 : subsetCard F = 0 := by
        unfold subsetCard
        have hf : (List.finRange 32).filter F = [] := by
          rw [List.filter_eq_nil_iff]; intro v _
          have hv := List.all_eq_true.mp h2 v (List.mem_finRange v)
          have hz : (⟨v.val ^^^ 0, xor_lt32 v.isLt (by decide)⟩ : Fin 32) = v := Fin.ext (Nat.xor_zero v.val)
          rw [hz] at hv; cases hFv : F v <;> simp_all
        rw [hf]; rfl
      omega
    have hne12 : d1.val ≠ d2.val := by
      intro heq
      have h0eq : (⟨d1.val ^^^ d2.val, xor_lt32 d1.isLt d2.isLt⟩ : Fin 32) = ⟨0, by decide⟩ :=
        Fin.ext (by change d1.val ^^^ d2.val = 0; rw [heq, xor_self'])
      rw [h0eq] at h3
      have h0 : subsetCard F = 0 := by
        unfold subsetCard
        have hf : (List.finRange 32).filter F = [] := by
          rw [List.filter_eq_nil_iff]; intro v _
          have hv := List.all_eq_true.mp h3 v (List.mem_finRange v)
          have hz : (⟨v.val ^^^ 0, xor_lt32 v.isLt (by decide)⟩ : Fin 32) = v := Fin.ext (Nat.xor_zero v.val)
          rw [hz] at hv; cases hFv : F v <;> simp_all
        rw [hf]; rfl
      omega
    let tr (d : Fin 32) : Fin 32 → Fin 32 := fun v => ⟨v.val ^^^ d.val, xor_lt32 v.isLt d.isLt⟩
    have htr_inj : ∀ d, ∀ x y : Fin 32, tr d x = tr d y → x = y := fun d x y h =>
      Fin.ext (by
        have hv : x.val ^^^ d.val = y.val ^^^ d.val := congrArg Fin.val h
        have := congrArg (fun t => t ^^^ d.val) hv
        simp only [xor_invol_right'] at this; exact this)
    let L0 := (List.finRange 32).filter F
    let d3 : Fin 32 := ⟨d1.val ^^^ d2.val, xor_lt32 d1.isLt d2.isLt⟩
    let L1 := L0.map (tr d1)
    let L2 := L0.map (tr d2)
    let L3 := L0.map (tr d3)
    have hL0_nd : L0.Nodup := nodup_filter' _ _ (List.nodup_finRange 32)
    have hnd1 : L1.Nodup := nodup_map_inj' (htr_inj d1) L0 hL0_nd
    have hnd2 : L2.Nodup := nodup_map_inj' (htr_inj d2) L0 hL0_nd
    have hnd3 : L3.Nodup := nodup_map_inj' (htr_inj d3) L0 hL0_nd
    have hav_pair : ∀ (d : Fin 32), avoidsDir 5 F d = true → ∀ v : Fin 32, ¬ (F v = true ∧ F (tr d v) = true) := by
      intro d hd v ⟨hFv, hFvd⟩
      have hv := List.all_eq_true.mp hd v (List.mem_finRange v)
      change (!(F v && F (tr d v))) = true at hv
      rw [hFv, hFvd] at hv; cases hv
    have hdisj : ∀ (da db : Fin 32), avoidsDir 5 F ⟨da.val ^^^ db.val, xor_lt32 da.isLt db.isLt⟩ = true →
        ∀ x, x ∈ L0.map (tr da) → x ∉ L0.map (tr db) := by
      intro da db hab x hxa hxb
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hxa
      obtain ⟨v, hv, huv⟩ := List.mem_map.mp hxb
      have hFu : F u = true := (List.mem_filter.mp hu).2
      have hFv : F v = true := (List.mem_filter.mp hv).2
      have hv_eq : v = tr ⟨da.val ^^^ db.val, xor_lt32 da.isLt db.isLt⟩ u := by
        apply Fin.ext
        have h1' : v.val ^^^ db.val = u.val ^^^ da.val := congrArg Fin.val huv
        have h2' := congrArg (fun t => t ^^^ db.val) h1'
        simp only [xor_invol_right', xor_assoc'] at h2'
        exact h2'
      rw [hv_eq] at hFv
      exact hav_pair _ hab u ⟨hFu, hFv⟩
    have h01 : ∀ x ∈ L0, x ∉ L1 := by
      intro x hx hx1
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx1
      exact hav_pair d1 h1 u ⟨(List.mem_filter.mp hu).2, (List.mem_filter.mp hx).2⟩
    have h02 : ∀ x ∈ L0, x ∉ L2 := by
      intro x hx hx2
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx2
      exact hav_pair d2 h2 u ⟨(List.mem_filter.mp hu).2, (List.mem_filter.mp hx).2⟩
    have h03 : ∀ x ∈ L0, x ∉ L3 := by
      intro x hx hx3
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx3
      exact hav_pair d3 h3 u ⟨(List.mem_filter.mp hu).2, (List.mem_filter.mp hx).2⟩
    have h12 : ∀ x ∈ L1, x ∉ L2 := hdisj d1 d2 h3
    have h13 : ∀ x ∈ L1, x ∉ L3 := hdisj d1 d3 (by
      have heq : (⟨d1.val ^^^ d3.val, xor_lt32 d1.isLt d3.isLt⟩ : Fin 32) = d2 :=
        Fin.ext (by dsimp only [d3]; rw [← xor_assoc', xor_self', Nat.zero_xor])
      rw [heq]; exact h2)
    have h23 : ∀ x ∈ L2, x ∉ L3 := hdisj d2 d3 (by
      have heq : (⟨d2.val ^^^ d3.val, xor_lt32 d2.isLt d3.isLt⟩ : Fin 32) = d1 :=
        Fin.ext (by dsimp only [d3]; rw [Nat.xor_comm d1.val d2.val, ← xor_assoc', xor_self', Nat.zero_xor])
      rw [heq]; exact h1)
    have hall_nd : (L0 ++ L1 ++ L2 ++ L3).Nodup := by
      rw [List.nodup_append, List.nodup_append, List.nodup_append]
      refine ⟨⟨⟨hL0_nd, hnd1, fun x hx y hy heq => h01 x hx (heq ▸ hy)⟩, hnd2, ?_⟩, hnd3, ?_⟩
      · intro x hx y hy heq; subst heq
        rcases List.mem_append.mp hx with h | h
        · exact h02 x h hy
        · exact h12 x h hy
      · intro x hx y hy heq; subst heq
        rcases List.mem_append.mp hx with h12' | h2'
        · rcases List.mem_append.mp h12' with h0' | h1'
          · exact h03 x h0' hy
          · exact h13 x h1' hy
        · exact h23 x h2' hy
    have hle := hall_nd.length_le_of_subset (l₂ := List.finRange 32) (fun _ _ => List.mem_finRange _)
    dsimp only [L1, L2, L3] at hle
    simp only [List.length_append, List.length_map, List.length_finRange] at hle
    change L0.length ≤ 8; omega

/-- Linear map `F_2^4 → F_2^5` determined by four column vectors `(v0, v1, v2, v3) : Fin 32`. -/
def linMap4to5 (v0 v1 v2 v3 : Fin 32) (x : Fin 16) : Fin 32 :=
  let a0 := if x.val.testBit 0 then v0.val else 0
  let a1 := if x.val.testBit 1 then v1.val else 0
  let a2 := if x.val.testBit 2 then v2.val else 0
  let a3 := if x.val.testBit 3 then v3.val else 0
  ⟨a0 ^^^ a1 ^^^ a2 ^^^ a3, by
    have h0 : a0 < 32 := by dsimp [a0]; split; exact v0.isLt; decide
    have h1 : a1 < 32 := by dsimp [a1]; split; exact v1.isLt; decide
    have h2 : a2 < 32 := by dsimp [a2]; split; exact v2.isLt; decide
    have h3 : a3 < 32 := by dsimp [a3]; split; exact v3.isLt; decide
    exact xor_lt32 (xor_lt32 (xor_lt32 h0 h1) h2) h3⟩

/-- Adjoint linear map `T^T : F_2^5 → F_2^4` satisfying `⟨T^T ψ, x⟩_4 = ⟨ψ, T x⟩_5`. -/
def linMap4to5T (v0 v1 v2 v3 : Fin 32) (ψ : Fin 32) : Fin 16 :=
  ⟨bitMask (fun i =>
    if i == 0 then parityDot 5 ψ.val v0.val
    else if i == 1 then parityDot 5 ψ.val v1.val
    else if i == 2 then parityDot 5 ψ.val v2.val
    else parityDot 5 ψ.val v3.val) 4, bitMask_lt _ 4⟩

private theorem linMap4to5_xor (v0 v1 v2 v3 : Fin 32) (x y : Fin 16) :
    (linMap4to5 v0 v1 v2 v3 ⟨x.val ^^^ y.val, Nat.xor_lt_two_pow (n := 4) x.isLt y.isLt⟩).val =
      (linMap4to5 v0 v1 v2 v3 x).val ^^^ (linMap4to5 v0 v1 v2 v3 y).val := by
  dsimp only [linMap4to5]
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_xor]
  have hbit : ∀ (bx by' bv : Bool),
      (if xor bx by' then bv else false) = xor (if bx then bv else false) (if by' then bv else false) := by decide
  have hite : ∀ (b : Bool) (v : Nat), (if b then v else 0).testBit i = if b then v.testBit i else false := by
    intro b v; cases b <;> simp
  simp only [hite, hbit]
  have h4 : ∀ a b c d e f g h : Bool,
      xor (xor (xor (xor a e) (xor b f)) (xor c g)) (xor d h) =
      xor (xor (xor (xor a b) c) d) (xor (xor (xor e f) g) h) := by decide
  exact h4 _ _ _ _ _ _ _ _

private theorem linMap4to5_adjoint (v0 v1 v2 v3 ψ : Fin 32) (x : Fin 16) :
    parityDot 4 (linMap4to5T v0 v1 v2 v3 ψ).val x.val =
      parityDot 5 ψ.val (linMap4to5 v0 v1 v2 v3 x).val := by
  dsimp only [linMap4to5T, linMap4to5]
  have h0 : parityDot 5 ψ.val (if x.val.testBit 0 = true then v0.val else 0) =
            (parityDot 5 ψ.val v0.val && x.val.testBit 0) := by
    cases x.val.testBit 0 <;> simp [parityDot_zero_right]
  have h1 : parityDot 5 ψ.val (if x.val.testBit 1 = true then v1.val else 0) =
            (parityDot 5 ψ.val v1.val && x.val.testBit 1) := by
    cases x.val.testBit 1 <;> simp [parityDot_zero_right]
  have h2 : parityDot 5 ψ.val (if x.val.testBit 2 = true then v2.val else 0) =
            (parityDot 5 ψ.val v2.val && x.val.testBit 2) := by
    cases x.val.testBit 2 <;> simp [parityDot_zero_right]
  have h3 : parityDot 5 ψ.val (if x.val.testBit 3 = true then v3.val else 0) =
            (parityDot 5 ψ.val v3.val && x.val.testBit 3) := by
    cases x.val.testBit 3 <;> simp [parityDot_zero_right]
  rw [parityDot_xor_right, parityDot_xor_right, parityDot_xor_right, h0, h1, h2, h3]
  simp only [parityDot, bitMask_testBit, show 0 < 4 by decide, show 1 < 4 by decide,
    show 2 < 4 by decide, show 3 < 4 by decide, ↓reduceIte, beq_self_eq_true,
    show (1 == 0) = false by rfl, show (2 == 0) = false by rfl, show (2 == 1) = false by rfl,
    show (3 == 0) = false by rfl, show (3 == 1) = false by rfl, show (3 == 2) = false by rfl,
    Bool.false_eq_true, Bool.false_xor]

private theorem linMap4to5_inj_of_ker {v0 v1 v2 v3 : Fin 32}
    (hker : ∀ x : Fin 16, (linMap4to5 v0 v1 v2 v3 x).val = 0 → x.val = 0) :
    ∀ x y : Fin 16, linMap4to5 v0 v1 v2 v3 x = linMap4to5 v0 v1 v2 v3 y → x = y := by
  intro x y hxy
  have h0 : (linMap4to5 v0 v1 v2 v3 ⟨x.val ^^^ y.val, Nat.xor_lt_two_pow (n := 4) x.isLt y.isLt⟩).val = 0 := by
    rw [linMap4to5_xor, congrArg Fin.val hxy, xor_self']
  exact Fin.ext (xor_eq_zero_iff'.mp (hker _ h0))

private def selectByMask5 : List (Fin 32) → Nat → List (Fin 32)
  | [], _ => []
  | b :: bs, m => if m % 2 == 1 then b :: selectByMask5 bs (m / 2) else selectByMask5 bs (m / 2)

private theorem selectByMask5_props (B : List (Fin 32)) (m : Nat) :
    (∀ x ∈ selectByMask5 B m, x ∈ B) ∧
    (selectByMask5 B m).length ≤ B.length ∧
    ((selectByMask5 B m).foldl (fun acc b => acc ^^^ (32 ||| b.val)) 0 = xorMaskLift 5 B m) ∧
    (∀ k < 2 ^ (selectByMask5 B m).length,
      ∃ m' < 2 ^ B.length, (k ≠ 0 → m' ≠ 0) ∧
        xorMaskLift 5 (selectByMask5 B m) k = xorMaskLift 5 B m') := by
  induction B generalizing m with
  | nil =>
    refine ⟨(fun _ h => by cases h), Nat.le_refl 0, rfl, ?_⟩
    intro k hk; simp [selectByMask5] at hk; refine ⟨0, by decide, fun h => absurd (by omega) h, ?_⟩
    simp [selectByMask5, xorMaskLift]
  | cons b bs ih =>
    rcases ih (m / 2) with ⟨hsub, hlen, hfold, hinj⟩
    have hfold_acc : ∀ (l : List (Fin 32)) (init : Nat),
        l.foldl (fun acc x => acc ^^^ (32 ||| x.val)) init =
        init ^^^ l.foldl (fun acc x => acc ^^^ (32 ||| x.val)) 0 := by
      intro l; induction l with
      | nil => intro init; simp
      | cons u us ihu =>
        intro init; simp only [List.foldl_cons, Nat.zero_xor]
        rw [ihu (init ^^^ (32 ||| u.val)), ihu (32 ||| u.val), xor_assoc']
    dsimp only [selectByMask5]
    cases hm : (m % 2 == 1)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨fun x hx => List.mem_cons_of_mem b (hsub x hx), by simp; omega, ?_, ?_⟩
      · simp only [xorMaskLift, hm, Bool.false_eq_true, ↓reduceIte, Nat.zero_xor]; exact hfold
      · intro k hk
        obtain ⟨m', hm', hne, hxeq⟩ := hinj k hk
        refine ⟨2 * m', by simp [Nat.pow_succ]; omega, fun hk0 => by have := hne hk0; omega, ?_⟩
        simp only [xorMaskLift, show (2 * m') % 2 = 0 by omega, show (2 * m') / 2 = m' by omega]
        simp [hxeq]
    · simp only [↓reduceIte]
      refine ⟨fun x hx => by
        cases List.mem_cons.mp hx with
        | inl h => subst h; exact List.mem_cons_self
        | inr h => exact List.mem_cons_of_mem b (hsub x h),
        by simp; omega, ?_, ?_⟩
      · simp only [List.foldl_cons, Nat.zero_xor, xorMaskLift, hm, ↓reduceIte]
        rw [hfold_acc, hfold]
      · intro k hk
        simp only [List.length_cons, Nat.pow_succ] at hk
        obtain ⟨m', hm', hne, hxeq⟩ := hinj (k / 2) (by omega)
        by_cases hk0 : k % 2 = 0
        · refine ⟨2 * m', by simp [Nat.pow_succ]; omega, fun hkn0 => by
            have hkdiv : k / 2 ≠ 0 := by omega
            have := hne hkdiv; omega, ?_⟩
          simp only [xorMaskLift, hk0, show (2 * m') % 2 = 0 by omega, show (2 * m') / 2 = m' by omega]
          simp [hxeq]
        · have hk1 : k % 2 = 1 := by omega
          refine ⟨2 * m' + 1, by simp [Nat.pow_succ]; omega, fun _ => by omega, ?_⟩
          simp only [xorMaskLift, hk1, show (2 * m' + 1) % 2 = 1 by omega,
            show (2 * m' + 1) / 2 = m' by omega, beq_self_eq_true, ↓reduceIte, hxeq]

private theorem foldl_lift32_bit5 : ∀ l : List (Fin 32),
    (l.foldl (fun acc (b : Fin 32) => acc ^^^ (32 ||| b.val)) 0).testBit 5 = (l.length % 2 == 1) := by
  intro l
  have haux : ∀ (xs : List (Fin 32)) (init : Nat),
      (xs.foldl (fun acc (b : Fin 32) => acc ^^^ (32 ||| b.val)) init).testBit 5 =
        xor (init.testBit 5) (xs.length % 2 == 1) := by
    intro xs; induction xs with
    | nil => intro init; simp
    | cons x xs ih =>
      intro init; simp only [List.foldl_cons, List.length_cons]
      rw [ih, Nat.testBit_xor, testBit_lor_pow2_self 5 x.val x.isLt]
      cases init.testBit 5 <;> cases hpar : (xs.length % 2 == 1)
      · have h0 : xs.length % 2 = 0 := by
          have : ¬ (xs.length % 2 = 1) := fun h => by simp [h] at hpar
          omega
        simp [show (xs.length + 1) % 2 = 1 by omega]
      · have h1 : xs.length % 2 = 1 := by simpa using hpar
        simp [show (xs.length + 1) % 2 = 0 by omega]
      · have h0 : xs.length % 2 = 0 := by
          have : ¬ (xs.length % 2 = 1) := fun h => by simp [h] at hpar
          omega
        simp [show (xs.length + 1) % 2 = 1 by omega]
      · have h1 : xs.length % 2 = 1 := by simpa using hpar
        simp [show (xs.length + 1) % 2 = 0 by omega]
  simpa using haux l 0

private theorem foldl_lift32_mod32 : ∀ l : List (Fin 32),
    (l.foldl (fun acc b => acc ^^^ (32 ||| b.val)) 0) % 32 =
    l.foldl (fun acc b => acc ^^^ b.val) 0 := by
  intro l
  have haux : ∀ (xs : List (Fin 32)) (init : Nat),
      (xs.foldl (fun acc b => acc ^^^ (32 ||| b.val)) init) % 32 =
      xs.foldl (fun acc b => acc ^^^ b.val) (init % 32) := by
    intro xs; induction xs with
    | nil => intro init; rfl
    | cons x xs ih =>
      intro init; simp only [List.foldl_cons]; rw [ih]; congr 1
      apply Nat.eq_of_testBit_eq; intro i
      change ((init ^^^ (32 ||| x.val)) % 2 ^ 5).testBit i = (init % 2 ^ 5 ^^^ x.val).testBit i
      rw [Nat.testBit_mod_two_pow, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_mod_two_pow]
      by_cases hi : i < 5
      · simp only [hi, decide_true, Bool.true_and, testBit_lor_pow2_lt 5 x.val i hi]
      · have hxb : x.val.testBit i = false := testBit_eq_false_of_lt_pow (n := 5) (x := x.val) (i := i) x.isLt (by omega)
        simp only [hi, decide_false, Bool.false_and, hxb, Bool.false_xor]
  simpa using haux l 0

/-- **2-Coset Clebsch Dichotomy Theorem on `F_2^5` (`clebsch_dichotomy_f2_5`)**:
    Every subset `F ⊆ F_2^5` with `|F| ≥ 11` has all avoided directions contained in an
    affine hyperplane `⟨φ, d⟩ = 1` (`φ ≠ 0`). -/
theorem clebsch_dichotomy_f2_5 (F : Fin 32 → Bool) (hcard : 11 ≤ subsetCard F) :
    ∃ φ : Fin 32, φ.val ≠ 0 ∧ ∀ d : Fin 32, avoidsDir 5 F d = true →
      parityDot 5 φ.val d.val = true := by
  let ds := (List.finRange 32).filter (avoidsDir 5 F)
  have hds_def : ds = (List.finRange 32).filter (avoidsDir 5 F) := rfl
  cases hds : ds with
  | nil =>
    refine ⟨⟨1, by decide⟩, by decide, fun d hd => ?_⟩
    have hm : d ∈ ds := List.mem_filter.mpr ⟨List.mem_finRange d, hd⟩
    rw [hds] at hm; cases hm
  | cons d0 _ =>
    have hd0_av : avoidsDir 5 F d0 = true := by
      have hm : d0 ∈ (List.finRange 32).filter (avoidsDir 5 F) := by rw [← hds_def, hds]; exact List.mem_cons_self
      exact (List.mem_filter.mp hm).2
    have hinv := buildSpan_invariants 5 ds
    let U := (buildSpan 5 ds).1
    let B := (buildSpan 5 ds).2
    rcases hinv with ⟨hU0, hUxor, hUmem, hBsub, hUspan, hBind⟩
    have hBlen : B.length ≤ 6 := by
      apply Classical.byContradiction; intro hgt
      have hlt : 64 < 2 ^ B.length := by
        have h7 : 7 ≤ B.length := by omega
        exact Nat.lt_of_lt_of_le (by decide : 64 < 2 ^ 7) (Nat.pow_le_pow_right (n := 2) (by decide) h7)
      let f : Fin (2 ^ B.length) → Fin 64 := fun m => ⟨xorMaskLift 5 B m.val, xorMaskLift_lt 5 B m.val⟩
      obtain ⟨m1, m2, hne, hfeq⟩ := finite_pigeonhole hlt f
      have h0 : xorMaskLift 5 B (m1.val ^^^ m2.val) = 0 := by
        have hfeqV : xorMaskLift 5 B m1.val = xorMaskLift 5 B m2.val := congrArg Fin.val hfeq
        rw [xorMaskLift_xor, hfeqV, xor_self']
      exact hne (Fin.ext (xor_eq_zero_iff'.mp (hBind _ (Nat.xor_lt_two_pow m1.isLt m2.isLt) h0)))
    cases htop : U ⟨32, by decide⟩
    · obtain ⟨φ, hφ⟩ := walsh_character_hyperplane 5 U hU0 hUxor htop
      have hall : ∀ d : Fin 32, avoidsDir 5 F d = true → parityDot 5 φ.val d.val = true := by
        intro d hd
        have hd_in : d ∈ ds := List.mem_filter.mpr ⟨List.mem_finRange d, hd⟩
        have hdot := hφ ⟨32 ||| d.val, lor_pow2_lt (n := 5) d.isLt⟩ (hUmem d hd_in)
        rw [parityDot_succ_lor_pow2 5 φ.val (32 ||| d.val) φ.isLt,
            lor_pow2_mod 5 d.val d.isLt, testBit_lor_pow2_self 5 d.val d.isLt] at hdot
        cases hp : parityDot 5 φ.val d.val <;> rw [hp] at hdot <;> simp_all
      have hφne0 : φ.val ≠ 0 := by
        intro h0; have := hall d0 hd0_av; rw [h0, parityDot_zero_left] at this; cases this
      exact ⟨φ, hφne0, hall⟩
    · exfalso
      obtain ⟨m, hm, hmeq⟩ := (hUspan ⟨32, by decide⟩).mp htop
      let C := selectByMask5 B m
      rcases selectByMask5_props B m with ⟨hCsub, hClen, hCfold, hCinj⟩
      have hCav : ∀ d ∈ C, avoidsDir 5 F d = true := fun d hd =>
        (List.mem_filter.mp (hBsub d (hCsub d hd))).2
      have hCind : ∀ k < 2 ^ C.length, xorMaskLift 5 C k = 0 → k = 0 := by
        intro k hk hzk
        obtain ⟨m', hm', hne, hxeq⟩ := hCinj k hk
        apply Classical.byContradiction; intro hk0
        exact hne hk0 (hBind m' hm' (hxeq.symm.trans hzk))
      have hCbit5 := foldl_lift32_bit5 C
      rw [hCfold, hmeq] at hCbit5
      have hCodd : C.length % 2 = 1 := by
        have ht : (32 : Nat).testBit 5 = true := by decide
        rw [ht] at hCbit5; simpa using hCbit5.symm
      have hCxor0 : C.foldl (fun acc b => acc ^^^ b.val) 0 = 0 := by
        rw [← foldl_lift32_mod32, hCfold, hmeq]; rfl
      have hClen6 : C.length ≤ 6 := Nat.le_trans hClen hBlen
      have hCcases : C.length = 1 ∨ C.length = 3 ∨ C.length = 5 := by omega
      rcases hCcases with h1 | h3 | h5
      · cases hCe : C with
        | nil => rw [hCe] at h1; cases h1
        | cons d1 rest =>
          cases rest with
          | cons _ _ => rw [hCe] at h1; simp at h1
          | nil =>
            rw [hCe] at hCxor0; simp only [List.foldl_cons, List.foldl_nil, Nat.zero_xor] at hCxor0
            have hd1_av : avoidsDir 5 F d1 = true := hCav d1 (by rw [hCe]; exact List.mem_cons_self)
            rw [show d1 = ⟨0, by decide⟩ from Fin.ext hCxor0] at hd1_av
            have h0 : subsetCard F = 0 := by
              unfold subsetCard
              have hf : (List.finRange 32).filter F = [] := by
                rw [List.filter_eq_nil_iff]; intro v _
                have hv := List.all_eq_true.mp hd1_av v (List.mem_finRange v)
                have hz : (⟨v.val ^^^ 0, xor_lt32 v.isLt (by decide)⟩ : Fin 32) = v := Fin.ext (Nat.xor_zero v.val)
                rw [hz] at hv; cases hFv : F v <;> simp_all
              rw [hf]; rfl
            omega
      · cases hCe : C with
        | nil => rw [hCe] at h3; cases h3
        | cons d1 r1 =>
          cases r1 with
          | nil => rw [hCe] at h3; simp at h3
          | cons d2 r2 =>
            cases r2 with
            | nil => rw [hCe] at h3; simp at h3
            | cons d3 r3 =>
              cases r3 with
              | cons _ _ => rw [hCe] at h3; simp at h3
              | nil =>
                rw [hCe] at hCxor0; simp only [List.foldl_cons, List.foldl_nil, Nat.zero_xor] at hCxor0
                have hd3_eq : d3 = ⟨d1.val ^^^ d2.val, xor_lt32 d1.isLt d2.isLt⟩ :=
                  Fin.ext (xor_eq_zero_iff'.mp hCxor0).symm
                have hle8 := card_le_8_of_triangle_f2_5 F d1 d2
                  (hCav d1 (by rw [hCe]; simp))
                  (hCav d2 (by rw [hCe]; simp))
                  (by rw [← hd3_eq]; exact hCav d3 (by rw [hCe]; simp))
                omega
      · -- Length 5: 2 disjoint cosets of the 4D Clebsch subspace `⟨d0, d1, d2, d3⟩`, each `≤ 5`!
        cases hCe : C with
        | nil => rw [hCe] at h5; cases h5
        | cons d0 r1 =>
          cases r1 with
          | nil => rw [hCe] at h5; simp at h5
          | cons d1 r2 =>
            cases r2 with
            | nil => rw [hCe] at h5; simp at h5
            | cons d2 r3 =>
              cases r3 with
              | nil => rw [hCe] at h5; simp at h5
              | cons d3 r4 =>
                cases r4 with
                | nil => rw [hCe] at h5; simp at h5
                | cons d4 r5 =>
                  cases r5 with
                  | cons _ _ => rw [hCe] at h5; simp at h5
                  | nil =>
                    have hCind' : ∀ k < 32, xorMaskLift 5 [d0, d1, d2, d3, d4] k = 0 → k = 0 := by
                      intro k hk hz; rw [← hCe] at hz; exact hCind k (by rw [h5]; exact hk) hz
                    have hall31 : xorMaskLift 5 [d0, d1, d2, d3, d4] 31 = 32 := by
                      have h31 : selectByMask5 [d0, d1, d2, d3, d4] 31 = [d0, d1, d2, d3, d4] := rfl
                      have hf := (selectByMask5_props [d0, d1, d2, d3, d4] 31).2.2.1
                      rw [h31] at hf
                      exact hf.symm.trans (by rw [← hCe, hCfold, hmeq])
                    have hker : ∀ x : Fin 16, (linMap4to5 d0 d1 d2 d3 x).val = 0 → x.val = 0 := by
                      intro x hx0
                      let v := xorMaskLift 5 [d0, d1, d2, d3, d4] x.val
                      have hv_mod : v % 32 = (linMap4to5 d0 d1 d2 d3 x).val := by
                        dsimp only [v, xorMaskLift, linMap4to5]
                        have h0 : (x.val % 2 == 1) = x.val.testBit 0 := by rw [Nat.testBit_zero]; rfl
                        have h1 : (x.val / 2 % 2 == 1) = x.val.testBit 1 := by
                          rw [Nat.testBit_succ, Nat.testBit_zero]; rfl
                        have h2 : (x.val / 2 / 2 % 2 == 1) = x.val.testBit 2 := by
                          rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_zero]; rfl
                        have h3 : (x.val / 2 / 2 / 2 % 2 == 1) = x.val.testBit 3 := by
                          rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_zero]; rfl
                        have h4 : (x.val / 2 / 2 / 2 / 2 % 2 == 1) = false := by
                          have : x.val / 2 / 2 / 2 / 2 = 0 := by omega
                          rw [this]; rfl
                        rw [h0, h1, h2, h3, h4]
                        simp only [Bool.false_eq_true, ↓reduceIte, Nat.xor_zero]
                        apply Nat.eq_of_testBit_eq; intro i
                        change (_ % 2 ^ 5).testBit i = _
                        rw [Nat.testBit_mod_two_pow]
                        by_cases hi : i < 5
                        · simp only [hi, decide_true, Bool.true_and, Nat.testBit_xor]
                          have hite : ∀ (b : Bool) (d : Fin 32),
                              (if b = true then 32 ||| d.val else 0).testBit i =
                              (if b = true then d.val else 0).testBit i := fun b d => by
                            cases b
                            · rfl
                            · simp only [↓reduceIte, testBit_lor_pow2_lt 5 d.val i hi]
                          rw [hite _ d0, hite _ d1, hite _ d2, hite _ d3]
                          simp only [Bool.xor_assoc]
                        · simp only [hi, decide_false, Bool.false_and]
                          have hlt : (if x.val.testBit 0 = true then d0.val else 0) ^^^
                              (if x.val.testBit 1 = true then d1.val else 0) ^^^
                              (if x.val.testBit 2 = true then d2.val else 0) ^^^
                              (if x.val.testBit 3 = true then d3.val else 0) < 32 := by
                            have a0 : (if x.val.testBit 0 = true then d0.val else 0) < 32 := by split; exact d0.isLt; decide
                            have a1 : (if x.val.testBit 1 = true then d1.val else 0) < 32 := by split; exact d1.isLt; decide
                            have a2 : (if x.val.testBit 2 = true then d2.val else 0) < 32 := by split; exact d2.isLt; decide
                            have a3 : (if x.val.testBit 3 = true then d3.val else 0) < 32 := by split; exact d3.isLt; decide
                            exact xor_lt32 (xor_lt32 (xor_lt32 a0 a1) a2) a3
                          exact (testBit_eq_false_of_lt_pow (n := 5) hlt (by omega)).symm
                      rw [hx0] at hv_mod
                      have hv_lt : v < 64 := xorMaskLift_lt 5 [d0, d1, d2, d3, d4] x.val
                      have hv_cases : v = 0 ∨ v = 32 := by omega
                      rcases hv_cases with hv0 | hv32
                      · exact hCind' x.val (by omega) hv0
                      · exfalso
                        have hv32' : xorMaskLift 5 [d0, d1, d2, d3, d4] x.val = 32 := hv32
                        have hcomp : xorMaskLift 5 [d0, d1, d2, d3, d4] (31 ^^^ x.val) = 0 := by
                          rw [xorMaskLift_xor, hall31, hv32', xor_self']
                        have hlt31 : 31 ^^^ x.val < 32 := Nat.xor_lt_two_pow (n := 5) (by decide) (by omega)
                        have heq31 : x.val = 31 := (xor_eq_zero_iff'.mp (hCind' (31 ^^^ x.val) hlt31 hcomp)).symm
                        omega
                    have hinj := linMap4to5_inj_of_ker hker
                    -- Pick a vector `w ∈ F_2^5 \ im(L)` so `im(L) ⊔ (w ⊕ im(L)) = F_2^5`
                    let Vlist := (List.finRange 16).map (linMap4to5 d0 d1 d2 d3)
                    have hVnd : Vlist.Nodup := nodup_map_inj' hinj (List.finRange 16) (List.nodup_finRange 16)
                    have hexW : ∃ w : Fin 32, w ∉ Vlist := by
                      cases hrem : (List.finRange 32).filter (fun w => !(Vlist.elem w)) with
                      | nil =>
                        exfalso
                        have hsub : List.finRange 32 ⊆ Vlist := by
                          intro y hy
                          have hf := List.filter_eq_nil_iff.mp hrem y hy
                          cases hel : Vlist.elem y
                          · simp at hf; exact hf
                          · exact List.mem_of_elem_eq_true hel
                        have hle := (List.nodup_finRange 32).length_le_of_subset hsub
                        simp only [Vlist, List.length_finRange, List.length_map] at hle; omega
                      | cons w _ =>
                        have hmw := List.mem_filter.mp (by rw [hrem]; exact List.mem_cons_self)
                        refine ⟨w, fun hm => ?_⟩
                        have he := List.elem_eq_true_of_mem hm; have h2 := hmw.2; rw [he] at h2; cases h2
                    obtain ⟨w, hw_not⟩ := hexW
                    let Wlist := (List.finRange 16).map (fun x => (⟨w.val ^^^ (linMap4to5 d0 d1 d2 d3 x).val,
                      xor_lt32 w.isLt (linMap4to5 d0 d1 d2 d3 x).isLt⟩ : Fin 32))
                    have hW_inj : ∀ x y : Fin 16,
                        (⟨w.val ^^^ (linMap4to5 d0 d1 d2 d3 x).val, xor_lt32 w.isLt (linMap4to5 d0 d1 d2 d3 x).isLt⟩ : Fin 32) =
                        ⟨w.val ^^^ (linMap4to5 d0 d1 d2 d3 y).val, xor_lt32 w.isLt (linMap4to5 d0 d1 d2 d3 y).isLt⟩ → x = y := by
                      intro x y heq
                      have hv := congrArg Fin.val heq
                      have hv2 := congrArg (fun t => w.val ^^^ t) hv
                      simp only [← xor_assoc', xor_self', Nat.zero_xor] at hv2
                      exact hinj x y (Fin.ext hv2)
                    have hWnd : Wlist.Nodup := nodup_map_inj' hW_inj (List.finRange 16) (List.nodup_finRange 16)
                    have hVW_disj : ∀ z ∈ Vlist, z ∉ Wlist := by
                      intro z hzV hzW
                      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hzV
                      obtain ⟨y, _, hyz⟩ := List.mem_map.mp hzW
                      have hweq : w = linMap4to5 d0 d1 d2 d3 ⟨x.val ^^^ y.val, Nat.xor_lt_two_pow (n := 4) x.isLt y.isLt⟩ := by
                        apply Fin.ext
                        rw [linMap4to5_xor]
                        have hv := congrArg Fin.val hyz
                        have hv2 := congrArg (fun t => t ^^^ (linMap4to5 d0 d1 d2 d3 y).val) hv
                        simp only [xor_invol_right'] at hv2
                        exact hv2
                      exact hw_not (by rw [hweq]; exact List.mem_map.mpr ⟨_, List.mem_finRange _, rfl⟩)
                    have hVW_nd : (Vlist ++ Wlist).Nodup :=
                      List.nodup_append.mpr ⟨hVnd, hWnd, fun a ha b hb heq => hVW_disj a ha (heq ▸ hb)⟩
                    have hVW_perm : (Vlist ++ Wlist).Perm (List.finRange 32) := by
                      rw [List.perm_ext_iff_of_nodup hVW_nd (List.nodup_finRange 32)]
                      intro y; constructor
                      · intro _; exact List.mem_finRange y
                      · intro _
                        apply Classical.byContradiction; intro hnot
                        have hsub : Vlist ++ Wlist ⊆ (List.finRange 32).filter (fun z => decide (z ≠ y)) :=
                          fun z hz => List.mem_filter.mpr ⟨List.mem_finRange z, decide_eq_true (fun h => hnot (h ▸ hz))⟩
                        have hle := hVW_nd.length_le_of_subset hsub
                        have hlen32 : (Vlist ++ Wlist).length = 32 := by
                          simp [Vlist, Wlist]
                        have hrem : ((List.finRange 32).filter (fun z => decide (z ≠ y))).length + 1 = 32 := by
                          have hsp := sumN_filter_split (fun _ => 1) (fun z => decide (z ≠ y)) (List.finRange 32)
                          rw [sumN_const, sumN_const, sumN_const, List.length_finRange, Nat.mul_one, Nat.mul_one, Nat.mul_one] at hsp
                          have hp1 : ((List.finRange 32).filter (fun z => !(decide (z ≠ y)))).Perm [y] :=
                            (List.perm_ext_iff_of_nodup (nodup_filter' _ _ (List.nodup_finRange 32))
                              (List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩)).mpr fun z => by
                              simp only [List.mem_filter, List.mem_finRange, true_and, List.mem_cons, List.not_mem_nil, or_false]
                              by_cases h : z = y <;> simp [h]
                          have h1 : ((List.finRange 32).filter (fun z => !(decide (z ≠ y)))).length = 1 := by
                            simpa using hp1.length_eq
                          omega
                        omega
                    -- Restrict F to both 4D cosets and bound each by clebsch_indep_le_5 (≤ 5)!
                    let F0 : Fin 16 → Bool := fun x => F (linMap4to5 d0 d1 d2 d3 x)
                    let F1 : Fin 16 → Bool := fun x => F ⟨w.val ^^^ (linMap4to5 d0 d1 d2 d3 x).val,
                      xor_lt32 w.isLt (linMap4to5 d0 d1 d2 d3 x).isLt⟩
                    have hcard_split : subsetCard F = subsetCard F0 + subsetCard F1 := by
                      have hp := (hVW_perm.filter F).length_eq
                      rw [List.filter_append, List.length_append] at hp
                      have hl0 : (Vlist.filter F).length = subsetCard F0 := by
                        dsimp only [Vlist, subsetCard, F0]; rw [List.filter_map, List.length_map]; rfl
                      have hl1 : (Wlist.filter F).length = subsetCard F1 := by
                        dsimp only [Wlist, subsetCard, F1]; rw [List.filter_map, List.length_map]; rfl
                      change (Vlist.filter F).length + (Wlist.filter F).length = subsetCard F at hp
                      omega
                    have hpull0 : ∀ (e : Fin 16), avoidsDir 5 F (linMap4to5 d0 d1 d2 d3 e) = true →
                        avoidsDir 4 F0 e = true := by
                      intro e he
                      unfold avoidsDir; rw [List.all_eq_true]; intro v _
                      dsimp only [F0]
                      have hlin : linMap4to5 d0 d1 d2 d3 ⟨v.val ^^^ e.val, Nat.xor_lt_two_pow (n := 4) v.isLt e.isLt⟩ =
                          ⟨(linMap4to5 d0 d1 d2 d3 v).val ^^^ (linMap4to5 d0 d1 d2 d3 e).val,
                           xor_lt32 (linMap4to5 d0 d1 d2 d3 v).isLt (linMap4to5 d0 d1 d2 d3 e).isLt⟩ :=
                        Fin.ext (linMap4to5_xor d0 d1 d2 d3 v e)
                      rw [hlin]
                      exact List.all_eq_true.mp he (linMap4to5 d0 d1 d2 d3 v) (List.mem_finRange _)
                    have hpull1 : ∀ (e : Fin 16), avoidsDir 5 F (linMap4to5 d0 d1 d2 d3 e) = true →
                        avoidsDir 4 F1 e = true := by
                      intro e he
                      unfold avoidsDir; rw [List.all_eq_true]; intro v _
                      dsimp only [F1]
                      have hlin : (⟨w.val ^^^ (linMap4to5 d0 d1 d2 d3 ⟨v.val ^^^ e.val, Nat.xor_lt_two_pow (n := 4) v.isLt e.isLt⟩).val,
                          xor_lt32 w.isLt (linMap4to5 d0 d1 d2 d3 _).isLt⟩ : Fin 32) =
                          ⟨(w.val ^^^ (linMap4to5 d0 d1 d2 d3 v).val) ^^^ (linMap4to5 d0 d1 d2 d3 e).val,
                           xor_lt32 (xor_lt32 w.isLt (linMap4to5 d0 d1 d2 d3 v).isLt) (linMap4to5 d0 d1 d2 d3 e).isLt⟩ :=
                        Fin.ext (by
                          change w.val ^^^ (linMap4to5 d0 d1 d2 d3 ⟨v.val ^^^ e.val, _⟩).val =
                            (w.val ^^^ (linMap4to5 d0 d1 d2 d3 v).val) ^^^ (linMap4to5 d0 d1 d2 d3 e).val
                          rw [linMap4to5_xor, xor_assoc'])
                      rw [hlin]
                      exact List.all_eq_true.mp he ⟨w.val ^^^ (linMap4to5 d0 d1 d2 d3 v).val,
                        xor_lt32 w.isLt (linMap4to5 d0 d1 d2 d3 v).isLt⟩ (List.mem_finRange _)
                    rw [hCe] at hCxor0; simp only [List.foldl_cons, List.foldl_nil, Nat.zero_xor] at hCxor0
                    have hd4_eq : d4 = linMap4to5 d0 d1 d2 d3 ⟨15, by decide⟩ :=
                      Fin.ext (by
                        change d4.val = d0.val ^^^ d1.val ^^^ d2.val ^^^ d3.val
                        exact (xor_eq_zero_iff'.mp hCxor0).symm)
                    have hm1 : linMap4to5 d0 d1 d2 d3 ⟨1, by decide⟩ = d0 :=
                      Fin.ext (by change d0.val ^^^ 0 ^^^ 0 ^^^ 0 = d0.val; simp)
                    have hm2 : linMap4to5 d0 d1 d2 d3 ⟨2, by decide⟩ = d1 :=
                      Fin.ext (by change 0 ^^^ d1.val ^^^ 0 ^^^ 0 = d1.val; simp)
                    have hm4 : linMap4to5 d0 d1 d2 d3 ⟨4, by decide⟩ = d2 :=
                      Fin.ext (by change 0 ^^^ 0 ^^^ d2.val ^^^ 0 = d2.val; simp)
                    have hm8 : linMap4to5 d0 d1 d2 d3 ⟨8, by decide⟩ = d3 :=
                      Fin.ext (by change 0 ^^^ 0 ^^^ 0 ^^^ d3.val = d3.val; simp)
                    have ha0 : avoidsDir 5 F d0 = true := hCav d0 (by rw [hCe]; simp)
                    have ha1 : avoidsDir 5 F d1 = true := hCav d1 (by rw [hCe]; simp)
                    have ha2 : avoidsDir 5 F d2 = true := hCav d2 (by rw [hCe]; simp)
                    have ha3 : avoidsDir 5 F d3 = true := hCav d3 (by rw [hCe]; simp)
                    have ha4 : avoidsDir 5 F d4 = true := hCav d4 (by rw [hCe]; simp)
                    have hle5_0 := clebsch_indep_le_5 F0
                      (hpull0 ⟨1, by decide⟩ (by rw [hm1]; exact ha0))
                      (hpull0 ⟨2, by decide⟩ (by rw [hm2]; exact ha1))
                      (hpull0 ⟨4, by decide⟩ (by rw [hm4]; exact ha2))
                      (hpull0 ⟨8, by decide⟩ (by rw [hm8]; exact ha3))
                      (hpull0 ⟨15, by decide⟩ (by rw [← hd4_eq]; exact ha4))
                    have hle5_1 := clebsch_indep_le_5 F1
                      (hpull1 ⟨1, by decide⟩ (by rw [hm1]; exact ha0))
                      (hpull1 ⟨2, by decide⟩ (by rw [hm2]; exact ha1))
                      (hpull1 ⟨4, by decide⟩ (by rw [hm4]; exact ha2))
                      (hpull1 ⟨8, by decide⟩ (by rw [hm8]; exact ha3))
                      (hpull1 ⟨15, by decide⟩ (by rw [← hd4_eq]; exact ha4))
                    omega

/-! ## Section 4. Strict Sub-Half-Density at `n = 5`: `α_4((Z/4Z)^5) ≤ 492 < 512`! -/

/-- Explicit 4-vector basis for the 4D kernel `ker(φ0) ⊆ F_2^5` for every nonzero `φ0 ∈ F_2^5`. -/
def kerBasis5 (φ0 : Fin 32) : Fin 32 × Fin 32 × Fin 32 × Fin 32 :=
  let p : Nat :=
    if φ0.val.testBit 0 then 0
    else if φ0.val.testBit 1 then 1
    else if φ0.val.testBit 2 then 2
    else if φ0.val.testBit 3 then 3
    else 4
  let qs : List Nat := ([0, 1, 2, 3, 4]).filter (fun j => j != p)
  let mkB (idx : Nat) : Fin 32 :=
    let q := qs.getD idx 0
    let v := (1 <<< q) ^^^ (if φ0.val.testBit q then (1 <<< p) else 0)
    ⟨v % 32, Nat.mod_lt _ (by decide)⟩
  (mkB 0, mkB 1, mkB 2, mkB 3)

/-- Check ONLY the 4 basis vectors per nonzero `φ0` (`31 × 4 = 124` fast checks):
    (1) each `b_j` is orthogonal to `φ0`, and (2) `(b_j).testBit q_i = (i == j)`. -/
private theorem kerBasis5_basis_ok :
    ((List.finRange 32).all fun φ0 =>
      if φ0.val == 0 then true
      else
        let p : Nat :=
          if φ0.val.testBit 0 then 0
          else if φ0.val.testBit 1 then 1
          else if φ0.val.testBit 2 then 2
          else if φ0.val.testBit 3 then 3
          else 4
        let qs : List Nat := ([0, 1, 2, 3, 4]).filter (fun j => j != p)
        let b := kerBasis5 φ0
        let bs := [b.1.val, b.2.1.val, b.2.2.1.val, b.2.2.2.val]
        (bs.all fun v => !(parityDot 5 φ0.val v)) &&
        ((List.range 4).all fun i => (List.range 4).all fun j =>
          (bs.getD j 0).testBit (qs.getD i 0) == (i == j))) = true := by decide

private theorem kerBasis5_orth_all (φ0 : Fin 32) (hφ0 : φ0.val ≠ 0) (x : Fin 16) :
    let b := kerBasis5 φ0
    parityDot 5 φ0.val (linMap4to5 b.1 b.2.1 b.2.2.1 b.2.2.2 x).val = false := by
  intro b
  have h1 := List.all_eq_true.mp kerBasis5_basis_ok φ0 (List.mem_finRange φ0)
  have hnzb : (φ0.val == 0) = false := beq_false_of_ne hφ0
  rw [hnzb] at h1
  have hpart := (Bool.and_eq_true _ _).mp h1
  have hb_orth : ∀ v ∈ [b.1.val, b.2.1.val, b.2.2.1.val, b.2.2.2.val], parityDot 5 φ0.val v = false := by
    intro v hv
    have hneg := List.all_eq_true.mp hpart.1 v hv
    cases hp : parityDot 5 φ0.val v
    · rfl
    · rw [hp] at hneg; cases hneg
  have h0 : parityDot 5 φ0.val b.1.val = false := hb_orth _ (by simp)
  have h1' : parityDot 5 φ0.val b.2.1.val = false := hb_orth _ (by simp)
  have h2 : parityDot 5 φ0.val b.2.2.1.val = false := hb_orth _ (by simp)
  have h3 : parityDot 5 φ0.val b.2.2.2.val = false := hb_orth _ (by simp)
  dsimp only [linMap4to5]
  rw [parityDot_xor_right, parityDot_xor_right, parityDot_xor_right]
  have ht : ∀ (c : Bool) (v : Nat), parityDot 5 φ0.val v = false →
      parityDot 5 φ0.val (if c = true then v else 0) = false := fun c v hv => by
    cases c <;> simp [parityDot_zero_right, hv]
  rw [ht _ _ h0, ht _ _ h1', ht _ _ h2, ht _ _ h3]; rfl

private theorem kerBasis5_ker_all (φ0 : Fin 32) (hφ0 : φ0.val ≠ 0) (x : Fin 16) :
    let b := kerBasis5 φ0
    (linMap4to5 b.1 b.2.1 b.2.2.1 b.2.2.2 x).val = 0 → x.val = 0 := by
  intro b hx0
  have h1 := List.all_eq_true.mp kerBasis5_basis_ok φ0 (List.mem_finRange φ0)
  have hnzb : (φ0.val == 0) = false := beq_false_of_ne hφ0
  rw [hnzb] at h1
  have hpart := (Bool.and_eq_true _ _).mp h1
  let p : Nat :=
    if φ0.val.testBit 0 then 0
    else if φ0.val.testBit 1 then 1
    else if φ0.val.testBit 2 then 2
    else if φ0.val.testBit 3 then 3
    else 4
  let qs : List Nat := ([0, 1, 2, 3, 4]).filter (fun j => j != p)
  let bs := [b.1.val, b.2.1.val, b.2.2.1.val, b.2.2.2.val]
  have hbij : ∀ i < 4, ∀ j < 4, (bs.getD j 0).testBit (qs.getD i 0) = (i == j) := fun i hi j hj => by
    have heq := List.all_eq_true.mp (List.all_eq_true.mp hpart.2 i (List.mem_range.mpr hi)) j (List.mem_range.mpr hj)
    exact beq_iff_eq.mp heq
  have hbit : ∀ i < 4, x.val.testBit i = false := by
    intro i hi
    have hz := congrArg (fun n => n.testBit (qs.getD i 0)) hx0
    simp only [Nat.zero_testBit] at hz
    dsimp only [linMap4to5] at hz
    simp only [Nat.testBit_xor] at hz
    have hite : ∀ (c : Bool) (v : Nat), (if c = true then v else 0).testBit (qs.getD i 0) =
        (c && v.testBit (qs.getD i 0)) := fun c v => by cases c <;> simp
    rw [hite, hite, hite, hite] at hz
    have e0 : b.1.val.testBit (qs.getD i 0) = (i == 0) := hbij i hi 0 (by decide)
    have e1 : b.2.1.val.testBit (qs.getD i 0) = (i == 1) := hbij i hi 1 (by decide)
    have e2 : b.2.2.1.val.testBit (qs.getD i 0) = (i == 2) := hbij i hi 2 (by decide)
    have e3 : b.2.2.2.val.testBit (qs.getD i 0) = (i == 3) := hbij i hi 3 (by decide)
    rw [e0, e1, e2, e3] at hz
    have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hcases with rfl | rfl | rfl | rfl <;> simpa using hz
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.zero_testBit]
  by_cases hi : i < 4
  · exact hbit i hi
  · exact testBit_eq_false_of_lt_pow (n := 4) (x := x.val) (i := i) x.isLt (by omega)

private theorem kerBasis5_zero_all (φ0 : Fin 32) :
    let b := kerBasis5 φ0
    (linMap4to5 b.1 b.2.1 b.2.2.1 b.2.2.2 ⟨0, by decide⟩).val = 0 := by
  intro b; simp [linMap4to5]

private theorem finRange32_zero_filter :
    ((List.finRange 32).filter (fun c => !(decide (c.val ≠ 0)))) = [⟨0, by decide⟩] := by decide

private theorem finRange32_nz_len :
    ((List.finRange 32).filter (fun c => decide (c.val ≠ 0))).length = 31 := by decide

private theorem finRange16_nz_len :
    ((List.finRange 16).filter (fun x => decide (x.val ≠ 0))).length = 15 := by decide

/-- Opaque-list wrapper for `hadamard_bound_heavy` at `n = 5` (prevents `whnf` unfolding). -/
private theorem z4Pow5_heavy_list_le_25 (T : Fin (2 ^ 5 * 2 ^ 5) → Bool)
    (hTfree : (Z4Pow 5).AP4Free T) (L : List (Fin (2 ^ 5))) (hnd : L.Nodup)
    (hprop : ∀ c ∈ L, c.val ≠ 0 ∧ 11 ≤ subsetCard (sliceAt 5 T c))
    (hav : ∀ c : Fin (2 ^ 5), c.val ≠ 0 → avoidsDir 5 (sliceAt 5 T c) c = true) :
    L.length ≤ 25 := by
  let cFn : Fin L.length → Fin (2 ^ 5) := fun i => L[i]
  have hc_prop : ∀ i : Fin L.length, (cFn i).val ≠ 0 ∧ 11 ≤ subsetCard (sliceAt 5 T (cFn i)) :=
    fun i => hprop (cFn i) (List.getElem_mem i.isLt)
  have hExPhi : ∀ i : Fin L.length,
      ∃ φ : Fin (2 ^ 5), ∀ d : Fin (2 ^ 5),
        avoidsDir 5 (sliceAt 5 T (cFn i)) d = true → parityDot 5 φ.val d.val = true := fun i => by
    obtain ⟨φ, _, hφ⟩ := clebsch_dichotomy_f2_5 (sliceAt 5 T (cFn i)) (hc_prop i).2
    exact ⟨φ, hφ⟩
  let φFn : Fin L.length → Fin (2 ^ 5) := fun i => Classical.choose (hExPhi i)
  have hφSpec : ∀ i : Fin L.length, ∀ d : Fin (2 ^ 5),
      avoidsDir 5 (sliceAt 5 T (cFn i)) d = true → parityDot 5 (φFn i).val d.val = true :=
    fun i => Classical.choose_spec (hExPhi i)
  apply hadamard_bound_heavy (n := 5) (m := L.length) cFn φFn
  · intro i; exact hφSpec i (cFn i) (hav (cFn i) (hc_prop i).1)
  · intro i j hne
    have hc_ne : cFn i ≠ cFn j := fun heq => hne (Fin.ext (nodup_getElem_inj' hnd i.isLt j.isLt heq))
    rcases ap4Free_avoids_cross hTfree hc_ne with h1 | h2
    · exact Or.inl (hφSpec i ⟨(cFn i).val ^^^ (cFn j).val, Nat.xor_lt_two_pow (cFn i).isLt (cFn j).isLt⟩ h1)
    · exact Or.inr (hφSpec j ⟨(cFn i).val ^^^ (cFn j).val, Nat.xor_lt_two_pow (cFn i).isLt (cFn j).isLt⟩ h2)

private theorem z4Pow5_heavy_at0_le_492 (T : Fin (2 ^ 5 * 2 ^ 5) → Bool)
    (hTfree : (Z4Pow 5).AP4Free T) (hT0_heavy : 17 ≤ subsetCard (sliceAt 5 T ⟨0, by decide⟩)) :
    subsetCard T ≤ 492 := by
  have hTc_av : ∀ c : Fin 32, c.val ≠ 0 → avoidsDir 5 (sliceAt 5 T c) c = true := by
    intro c hc0'
    have hne0 : (⟨0, by decide⟩ : Fin 32) ≠ c := fun h => hc0' (congrArg Fin.val h).symm
    have hcr := ap4Free_avoids_cross hTfree hne0
    have hd_eq : (⟨0 ^^^ c.val, xor_lt32 (by decide) c.isLt⟩ : Fin 32) = c := Fin.ext (Nat.zero_xor c.val)
    rw [hd_eq] at hcr
    rcases hcr with h0 | hc
    · exfalso; have hb := card_le_half_of_avoids (sliceAt 5 T ⟨0, by decide⟩) c h0; omega
    · exact hc
  have hTc_le16 : ∀ c : Fin 32, c.val ≠ 0 → subsetCard (sliceAt 5 T c) ≤ 16 := by
    intro c hc0'; have hb := card_le_half_of_avoids (sliceAt 5 T c) c (hTc_av c hc0'); omega
  let H : Fin 32 → Bool := fun c => decide (c.val ≠ 0 ∧ 11 ≤ subsetCard (sliceAt 5 T c))
  let Hlist := (List.finRange 32).filter H
  have hH_nd : Hlist.Nodup := nodup_filter' _ _ (List.nodup_finRange 32)
  have hH_le25 : Hlist.length ≤ 25 :=
    z4Pow5_heavy_list_le_25 T hTfree Hlist hH_nd
      (fun c hc => of_decide_eq_true (List.mem_filter.mp hc).2) hTc_av
  rw [subsetCard_eq_sumN_slices 5 T]
  let nz := (List.finRange 32).filter (fun c => decide (c.val ≠ 0))
  have hsplit0 := sumN_filter_split (fun c => subsetCard (sliceAt 5 T c)) (fun c => decide (c.val ≠ 0)) (List.finRange 32)
  have hzero_sum : sumN (fun c => subsetCard (sliceAt 5 T c))
      ((List.finRange 32).filter (fun c => !(decide (c.val ≠ 0)))) ≤ 32 := by
    rw [finRange32_zero_filter]; simp only [sumN, Nat.add_zero]
    exact Nat.le_trans (List.length_filter_le _ _) (by simp)
  have hsplitH := sumN_filter_split (fun c => subsetCard (sliceAt 5 T c)) H nz
  have hH_perm : (nz.filter H).Perm Hlist :=
    (List.perm_ext_iff_of_nodup (nodup_filter' _ _ (nodup_filter' _ _ (List.nodup_finRange 32))) hH_nd).mpr fun x => by
      simp only [Hlist, H, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
      exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
  have hH_sum : sumN (fun c => subsetCard (sliceAt 5 T c)) (nz.filter H) ≤ Hlist.length * 16 := by
    rw [sumN_perm _ hH_perm]
    have hle := sumN_le (fun c => subsetCard (sliceAt 5 T c)) (fun _ => 16) Hlist
      (fun c hc => hTc_le16 c (of_decide_eq_true (List.mem_filter.mp hc).2).1)
    rw [sumN_const] at hle; exact hle
  have hrem_len : (nz.filter (fun c => !(H c))).length = 31 - Hlist.length := by
    have hsp := sumN_filter_split (fun _ => 1) H nz
    rw [sumN_const, sumN_const, sumN_const, Nat.mul_one, Nat.mul_one, Nat.mul_one, hH_perm.length_eq] at hsp
    have hnz31 : nz.length = 31 := finRange32_nz_len
    have h1 : nz.length = Hlist.length + (nz.filter (fun c => !(H c))).length := hsp
    omega
  have hrem_sum : sumN (fun c => subsetCard (sliceAt 5 T c)) (nz.filter (fun c => !(H c))) ≤ (31 - Hlist.length) * 10 := by
    have hle := sumN_le (fun c => subsetCard (sliceAt 5 T c)) (fun _ => 10) (nz.filter (fun c => !(H c))) (fun c hc => by
      have h1 := List.mem_filter.mp hc
      have hc0' : c.val ≠ 0 := of_decide_eq_true (List.mem_filter.mp h1.1).2
      apply Classical.byContradiction; intro hgt
      have ht : H c = true := decide_eq_true ⟨hc0', by omega⟩
      have hf := h1.2; rw [ht] at hf; cases hf)
    rw [sumN_const, hrem_len] at hle; exact hle
  change sumN (fun c => subsetCard (sliceAt 5 T c)) (List.finRange 32) ≤ 492
  rw [hsplit0, show (List.finRange 32).filter (fun c => decide (c.val ≠ 0)) = nz from rfl, hsplitH]
  have hcomb := Nat.add_le_add (Nat.add_le_add hH_sum hrem_sum) hzero_sum
  have h492 : Hlist.length * 16 + (31 - Hlist.length) * 10 + 32 ≤ 492 := by omega
  exact Nat.le_trans hcomb h492

private theorem z4Pow5_noHeavy_at0_le_492 (T : Fin (2 ^ 5 * 2 ^ 5) → Bool)
    (hTfree : (Z4Pow 5).AP4Free T)
    (hT_le16 : ∀ c : Fin 32, subsetCard (sliceAt 5 T c) ≤ 16)
    (hT0_ge11 : 11 ≤ subsetCard (sliceAt 5 T ⟨0, by decide⟩)) :
    subsetCard T ≤ 492 := by
  obtain ⟨φ0, hφ0_nz, hφ0_spec⟩ := clebsch_dichotomy_f2_5 (sliceAt 5 T ⟨0, by decide⟩) hT0_ge11
  let b := kerBasis5 φ0
  let L : Fin 16 → Fin 32 := linMap4to5 b.1 b.2.1 b.2.2.1 b.2.2.2
  let LT : Fin 32 → Fin 16 := linMap4to5T b.1 b.2.1 b.2.2.1 b.2.2.2
  have hL_orth : ∀ x : Fin 16, parityDot 5 φ0.val (L x).val = false :=
    fun x => kerBasis5_orth_all φ0 hφ0_nz x
  have hL_inj : ∀ x y : Fin 16, L x = L y → x = y :=
    linMap4to5_inj_of_ker (fun x hx0 => kerBasis5_ker_all φ0 hφ0_nz x hx0)
  have hL_zero : (L ⟨0, by decide⟩).val = 0 := kerBasis5_zero_all φ0
  have hLx_av : ∀ x : Fin 16, x.val ≠ 0 → avoidsDir 5 (sliceAt 5 T (L x)) (L x) = true := by
    intro x hx0
    have hLnz : (L x).val ≠ 0 := by
      intro h0
      have heq : L x = L ⟨0, by decide⟩ := Fin.ext (by rw [h0, hL_zero])
      exact hx0 (congrArg Fin.val (hL_inj x ⟨0, by decide⟩ heq))
    have hne0 : (⟨0, by decide⟩ : Fin 32) ≠ L x := fun h => hLnz (congrArg Fin.val h).symm
    have hcr := ap4Free_avoids_cross hTfree hne0
    have hd_eq : (⟨0 ^^^ (L x).val, xor_lt32 (by decide) (L x).isLt⟩ : Fin 32) = L x := Fin.ext (Nat.zero_xor _)
    rw [hd_eq] at hcr
    rcases hcr with h0av | hLxav
    · exfalso; have h1 := hφ0_spec (L x) h0av; rw [hL_orth x] at h1; cases h1
    · exact hLxav
  let H4 : Fin 16 → Bool := fun x => decide (x.val ≠ 0 ∧ 11 ≤ subsetCard (sliceAt 5 T (L x)))
  have hH4_0 : H4 ⟨0, by decide⟩ = false := by simp [H4]
  have hExPhi4 : ∀ x : Fin 16,
      ∃ φ : Fin 32, H4 x = true →
        ∀ d : Fin 32, avoidsDir 5 (sliceAt 5 T (L x)) d = true → parityDot 5 φ.val d.val = true := by
    intro x
    by_cases hx : H4 x = true
    · obtain ⟨φ, _, hφ⟩ := clebsch_dichotomy_f2_5 (sliceAt 5 T (L x)) (of_decide_eq_true hx).2
      exact ⟨φ, fun _ => hφ⟩
    · exact ⟨⟨0, by decide⟩, fun h => absurd h hx⟩
  let φ5 : Fin 16 → Fin 32 := fun x => Classical.choose (hExPhi4 x)
  have hφ5Spec : ∀ x : Fin 16, H4 x = true →
      ∀ d : Fin 32, avoidsDir 5 (sliceAt 5 T (L x)) d = true → parityDot 5 (φ5 x).val d.val = true :=
    fun x => Classical.choose_spec (hExPhi4 x)
  let φ4 : Fin 16 → Fin 16 := fun x => LT (φ5 x)
  have hH4_le11 : subsetCard H4 ≤ 11 := by
    apply heavy_hyperplane_f2_4_le_11 H4 hH4_0 φ4
    · intro x hx
      dsimp only [φ4, LT]; rw [linMap4to5_adjoint]
      exact hφ5Spec x hx (L x) (hLx_av x (of_decide_eq_true hx).1)
    · intro x1 x2 hx1 hx2 hne ⟨h1, h2⟩
      dsimp only [φ4, LT] at h1 h2; rw [linMap4to5_adjoint] at h1 h2
      have hd1 := hφ5Spec x1 hx1 (L x1) (hLx_av x1 (of_decide_eq_true hx1).1)
      have hd2 := hφ5Spec x2 hx2 (L x2) (hLx_av x2 (of_decide_eq_true hx2).1)
      have hLne : L x1 ≠ L x2 := fun heq => hne (hL_inj x1 x2 heq)
      rcases ap4Free_avoids_cross hTfree hLne with hav1 | hav2
      · have hdot := hφ5Spec x1 hx1 _ hav1
        rw [parityDot_xor_right, hd1, h1] at hdot; cases hdot
      · have hdot := hφ5Spec x2 hx2 _ hav2
        rw [parityDot_xor_right, h2, hd2] at hdot; cases hdot
  let small4 := ((List.finRange 16).filter (fun x => decide (x.val ≠ 0))).filter (fun x => !(H4 x))
  have hsmall4_len : 4 ≤ small4.length := by
    have hsp := sumN_filter_split (fun _ => 1) H4 ((List.finRange 16).filter (fun x => decide (x.val ≠ 0)))
    rw [sumN_const, sumN_const, sumN_const, Nat.mul_one, Nat.mul_one, Nat.mul_one] at hsp
    have hnz15 : ((List.finRange 16).filter (fun x => decide (x.val ≠ 0))).length = 15 := finRange16_nz_len
    have hH4p : (((List.finRange 16).filter (fun x => decide (x.val ≠ 0))).filter H4).Perm ((List.finRange 16).filter H4) :=
      (List.perm_ext_iff_of_nodup (nodup_filter' _ _ (nodup_filter' _ _ (List.nodup_finRange 16)))
        (nodup_filter' _ _ (List.nodup_finRange 16))).mpr fun x => by
        simp only [H4, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
        exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
    have hlenH : (((List.finRange 16).filter (fun x => decide (x.val ≠ 0))).filter H4).length = subsetCard H4 :=
      hH4p.length_eq
    have h1 : 15 = subsetCard H4 + small4.length := by rw [← hnz15, ← hlenH]; exact hsp
    omega
  let small5 := small4.map L
  have hsmall5_nd : small5.Nodup :=
    nodup_map_inj' hL_inj small4 (nodup_filter' _ _ (nodup_filter' _ _ (List.nodup_finRange 16)))
  have hsmall5_le10 : ∀ c ∈ small5, subsetCard (sliceAt 5 T c) ≤ 10 := by
    intro c hc
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
    have h1 := List.mem_filter.mp hx
    have hx0 : x.val ≠ 0 := of_decide_eq_true (List.mem_filter.mp h1.1).2
    apply Classical.byContradiction; intro hgt
    have ht : H4 x = true := decide_eq_true ⟨hx0, by omega⟩
    have hf := h1.2; rw [ht] at hf; cases hf
  rw [subsetCard_eq_sumN_slices 5 T]
  let inSmall : Fin 32 → Bool := fun c => small5.elem c
  change sumN (fun c => subsetCard (sliceAt 5 T c)) (List.finRange 32) ≤ 492
  rw [sumN_filter_split _ inSmall (List.finRange 32)]
  have hS_perm : ((List.finRange 32).filter inSmall).Perm small5 :=
    (List.perm_ext_iff_of_nodup (nodup_filter' _ _ (List.nodup_finRange 32)) hsmall5_nd).mpr fun c => by
      simp only [inSmall, List.mem_filter, List.mem_finRange, true_and]
      exact ⟨List.mem_of_elem_eq_true, List.elem_eq_true_of_mem⟩
  have hS_sum : sumN (fun c => subsetCard (sliceAt 5 T c)) ((List.finRange 32).filter inSmall) ≤ small5.length * 10 := by
    rw [sumN_perm _ hS_perm]
    have hle := sumN_le (fun c => subsetCard (sliceAt 5 T c)) (fun _ => 10) small5 hsmall5_le10
    rw [sumN_const] at hle; exact hle
  have hR_len : ((List.finRange 32).filter (fun c => !(inSmall c))).length = 32 - small5.length := by
    have hsp := sumN_filter_split (fun _ => 1) inSmall (List.finRange 32)
    rw [sumN_const, sumN_const, sumN_const, List.length_finRange, Nat.mul_one, Nat.mul_one, Nat.mul_one, hS_perm.length_eq] at hsp
    omega
  have hR_sum : sumN (fun c => subsetCard (sliceAt 5 T c))
      ((List.finRange 32).filter (fun c => !(inSmall c))) ≤ (32 - small5.length) * 16 := by
    have hle := sumN_le (fun c => subsetCard (sliceAt 5 T c)) (fun _ => 16)
      ((List.finRange 32).filter (fun c => !(inSmall c))) (fun c _ => hT_le16 c)
    rw [sumN_const, hR_len] at hle; exact hle
  have hsmall5_len : small5.length = small4.length := List.length_map _
  have hsmall5_le32 : small5.length ≤ 32 := by
    have hle := hsmall5_nd.length_le_of_subset (l₂ := List.finRange 32) (fun _ _ => List.mem_finRange _)
    simpa using hle
  have htot := Nat.add_le_add hS_sum hR_sum
  have h492 : small5.length * 10 + (32 - small5.length) * 16 ≤ 492 := by omega
  exact Nat.le_trans htot h492

/-- **Strict Sub-Half-Density Theorem at `n = 5` (`upper_Z4Pow5_492`)**:
    `α_4((Z/4Z)^5) ≤ 492 < 512 = 4^5 / 2`!
    Beats the prior `518` upper bound by `26` elements and breaks half-density by `20` elements
    with ZERO new SAT solving (combining `clebsch_dichotomy_f2_5`, `hadamard_bound_heavy`, and
    4D kernel restriction to `heavy_hyperplane_f2_4_le_11`)! -/
theorem upper_Z4Pow5_492 : (Z4Pow 5).UpperBound 492 := by
  intro S hfree
  by_cases hheavy : ∃ c0 : Fin 32, 17 ≤ subsetCard (sliceAt 5 S c0)
  · obtain ⟨c0, hc0⟩ := hheavy
    let e0 := z4Pack' 5 c0.val 0 c0.isLt (by decide)
    let T : Fin (2 ^ 5 * 2 ^ 5) → Bool := fun x => S ((Z4Pow 5).mul e0 x)
    have ⟨hTfree, hTcard⟩ := z4Pow_leftMul_pres' e0 hfree
    rw [← hTcard]
    have hT0_heavy : 17 ≤ subsetCard (sliceAt 5 T ⟨0, by decide⟩) := by
      have hsame : sliceAt 5 T ⟨0, by decide⟩ = sliceAt 5 S c0 := by
        funext v; simp only [sliceAt_eq', T, e0]
        rw [z4Pow_mul_pack']; congr 1
        apply z4Pack'_ext
        · exact Nat.xor_zero _
        · rw [Nat.zero_xor, Nat.and_zero, Nat.xor_zero]
      rw [hsame]; exact hc0
    exact z4Pow5_heavy_at0_le_492 T hTfree hT0_heavy
  · have hall_le16 : ∀ c : Fin 32, subsetCard (sliceAt 5 S c) ≤ 16 := by
      intro c; apply Classical.byContradiction; intro hgt; exact hheavy ⟨c, by omega⟩
    by_cases hex11 : ∃ c0 : Fin 32, 11 ≤ subsetCard (sliceAt 5 S c0)
    · obtain ⟨c0, hc0⟩ := hex11
      let e0 := z4Pack' 5 c0.val 0 c0.isLt (by decide)
      let T : Fin (2 ^ 5 * 2 ^ 5) → Bool := fun x => S ((Z4Pow 5).mul e0 x)
      have ⟨hTfree, hTcard⟩ := z4Pow_leftMul_pres' e0 hfree
      rw [← hTcard]
      have hT_le16 : ∀ c : Fin 32, subsetCard (sliceAt 5 T c) ≤ 16 := by
        intro c
        let shift : Nat := c0.val &&& c.val
        have hshift_lt : shift < 32 := Nat.lt_of_le_of_lt Nat.and_le_left c0.isLt
        let trS : Fin 32 → Fin 32 := fun v => ⟨v.val ^^^ shift, xor_lt32 v.isLt hshift_lt⟩
        have htr_inj : ∀ x y : Fin 32, trS x = trS y → x = y := fun x y h =>
          Fin.ext (by
            have hv : x.val ^^^ shift = y.val ^^^ shift := congrArg Fin.val h
            have := congrArg (fun t => t ^^^ shift) hv
            simp only [xor_invol_right'] at this; exact this)
        have htr_perm : ((List.finRange 32).map trS).Perm (List.finRange 32) := by
          have hnd := nodup_map_inj' htr_inj (List.finRange 32) (List.nodup_finRange 32)
          rw [List.perm_ext_iff_of_nodup hnd (List.nodup_finRange 32)]
          intro y; constructor
          · intro _; exact List.mem_finRange y
          · intro _
            refine List.mem_map.mpr ⟨⟨y.val ^^^ shift, xor_lt32 y.isLt hshift_lt⟩, List.mem_finRange _, ?_⟩
            exact Fin.ext (xor_invol_right' y.val shift)
        have hsame_card : subsetCard (sliceAt 5 T c) =
            subsetCard (sliceAt 5 S ⟨c0.val ^^^ c.val, xor_lt32 c0.isLt c.isLt⟩) := by
          have hp := (htr_perm.filter (sliceAt 5 S ⟨c0.val ^^^ c.val, xor_lt32 c0.isLt c.isLt⟩)).length_eq
          rw [List.filter_map, List.length_map] at hp
          have hcomp : ((sliceAt 5 S ⟨c0.val ^^^ c.val, xor_lt32 c0.isLt c.isLt⟩) ∘ trS) = sliceAt 5 T c := by
            funext v; simp only [Function.comp, trS, sliceAt_eq', T, e0]
            rw [z4Pow_mul_pack']; congr 1
            apply z4Pack'_ext
            · rfl
            · rw [Nat.zero_xor]
          rw [hcomp] at hp; exact hp
        rw [hsame_card]; exact hall_le16 _
      have hT0_ge11 : 11 ≤ subsetCard (sliceAt 5 T ⟨0, by decide⟩) := by
        have hsame : sliceAt 5 T ⟨0, by decide⟩ = sliceAt 5 S c0 := by
          funext v; simp only [sliceAt_eq', T, e0]
          rw [z4Pow_mul_pack']; congr 1
          apply z4Pack'_ext
          · exact Nat.xor_zero _
          · rw [Nat.zero_xor, Nat.and_zero, Nat.xor_zero]
        rw [hsame]; exact hc0
      exact z4Pow5_noHeavy_at0_le_492 T hTfree hT_le16 hT0_ge11
    · rw [subsetCard_eq_sumN_slices 5 S]
      have hle := sumN_le (fun c => subsetCard (sliceAt 5 S c)) (fun _ => 10) (List.finRange (2 ^ 5))
        (fun c _ => by
          apply Classical.byContradiction; intro hgt; exact hex11 ⟨c, by omega⟩)
      rw [sumN_const, List.length_finRange] at hle
      omega

/-! ## Section 5. Master Complete Zero-Gap All-`n` Phase Transition Theorem -/

/-- **COMPLETE ZERO-GAP ALL-`n` PHASE TRANSITION OF `α_4((Z/4Z)^n)`**:
    For EVERY positive integer `n ≥ 1`, with ZERO GAP:
    - **Regime I (`n ∈ {1, 2, 3}`, Super-Half-Density):**
      `α_4(Z_4^1) = 3 > 2`, `α_4(Z_4^2) = 10 > 8`, `α_4(Z_4^3) = 36 > 32`.
    - **Regime II (`n = 4`, Exact Critical Half-Density & Balanced Rigidity):**
      `α_4(Z_4^4) = 128 = 4^4 / 2`, every heavy-fiber set satisfies `|S| ≤ 124`,
      and EVERY 128-element extremal set has exact size `8` in every one of the 16 fibers.
    - **Regime III (`∀ n ≥ 5`, Strict Sub-Half-Density with Exponential Collapse for `n ≥ 6`):**
      - `n = 5`: `α_4(Z_4^5) ≤ 492 < 512 = 4^5 / 2`.
      - `∀ n ≥ 6`: `α_4(Z_4^n) ≤ 2^(2n-1) - (3 * 2^(n-1) - 2n^2 - 2) < 4^n / 2`. -/
theorem z4Pow_complete_zero_gap_phase_transition :
    (Z4.ExactMax 3 ∧ Z4xZ4.ExactMax 10 ∧ Z4xZ4xZ4.ExactMax 36) ∧
    ((Z4Pow 4).ExactMax 128 ∧
     (∀ S, (Z4Pow 4).AP4Free S → subsetCard S = 128 → ∀ c : Fin 16, subsetCard (sliceAt 4 S c) = 8)) ∧
    ((Z4Pow 5).UpperBound 492) ∧
    (∀ n : Nat, 6 ≤ n → ∀ S : Fin (2 ^ n * 2 ^ n) → Bool, (Z4Pow n).AP4Free S →
      subsetCard S + (3 * 2 ^ (n - 1) - 2 * n * n - 2) ≤ 2 ^ (2 * n - 1) ∧
      subsetCard S < 2 ^ (2 * n - 1)) ∧
    (∀ n : Nat, 5 ≤ n → ∀ S : Fin (2 ^ n * 2 ^ n) → Bool, (Z4Pow n).AP4Free S →
      subsetCard S < 2 ^ (2 * n - 1)) := by
  refine ⟨⟨exact_Z4, exact_Z4xZ4, exact_Z4xZ4xZ4⟩,
          ⟨exact_Z4Pow4_128, fun _ hf hc => z4Pow4_extremal_balanced hf hc⟩,
          upper_Z4Pow5_492,
          fun _ hn S hf => z4Pow_exponential_subhalf_ge_6 hn S hf,
          ?_⟩
  intro n hn S hf
  by_cases h5 : n = 5
  · subst h5
    have h492 := upper_Z4Pow5_492 S hf
    exact Nat.lt_of_le_of_lt h492 (by decide)
  · exact (z4Pow_exponential_subhalf_ge_6 (by omega) S hf).2

end Z4PowZeroGapPhaseTransition
