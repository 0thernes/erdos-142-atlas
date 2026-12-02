import SheraliAdams1

/-!
# First PSD Lift (`SA_1^+`) Structural Theory (for P1 Theorem 5.11)

Zero-Mathlib Lean 4.35.0 proofs of the structural components of P1 Theorem 5.11:
1. Integer Cauchy-Schwarz: `(∑_{i < n} f i)^2 ≤ n * ∑_{i < n} (f i)^2`.
2. Rank-1 integral PSD feasibility (`integral_psd_feasible`): every 3-AP-free binary
   indicator on `[0, N)` yields a `SA_1^+`-feasible point.
3. Odd-modulus repeated-residue PSD feasibility (`mod_odd_psd_feasible`): for every
   odd `q ≥ 7` and `N ≤ 2 * q`, reducing modulo `q` with `u = (q + 1) / (2 * q)` is
   `SA_1^+`-feasible, giving:
   - `q = 7`: `SA_1^+(N) ≥ 4N/7` for every `N ≤ 14` (equality for `N = 7, 9, 11, 12, 13, 14`),
   - `q = 9`: `SA_1^+(15) ≥ 25/3`.
4. Exact integer Sum-of-Squares (SOS) PSD feasibility (`sos_psd_feasible`): certifies
   the rational PSD witnesses at `N = 8` (`60/13`) and `N = 10` (`166/29`).
5. Uniform Dash-refined PSD witness (`uniform_psd_lower`): `SA_1^+(N) ≥ (N + 1) / 2`
   for every `N ≥ 7`.
6. All-size window upper bound (`psd_window_upper`): for every `N ≥ 1`, `L ≥ 1`, and
   every `SA_1^+`-feasible point `(D, X, Y)`,
   `2 * L * sumX N X ≤ (N + L - 1) * (L + 1) * D`.
-/

namespace PSDSeparation

open SheraliAdams1

/-! ### Bilinear sum and integer Cauchy-Schwarz -/

theorem sumRange_mul_right (N : Nat) (f : Nat → Int) (c : Int) :
    sumRange N (fun i => f i * c) = sumRange N f * c := by
  induction N with
  | zero => simp [sumRange]
  | succ n ih =>
    rw [sumRange_succ, sumRange_succ, ih, Int.add_mul]

theorem sumRange_mul_sumRange (M N : Nat) (a b : Nat → Int) :
    sumRange M (fun i => sumRange N (fun j => a i * b j)) = sumRange M a * sumRange N b := by
  have h : ∀ i, i < M → sumRange N (fun j => a i * b j) = a i * sumRange N b :=
    fun i _ => sumRange_mul_left N (a i) b
  rw [sumRange_congr h, sumRange_mul_right]

theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases Int.le_total 0 x with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have h1 : 0 ≤ -x := by omega
    have h2 : (-x) * (-x) = x * x := by rw [Int.neg_mul_neg]
    rw [← h2]
    exact Int.mul_nonneg h1 h1

/-- Integer Cauchy-Schwarz: `(∑_{i < n} f i)^2 ≤ n * ∑_{i < n} (f i)^2`.
    Proved directly from `∑_{i, j < n} (f i - f j)^2 = 2 n ∑ (f i)^2 - 2 (∑ f i)^2 ≥ 0`. -/
theorem cauchy_schwarz_int (n : Nat) (f : Nat → Int) :
    sumRange n f * sumRange n f ≤ (n : Int) * sumRange n (fun i => f i * f i) := by
  have hnonneg : 0 ≤ sumRange n (fun i => sumRange n (fun j => (f i - f j) * (f i - f j))) :=
    sumRange_nonneg (fun i _ => sumRange_nonneg (fun j _ => sq_nonneg (f i - f j)))
  have hexpand : ∀ i j, (f i - f j) * (f i - f j) =
      f i * f i + f j * f j + (-(2 * (f i * f j))) := by
    intro i j
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm (f j) (f i)]
    omega
  have hinner : ∀ i, i < n →
      sumRange n (fun j => (f i - f j) * (f i - f j)) =
      (n : Int) * (f i * f i) + sumRange n (fun j => f j * f j) - 2 * f i * sumRange n f := by
    intro i _
    rw [sumRange_congr (fun j _ => hexpand i j), sumRange_add_fn, sumRange_add_fn, sumRange_const]
    have hneg : sumRange n (fun j => -(2 * (f i * f j))) = -(2 * f i * sumRange n f) := by
      have h1 : ∀ j, j < n → -(2 * (f i * f j)) = (-(2 * f i)) * f j := by
        intro j _
        rw [Int.neg_mul, Int.mul_assoc]
      rw [sumRange_congr h1, sumRange_mul_left, Int.neg_mul]
    rw [hneg]
    omega
  rw [sumRange_congr hinner] at hnonneg
  have houter : sumRange n (fun i =>
      (n : Int) * (f i * f i) + sumRange n (fun j => f j * f j) - 2 * f i * sumRange n f) =
      2 * ((n : Int) * sumRange n (fun i => f i * f i)) - 2 * (sumRange n f * sumRange n f) := by
    have h1 : ∀ i, i < n →
        (n : Int) * (f i * f i) + sumRange n (fun j => f j * f j) - 2 * f i * sumRange n f =
        ((n : Int) * (f i * f i) + sumRange n (fun j => f j * f j)) + (-(2 * sumRange n f) * f i) := by
      intro i _
      have hcomm : 2 * f i * sumRange n f = 2 * sumRange n f * f i := by ac_rfl
      rw [Int.neg_mul, hcomm]
      omega
    rw [sumRange_congr h1, sumRange_add_fn, sumRange_add_fn,
      sumRange_mul_left, sumRange_const, sumRange_mul_left, Int.neg_mul, Int.mul_assoc]
    omega
  rw [houter] at hnonneg
  omega

/-- Partition a sum over `[0, N)` by residue class modulo `q > 0`. -/
theorem sumRange_mod_partition {q : Nat} (hq : 0 < q) (N : Nat) (f : Nat → Int) :
    sumRange q (fun r => sumRange N (fun i => if i % q = r then f i else 0)) =
    sumRange N f := by
  rw [sumRange_swap]
  apply sumRange_congr
  intro i _
  have hlt : i % q < q := Nat.mod_lt i hq
  have hcongr : ∀ r, r < q → (if i % q = r then f i else 0) = if r = i % q then f i else 0 := by
    intro r _
    by_cases h : i % q = r
    · subst h; simp
    · have h' : r ≠ i % q := fun hc => h hc.symm
      simp [h, h']
  rw [sumRange_congr hcongr, sumRange_single hlt (fun _ => f i)]

/-! ### 1. Rank-1 integral PSD witnesses -/

/-- Decidable check that a Boolean indicator `p` on `[0, N)` avoids 3-APs. -/
def is3APFreeBool (N : Nat) (p : Nat → Bool) : Bool :=
  (List.range N).all (fun a =>
    (List.range N).all (fun d =>
      if 0 < d ∧ a + 2 * d < N then
        !(p a && p (a + d) && p (a + 2 * d))
      else true))

/-- Every 3-AP-free binary indicator on `[0, N)` induces a rank-1 `SA_1^+`-feasible point. -/
theorem integral_psd_feasible {N : Nat} {p : Nat → Bool}
    (hfree : is3APFreeBool N p = true) :
    SA1PSDFeasible N 1
      (fun i => if p i then 1 else 0)
      (fun i j => if p i && p j then 1 else 0) := by
  have hnoap : ∀ a d, 0 < d → a + 2 * d < N → ¬ (p a = true ∧ p (a + d) = true ∧ p (a + 2 * d) = true) := by
    unfold is3APFreeBool at hfree
    simp only [List.all_eq_true, List.mem_range] at hfree
    intro a d hd hlt ⟨h1, h2, h3⟩
    have := hfree a (by omega) d (by omega)
    simp only [hd, hlt, and_self, ↓reduceIte, h1, h2, h3, Bool.and_self, Bool.not_true] at this
    cases this
  let X : Nat → Int := fun i => if p i then 1 else 0
  let Y : Nat → Nat → Int := fun i j => if p i && p j then 1 else 0
  refine ⟨?_, ?_⟩
  · refine
      { D_pos := by decide
        symm := fun i j _ _ => by simp only [Bool.and_comm]
        diag := fun i _ => by simp only [Bool.and_self]
        loS := fun i _ => by cases p i <;> decide
        hiS := fun i _ => by cases p i <;> decide
        loP := fun i j _ _ => by cases p i <;> cases p j <;> decide
        pi := fun i j _ _ => by cases p i <;> cases p j <;> decide
        pj := fun i j _ _ => by cases p i <;> cases p j <;> decide
        pc := fun i j _ _ => by cases p i <;> cases p j <;> decide
        edge := fun a d hd hlt => by
          have h := hnoap a d hd hlt
          cases h1 : p a <;> cases h2 : p (a + d) <;> cases h3 : p (a + 2 * d) <;> simp_all
        xLift := fun a d j hd hlt _ => by
          have h := hnoap a d hd hlt
          cases h1 : p a <;> cases h2 : p (a + d) <;> cases h3 : p (a + 2 * d) <;>
            cases h4 : p j <;> simp_all
        cLift := fun a d j hd hlt _ => by
          have h := hnoap a d hd hlt
          cases h1 : p a <;> cases h2 : p (a + d) <;> cases h3 : p (a + 2 * d) <;>
            cases h4 : p j <;> simp_all }
  · intro v0 v
    unfold quadForm
    have hprod : ∀ i j, v i * v j * Y i j = (v i * X i) * (v j * X j) := by
      intro i j
      dsimp only [X, Y]
      cases p i <;> cases p j <;> simp
    have hdouble :
        sumRange N (fun i => sumRange N (fun j => v i * v j * Y i j)) =
        sumRange N (fun i => v i * X i) * sumRange N (fun i => v i * X i) := by
      rw [sumRange_congr (fun i _ => sumRange_congr (fun j _ => hprod i j))]
      exact sumRange_mul_sumRange N N (fun i => v i * X i) (fun j => v j * X j)
    rw [hdouble]
    let S := sumRange N (fun i => v i * X i)
    have hsq : ((1 : Nat) : Int) * v0 * v0 + 2 * v0 * S + S * S = (v0 + S) * (v0 + S) := by
      have h1 : ((1 : Nat) : Int) * v0 * v0 = v0 * v0 := by change (1 : Int) * v0 * v0 = v0 * v0; rw [Int.one_mul]
      have h2 : 2 * v0 * S = 2 * (v0 * S) := Int.mul_assoc 2 v0 S
      rw [h1, h2, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm S v0]
      omega
    change ((1 : Nat) : Int) * v0 * v0 + 2 * v0 * S + S * S ≥ 0
    rw [hsq]
    exact sq_nonneg (v0 + S)

/-! ### 2. Odd-modulus repeated-residue PSD witnesses (`q = 7` for `N ≤ 14`, `q = 9` for `N = 15`) -/

private theorem mod_add_ne {q x y : Nat} (hx : x < q) (hy0 : 0 < y) (hyq : y < q) :
    x ≠ (x + y) % q := by
  by_cases hlt : x + y < q
  · rw [Nat.mod_eq_of_lt hlt]; omega
  · have hsub : (x + y) % q = x + y - q := by
      have : x + y = q + (x + y - q) := by omega
      conv => lhs; rw [this]
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [hsub]; omega

private theorem odd_mod_distinct {q a d : Nat} (hq : q % 2 = 1) (hd0 : 0 < d) (hdq : d < q) :
    a % q ≠ (a + d) % q ∧ (a + d) % q ≠ (a + 2 * d) % q ∧ a % q ≠ (a + 2 * d) % q := by
  have h1 : a % q ≠ (a + d) % q := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt hdq]
    exact mod_add_ne (Nat.mod_lt a (by omega)) hd0 hdq
  have h2 : (a + d) % q ≠ (a + 2 * d) % q := by
    have : a + 2 * d = (a + d) + d := by omega
    rw [this, Nat.add_mod (a + d) d q, Nat.mod_eq_of_lt hdq]
    exact mod_add_ne (Nat.mod_lt (a + d) (by omega)) hd0 hdq
  have h3 : a % q ≠ (a + 2 * d) % q := by
    rw [Nat.add_mod]
    have h2d_pos : 0 < (2 * d) % q := by
      by_cases hlt : 2 * d < q
      · rw [Nat.mod_eq_of_lt hlt]; omega
      · have hsub : (2 * d) % q = 2 * d - q := by
          have : 2 * d = q + (2 * d - q) := by omega
          conv => lhs; rw [this]
          rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [hsub]; omega
    exact mod_add_ne (Nat.mod_lt a (by omega)) h2d_pos (Nat.mod_lt (2 * d) (by omega))
  exact ⟨h1, h2, h3⟩

/-- **General Odd-Modulus Modular PSD Construction.**
    For any odd `q ≥ 7` and `N ≤ 2 * q`, reducing sites mod `q` with
    `x_i = (q + 1) / (2q)` and `Y_{ij} = x_i` if `i ≡ j (mod q)` else `x_i / 2`
    is `SA_1^+`-feasible, attaining `N · (q + 1) / (2q)`.
    - `q = 7, N ≤ 14`: attains `4N/7` (matching `SA_1(N)` on `N = 7, 9, 11, 12, 13, 14`).
    - `q = 9, N = 15`: attains `25/3` (lower half of Theorem 5.11's 15-site bracket). -/
theorem mod_odd_psd_feasible {q N : Nat} (hq7 : 7 ≤ q) (hodd : q % 2 = 1) (hN : N ≤ 2 * q) :
    SA1PSDFeasible N (2 * q)
      (fun _ => (q + 1 : Int))
      (fun i j => if i % q = j % q then (q + 1 : Int) else ((q + 1) / 2 : Nat)) := by
  let h : Nat := (q + 1) / 2
  have hq_eq : q = 2 * h - 1 := by dsimp [h]; omega
  have h2h : (q + 1 : Int) = 2 * (h : Int) := by dsimp [h]; omega
  let X : Nat → Int := fun _ => (q + 1 : Int)
  let Y : Nat → Nat → Int := fun i j => if i % q = j % q then (q + 1 : Int) else (h : Int)
  have hqpos : 0 < q := by omega
  refine ⟨?_, ?_⟩
  · refine
      { D_pos := by omega
        symm := fun i j _ _ => by by_cases hc : i % q = j % q <;> simp [hc, eq_comm]
        diag := fun i _ => by simp
        loS := fun _ _ => by omega
        hiS := fun _ _ => by omega
        loP := fun i j _ _ => by split <;> omega
        pi := fun i j _ _ => by split <;> omega
        pj := fun i j _ _ => by split <;> omega
        pc := fun i j _ _ => by split <;> omega
        edge := fun _ _ _ _ => by omega
        xLift := fun a d j hd hlt _ => by
          have hdq : d < q := by omega
          have ⟨h12, h23, h13⟩ := odd_mod_distinct (a := a) hodd hd hdq
          by_cases c1 : a % q = j % q
          · have c2 : (a + d) % q ≠ j % q := fun hc => h12 (c1.trans hc.symm)
            have c3 : (a + 2 * d) % q ≠ j % q := fun hc => h13 (c1.trans hc.symm)
            simp [c1, c2, c3]; omega
          · by_cases c2 : (a + d) % q = j % q
            · have c3 : (a + 2 * d) % q ≠ j % q := fun hc => h23 (c2.trans hc.symm)
              simp [c1, c2, c3]; omega
            · by_cases c3 : (a + 2 * d) % q = j % q
              · simp [c1, c2, c3]; omega
              · simp [c1, c2, c3]; omega
        cLift := fun a d j hd hlt _ => by
          have hdq : d < q := by omega
          have ⟨h12, h23, h13⟩ := odd_mod_distinct (a := a) hodd hd hdq
          by_cases c1 : a % q = j % q
          · have c2 : (a + d) % q ≠ j % q := fun hc => h12 (c1.trans hc.symm)
            have c3 : (a + 2 * d) % q ≠ j % q := fun hc => h13 (c1.trans hc.symm)
            simp [c1, c2, c3]; omega
          · by_cases c2 : (a + d) % q = j % q
            · have c3 : (a + 2 * d) % q ≠ j % q := fun hc => h23 (c2.trans hc.symm)
              simp [c1, c2, c3]; omega
            · by_cases c3 : (a + 2 * d) % q = j % q
              · simp [c1, c2, c3]; omega
              · simp [c1, c2, c3]; omega }
  · intro v0 v
    unfold quadForm
    let s : Nat → Int := fun r => sumRange N (fun i => if i % q = r then v i else 0)
    let S : Int := sumRange N v
    have hs_sum : sumRange q s = S := sumRange_mod_partition hqpos N v
    have hlin_sum : sumRange N (fun i => v i * X i) = 2 * (h : Int) * S := by
      have h1 : ∀ i, i < N → v i * X i = (2 * (h : Int)) * v i := by
        intro i _; dsimp only [X]; rw [h2h, Int.mul_comm]
      rw [sumRange_congr h1, sumRange_mul_left]
    have hsplitY : ∀ i j, v i * v j * Y i j =
        (h : Int) * (v i * v j) + (h : Int) * (if i % q = j % q then v i * v j else 0) := by
      intro i j
      dsimp only [Y]
      by_cases hc : i % q = j % q
      · simp only [hc, ↓reduceIte]
        rw [h2h, Int.mul_comm (v i * v j) (2 * (h : Int)), Int.mul_assoc]
        omega
      · simp only [hc, ↓reduceIte]
        rw [Int.mul_zero, Int.add_zero, Int.mul_comm]
    have hres_sq :
        sumRange N (fun i => sumRange N (fun j => if i % q = j % q then v i * v j else 0)) =
        sumRange q (fun r => s r * s r) := by
      have h1 : ∀ r, r < q →
          s r * s r =
          sumRange N (fun i => sumRange N (fun j =>
            if i % q = r then (if j % q = r then v i * v j else 0) else 0)) := by
        intro r _
        rw [← sumRange_mul_sumRange]
        apply sumRange_congr; intro i _
        apply sumRange_congr; intro j _
        by_cases hi : i % q = r <;> by_cases hj : j % q = r <;> simp [hi, hj]
      symm
      rw [sumRange_congr h1, sumRange_swap]
      apply sumRange_congr; intro i _
      rw [sumRange_swap]
      apply sumRange_congr; intro j _
      have hiq : i % q < q := Nat.mod_lt i hqpos
      have hpt : ∀ r, r < q →
          (if i % q = r then (if j % q = r then v i * v j else 0) else 0) =
          if r = i % q then (if i % q = j % q then v i * v j else 0) else 0 := by
        intro r _
        by_cases hr : r = i % q
        · subst hr
          by_cases hj : i % q = j % q <;> simp [hj, eq_comm]
        · have hr' : i % q ≠ r := fun hc => hr hc.symm
          simp [hr, hr']
      rw [sumRange_congr hpt, sumRange_single hiq]
    have hquad_sum :
        sumRange N (fun i => sumRange N (fun j => v i * v j * Y i j)) =
        (h : Int) * (S * S) + (h : Int) * sumRange q (fun r => s r * s r) := by
      have h1 : ∀ i, i < N →
          sumRange N (fun j => v i * v j * Y i j) =
          (h : Int) * sumRange N (fun j => v i * v j) +
          (h : Int) * sumRange N (fun j => if i % q = j % q then v i * v j else 0) := by
        intro i _
        rw [sumRange_congr (fun j _ => hsplitY i j), sumRange_add_fn]
        congr 1
        · exact sumRange_mul_left N (h : Int) (fun j => v i * v j)
        · exact sumRange_mul_left N (h : Int) (fun j => if i % q = j % q then v i * v j else 0)
      rw [sumRange_congr h1, sumRange_add_fn]
      rw [sumRange_mul_left, sumRange_mul_left, sumRange_mul_sumRange, hres_sq]
    rw [hlin_sum, hquad_sum]
    have hcs : S * S ≤ (q : Int) * sumRange q (fun r => s r * s r) := by
      rw [← hs_sum]
      exact cauchy_schwarz_int q s
    have hmul_cs : (h : Int) * (S * S) ≤ (h : Int) * ((q : Int) * sumRange q (fun r => s r * s r)) :=
      Int.mul_le_mul_of_nonneg_left hcs (by omega)
    have hsq0 : 0 ≤ ((q : Int) * v0 + (h : Int) * S) * ((q : Int) * v0 + (h : Int) * S) :=
      sq_nonneg _
    have hident :
        (q : Int) * (((2 * q : Nat) : Int) * v0 * v0 + 2 * v0 * (2 * (h : Int) * S) +
          ((h : Int) * (S * S) + (h : Int) * sumRange q (fun r => s r * s r))) =
        2 * (((q : Int) * v0 + (h : Int) * S) * ((q : Int) * v0 + (h : Int) * S)) +
        ((h : Int) * ((q : Int) * sumRange q (fun r => s r * s r)) - (h : Int) * (S * S)) := by
      have hcast : ((2 * q : Nat) : Int) = 2 * (q : Int) := by omega
      have hqh : (q : Int) = 2 * (h : Int) - 1 := by omega
      rw [hcast]
      have e1 : ((q : Int) * v0 + (h : Int) * S) * ((q : Int) * v0 + (h : Int) * S) =
          (q : Int) * (q : Int) * (v0 * v0) + 2 * ((q : Int) * (h : Int) * (v0 * S)) +
          (h : Int) * (h : Int) * (S * S) := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add]
        have a1 : (q : Int) * v0 * ((q : Int) * v0) = (q : Int) * (q : Int) * (v0 * v0) := by ac_rfl
        have a2 : (q : Int) * v0 * ((h : Int) * S) = (q : Int) * (h : Int) * (v0 * S) := by ac_rfl
        have a3 : (h : Int) * S * ((q : Int) * v0) = (q : Int) * (h : Int) * (v0 * S) := by ac_rfl
        have a4 : (h : Int) * S * ((h : Int) * S) = (h : Int) * (h : Int) * (S * S) := by ac_rfl
        rw [a1, a2, a3, a4]
        omega
      rw [e1, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
      have b1 : (q : Int) * (2 * (q : Int) * v0 * v0) = 2 * ((q : Int) * (q : Int) * (v0 * v0)) := by ac_rfl
      have b2 : (q : Int) * (2 * v0 * (2 * (h : Int) * S)) = 2 * (2 * ((q : Int) * (h : Int) * (v0 * S))) := by ac_rfl
      have b3 : (q : Int) * ((h : Int) * (S * S)) =
          2 * ((h : Int) * (h : Int) * (S * S)) - (h : Int) * (S * S) := by
        rw [hqh, Int.sub_mul, Int.one_mul]
        have : 2 * (h : Int) * ((h : Int) * (S * S)) = 2 * ((h : Int) * (h : Int) * (S * S)) := by ac_rfl
        omega
      have b4 : (q : Int) * ((h : Int) * sumRange q (fun r => s r * s r)) =
          (h : Int) * ((q : Int) * sumRange q (fun r => s r * s r)) := by ac_rfl
      rw [b1, b2, b3, b4]
      omega
    have hprod_nn : 0 ≤ (q : Int) * (((2 * q : Nat) : Int) * v0 * v0 +
        2 * v0 * (2 * (h : Int) * S) +
        ((h : Int) * (S * S) + (h : Int) * sumRange q (fun r => s r * s r))) := by
      rw [hident]; omega
    by_cases hlt : 0 ≤ ((2 * q : Nat) : Int) * v0 * v0 + 2 * v0 * (2 * (h : Int) * S) +
        ((h : Int) * (S * S) + (h : Int) * sumRange q (fun r => s r * s r))
    · exact hlt
    · exfalso
      have hneg : ((2 * q : Nat) : Int) * v0 * v0 + 2 * v0 * (2 * (h : Int) * S) +
          ((h : Int) * (S * S) + (h : Int) * sumRange q (fun r => s r * s r)) ≤ -1 := by omega
      have hmul := Int.mul_le_mul_of_nonneg_left hneg (show (0 : Int) ≤ (q : Int) by omega)
      omega

/-! ### 3. Exact integer Sum-of-Squares (SOS) PSD witness verifier -/

/-- Entry `(r, c)` (`0 ≤ r, c ≤ N`) of the integer-scaled moment matrix `D · M`. -/
def momentEntry (N D : Nat) (v : List Int) (r c : Nat) : Int :=
  if r = 0 ∧ c = 0 then (D : Int)
  else if r = 0 then vecX v (c - 1)
  else if c = 0 then vecX v (r - 1)
  else vecY N v (r - 1) (c - 1)

/-- Evaluate `∑_{(a, w) ∈ factors} a * w[r] * w[c]`. -/
def sosEntry (factors : List (Int × List Int)) (r c : Nat) : Int :=
  factors.foldl (fun acc fw => acc + fw.1 * fw.2.getD r 0 * fw.2.getD c 0) 0

/-- Decidable check that `scaleK > 0`, every `a ≥ 0`, and
    `scaleK * (D · M)[r, c] = sosEntry factors r c` for all `0 ≤ r, c ≤ N`. -/
def checkSOS (N D : Nat) (v : List Int) (scaleK : Int)
    (factors : List (Int × List Int)) : Bool :=
  decide (0 < scaleK) &&
  factors.all (fun fw => decide (0 ≤ fw.1)) &&
  (List.range (N + 1)).all (fun r =>
    (List.range (N + 1)).all (fun c =>
      decide (scaleK * momentEntry N D v r c = sosEntry factors r c)))

private theorem foldl_add_shift_sos {α : Type} (f : α → Int) (l : List α) (init : Int) :
    l.foldl (fun acc x => acc + f x) init = init + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons]
    rw [ih (init + f a), ih (0 + f a)]
    omega

private theorem sos_quad_eq (N : Nat) (factors : List (Int × List Int))
    (u : Nat → Int) :
    sumRange (N + 1) (fun r => sumRange (N + 1) (fun c => u r * u c * sosEntry factors r c)) =
    factors.foldl (fun acc fw =>
      let lin := sumRange (N + 1) (fun r => u r * fw.2.getD r 0)
      acc + fw.1 * (lin * lin)) 0 := by
  induction factors with
  | nil =>
    unfold sosEntry
    simp only [List.foldl_nil, Int.mul_zero]
    rw [sumRange_congr (g := fun _ => 0) (fun _ _ => by
      rw [sumRange_congr (g := fun _ => 0) (fun _ _ => rfl), sumRange_const]; rfl), sumRange_const]
    rfl
  | cons fw fs ih =>
    unfold sosEntry at ih ⊢
    simp only [List.foldl_cons]
    rw [foldl_add_shift_sos
      (fun p : Int × List Int =>
        let lin := sumRange (N + 1) (fun r => u r * p.2.getD r 0)
        p.1 * (lin * lin)) fs _]
    rw [Int.zero_add, ← ih]
    have hpt : ∀ r c, u r * u c *
        fs.foldl (fun acc p => acc + p.1 * p.2.getD r 0 * p.2.getD c 0)
          (0 + fw.1 * fw.2.getD r 0 * fw.2.getD c 0) =
        fw.1 * ((u r * fw.2.getD r 0) * (u c * fw.2.getD c 0)) +
        u r * u c * fs.foldl (fun acc p => acc + p.1 * p.2.getD r 0 * p.2.getD c 0) 0 := by
      intro r c
      rw [foldl_add_shift_sos (fun p : Int × List Int => p.1 * p.2.getD r 0 * p.2.getD c 0) fs _,
        Int.zero_add, Int.mul_add]
      congr 1
      ac_rfl
    have hinner : ∀ r, r < N + 1 →
        sumRange (N + 1) (fun c => u r * u c *
          fs.foldl (fun acc p => acc + p.1 * p.2.getD r 0 * p.2.getD c 0)
            (0 + fw.1 * fw.2.getD r 0 * fw.2.getD c 0)) =
        fw.1 * sumRange (N + 1) (fun c => (u r * fw.2.getD r 0) * (u c * fw.2.getD c 0)) +
        sumRange (N + 1) (fun c => u r * u c *
          fs.foldl (fun acc p => acc + p.1 * p.2.getD r 0 * p.2.getD c 0) 0) := by
      intro r _
      rw [sumRange_congr (fun c _ => hpt r c), sumRange_add_fn, sumRange_mul_left]
    rw [sumRange_congr hinner, sumRange_add_fn, sumRange_mul_left, sumRange_mul_sumRange]

private theorem sos_foldl_nonneg (N : Nat) (factors : List (Int × List Int))
    (u : Nat → Int) (hnn : ∀ fw ∈ factors, 0 ≤ fw.1) :
    0 ≤ factors.foldl (fun acc fw =>
      let lin := sumRange (N + 1) (fun r => u r * fw.2.getD r 0)
      acc + fw.1 * (lin * lin)) 0 := by
  induction factors with
  | nil => simp
  | cons fw fs ih =>
    simp only [List.foldl_cons]
    have hshift := foldl_add_shift_sos
      (fun p : Int × List Int =>
        let lin := sumRange (N + 1) (fun r => u r * p.2.getD r 0)
        p.1 * (lin * lin)) fs
      (0 + fw.1 * (sumRange (N + 1) (fun r => u r * fw.2.getD r 0) *
        sumRange (N + 1) (fun r => u r * fw.2.getD r 0)))
    have h1 : 0 ≤ fw.1 * (sumRange (N + 1) (fun r => u r * fw.2.getD r 0) *
        sumRange (N + 1) (fun r => u r * fw.2.getD r 0)) :=
      Int.mul_nonneg (hnn fw (by simp)) (sq_nonneg _)
    have h2 := ih (fun p hp => hnn p (by simp [hp]))
    calc (0 : Int)
      _ ≤ (0 + fw.1 * (sumRange (N + 1) (fun r => u r * fw.2.getD r 0) *
            sumRange (N + 1) (fun r => u r * fw.2.getD r 0))) +
          fs.foldl (fun acc fw =>
            let lin := sumRange (N + 1) (fun r => u r * fw.2.getD r 0)
            acc + fw.1 * (lin * lin)) 0 := by omega
      _ = _ := hshift.symm

/-- Any `SA_1`-feasible vector whose scaled moment matrix admits a checked nonnegative
    integer sum-of-squares decomposition is `SA_1^+`-feasible. -/
theorem sos_psd_feasible {N D : Nat} {v : List Int} {scaleK : Int}
    {factors : List (Int × List Int)}
    (hlin : checkPrimalSA1 N D v = true)
    (hsos : checkSOS N D v scaleK factors = true) :
    SA1PSDFeasible N D (vecX v) (vecY N v) := by
  have hfeas := primal_sound_sa1 hlin
  unfold checkSOS at hsos
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range] at hsos
  rcases hsos with ⟨⟨hK, hnn⟩, hmat⟩
  refine ⟨hfeas, fun v0 w => ?_⟩
  let u : Nat → Int := fun r => if r = 0 then v0 else w (r - 1)
  have hquad_mat :
      sumRange (N + 1) (fun r => sumRange (N + 1) (fun c => u r * u c * momentEntry N D v r c)) =
      quadForm N D (vecX v) (vecY N v) v0 w := by
    have hsplit_sum : ∀ (g : Nat → Int),
        sumRange (N + 1) g = g 0 + sumRange N (fun i => g (i + 1)) := by
      intro g
      have h1 : N + 1 = 1 + N := by omega
      rw [h1, sumRange_add]
      simp [sumRange]
      exact sumRange_congr (fun i _ => by congr 1; omega)
    rw [hsplit_sum]
    have hrow0 : sumRange (N + 1) (fun c => u 0 * u c * momentEntry N D v 0 c) =
        (D : Int) * v0 * v0 + v0 * sumRange N (fun j => w j * vecX v j) := by
      rw [hsplit_sum]
      have h00 : u 0 * u 0 * momentEntry N D v 0 0 = (D : Int) * v0 * v0 := by
        simp [u, momentEntry]; ac_rfl
      have h0j : ∀ j, j < N → u 0 * u (j + 1) * momentEntry N D v 0 (j + 1) =
          v0 * (w j * vecX v j) := by
        intro j _
        simp [u, momentEntry, Int.mul_assoc]
      rw [h00, sumRange_congr h0j, sumRange_mul_left]
    have hrowi : ∀ i, i < N →
        sumRange (N + 1) (fun c => u (i + 1) * u c * momentEntry N D v (i + 1) c) =
        v0 * (w i * vecX v i) + sumRange N (fun j => w i * w j * vecY N v i j) := by
      intro i _
      rw [hsplit_sum]
      have hi0 : u (i + 1) * u 0 * momentEntry N D v (i + 1) 0 = v0 * (w i * vecX v i) := by
        simp [u, momentEntry]; ac_rfl
      have hij : ∀ j, j < N → u (i + 1) * u (j + 1) * momentEntry N D v (i + 1) (j + 1) =
          w i * w j * vecY N v i j := by
        intro j _; simp [u, momentEntry]
      rw [hi0, sumRange_congr hij]
    rw [hrow0, sumRange_congr hrowi, sumRange_add_fn, sumRange_mul_left]
    unfold quadForm
    have h2v : 2 * v0 * sumRange N (fun i => w i * vecX v i) =
        2 * (v0 * sumRange N (fun i => w i * vecX v i)) := Int.mul_assoc 2 v0 _
    rw [h2v]
    omega
  have hscaled :
      scaleK * quadForm N D (vecX v) (vecY N v) v0 w =
      sumRange (N + 1) (fun r => sumRange (N + 1) (fun c => u r * u c * sosEntry factors r c)) := by
    rw [← hquad_mat, ← sumRange_mul_left]
    apply sumRange_congr; intro r hr
    rw [← sumRange_mul_left]
    apply sumRange_congr; intro c hc
    rw [← hmat r hr c hc]
    ac_rfl
  have hprod_nn : 0 ≤ scaleK * quadForm N D (vecX v) (vecY N v) v0 w := by
    rw [hscaled, sos_quad_eq]
    exact sos_foldl_nonneg N factors u hnn
  by_cases hok : 0 ≤ quadForm N D (vecX v) (vecY N v) v0 w
  · exact hok
  · exfalso
    have hneg : quadForm N D (vecX v) (vecY N v) v0 w ≤ -1 := by omega
    have hmul := Int.mul_le_mul_of_nonneg_left hneg (show (0 : Int) ≤ scaleK by omega)
    omega

/-! ### 4. Uniform PSD lower witness `(N + 1) / 2` for every `N ≥ 7` -/

/-- For every `N ≥ 7`, setting `x_i = (N + 1)/(2N)` and `Y_{ij} = (N + 1)/(4N)` (`i ≠ j`)
    gives a `SA_1^+`-feasible point attaining objective `(N + 1) / 2`. -/
theorem uniform_psd_lower {N : Nat} (hN : 7 ≤ N) :
    SA1PSDFeasible N (4 * N)
      (fun _ => 2 * ((N : Int) + 1))
      (fun i j => if i = j then 2 * ((N : Int) + 1) else ((N : Int) + 1)) := by
  let X : Nat → Int := fun _ => 2 * ((N : Int) + 1)
  let Y : Nat → Nat → Int := fun i j => if i = j then 2 * ((N : Int) + 1) else ((N : Int) + 1)
  refine ⟨?_, ?_⟩
  · refine
      { D_pos := by omega
        symm := fun i j _ _ => by by_cases h : i = j <;> simp [h, eq_comm]
        diag := fun i _ => by simp
        loS := fun _ _ => by omega
        hiS := fun _ _ => by omega
        loP := fun i j _ _ => by split <;> omega
        pi := fun i j _ _ => by split <;> omega
        pj := fun i j _ _ => by split <;> omega
        pc := fun i j _ _ => by split <;> omega
        edge := fun _ _ _ _ => by omega
        xLift := fun a d j hd _ _ => by
          by_cases h1 : a = j
          · have hd0 : d ≠ 0 := by omega
            have h2d0 : 2 * d ≠ 0 := by omega
            simp [h1, hd0, h2d0]; omega
          · by_cases h2 : a + d = j
            · have h3 : a + 2 * d ≠ j := by omega
              simp [h1, h2, h3]; omega
            · by_cases h3 : a + 2 * d = j
              · simp [h1, h2, h3]; omega
              · simp [h1, h2, h3]; omega
        cLift := fun a d j hd _ _ => by
          by_cases h1 : a = j
          · have hd0 : d ≠ 0 := by omega
            have h2d0 : 2 * d ≠ 0 := by omega
            simp [h1, hd0, h2d0]; omega
          · by_cases h2 : a + d = j
            · have h3 : a + 2 * d ≠ j := by omega
              simp [h1, h2, h3]; omega
            · by_cases h3 : a + 2 * d = j
              · simp [h1, h2, h3]; omega
              · simp [h1, h2, h3]; omega }
  · intro v0 v
    unfold quadForm
    let S := sumRange N v
    let Q := sumRange N (fun i => v i * v i)
    let u : Int := (N : Int) + 1
    have hlin : sumRange N (fun i => v i * X i) = 2 * u * S := by
      have h1 : ∀ i, i < N → v i * X i = (2 * u) * v i := by
        intro i _; dsimp only [X, u]; rw [Int.mul_comm]
      rw [sumRange_congr h1, sumRange_mul_left]
    have hsplit : ∀ i j, v i * v j * Y i j = u * (v i * v j) + u * (if i = j then v i * v j else 0) := by
      intro i j
      dsimp only [Y, u]
      by_cases h : i = j
      · simp only [h, ↓reduceIte]
        have : v j * v j * (2 * ((N : Int) + 1)) = 2 * (((N : Int) + 1) * (v j * v j)) := by ac_rfl
        omega
      · simp [h, Int.mul_comm]
    have hdiag_sum : sumRange N (fun i => sumRange N (fun j => if i = j then v i * v j else 0)) = Q := by
      apply sumRange_congr
      intro i hi
      have h1 : ∀ j, j < N → (if i = j then v i * v j else 0) = if j = i then v i * v j else 0 := by
        intro j _; by_cases h : i = j <;> simp [h, eq_comm]
      rw [sumRange_congr h1, sumRange_single hi]
    have hquad : sumRange N (fun i => sumRange N (fun j => v i * v j * Y i j)) =
        u * (S * S) + u * Q := by
      have h1 : ∀ i, i < N →
          sumRange N (fun j => v i * v j * Y i j) =
          u * sumRange N (fun j => v i * v j) +
          u * sumRange N (fun j => if i = j then v i * v j else 0) := by
        intro i _
        rw [sumRange_congr (fun j _ => hsplit i j), sumRange_add_fn]
        congr 1
        · exact sumRange_mul_left N u (fun j => v i * v j)
        · exact sumRange_mul_left N u (fun j => if i = j then v i * v j else 0)
      rw [sumRange_congr h1, sumRange_add_fn]
      rw [sumRange_mul_left, sumRange_mul_left, sumRange_mul_sumRange, hdiag_sum]
    rw [hlin, hquad]
    have hcs : S * S ≤ (N : Int) * Q := cauchy_schwarz_int N v
    have hmul_cs : u * (S * S) ≤ u * ((N : Int) * Q) :=
      Int.mul_le_mul_of_nonneg_left hcs (by dsimp [u]; omega)
    have hsq0 : 0 ≤ (2 * (N : Int) * v0 + u * S) * (2 * (N : Int) * v0 + u * S) := sq_nonneg _
    have hident :
        (N : Int) * (((4 * N : Nat) : Int) * v0 * v0 + 2 * v0 * (2 * u * S) + (u * (S * S) + u * Q)) =
        (2 * (N : Int) * v0 + u * S) * (2 * (N : Int) * v0 + u * S) +
        (u * ((N : Int) * Q) - u * (S * S)) := by
      have hcast : ((4 * N : Nat) : Int) = 4 * (N : Int) := by omega
      have h4eq : (2 : Int) * 2 = 4 := rfl
      rw [hcast]
      have e1 : (2 * (N : Int) * v0 + u * S) * (2 * (N : Int) * v0 + u * S) =
          4 * ((N : Int) * (N : Int)) * (v0 * v0) + 2 * (2 * (N : Int) * u * (v0 * S)) + u * u * (S * S) := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add]
        have a1 : 2 * (N : Int) * v0 * (2 * (N : Int) * v0) = 4 * ((N : Int) * (N : Int)) * (v0 * v0) := by
          rw [← h4eq]; ac_rfl
        have a2 : 2 * (N : Int) * v0 * (u * S) = 2 * (N : Int) * u * (v0 * S) := by ac_rfl
        have a3 : u * S * (2 * (N : Int) * v0) = 2 * (N : Int) * u * (v0 * S) := by ac_rfl
        have a4 : u * S * (u * S) = u * u * (S * S) := by ac_rfl
        rw [a1, a2, a3, a4]; omega
      rw [e1, Int.mul_add (N : Int), Int.mul_add (N : Int), Int.mul_add (N : Int)]
      have b1 : (N : Int) * (4 * (N : Int) * v0 * v0) = 4 * ((N : Int) * (N : Int)) * (v0 * v0) := by ac_rfl
      have b2 : (N : Int) * (2 * v0 * (2 * u * S)) = 2 * (2 * (N : Int) * u * (v0 * S)) := by ac_rfl
      have b3 : (N : Int) * (u * (S * S)) = u * u * (S * S) - u * (S * S) := by
        have huN : (N : Int) = u - 1 := by dsimp [u]; omega
        rw [huN, Int.sub_mul, Int.one_mul]
        have : u * (u * (S * S)) = u * u * (S * S) := by ac_rfl
        omega
      have b4 : (N : Int) * (u * Q) = u * ((N : Int) * Q) := by ac_rfl
      rw [b1, b2, b3, b4]
      omega
    have hprod_nn : 0 ≤ (N : Int) * (((4 * N : Nat) : Int) * v0 * v0 +
        2 * v0 * (2 * u * S) + (u * (S * S) + u * Q)) := by
      rw [hident]; omega
    by_cases hok : 0 ≤ ((4 * N : Nat) : Int) * v0 * v0 + 2 * v0 * (2 * u * S) + (u * (S * S) + u * Q)
    · exact hok
    · exfalso
      have hneg : ((4 * N : Nat) : Int) * v0 * v0 + 2 * v0 * (2 * u * S) + (u * (S * S) + u * Q) ≤ -1 := by omega
      have hmul := Int.mul_le_mul_of_nonneg_left hneg (show (0 : Int) ≤ (N : Int) by omega)
      omega

theorem uniform_psd_lower_obj (N : Nat) :
    2 * sumX N (fun _ => 2 * ((N : Int) + 1)) = ((N : Int) + 1) * ((4 * N : Nat) : Int) := by
  unfold sumX
  rw [sumRange_const]
  have hcast : ((4 * N : Nat) : Int) = 4 * (N : Int) := by omega
  rw [hcast]
  have e1 : 2 * ((N : Int) * (2 * ((N : Int) + 1))) = 4 * ((N : Int) * ((N : Int) + 1)) := by
    have : 2 * ((N : Int) * (2 * ((N : Int) + 1))) = (2 * 2) * ((N : Int) * ((N : Int) + 1)) := by ac_rfl
    omega
  have e2 : ((N : Int) + 1) * (4 * (N : Int)) = 4 * ((N : Int) * ((N : Int) + 1)) := by ac_rfl
  omega

/-! ### 5. All-size window upper bound (`G(N) ≤ (N + L - 1)(L + 1)/(2L)`) -/

/-- Center-AP inequality (Astra PSD windows eq. (2)):
    for every `d ≥ 1` and `i < N`, `Y_{i-d,i} + Y_{i,i+d} ≤ X_i` (with out-of-range terms 0). -/
private theorem center_ap_ineq {N D : Nat} {X : Nat → Int} {Y : Nat → Nat → Int}
    (h : SA1Feasible N D X Y) (d i : Nat) (hd : 0 < d) (hi : i < N) :
    (if d ≤ i then Y (i - d) i else 0) + (if i + d < N then Y i (i + d) else 0) ≤ X i := by
  by_cases h1 : d ≤ i
  · by_cases h2 : i + d < N
    · simp only [h1, h2, ↓reduceIte]
      have hx := h.xLift (i - d) d i hd (by omega) hi
      have e1 : i - d + d = i := by omega
      have e2 : i - d + 2 * d = i + d := by omega
      rw [e1, e2, h.diag i hi, h.symm (i + d) i h2 hi] at hx
      omega
    · simp only [h1, h2, ↓reduceIte, Int.add_zero]
      exact h.pj (i - d) i (by omega) hi
  · by_cases h2 : i + d < N
    · simp only [h1, h2, ↓reduceIte, Int.zero_add]
      exact h.pi i (i + d) hi h2
    · simp only [h1, h2, ↓reduceIte, Int.add_zero]
      exact h.loS i hi

/-- Diagonal-offset sum `D_d = ∑_{i < N, i + d < N} Y_{i, i + d}` satisfies `2 D_d ≤ S`. -/
private theorem two_diag_le_sumX {N D : Nat} {X : Nat → Int} {Y : Nat → Nat → Int}
    (h : SA1Feasible N D X Y) (d : Nat) (hd : 0 < d) :
    2 * sumRange N (fun i => if i + d < N then Y i (i + d) else 0) ≤ sumX N X := by
  have hsum := sumRange_le (N := N) (fun i hi => center_ap_ineq h d i hd hi)
  rw [sumRange_add_fn] at hsum
  -- Show the left shifted sum equals the right sum
  have hshift :
      sumRange N (fun i => if d ≤ i then Y (i - d) i else 0) =
      sumRange N (fun i => if i + d < N then Y i (i + d) else 0) := by
    by_cases hdN : d ≤ N
    · have hN : N = d + (N - d) := by omega
      have hN' : N = (N - d) + d := by omega
      have hL : sumRange N (fun i => if d ≤ i then Y (i - d) i else 0) =
          sumRange (N - d) (fun k => Y k (k + d)) := by
        conv => lhs; rw [hN]
        rw [sumRange_add]
        have hz : sumRange d (fun i => if d ≤ i then Y (i - d) i else 0) = 0 := by
          rw [sumRange_congr (g := fun _ => 0) (fun i hi => by
            have : ¬ d ≤ i := by omega
            simp [this]), sumRange_const]; rfl
        rw [hz, Int.zero_add]
        apply sumRange_congr
        intro k _
        have hk : d ≤ d + k := by omega
        have heq1 : d + k - d = k := by omega
        have heq2 : d + k = k + d := by omega
        simp [heq2]
      have hR : sumRange N (fun i => if i + d < N then Y i (i + d) else 0) =
          sumRange (N - d) (fun k => Y k (k + d)) := by
        have hsum_split := sumRange_add (N - d) d (fun i => if i + d < N then Y i (i + d) else 0)
        rw [← hN'] at hsum_split
        rw [hsum_split]
        have hz : sumRange d (fun k => if (N - d) + k + d < N then Y ((N - d) + k) ((N - d) + k + d) else 0) = 0 := by
          rw [sumRange_congr (g := fun _ => 0) (fun k _ => by
            have : ¬ (N - d) + k + d < N := by omega
            simp [this]), sumRange_const]; rfl
        rw [hz, Int.add_zero]
        apply sumRange_congr
        intro k hk
        have hlt : k + d < N := by omega
        simp [hlt]
      rw [hL, hR]
    · have hz1 : sumRange N (fun i => if d ≤ i then Y (i - d) i else 0) = 0 := by
        rw [sumRange_congr (g := fun _ => 0) (fun i hi => by
          have : ¬ d ≤ i := by omega
          simp [this]), sumRange_const]; rfl
      have hz2 : sumRange N (fun i => if i + d < N then Y i (i + d) else 0) = 0 := by
        rw [sumRange_congr (g := fun _ => 0) (fun i hi => by
          have : ¬ i + d < N := by omega
          simp [this]), sumRange_const]; rfl
      rw [hz1, hz2]
  rw [hshift] at hsum
  unfold sumX
  omega

/-- For any indicator `w : Nat → Bool`, PSD implies `(∑_{w i} X_i)^2 ≤ D * ∑_{w i, w j} Y_{ij}`. -/
private theorem window_schur {N D : Nat} {X : Nat → Int} {Y : Nat → Nat → Int}
    (h : SA1PSDFeasible N D X Y) (inW : Nat → Bool) :
    let m := sumRange N (fun i => if inW i then X i else 0)
    let Q := sumRange N (fun i => sumRange N (fun j => if inW i && inW j then Y i j else 0))
    m * m ≤ (D : Int) * Q := by
  intro m Q
  let v : Nat → Int := fun i => if inW i then -(D : Int) else 0
  have hq := h.psd m v
  unfold quadForm at hq
  have hlin : sumRange N (fun i => v i * X i) = -(D : Int) * m := by
    have h1 : ∀ i, i < N → v i * X i = (-(D : Int)) * (if inW i then X i else 0) := by
      intro i _; dsimp only [v]; cases inW i <;> simp
    rw [sumRange_congr h1, sumRange_mul_left]
  have hdouble : sumRange N (fun i => sumRange N (fun j => v i * v j * Y i j)) =
      (D : Int) * ((D : Int) * Q) := by
    have h1 : ∀ i j, v i * v j * Y i j =
        (D : Int) * ((D : Int) * (if inW i && inW j then Y i j else 0)) := by
      intro i j
      dsimp only [v]
      cases inW i <;> cases inW j
      · simp
      · simp
      · simp
      · simp only [↓reduceIte, Bool.and_self, Int.neg_mul_neg]
        ac_rfl
    have h2 : ∀ i, i < N →
        sumRange N (fun j => v i * v j * Y i j) =
        (D : Int) * ((D : Int) * sumRange N (fun j => if inW i && inW j then Y i j else 0)) := by
      intro i _
      rw [sumRange_congr (fun j _ => h1 i j), sumRange_mul_left, sumRange_mul_left]
    rw [sumRange_congr h2, sumRange_mul_left, sumRange_mul_left]
  rw [hlin, hdouble] at hq
  have hDpos : (0 : Int) < (D : Int) := by have := h.linear.D_pos; omega
  have hfact : (D : Int) * (Q * (D : Int) - m * m) =
      (D : Int) * m * m + 2 * m * (-(D : Int) * m) + (D : Int) * ((D : Int) * Q) := by
    have e1 : 2 * m * (-(D : Int) * m) = -2 * ((D : Int) * (m * m)) := by
      rw [Int.neg_mul, Int.mul_neg]
      have : 2 * m * ((D : Int) * m) = 2 * ((D : Int) * (m * m)) := by ac_rfl
      omega
    have e2 : (D : Int) * m * m = (D : Int) * (m * m) := Int.mul_assoc _ _ _
    have e3 : (D : Int) * (Q * (D : Int) - m * m) = (D : Int) * ((D : Int) * Q) - (D : Int) * (m * m) := by
      rw [Int.mul_sub]; congr 1; ac_rfl
    rw [e1, e2, e3]; omega
  have hnn : 0 ≤ (D : Int) * (Q * (D : Int) - m * m) := by rw [hfact]; exact hq
  by_cases hok : m * m ≤ (D : Int) * Q
  · exact hok
  · exfalso
    have hneg : Q * (D : Int) - m * m ≤ -1 := by
      have : Q * (D : Int) = (D : Int) * Q := Int.mul_comm _ _
      omega
    have hmul := Int.mul_le_mul_of_nonneg_left hneg (show (0 : Int) ≤ (D : Int) by omega)
    omega

/-- Number of shifted windows `a ∈ [0, N + L - 1)` containing site `i < N` is `L`. -/
private theorem count_windows_single {N L i : Nat} (hL : 1 ≤ L) (hi : i < N) :
    sumRange (N + L - 1) (fun a => if i ≤ a ∧ a < i + L then (1 : Int) else 0) = (L : Int) := by
  have hsplit : N + L - 1 = i + (L + (N - 1 - i)) := by omega
  rw [hsplit, sumRange_add, sumRange_add]
  have h1 : sumRange i (fun a => if i ≤ a ∧ a < i + L then (1 : Int) else 0) = 0 := by
    rw [sumRange_congr (g := fun _ => 0) (fun a ha => by
      have : ¬ (i ≤ a ∧ a < i + L) := by omega
      simp [this]), sumRange_const]; rfl
  have h2 : sumRange L (fun k => if i ≤ i + k ∧ i + k < i + L then (1 : Int) else 0) = (L : Int) := by
    rw [sumRange_congr (g := fun _ => 1) (fun k hk => by
      have : i ≤ i + k ∧ i + k < i + L := by omega
      simp [this]), sumRange_const]; omega
  have h3 : sumRange (N - 1 - i) (fun k =>
      if i ≤ i + (L + k) ∧ i + (L + k) < i + L then (1 : Int) else 0) = 0 := by
    rw [sumRange_congr (g := fun _ => 0) (fun k _ => by
      have : ¬ (i ≤ i + (L + k) ∧ i + (L + k) < i + L) := by omega
      exact ite_eq_right_of_eq_false _ _ (eq_false this)), sumRange_const]; rfl
  rw [h1, h2, h3]; omega

/-- Number of shifted windows `a ∈ [0, N + L - 1)` containing pair `i < j < N`
    is `L - (j - i)` if `j - i < L`, else `0`. -/
private theorem count_windows_pair {N L i j : Nat} (hL : 1 ≤ L) (hij : i < j) (hj : j < N) :
    sumRange (N + L - 1) (fun a =>
      if (i ≤ a ∧ a < i + L) ∧ (j ≤ a ∧ a < j + L) then (1 : Int) else 0) =
    if j - i < L then ((L - (j - i) : Nat) : Int) else 0 := by
  by_cases hdist : j - i < L
  · simp only [hdist, ↓reduceIte]
    have hcond : ∀ a, ((i ≤ a ∧ a < i + L) ∧ (j ≤ a ∧ a < j + L)) ↔ (j ≤ a ∧ a < i + L) := by
      intro a; omega
    have hcongr : ∀ a, a < N + L - 1 →
        (if (i ≤ a ∧ a < i + L) ∧ (j ≤ a ∧ a < j + L) then (1 : Int) else 0) =
        (if j ≤ a ∧ a < i + L then 1 else 0) := by
      intro a _; simp [hcond a]
    rw [sumRange_congr hcongr]
    let len := L - (j - i)
    have hsplit : N + L - 1 = j + (len + (N + L - 1 - (i + L))) := by dsimp [len]; omega
    rw [hsplit, sumRange_add, sumRange_add]
    have h1 : sumRange j (fun a => if j ≤ a ∧ a < i + L then (1 : Int) else 0) = 0 := by
      rw [sumRange_congr (g := fun _ => 0) (fun a ha => by
        have : ¬ (j ≤ a ∧ a < i + L) := by omega
        exact ite_eq_right_of_eq_false _ _ (eq_false this)), sumRange_const]; rfl
    have h2 : sumRange len (fun k => if j ≤ j + k ∧ j + k < i + L then (1 : Int) else 0) = (len : Int) := by
      rw [sumRange_congr (g := fun _ => 1) (fun k hk => by
        have : j ≤ j + k ∧ j + k < i + L := by dsimp [len] at hk; omega
        exact ite_eq_left_of_eq_true _ _ (eq_true this)), sumRange_const]; omega
    have h3 : sumRange (N + L - 1 - (i + L)) (fun k =>
        if j ≤ j + (len + k) ∧ j + (len + k) < i + L then (1 : Int) else 0) = 0 := by
      rw [sumRange_congr (g := fun _ => 0) (fun k _ => by
        have : ¬ (j ≤ j + (len + k) ∧ j + (len + k) < i + L) := by dsimp only [len]; omega
        exact ite_eq_right_of_eq_false _ _ (eq_false this)), sumRange_const]; rfl
    rw [h1, h2, h3]; omega
  · simp only [hdist, ↓reduceIte]
    rw [sumRange_congr (g := fun _ => 0) (fun a _ => by
      have : ¬ ((i ≤ a ∧ a < i + L) ∧ (j ≤ a ∧ a < j + L)) := by omega
      simp [this]), sumRange_const]; rfl

private theorem sum_triangles (L : Nat) :
    2 * sumRange L (fun d => if 0 < d then ((L - d : Nat) : Int) else 0) =
    (L : Int) * ((L : Int) - 1) := by
  induction L with
  | zero => simp [sumRange]
  | succ m ih =>
    have hsplit : ∀ d, d < m + 1 →
        (if 0 < d then ((m + 1 - d : Nat) : Int) else 0) =
        (if 0 < d then ((m - d : Nat) : Int) else 0) + (if 0 < d ∧ d ≤ m then (1 : Int) else 0) := by
      intro d hd
      by_cases h0 : 0 < d
      · by_cases hm : d ≤ m
        · simp only [h0, hm, and_self, ↓reduceIte]; omega
        · have : d = m + 1 := by omega
          omega
      · simp [h0]
    rw [sumRange_congr hsplit, sumRange_add_fn]
    have htail : sumRange (m + 1) (fun d => if 0 < d then ((m - d : Nat) : Int) else 0) =
        sumRange m (fun d => if 0 < d then ((m - d : Nat) : Int) else 0) := by
      rw [sumRange_succ]
      by_cases h0 : 0 < m <;> simp [h0]
    have hones : sumRange (m + 1) (fun d => if 0 < d ∧ d ≤ m then (1 : Int) else 0) = (m : Int) := by
      cases m with
      | zero => simp [sumRange]
      | succ k =>
        have h1 : k + 1 + 1 = 1 + (k + 1) := by omega
        rw [h1, sumRange_add]
        simp only [sumRange, Int.zero_add]
        have h0 : ¬ (0 < 0 ∧ 0 ≤ k + 1) := by omega
        simp only [h0, ↓reduceIte, Int.zero_add]
        rw [sumRange_congr (g := fun _ => 1) (fun d hd => by
          have : 0 < 1 + d ∧ 1 + d ≤ k + 1 := by omega
          simp [this]), sumRange_const]
        omega
    rw [htail, hones, Int.mul_add, ih]
    have hcast : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by omega
    rw [hcast]
    have e1 : ((m : Int) + 1) * ((m : Int) + 1 - 1) = (m : Int) * (m : Int) + (m : Int) := by
      have : (m : Int) + 1 - 1 = (m : Int) := by omega
      rw [this, Int.add_mul, Int.one_mul]
    have e2 : (m : Int) * ((m : Int) - 1) = (m : Int) * (m : Int) - (m : Int) := by
      rw [Int.mul_sub, Int.mul_one]
    rw [e1, e2]
    omega

/-- **All-size PSD Window Upper Bound (P1 Theorem 5.11, upper half of window sandwich).**
    For EVERY `N ≥ 1`, `L ≥ 1`, and EVERY `SA_1^+`-feasible point `(D, X, Y)`,
    `2 * L * sumX N X ≤ (N + L - 1) * (L + 1) * D`.
    In rational form: `SA_1^+(N) ≤ (N + L - 1)(L + 1) / (2L)`. -/
theorem psd_window_upper {N L D : Nat} (hN : 1 ≤ N) (hL : 1 ≤ L)
    {X : Nat → Int} {Y : Nat → Nat → Int} (h : SA1PSDFeasible N D X Y) :
    2 * (L : Int) * sumX N X ≤ ((N + L - 1 : Nat) : Int) * ((L : Int) + 1) * (D : Int) := by
  let W := N + L - 1
  have hWpos : 1 ≤ W := by dsimp [W]; omega
  let inW : Nat → Nat → Bool := fun a i => decide (i ≤ a ∧ a < i + L)
  let m : Nat → Int := fun a => sumRange N (fun i => if inW a i then X i else 0)
  let Q : Nat → Int := fun a =>
    sumRange N (fun i => sumRange N (fun j => if inW a i && inW a j then Y i j else 0))
  -- Step 1: ∑_a m_a = L * S
  have hsum_m : sumRange W m = (L : Int) * sumX N X := by
    dsimp only [m]
    rw [sumRange_swap]
    have h1 : ∀ i, i < N →
        sumRange W (fun a => if inW a i then X i else 0) = (L : Int) * X i := by
      intro i hi
      have h2 : ∀ a, a < W →
          (if inW a i then X i else 0) = (if i ≤ a ∧ a < i + L then (1 : Int) else 0) * X i := by
        intro a _
        dsimp only [inW]
        by_cases hc : i ≤ a ∧ a < i + L <;> simp [hc]
      rw [sumRange_congr h2, sumRange_mul_right, count_windows_single hL hi]
    rw [sumRange_congr h1, sumRange_mul_left]
    rfl
  -- Step 2: ∑_a m_a^2 ≤ D * ∑_a Q_a
  have hschur_sum : sumRange W (fun a => m a * m a) ≤ (D : Int) * sumRange W Q := by
    rw [← sumRange_mul_left]
    exact sumRange_le (fun a _ => window_schur h (inW a))
  -- Step 3: Cauchy-Schwarz on windows: (L * S)^2 ≤ W * D * ∑_a Q_a
  have hcs : ((L : Int) * sumX N X) * ((L : Int) * sumX N X) ≤
      (W : Int) * ((D : Int) * sumRange W Q) := by
    rw [← hsum_m]
    exact Int.le_trans (cauchy_schwarz_int W m)
      (Int.mul_le_mul_of_nonneg_left hschur_sum (by omega))
  -- Step 4: Expand ∑_a Q_a = L * S + 2 * ∑_{d=1}^{L-1} (L - d) * D_d
  have hsum_Q :
      sumRange W Q =
      (L : Int) * sumX N X +
      2 * sumRange L (fun d =>
        if 0 < d then ((L - d : Nat) : Int) *
          sumRange N (fun i => if i + d < N then Y i (i + d) else 0)
        else 0) := by
    -- Split each Q a into diagonal + 2 * sumPairs
    have hQa : ∀ a, Q a = m a + 2 * sumPairs N (fun i j => if inW a i && inW a j then Y i j else 0) := by
      intro a
      dsimp only [Q, m]
      have hsym : ∀ i j, i < N → j < N →
          (if inW a i && inW a j then Y i j else 0) =
          (if inW a j && inW a i then Y j i else 0) := by
        intro i j hi hj
        rw [Bool.and_comm, h.linear.symm i j hi hj]
      rw [sumDouble_symm N _ hsym]
      congr 1
      exact sumRange_congr (fun i hi => by simp [h.linear.diag i hi])
    rw [sumRange_congr (fun a _ => hQa a), sumRange_add_fn, hsum_m, sumRange_mul_left]
    congr 1; congr 1
    -- Swap ∑_a into sumPairs
    unfold sumPairs
    rw [sumRange_swap]
    have hswap2 :
        sumRange N (fun i => sumRange W (fun a =>
          sumRange N (fun j => if i < j then (if inW a i && inW a j then Y i j else 0) else 0))) =
        sumRange N (fun i => sumRange N (fun j =>
          if i < j ∧ j - i < L then ((L - (j - i) : Nat) : Int) * Y i j else 0)) := by
      apply sumRange_congr; intro i hi
      rw [sumRange_swap]
      apply sumRange_congr; intro j hj
      by_cases hij : i < j
      · have hpt : ∀ a, a < W →
            (if i < j then (if inW a i && inW a j then Y i j else 0) else 0) =
            (if (i ≤ a ∧ a < i + L) ∧ (j ≤ a ∧ a < j + L) then (1 : Int) else 0) * Y i j := by
          intro a _
          dsimp only [inW]
          by_cases c1 : i ≤ a ∧ a < i + L <;> by_cases c2 : j ≤ a ∧ a < j + L <;> simp [hij, c1, c2]
        rw [sumRange_congr hpt, sumRange_mul_right, count_windows_pair hL hij hj]
        by_cases hdist : j - i < L <;> simp [hij, hdist]
      · rw [sumRange_congr (g := fun _ => 0) (fun _ _ => by simp [hij]), sumRange_const]
        simp [hij]
    rw [hswap2]
    -- Re-index by step d = j - i
    have hreindex :
        sumRange N (fun i => sumRange N (fun j =>
          if i < j ∧ j - i < L then ((L - (j - i) : Nat) : Int) * Y i j else 0)) =
        sumRange L (fun d =>
          if 0 < d then ((L - d : Nat) : Int) *
            sumRange N (fun i => if i + d < N then Y i (i + d) else 0)
          else 0) := by
      have hR : sumRange L (fun d =>
          if 0 < d then ((L - d : Nat) : Int) *
            sumRange N (fun i => if i + d < N then Y i (i + d) else 0)
          else 0) =
          sumRange N (fun i => sumRange L (fun d =>
            if 0 < d ∧ i + d < N then ((L - d : Nat) : Int) * Y i (i + d) else 0)) := by
        rw [sumRange_swap]
        apply sumRange_congr; intro d _
        by_cases hd : 0 < d
        · simp only [hd, ↓reduceIte, true_and]
          rw [← sumRange_mul_left]
          exact sumRange_congr (fun i _ => by split <;> simp)
        · simp only [hd, ↓reduceIte, false_and]
          rw [sumRange_congr (g := fun _ => 0) (fun _ _ => rfl), sumRange_const]; rfl
      rw [hR]
      apply sumRange_congr; intro i hi
      -- Match ∑_{j < N} (i < j ∧ j - i < L) with ∑_{d < L} (0 < d ∧ i + d < N)
      have hmatch : ∀ j, j < N →
          (if i < j ∧ j - i < L then ((L - (j - i) : Nat) : Int) * Y i j else 0) =
          sumRange L (fun d =>
            if j = i + d ∧ 0 < d then ((L - d : Nat) : Int) * Y i (i + d) else 0) := by
        intro j hj
        by_cases hc : i < j ∧ j - i < L
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
          have hdlt : j - i < L := hc.2
          have hpt : ∀ d, d < L →
              (if j = i + d ∧ 0 < d then ((L - d : Nat) : Int) * Y i (i + d) else 0) =
              if d = j - i then ((L - d : Nat) : Int) * Y i (i + d) else 0 := by
            intro d _
            by_cases hdeq : d = j - i
            · subst hdeq
              have h1 : j = i + (j - i) := by omega
              have h2 : 0 < j - i := by omega
              rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨h1, h2⟩), ite_eq_left_of_eq_true _ _ (eq_true rfl)]
            · have hne : ¬ (j = i + d ∧ 0 < d) := by omega
              rw [ite_eq_right_of_eq_false _ _ (eq_false hne), ite_eq_right_of_eq_false _ _ (eq_false hdeq)]
          rw [sumRange_congr hpt, sumRange_single hdlt]
          have : i + (j - i) = j := by omega
          rw [this]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
          rw [sumRange_congr (g := fun _ => 0) (fun d hd => by
            have : ¬ (j = i + d ∧ 0 < d) := by omega
            exact ite_eq_right_of_eq_false _ _ (eq_false this)), sumRange_const]; rfl
      rw [sumRange_congr hmatch, sumRange_swap]
      apply sumRange_congr; intro d hd
      by_cases hcond : 0 < d ∧ i + d < N
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
        have hpt : ∀ j, j < N →
            (if j = i + d ∧ 0 < d then ((L - d : Nat) : Int) * Y i (i + d) else 0) =
            if j = i + d then ((L - d : Nat) : Int) * Y i (i + d) else 0 := by
          intro j _
          by_cases hjeq : j = i + d
          · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hjeq, hcond.1⟩), ite_eq_left_of_eq_true _ _ (eq_true hjeq)]
          · have hne : ¬ (j = i + d ∧ 0 < d) := fun h => hjeq h.1
            rw [ite_eq_right_of_eq_false _ _ (eq_false hne), ite_eq_right_of_eq_false _ _ (eq_false hjeq)]
        rw [sumRange_congr hpt, sumRange_single hcond.2]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hcond)]
        rw [sumRange_congr (g := fun _ => 0) (fun j hj => by
          have : ¬ (j = i + d ∧ 0 < d) := by omega
          exact ite_eq_right_of_eq_false _ _ (eq_false this)), sumRange_const]; rfl
    exact hreindex
  -- Step 5: Bound 2 * ∑_a Q_a ≤ L * (L + 1) * S
  have hQ_bound : 2 * sumRange W Q ≤ (L : Int) * ((L : Int) + 1) * sumX N X := by
    rw [hsum_Q, Int.mul_add]
    have hdiag_le :
        2 * (2 * sumRange L (fun d =>
          if 0 < d then ((L - d : Nat) : Int) *
            sumRange N (fun i => if i + d < N then Y i (i + d) else 0)
          else 0)) ≤
        (2 * sumRange L (fun d => if 0 < d then ((L - d : Nat) : Int) else 0)) * sumX N X := by
      have hLHS :
          2 * (2 * sumRange L (fun d =>
            if 0 < d then ((L - d : Nat) : Int) *
              sumRange N (fun i => if i + d < N then Y i (i + d) else 0)
            else 0)) =
          sumRange L (fun d =>
            2 * (2 * (if 0 < d then ((L - d : Nat) : Int) *
              sumRange N (fun i => if i + d < N then Y i (i + d) else 0)
            else 0))) := by
        rw [← sumRange_mul_left, ← sumRange_mul_left]
      have hRHS :
          (2 * sumRange L (fun d => if 0 < d then ((L - d : Nat) : Int) else 0)) * sumX N X =
          sumRange L (fun d => 2 * (if 0 < d then ((L - d : Nat) : Int) else 0) * sumX N X) := by
        rw [← sumRange_mul_left, ← sumRange_mul_right]
      rw [hLHS, hRHS]
      apply sumRange_le
      intro d _
      by_cases hd : 0 < d
      · simp only [hd, ↓reduceIte]
        have h2d := two_diag_le_sumX h.linear d hd
        have hmul := Int.mul_le_mul_of_nonneg_left h2d (show (0 : Int) ≤ ((L - d : Nat) : Int) by omega)
        have e1 : 2 * (((L - d : Nat) : Int) *
            sumRange N (fun i => if i + d < N then Y i (i + d) else 0)) =
            ((L - d : Nat) : Int) *
            (2 * sumRange N (fun i => if i + d < N then Y i (i + d) else 0)) := by ac_rfl
        have e2 : 2 * (((L - d : Nat) : Int) * sumX N X) =
            2 * ((L - d : Nat) : Int) * sumX N X := by ac_rfl
        rw [← e1] at hmul
        have h2e : 2 * (2 * (((L - d : Nat) : Int) *
            sumRange N (fun i => if i + d < N then Y i (i + d) else 0))) ≤
            2 * (((L - d : Nat) : Int) * sumX N X) :=
          Int.mul_le_mul_of_nonneg_left hmul (by decide)
        rw [e2] at h2e
        exact h2e
      · simp [hd]
    rw [sum_triangles L] at hdiag_le
    have e1 : 2 * ((L : Int) * sumX N X) + (L : Int) * ((L : Int) - 1) * sumX N X =
        (L : Int) * ((L : Int) + 1) * sumX N X := by
      have a1 : (L : Int) * ((L : Int) - 1) = (L : Int) * (L : Int) - (L : Int) := by
        rw [Int.mul_sub, Int.mul_one]
      have a2 : (L : Int) * ((L : Int) + 1) = (L : Int) * (L : Int) + (L : Int) := by
        rw [Int.mul_add, Int.mul_one]
      rw [a1, a2, Int.sub_mul, Int.add_mul]
      omega
    omega
  -- Step 6: Combine and cancel L * S
  have hS_nn : 0 ≤ sumX N X := sumRange_nonneg (fun i hi => h.linear.loS i hi)
  by_cases hS0 : sumX N X = 0
  · rw [hS0, Int.mul_zero]
    have hDnn : (0 : Int) ≤ (D : Int) := by omega
    have hWnn : (0 : Int) ≤ (W : Int) * ((L : Int) + 1) := Int.mul_nonneg (by omega) (by omega)
    exact Int.mul_nonneg hWnn hDnn
  · have hSpos : 0 < sumX N X := by omega
    have hLSpos : 0 < (L : Int) * sumX N X := Int.mul_pos (by omega) hSpos
    have h2cs : 2 * (((L : Int) * sumX N X) * ((L : Int) * sumX N X)) ≤
        (W : Int) * (D : Int) * (2 * sumRange W Q) := by
      have hmul := Int.mul_le_mul_of_nonneg_left hcs (show (0 : Int) ≤ 2 by decide)
      have e : 2 * ((W : Int) * ((D : Int) * sumRange W Q)) =
          (W : Int) * (D : Int) * (2 * sumRange W Q) := by ac_rfl
      rw [e] at hmul
      exact hmul
    have hWDnn : 0 ≤ (W : Int) * (D : Int) := Int.mul_nonneg (by omega) (by omega)
    have hcomb := Int.le_trans h2cs (Int.mul_le_mul_of_nonneg_left hQ_bound hWDnn)
    have hLhs : 2 * (((L : Int) * sumX N X) * ((L : Int) * sumX N X)) =
        (2 * (L : Int) * sumX N X) * ((L : Int) * sumX N X) := by ac_rfl
    have hRhs : (W : Int) * (D : Int) * ((L : Int) * ((L : Int) + 1) * sumX N X) =
        ((W : Int) * ((L : Int) + 1) * (D : Int)) * ((L : Int) * sumX N X) := by ac_rfl
    rw [hLhs, hRhs] at hcomb
    by_cases hok : 2 * (L : Int) * sumX N X ≤ (W : Int) * ((L : Int) + 1) * (D : Int)
    · exact hok
    · exfalso
      have hgt : (W : Int) * ((L : Int) + 1) * (D : Int) + 1 ≤ 2 * (L : Int) * sumX N X := by omega
      have hmul := Int.mul_le_mul_of_nonneg_right hgt (show (0 : Int) ≤ (L : Int) * sumX N X by omega)
      rw [Int.add_mul, Int.one_mul] at hmul
      omega

end PSDSeparation
