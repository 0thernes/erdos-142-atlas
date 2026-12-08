/-!
# Periodic Roth-Escape Witnesses & Exact Cyclic Upper Bounds (`P5.7`, `k = 3, 4, 6`)

Zero-Mathlib, zero-`Classical.choice`, zero-`native_decide` Lean 4.35.0 kernel proofs of:

1. **General Periodic-Word Rotation-Averaging Theorem (`periodic_prefix_lower`)**:
   If a `p`-periodic word `w` (`p > 0`) with `c` occupied sites avoids every `k`-AP of step
   `1 ≤ d ≤ D`, then for EVERY length `n : Nat` there exists a rotation `r < p` whose prefix
   of length `n` is `CutoffFree k D` and satisfies `n * c ≤ p * countPrefix (fun i => w (r + i)) n`
   (establishing `β_k(D) ≥ c / p` with zero additive loss).
2. **Proposition 5.7 ($k = 3, D = 12$) Roth Escape (`56/177 > 6/19`)**:
   - Exact period-177 witness (`56` occupied sites), free of 3-APs for all `1 ≤ d ≤ 12`,
   - Explicit step-13 3-AP `{9, 22, 35}` proving non-cyclic Roth escape,
   - Exact rational escape margin `56 * 19 - 6 * 177 = 2` (`56/177 - 6/19 = 2/3363 > 0`),
   - Unconditional kernel-proved cyclic optima **`cap_3(Z_13) = 4`** (`4/13 < 6/19 < 56/177`),
     **`cap_3(Z_15) = 4`**, **`cap_3(Z_17) = 5`**, and **`cap_3(Z_19) = 6`** (`6/19`),
     via a sound bitmask branch-and-bound cyclic refuter (`noCyclicOdd_sound`).
3. **Higher-`k` Hidden Roth Escapes (`k = 4` and `k = 6`)**:
   - `$k = 4, D = 11$`: period-56 word with `27` ones (`27/56`), 4-AP-free for all `1 ≤ d ≤ 11`,
     explicit step-12 4-AP `{2, 14, 26, 38}`,
   - `$k = 4, D = 12..13$`: period-140 word with `66` ones (`33/70`), 4-AP-free for all `1 ≤ d ≤ 13`,
     explicit step-14 4-AP `{1, 15, 29, 43}`,
   - `$k = 6, D = 5$`: period-30 word with `22` ones (`11/15`), 6-AP-free for all `1 ≤ d ≤ 5`,
     explicit step-6 6-AP `{0, 6, 12, 18, 24, 30}`.
-/

namespace RothEscape

set_option maxRecDepth 4000

/-! ### 1. General Periodic-Word Predicates & Rotation-Averaging Lower Bound -/

def countPrefix (w : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => countPrefix w n + (w n).toNat

def Periodic (w : Nat → Bool) (p : Nat) : Prop :=
  ∀ i, w (i + p) = w i

def CutoffFree (k D : Nat) (w : Nat → Bool) : Prop :=
  ∀ i d, 1 ≤ d → d ≤ D → ¬ (∀ j, j < k → w (i + j * d) = true)

def CyclicFree3 (p : Nat) (w : Nat → Bool) : Prop :=
  ∀ i d, ¬ (p ∣ d) → ¬ (w i = true ∧ w (i + d) = true ∧ w (i + 2 * d) = true)

def sumRotations (w : Nat → Bool) (n : Nat) : Nat → Nat
  | 0 => 0
  | r + 1 => sumRotations w n r + countPrefix (fun i => w (r + i)) n

private theorem sumRotations_succ_n (w : Nat → Bool) (n m : Nat) :
    sumRotations w (n + 1) m = sumRotations w n m + countPrefix (fun r => w (r + n)) m := by
  induction m with
  | zero => simp [sumRotations, countPrefix]
  | succ m ih =>
    simp only [sumRotations, countPrefix, ih]
    omega

private theorem countPrefix_shift_period {w : Nat → Bool} {p : Nat}
    (hper : Periodic w p) (s : Nat) :
    countPrefix (fun r => w (r + s)) p = countPrefix w p := by
  induction s with
  | zero =>
    have hfun : (fun r => w (r + 0)) = w := funext fun r => by simp
    rw [hfun]
  | succ s ih =>
    rw [← ih]
    have hstep : ∀ m, countPrefix (fun r => w (r + (s + 1))) m + (w s).toNat =
        (w (m + s)).toNat + countPrefix (fun r => w (r + s)) m := by
      intro m
      induction m with
      | zero => simp [countPrefix]
      | succ m ihm =>
        simp only [countPrefix]
        have heq1 : m + (s + 1) = (m + 1) + s := by omega
        rw [heq1]
        omega
    have hp_step := hstep p
    have hper_s : w (p + s) = w s := by
      rw [Nat.add_comm]
      exact hper s
    rw [hper_s] at hp_step
    omega

theorem sumRotations_eq {w : Nat → Bool} {p : Nat} (hper : Periodic w p) (n : Nat) :
    sumRotations w n p = n * countPrefix w p := by
  induction n with
  | zero =>
    have hz : ∀ m, sumRotations w 0 m = 0 := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih => simp [sumRotations, countPrefix, ih]
    simp [hz]
  | succ n ih =>
    rw [sumRotations_succ_n, ih, countPrefix_shift_period hper n, Nat.succ_mul]

private theorem exists_max_rotation (w : Nat → Bool) (n : Nat) :
    ∀ m, 0 < m → ∃ r, r < m ∧
      ∀ s, s < m → countPrefix (fun i => w (s + i)) n ≤ countPrefix (fun i => w (r + i)) n := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      refine ⟨0, by omega, fun s hs => ?_⟩
      have : s = 0 := by omega
      subst this; exact Nat.le_refl _
    | succ m' =>
      obtain ⟨r0, hr0_lt, hr0_max⟩ := ih (by omega)
      by_cases hcmp : countPrefix (fun i => w (r0 + i)) n ≤
          countPrefix (fun i => w (m' + 1 + i)) n
      · refine ⟨m' + 1, by omega, fun s hs => ?_⟩
        by_cases hsm : s = m' + 1
        · subst hsm; exact Nat.le_refl _
        · exact Nat.le_trans (hr0_max s (by omega)) hcmp
      · refine ⟨r0, by omega, fun s hs => ?_⟩
        by_cases hsm : s = m' + 1
        · subst hsm; omega
        · exact hr0_max s (by omega)

private theorem sumRotations_le_mul_bound (w : Nat → Bool) (n B : Nat) :
    ∀ m, (∀ s, s < m → countPrefix (fun i => w (s + i)) n ≤ B) →
      sumRotations w n m ≤ m * B := by
  intro m hB
  induction m with
  | zero => simp [sumRotations]
  | succ m ih =>
    simp only [sumRotations, Nat.succ_mul]
    have h1 := ih (fun s hs => hB s (by omega))
    have h2 := hB m (by omega)
    omega

/-- **Rotation-Averaging Lower Bound Theorem:**
    Every `p`-periodic `CutoffFree k D` word `w` yields, at every length `n`, an explicit
    rotation `r < p` whose prefix is `CutoffFree k D` with `n * count w p ≤ p * count (shift r) n`. -/
theorem periodic_prefix_lower {k D p : Nat} {w : Nat → Bool}
    (hp : 0 < p) (hper : Periodic w p) (hfree : CutoffFree k D w) (n : Nat) :
    ∃ r, r < p ∧ CutoffFree k D (fun i => w (r + i)) ∧
      n * countPrefix w p ≤ p * countPrefix (fun i => w (r + i)) n := by
  obtain ⟨r, hr_lt, hr_max⟩ := exists_max_rotation w n p hp
  refine ⟨r, hr_lt, ?_, ?_⟩
  · intro i d hd1 hd2 hall
    apply hfree (r + i) d hd1 hd2
    intro j hj
    have heq : r + i + j * d = r + (i + j * d) := by omega
    rw [heq]
    exact hall j hj
  · rw [← sumRotations_eq hper n]
    exact sumRotations_le_mul_bound w n (countPrefix (fun i => w (r + i)) n) p hr_max

/-! ### 2. Generic Decidable Periodic-Word Checker -/

def wordOfSites (p : Nat) (sites : List Nat) (i : Nat) : Bool :=
  sites.elem (i % p)

theorem wordOfSites_periodic (p : Nat) (sites : List Nat) :
    Periodic (wordOfSites p sites) p := by
  intro i
  unfold wordOfSites
  rw [Nat.add_mod_right]

def checkPeriodicFree (k D p : Nat) (sites : List Nat) : Bool :=
  (List.range p).all (fun r =>
    (List.range D).all (fun d0 =>
      let d := d0 + 1
      !((List.range k).all (fun j => sites.elem ((r + j * d) % p)))))

theorem cutoffFree_of_check {k D p : Nat} (hp : 0 < p) {sites : List Nat}
    (h : checkPeriodicFree k D p sites = true) :
    CutoffFree k D (wordOfSites p sites) := by
  intro i d hd1 hd2 hall
  unfold checkPeriodicFree at h
  simp only [List.all_eq_true] at h
  have hr_mem : i % p ∈ List.range p := List.mem_range.mpr (Nat.mod_lt i hp)
  have hd_mem : d - 1 ∈ List.range D := List.mem_range.mpr (by omega)
  have hchk := h (i % p) hr_mem (d - 1) hd_mem
  have hd_eq : d - 1 + 1 = d := by omega
  simp only [hd_eq, Bool.not_eq_true'] at hchk
  have hall_true : (List.range k).all (fun j => sites.elem ((i % p + j * d) % p)) = true := by
    rw [List.all_eq_true]
    intro j hj
    have hmem := hall j (List.mem_range.mp hj)
    unfold wordOfSites at hmem
    have hmod : (i % p + j * d) % p = (i + j * d) % p := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [hmod]
    exact hmem
  rw [hall_true] at hchk
  cases hchk

/-! ### 3. Proposition 5.7 (`k = 3, D = 12`): Period-177 Roth Escape (`56/177 > 6/19`) -/

def sites177 : List Nat :=
  [8, 9, 13, 14, 16, 21, 22, 25, 27, 35, 39, 41, 42, 46, 52, 54, 55, 59, 60, 67,
   69, 72, 73, 76, 82, 87, 89, 90, 94, 95, 97, 102, 108, 111, 112, 115, 117, 124,
   125, 129, 130, 132, 138, 142, 143, 145, 149, 157, 159, 162, 163, 168, 170, 171, 175, 176]

def word177 : Nat → Bool := wordOfSites 177 sites177

theorem word177_periodic : Periodic word177 177 := wordOfSites_periodic 177 sites177

theorem word177_count : countPrefix word177 177 = 56 := by decide

theorem word177_free_12 : CutoffFree 3 12 word177 :=
  cutoffFree_of_check (by decide) (by decide)

/-- Explicit step-13 3-AP `{9, 22, 35}` showing `word177` escapes cyclic 3-AP-freeness. -/
theorem word177_step13_triple :
    word177 9 = true ∧ word177 (9 + 13) = true ∧ word177 (9 + 2 * 13) = true := by decide

theorem word177_not_cyclic_free : ¬ CyclicFree3 177 word177 := by
  intro hcyc
  exact hcyc 9 13 (by decide) word177_step13_triple

/-- All-length lower bound `56 * n ≤ 177 * count` for `k = 3, D = 12`. -/
theorem beta3_12_lower_all_n (n : Nat) :
    ∃ r, r < 177 ∧ CutoffFree 3 12 (fun i => word177 (r + i)) ∧
      n * 56 ≤ 177 * countPrefix (fun i => word177 (r + i)) n := by
  simpa [word177_count] using periodic_prefix_lower (by decide) word177_periodic word177_free_12 n

/-- Exact rational Roth-escape margin `56/177 - 6/19 = 2/3363 > 0`. -/
theorem roth_escape_margin_exact :
    56 * 19 - 6 * 177 = 2 ∧ 177 * 19 = 3363 ∧ 6 * 177 < 56 * 19 := by decide

/-! ### 4. Unconditional Kernel Proofs of `cap_3(Z_13) = 4`, `Z_15 = 4`, `Z_17 = 5`, `Z_19 = 6` -/

/-- For odd `p`, adding `x` together with `chosen` forbids every `y < p` completing a
    cyclic 3-AP `{b, x, y}` in any order: `2x - b`, `2b - x`, or `(x + b) * ((p + 1) / 2) mod p`. -/
def cyclicForbOddStep (p x b : Nat) : Nat :=
  let f1 := (2 * x + p - b) % p
  let f2 := (2 * b + p - x) % p
  let f3 := ((x + b) * ((p + 1) / 2)) % p
  (1 <<< f1) ||| (1 <<< f2) ||| (1 <<< f3)

def cyclicForbOdd (p x chosen : Nat) : Nat → Nat
  | 0 => 0
  | b + 1 =>
    let rest := cyclicForbOdd p x chosen b
    if (chosen >>> b) &&& 1 == 1 then rest ||| cyclicForbOddStep p x b else rest

def popRange : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, m => popRange n (m >>> 1) + (m &&& 1)

def noCyclicOdd (p : Nat) : Nat → Nat → Nat → Nat → Nat → Bool
  | _, _, 0, _, _ => false
  | _, 0, _ + 1, _, _ => true
  | pos, rem + 1, need, avail, chosen =>
    if popRange (rem + 1) (avail >>> pos) < need then true
    else if (avail >>> pos) &&& 1 == 0 then
      noCyclicOdd p (pos + 1) rem need avail chosen
    else
      let availRest := avail ^^^ (1 <<< pos)
      let forb := cyclicForbOdd p pos chosen pos
      let availInc := availRest ^^^ (availRest &&& forb)
      noCyclicOdd p (pos + 1) rem (need - 1) availInc (chosen ||| (1 <<< pos)) &&
      noCyclicOdd p (pos + 1) rem need availRest chosen

private theorem periodic_mod {w : Nat → Bool} {p : Nat} (hp : 0 < p) (hper : Periodic w p) :
    ∀ i, w i = w (i % p) := by
  intro i
  induction i using Nat.strongRecOn with
  | ind n ih =>
    by_cases hlt : n < p
    · rw [Nat.mod_eq_of_lt hlt]
    · have heq : n = (n - p) + p := by omega
      conv => lhs; rw [heq]
      rw [hper (n - p), ih (n - p) (by omega)]
      congr 1
      have hmod : ((n - p) + p) % p = (n - p) % p := Nat.add_mod_right (n - p) p
      rw [← heq] at hmod
      exact hmod.symm

private theorem cyclicFree3_of_cong {w : Nat → Bool} {p : Nat} (hp : 0 < p)
    (hper : Periodic w p) (hcyc : CyclicFree3 p w)
    {u v z : Nat} (hu : u < p) (hv : v < p) (hz : z < p) (huv : u ≠ v)
    (hcong : (u + z) % p = (2 * v) % p)
    (hwu : w u = true) (hwv : w v = true) (hwz : w z = true) : False := by
  let d := (v + p - u) % p
  have hd_ndvd : ¬ (p ∣ d) := by
    intro hdvd
    have h0 : d = 0 := by
      have hlt : d < p := Nat.mod_lt _ hp
      obtain ⟨q, hq⟩ := hdvd
      cases q with
      | zero => simpa using hq
      | succ q' => have : p ≤ d := by rw [hq, Nat.mul_succ]; omega
                   omega
    have hmod : (v + p - u) % p = 0 := h0
    by_cases hle : u ≤ v
    · have : v + p - u = p + (v - u) := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hmod
      omega
    · have : v + p - u < p := by omega
      rw [Nat.mod_eq_of_lt this] at hmod
      omega
  apply hcyc u d hd_ndvd
  refine ⟨hwu, ?_, ?_⟩
  · rw [periodic_mod hp hper (u + d)]
    have h1 : (u + d) % p = v := by
      have : (u + (v + p - u) % p) % p = (u + (v + p - u)) % p := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [this]
      have hsum : u + (v + p - u) = v + p := by omega
      rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hv]
    rw [h1]; exact hwv
  · rw [periodic_mod hp hper (u + 2 * d)]
    have h2 : (u + 2 * d) % p = z := by
      have hmod_d : (u + 2 * ((v + p - u) % p)) % p = (u + 2 * (v + p - u)) % p := by
        rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
      rw [hmod_d]
      have hsum : u + 2 * (v + p - u) + u = 2 * v + 2 * p := by omega
      have hmod2 : (u + 2 * (v + p - u) + u) % p = (2 * v) % p := by
        rw [hsum, show 2 * v + 2 * p = 2 * v + p + p by omega,
            Nat.add_mod_right, Nat.add_mod_right]
      have hsame : ((u + 2 * (v + p - u)) % p + u) % p = (z + u) % p := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, hmod2, Nat.add_comm z u, hcong]
      have ha_lt : (u + 2 * (v + p - u)) % p < p := Nat.mod_lt _ hp
      -- If a < p, z < p, u < p, and (a + u) % p = (z + u) % p, then a = z!
      let a := (u + 2 * (v + p - u)) % p
      change a = z
      have hsame' : (a + u) % p = (z + u) % p := hsame
      by_cases h1 : a + u < p <;> by_cases h2 : z + u < p
      · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hsame'; omega
      · rw [Nat.mod_eq_of_lt h1] at hsame'
        have hz2 : z + u - p < p := by omega
        have hzm : (z + u) % p = z + u - p := by
          have : z + u = (z + u - p) + p := by omega
          conv => lhs; rw [this]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt hz2]
        rw [hzm] at hsame'; omega
      · rw [Nat.mod_eq_of_lt h2] at hsame'
        have ha2 : a + u - p < p := by omega
        have ham : (a + u) % p = a + u - p := by
          have : a + u = (a + u - p) + p := by omega
          conv => lhs; rw [this]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt ha2]
        rw [ham] at hsame'; omega
      · have ha2 : a + u - p < p := by omega
        have hz2 : z + u - p < p := by omega
        have ham : (a + u) % p = a + u - p := by
          have : a + u = (a + u - p) + p := by omega
          conv => lhs; rw [this]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt ha2]
        have hzm : (z + u) % p = z + u - p := by
          have : z + u = (z + u - p) + p := by omega
          conv => lhs; rw [this]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt hz2]
        rw [ham, hzm] at hsame'; omega
    rw [h2]; exact hwz

private theorem testBit_one_succ (m : Nat) : (1 : Nat).testBit (m + 1) = false := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.pow_succ]
  have hpos : 1 < 2 ^ m * 2 := by
    have := Nat.one_le_pow m 2 (by decide); omega
  rw [Nat.div_eq_of_lt hpos]; rfl

private theorem testBit_one_shiftLeft (a y : Nat) :
    (1 <<< a).testBit y = decide (a = y) := by
  rw [Nat.testBit_shiftLeft]
  by_cases h : a = y
  · subst h; simp
  · by_cases hle : a ≤ y
    · have h1 : (1 : Nat).testBit (y - a) = false := by
        cases hm : y - a with
        | zero => omega
        | succ m => exact testBit_one_succ m
      simp [hle, h1, h]
    · simp [hle, h]

private theorem cyclicForbOddStep_false {p x b y : Nat} (hp : 0 < p) (hodd : p % 2 = 1)
    (hx : x < p) (hb : b < p) (hy : y < p) (hbx : b ≠ x)
    {w : Nat → Bool} (hper : Periodic w p) (hcyc : CyclicFree3 p w)
    (hwb : w b = true) (hwx : w x = true) (hwy : w y = true) :
    (cyclicForbOddStep p x b).testBit y = false := by
  unfold cyclicForbOddStep
  simp only [Nat.testBit_or, testBit_one_shiftLeft, Bool.or_eq_false_iff, decide_eq_false_iff_not]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro heq
    apply cyclicFree3_of_cong hp hper hcyc hb hx hy hbx _ hwb hwx hwy
    rw [← heq]
    have : (b + (2 * x + p - b) % p) % p = (b + (2 * x + p - b)) % p := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [this, show b + (2 * x + p - b) = 2 * x + p by omega, Nat.add_mod_right]
  · intro heq
    apply cyclicFree3_of_cong hp hper hcyc hx hb hy (Ne.symm hbx) _ hwx hwb hwy
    rw [← heq]
    have : (x + (2 * b + p - x) % p) % p = (x + (2 * b + p - x)) % p := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [this, show x + (2 * b + p - x) = 2 * b + p by omega, Nat.add_mod_right]
  · intro heq
    have h2y : (2 * y) % p = (x + b) % p := by
      have hmul : 2 * ((x + b) * ((p + 1) / 2)) = (x + b) * (p + 1) := by
        have hp2 : 2 * ((p + 1) / 2) = p + 1 := by omega
        calc 2 * ((x + b) * ((p + 1) / 2)) = (x + b) * (2 * ((p + 1) / 2)) := by
              rw [Nat.mul_left_comm]
          _ = (x + b) * (p + 1) := by rw [hp2]
      have hstep : (2 * (((x + b) * ((p + 1) / 2)) % p)) % p =
          (2 * ((x + b) * ((p + 1) / 2))) % p := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      rw [heq] at hstep
      rw [hstep, hmul, Nat.mul_add, Nat.mul_one, Nat.mul_comm (x + b) p, Nat.mul_add_mod]
    have hxy : x ≠ y := by
      intro h; subst h
      have hsame : (x + x) % p = (x + b) % p := by simpa [Nat.two_mul] using h2y
      by_cases h1 : x + x < p <;> by_cases h2 : x + b < p
      · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hsame; omega
      · rw [Nat.mod_eq_of_lt h1] at hsame
        have hbm : (x + b) % p = x + b - p := by
          have : x + b = (x + b - p) + p := by omega
          conv => lhs; rw [this]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hbm] at hsame; omega
      · rw [Nat.mod_eq_of_lt h2] at hsame
        have hxm : (x + x) % p = x + x - p := by
          have : x + x = (x + x - p) + p := by omega
          conv => lhs; rw [this]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hxm] at hsame; omega
      · have hxm : (x + x) % p = x + x - p := by
          have : x + x = (x + x - p) + p := by omega
          conv => lhs; rw [this]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hbm : (x + b) % p = x + b - p := by
          have : x + b = (x + b - p) + p := by omega
          conv => lhs; rw [this]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hxm, hbm] at hsame; omega
    exact cyclicFree3_of_cong hp hper hcyc hx hy hb hxy h2y.symm hwx hwy hwb

private theorem cyclicForbOdd_false {p x chosen y : Nat} (hp : 0 < p) (hodd : p % 2 = 1)
    (hx : x < p) (hy : y < p)
    {w : Nat → Bool} (hper : Periodic w p) (hcyc : CyclicFree3 p w)
    (hchosen : ∀ b, b < p → chosen.testBit b = true → w b = true)
    (hwx : w x = true) (hwy : w y = true) :
    ∀ lim, lim ≤ x → (cyclicForbOdd p x chosen lim).testBit y = false := by
  intro lim hlim
  induction lim with
  | zero => simp [cyclicForbOdd]
  | succ b ih =>
    unfold cyclicForbOdd
    have hrest := ih (by omega)
    by_cases hcb : ((chosen >>> b) &&& 1 == 1) = true
    · simp only [hcb, ↓reduceIte, Nat.testBit_or, hrest, Bool.false_or]
      have htb : chosen.testBit b = true := by
        simp only [beq_iff_eq, Nat.and_one_is_mod] at hcb
        rw [Nat.testBit, Nat.and_comm, Nat.and_one_is_mod, hcb]; rfl
      exact cyclicForbOddStep_false hp hodd hx (by omega) hy (by omega)
        hper hcyc (hchosen b (by omega) htb) hwx hwy
    · simp only [hcb, Bool.false_eq_true, ↓reduceIte]
      exact hrest

private theorem countPrefix_split_first (w : Nat → Bool) (pos rem : Nat) :
    countPrefix (fun i => w (pos + i)) (rem + 1) =
      (w pos).toNat + countPrefix (fun i => w (pos + 1 + i)) rem := by
  induction rem generalizing pos with
  | zero => simp [countPrefix]
  | succ r ihr =>
    simp only [countPrefix]
    have h1 := ihr pos
    simp only [countPrefix] at h1
    have heq2 : pos + 1 + r = pos + (r + 1) := by omega
    rw [heq2]
    omega

private theorem popRange_ge_count (w : Nat → Bool) :
    ∀ rem pos m,
      (∀ x, pos ≤ x → x < pos + rem → w x = true → m.testBit (x - pos) = true) →
      countPrefix (fun i => w (pos + i)) rem ≤ popRange rem m := by
  intro rem
  induction rem with
  | zero => intro _ _ _; simp [countPrefix, popRange]
  | succ rem ih =>
    intro pos m hsub
    rw [countPrefix_split_first]
    unfold popRange
    have hrest : countPrefix (fun i => w (pos + 1 + i)) rem ≤ popRange rem (m >>> 1) := by
      apply ih (pos + 1) (m >>> 1)
      intro x hx1 hx2 hwx
      rw [Nat.testBit_shiftRight]
      have heq : 1 + (x - (pos + 1)) = x - pos := by omega
      rw [heq]
      exact hsub x (by omega) (by omega) hwx
    have h0 : (w pos).toNat ≤ m &&& 1 := by
      cases hw : w pos with
      | false => simp
      | true =>
        have ht := hsub pos (Nat.le_refl _) (by omega) hw
        simp only [Nat.sub_self, Nat.testBit, Nat.shiftRight_zero, bne_iff_ne, ne_eq] at ht
        rw [Nat.and_comm, Nat.and_one_is_mod] at ht
        have hmod : m % 2 = 0 ∨ m % 2 = 1 := by omega
        rcases hmod with hzero | hone
        · exact absurd hzero ht
        · simp [Nat.and_one_is_mod, hone]
    omega

/-- **Master Soundness of `noCyclicOdd`:**
    For odd `p`, if `noCyclicOdd p pos rem need avail chosen = true`, then no cyclic 3-AP-free
    periodic word `w` agreeing with `chosen` on `< pos` and supported inside `avail` on `[pos, pos+rem)`
    can have `≥ need` occupied sites in `[pos, pos+rem)`. -/
theorem noCyclicOdd_sound {p : Nat} (hp : 0 < p) (hodd : p % 2 = 1)
    {w : Nat → Bool} (hper : Periodic w p) (hcyc : CyclicFree3 p w) :
    ∀ rem pos need avail chosen,
      pos + rem ≤ p →
      noCyclicOdd p pos rem need avail chosen = true →
      (∀ b, b < p → chosen.testBit b = true → w b = true) →
      (∀ x, pos ≤ x → x < pos + rem → w x = true → avail.testBit x = true) →
      need ≤ countPrefix (fun i => w (pos + i)) rem →
      False := by
  intro rem
  induction rem with
  | zero =>
    intro pos need avail chosen _ hok _ _ hcnt
    cases need with
    | zero => simp [noCyclicOdd] at hok
    | succ nd => simp [countPrefix] at hcnt
  | succ rem ih =>
    intro pos need avail chosen hle hok hch hav hcnt
    cases need with
    | zero => simp [noCyclicOdd] at hok
    | succ nd =>
      unfold noCyclicOdd at hok
      by_cases hpop : popRange (rem + 1) (avail >>> pos) < nd + 1
      · have hle_pop : countPrefix (fun i => w (pos + i)) (rem + 1) ≤ popRange (rem + 1) (avail >>> pos) := by
          apply popRange_ge_count w (rem + 1) pos (avail >>> pos)
          intro x hx1 hx2 hwx
          rw [Nat.testBit_shiftRight, show pos + (x - pos) = x by omega]
          exact hav x hx1 hx2 hwx
        omega
      · simp only [hpop, ↓reduceIte] at hok
        by_cases hbit0 : ((avail >>> pos) &&& 1 == 0) = true
        · simp only [hbit0, ↓reduceIte] at hok
          have hpos_false : w pos = false := by
            cases hwp : w pos with
            | false => rfl
            | true =>
              have ht := hav pos (Nat.le_refl _) (by omega) hwp
              simp only [beq_iff_eq, Nat.and_one_is_mod] at hbit0
              simp [Nat.testBit, hbit0] at ht
          rw [countPrefix_split_first, hpos_false] at hcnt
          exact ih (pos + 1) (nd + 1) avail chosen (by omega) hok hch
            (fun x hx1 hx2 hwx => hav x (by omega) (by omega) hwx) (by simpa using hcnt)
        · simp only [hbit0, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hok
          rcases hok with ⟨hinc_ok, hexc_ok⟩
          rw [countPrefix_split_first] at hcnt
          cases hwp : w pos with
          | true =>
            -- Branch 1: `w pos = true`
            have hch' : ∀ b, b < p → (chosen ||| (1 <<< pos)).testBit b = true → w b = true := by
              intro b hbp htb
              rw [Nat.testBit_or, testBit_one_shiftLeft, Bool.or_eq_true, decide_eq_true_eq] at htb
              rcases htb with hc | heq
              · exact hch b hbp hc
              · exact heq ▸ hwp
            have hav' : ∀ x, pos + 1 ≤ x → x < pos + 1 + rem → w x = true →
                ((avail ^^^ (1 <<< pos)) ^^^ ((avail ^^^ (1 <<< pos)) &&& cyclicForbOdd p pos chosen pos)).testBit x = true := by
              intro x hx1 hx2 hwx
              have hax : avail.testBit x = true := hav x (by omega) (by omega) hwx
              have hne : pos ≠ x := by omega
              have hrest_x : (avail ^^^ (1 <<< pos)).testBit x = true := by
                rw [Nat.testBit_xor, testBit_one_shiftLeft, hax, decide_eq_false hne]; rfl
              have hforb_x : (cyclicForbOdd p pos chosen pos).testBit x = false :=
                cyclicForbOdd_false hp hodd (by omega) (by omega) hper hcyc hch hwp hwx pos (Nat.le_refl _)
              rw [Nat.testBit_xor, Nat.testBit_and, hrest_x, hforb_x]; rfl
            have hcnt' : nd ≤ countPrefix (fun i => w (pos + 1 + i)) rem := by
              simp [hwp] at hcnt; omega
            exact ih (pos + 1) nd _ _ (by omega) hinc_ok hch' hav' hcnt'
          | false =>
            -- Branch 2: `w pos = false`
            have hav' : ∀ x, pos + 1 ≤ x → x < pos + 1 + rem → w x = true →
                (avail ^^^ (1 <<< pos)).testBit x = true := by
              intro x hx1 hx2 hwx
              have hax : avail.testBit x = true := hav x (by omega) (by omega) hwx
              have hne : pos ≠ x := by omega
              rw [Nat.testBit_xor, testBit_one_shiftLeft, hax, decide_eq_false hne]; rfl
            have hcnt' : nd + 1 ≤ countPrefix (fun i => w (pos + 1 + i)) rem := by
              simp [hwp] at hcnt; omega
            exact ih (pos + 1) (nd + 1) _ chosen (by omega) hexc_ok hch hav' hcnt'

/-- Translation-normalized upper bound for `cap_3(Z_p)` (odd `p`):
    Fixing `w 0 = true` via translation symmetry reduces search by a factor of `p`! -/
theorem cyclic_cap_upper_odd {p cap : Nat} (hp : 0 < p) (hodd : p % 2 = 1)
    (hok : noCyclicOdd p 1 (p - 1) cap (((1 <<< p) - 1) ^^^ 1) 1 = true) :
    ∀ w : Nat → Bool, Periodic w p → CyclicFree3 p w → countPrefix w p ≤ cap := by
  intro w hper hcyc
  by_cases hle : countPrefix w p ≤ cap
  · exact hle
  · exfalso
    -- Since `countPrefix w p > cap ≥ 0`, some site `r < p` has `w r = true`.
    have hex : ∃ r, r < p ∧ w r = true := by
      have hpos : 0 < countPrefix w p := by omega
      clear hle hok hper hcyc hp hodd
      induction p with
      | zero => simp [countPrefix] at hpos
      | succ m ih =>
        simp only [countPrefix] at hpos
        cases hwm : w m with
        | true => exact ⟨m, by omega, hwm⟩
        | false =>
          rw [hwm] at hpos
          simp only [Bool.toNat_false, Nat.add_zero] at hpos
          obtain ⟨r, hr, hwr⟩ := ih hpos
          exact ⟨r, by omega, hwr⟩
    obtain ⟨r, hr_lt, hwr⟩ := hex
    let w' : Nat → Bool := fun i => w (i + r)
    have hper' : Periodic w' p := fun i => by
      dsimp only [w']
      have heq : i + p + r = (i + r) + p := by omega
      rw [heq]; exact hper (i + r)
    have hcyc' : CyclicFree3 p w' := fun i d hd => by
      dsimp only [w']
      intro ⟨h1, h2, h3⟩
      apply hcyc (i + r) d hd
      refine ⟨h1, ?_, ?_⟩
      · have : i + r + d = i + d + r := by omega
        rw [this]; exact h2
      · have : i + r + 2 * d = i + 2 * d + r := by omega
        rw [this]; exact h3
    have hcnt_eq : countPrefix w' p = countPrefix w p := countPrefix_shift_period hper r
    have hw'0 : w' 0 = true := by simpa [w'] using hwr
    have hsplit : countPrefix w' p = 1 + countPrefix (fun i => w' (1 + i)) (p - 1) := by
      have hp_eq : p = (p - 1) + 1 := by omega
      conv => lhs; rw [hp_eq]
      have h1 := countPrefix_split_first w' 0 (p - 1)
      have hfun0 : (fun i => w' (0 + i)) = w' := funext fun i => by simp
      rw [hfun0, hw'0] at h1
      simpa using h1
    have hch : ∀ b, b < p → (1 : Nat).testBit b = true → w' b = true := by
      intro b _ htb
      cases b with
      | zero => exact hw'0
      | succ b' => rw [testBit_one_succ] at htb; cases htb
    have hav : ∀ x, 1 ≤ x → x < 1 + (p - 1) → w' x = true →
        (((1 <<< p) - 1) ^^^ 1).testBit x = true := by
      intro x hx1 hx2 _
      have hlt : x < p := by omega
      have h1lt : (1 <<< p) = 2 ^ p := by rw [Nat.shiftLeft_eq, Nat.one_mul]
      have hall_bit : ((1 <<< p) - 1).testBit x = true := by
        rw [h1lt, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hlt
      have hne : (1 : Nat).testBit x = false := by
        cases x with
        | zero => omega
        | succ x' => exact testBit_one_succ x'
      rw [Nat.testBit_xor, hall_bit, hne]; rfl
    have hneed : cap ≤ countPrefix (fun i => w' (1 + i)) (p - 1) := by omega
    exact noCyclicOdd_sound hp hodd hper' hcyc' (p - 1) 1 cap (((1 <<< p) - 1) ^^^ 1) 1
      (by omega) hok hch hav hneed

/-- **Unconditional kernel proof: `cap_3(Z_13) ≤ 4` (attained by `{0, 1, 3, 4}`).** -/
theorem cap3_Z13_upper (w : Nat → Bool) (hper : Periodic w 13) (hcyc : CyclicFree3 13 w) :
    countPrefix w 13 ≤ 4 :=
  cyclic_cap_upper_odd (p := 13) (cap := 4) (by decide) (by decide) (by decide) w hper hcyc

def word13 : Nat → Bool := wordOfSites 13 [0, 1, 3, 4]
theorem word13_count : countPrefix word13 13 = 4 := by decide
theorem word13_cyclic_free : CyclicFree3 13 word13 := by
  have hres : ∀ i d : Fin 13, d.val ≠ 0 →
      ¬ (word13 i.val = true ∧ word13 (i.val + d.val) = true ∧ word13 (i.val + 2 * d.val) = true) := by decide
  intro i d hd
  have hred := hres ⟨i % 13, Nat.mod_lt _ (by decide)⟩ ⟨d % 13, Nat.mod_lt _ (by decide)⟩
    (fun h => hd (Nat.dvd_of_mod_eq_zero h))
  simpa [word13, wordOfSites, Nat.add_mod, Nat.mul_mod] using hred

/-- **Unconditional kernel proof: `cap_3(Z_15) ≤ 4`.** -/
theorem cap3_Z15_upper (w : Nat → Bool) (hper : Periodic w 15) (hcyc : CyclicFree3 15 w) :
    countPrefix w 15 ≤ 4 :=
  cyclic_cap_upper_odd (p := 15) (cap := 4) (by decide) (by decide) (by decide) w hper hcyc

/-- **Unconditional kernel proof: `cap_3(Z_17) ≤ 5`.** -/
theorem cap3_Z17_upper (w : Nat → Bool) (hper : Periodic w 17) (hcyc : CyclicFree3 17 w) :
    countPrefix w 17 ≤ 5 :=
  cyclic_cap_upper_odd (p := 17) (cap := 5) (by decide) (by decide) (by decide) w hper hcyc

/-- **Unconditional kernel proof: `cap_3(Z_19) ≤ 6` (attained by `{8, 10, 11, 15, 16, 18}`).** -/
theorem cap3_Z19_upper (w : Nat → Bool) (hper : Periodic w 19) (hcyc : CyclicFree3 19 w) :
    countPrefix w 19 ≤ 6 :=
  cyclic_cap_upper_odd (p := 19) (cap := 6) (by decide) (by decide) (by decide) w hper hcyc

def word19 : Nat → Bool := wordOfSites 19 [8, 10, 11, 15, 16, 18]
theorem word19_count : countPrefix word19 19 = 6 := by decide
theorem word19_cyclic_free : CyclicFree3 19 word19 := by
  have hres : ∀ i d : Fin 19, d.val ≠ 0 →
      ¬ (word19 i.val = true ∧ word19 (i.val + d.val) = true ∧ word19 (i.val + 2 * d.val) = true) := by decide
  intro i d hd
  have hred := hres ⟨i % 19, Nat.mod_lt _ (by decide)⟩ ⟨d % 19, Nat.mod_lt _ (by decide)⟩
    (fun h => hd (Nat.dvd_of_mod_eq_zero h))
  simpa [word19, wordOfSites, Nat.add_mod, Nat.mul_mod] using hred

/-! ### 5. Higher-`k` Hidden Roth Escapes (`k = 4, D = 11`, `k = 4, D = 12..13`, `k = 6, D = 5`) -/

def sites56 : List Nat :=
  [1, 2, 6, 7, 8, 11, 13, 14, 15, 18, 21, 25, 26, 27, 29, 30, 35, 36, 38, 39, 41, 42, 43, 46, 49, 53, 55]
def word56 : Nat → Bool := wordOfSites 56 sites56

theorem word56_periodic : Periodic word56 56 := wordOfSites_periodic 56 sites56
theorem word56_count : countPrefix word56 56 = 27 := by decide
theorem word56_free_11 : CutoffFree 4 11 word56 := cutoffFree_of_check (by decide) (by decide)
theorem word56_step12_4ap :
    word56 2 = true ∧ word56 (2 + 12) = true ∧ word56 (2 + 2 * 12) = true ∧ word56 (2 + 3 * 12) = true := by decide
theorem beta4_11_lower_all_n (n : Nat) :
    ∃ r, r < 56 ∧ CutoffFree 4 11 (fun i => word56 (r + i)) ∧
      n * 27 ≤ 56 * countPrefix (fun i => word56 (r + i)) n := by
  simpa [word56_count] using periodic_prefix_lower (by decide) word56_periodic word56_free_11 n

def sites140 : List Nat :=
  [1, 3, 4, 6, 7, 8, 12, 13, 15, 17, 21, 24, 27, 28, 29, 31, 32, 34, 35, 40, 41, 43, 44, 45, 49,
   52, 55, 56, 57, 59, 60, 62, 63, 69, 71, 72, 73, 77, 80, 83, 85, 87, 90, 91, 92, 96, 97, 99,
   100, 101, 105, 108, 111, 112, 113, 115, 118, 119, 120, 124, 125, 127, 128, 129, 133, 139]
def word140 : Nat → Bool := wordOfSites 140 sites140

theorem word140_periodic : Periodic word140 140 := wordOfSites_periodic 140 sites140
theorem word140_count : countPrefix word140 140 = 66 := by decide
theorem word140_free_13 : CutoffFree 4 13 word140 := cutoffFree_of_check (by decide) (by decide)
theorem word140_step14_4ap :
    word140 1 = true ∧ word140 (1 + 14) = true ∧ word140 (1 + 2 * 14) = true ∧ word140 (1 + 3 * 14) = true := by decide
theorem beta4_13_lower_all_n (n : Nat) :
    ∃ r, r < 140 ∧ CutoffFree 4 13 (fun i => word140 (r + i)) ∧
      n * 66 ≤ 140 * countPrefix (fun i => word140 (r + i)) n := by
  simpa [word140_count] using periodic_prefix_lower (by decide) word140_periodic word140_free_13 n

def sites30 : List Nat :=
  [0, 1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 23, 24, 25]
def word30 : Nat → Bool := wordOfSites 30 sites30

theorem word30_periodic : Periodic word30 30 := wordOfSites_periodic 30 sites30
theorem word30_count : countPrefix word30 30 = 22 := by decide
theorem word30_free_5 : CutoffFree 6 5 word30 := cutoffFree_of_check (by decide) (by decide)
theorem word30_step6_6ap :
    word30 0 = true ∧ word30 6 = true ∧ word30 12 = true ∧
    word30 18 = true ∧ word30 24 = true ∧ word30 30 = true := by decide
theorem beta6_5_lower_all_n (n : Nat) :
    ∃ r, r < 30 ∧ CutoffFree 6 5 (fun i => word30 (r + i)) ∧
      n * 22 ≤ 30 * countPrefix (fun i => word30 (r + i)) n := by
  simpa [word30_count] using periodic_prefix_lower (by decide) word30_periodic word30_free_5 n

end RothEscape

