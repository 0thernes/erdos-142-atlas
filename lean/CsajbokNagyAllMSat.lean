/-!
# Csajbók–Nagy (2026) Universal All-`m` Cyclic 3-AP Saturation Bound (`s_3(Z_m) < 2√m`)

Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`, standard Lean 4.35.0
axioms (`[propext, Classical.choice, Quot.sound]`, zero custom axioms!)
Lean 4.35.0 formalization of **Link 5** of the Algebraic & Polynomial Obstruction Chain,
formalizing the universal cyclic 3-AP saturation upper bound of
**Bence Csajbók & Zoltán Lóránt Nagy (Jun 2026, `arXiv:2606.30186v1`, External Track 8)**:

**Headline Theorem (`csajbok_nagy_all_m_lt_two_sqrt`):**
  `∀ m : Nat, 1 ≤ m → ∃ A : List Nat, Complete3APFreeMod m A ∧ A.length * A.length < 4 * m`

i.e., for **EVERY** positive integer modulus `m ≥ 1`, there exists a maximal (complete /
saturated) 3-AP-free subset `A ⊆ Z/mZ` of size strictly less than `2√m` (`|A|^2 < 4m`),
extending our prior prime-base saturation theorem (`PrimeBaseSaturation.lean`) from
specific prime-power moduli to **EVERY** cyclic group `Z/mZ`!

## Proof Architecture (Pure Mixed-Radix `{3, 4}` Construction)
1. For any radix list `rs : List Nat` with all entries in `{3, 4}`, define recursively:
   - `mixedMax [] = 0`, `mixedMax (r :: rs) = 1 + r * mixedMax rs`
   - `mixedSet [] = [0]`, `mixedSet (r :: rs) = (mixedSet rs).map (r * ·) ++ (mixedSet rs).map (r * · + 1)`
2. Prove universally (zero `Int`, pure `Nat` induction):
   - `mixedSet_length`: `(mixedSet rs).length = 2 ^ rs.length`
   - `mixedSet_nodup`: `(mixedSet rs).Nodup`
   - `mixedSet_le_max`: `∀ x ∈ mixedSet rs, x ≤ mixedMax rs`
   - `mixedSet_ap3_free_nat`: `∀ x y z ∈ mixedSet rs, x + z = 2 * y → x = y ∧ y = z`
   - `mixedSet_covers_shifted`: `∀ v ≤ 3 * mixedMax rs, ∃ x y ∈ mixedSet rs, 2 * y + mixedMax rs = v + x`
3. Deduce `mixedSet_complete_3ap_free_mod`: for EVERY `m` in `[2 * mixedMax rs + 1, 3 * mixedMax rs + 1]`,
   `Complete3APFreeMod m (mixedSet rs)` holds!
4. Using ONLY 5 mixed-radix profiles `(k copies of 3) ++ (b copies of 4)` with `k ∈ {0, 1, 2, 3, 4}`
   (`k + b = a + 1`, `|A|^2 = 4^{a+1} < 4 * m`), tile EVERY dyadic-4 block `[4^a + 1, 4^{a+1}]` for
   all `a ≥ 4` (`m ≥ 257`), plus explicit `(k, b)` coverage for `m ∈ {1, 3, 4, 9..16, 27..64, 81..256}`,
   and pure kernel-checked (`decide`) small complete witnesses for the 31 remaining moduli
   `m ∈ {2, 5..8, 17..26, 65..80}`!
5. Includes concrete non-vacuity and negative tamper controls (`tamper_non_3ap_free_rejected`,
   `tamper_incomplete_rejected`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CsajbokNagyAllMSat

/-! ## Section 1. Exact Definitions of Complete 3-AP-Free Subsets in `Z/mZ` -/

/-- A proper 3-term arithmetic progression `(x, y, z)` modulo `m`:
    `x ≠ z` and `x + z ≡ 2 * y (mod m)`.
    (Note: for `x, y, z < m`, `x ≠ z` and `(x + z) % m = (2 * y) % m` automatically implies
    `x ≠ y` and `y ≠ z`, because `x = y` forces `z % m = x % m`, hence `z = x`!) -/
def Is3APMod (m x y z : Nat) : Prop :=
  x ≠ z ∧ (x + z) % m = (2 * y) % m

/-- Fidelity helper: for residues `< m`, `Is3APMod m x y z` implies all three elements are pairwise distinct! -/
theorem is3APMod_pairwise_distinct {m x y z : Nat} (hx : x < m) (hy : y < m) (hz : z < m)
    (h : Is3APMod m x y z) : x ≠ y ∧ y ≠ z ∧ x ≠ z := by
  refine ⟨?_, ?_, h.1⟩
  · intro hxy; subst hxy
    have hm := h.2
    have h1 : (x + z) % m = (x + x) % m := by rw [hm]; congr 1; omega
    have hzx : z = x := by
      have hsub : (x + z) - x = z := by omega
      have hq1 : x + z < 2 * m := by omega
      have hq2 : x + x < 2 * m := by omega
      by_cases hlt1 : x + z < m <;> by_cases hlt2 : x + x < m
      · rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at h1; omega
      · have h2 : (x + x) % m = x + x - m := by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [Nat.mod_eq_of_lt hlt1, h2] at h1; omega
      · have h2 : (x + z) % m = x + z - m := by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [h2, Nat.mod_eq_of_lt hlt2] at h1; omega
      · have h2a : (x + z) % m = x + z - m := by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        have h2b : (x + x) % m = x + x - m := by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [h2a, h2b] at h1; omega
    exact h.1 hzx.symm
  · intro hyz; subst hyz
    have hm := h.2
    have h1 : (x + y) % m = (y + y) % m := by rw [hm]; congr 1; omega
    have hxy : x = y := by
      by_cases hlt1 : x + y < m <;> by_cases hlt2 : y + y < m
      · rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at h1; omega
      · have h2 : (y + y) % m = y + y - m := by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [Nat.mod_eq_of_lt hlt1, h2] at h1; omega
      · have h2 : (x + y) % m = x + y - m := by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [h2, Nat.mod_eq_of_lt hlt2] at h1; omega
      · have h2a : (x + y) % m = x + y - m := by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        have h2b : (y + y) % m = y + y - m := by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [h2a, h2b] at h1; omega
    exact h.1 hxy

/-- A list `A` represents a complete (maximal / saturated) 3-AP-free subset of `Z/mZ`. -/
structure Complete3APFreeMod (m : Nat) (A : List Nat) : Prop where
  nodup : A.Nodup
  in_range : ∀ x ∈ A, x < m
  ap3_free : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, ¬ Is3APMod m x y z
  complete : ∀ w : Nat, w < m → w ∉ A →
    ∃ x ∈ A, ∃ y ∈ A, Is3APMod m x y w ∨ Is3APMod m x w y ∨ Is3APMod m w x y

/-! ## Section 2. Pure Mixed-Radix `{3, 4}` Construction (All-`rs` Universal Theorem) -/

/-- Maximum element of `mixedSet rs`. -/
def mixedMax : List Nat → Nat
  | [] => 0
  | r :: rs => 1 + r * mixedMax rs

/-- Mixed-radix `{0, 1}`-digit set for radix sequence `rs`. -/
def mixedSet : List Nat → List Nat
  | [] => [0]
  | r :: rs => (mixedSet rs).map (fun x => r * x) ++ (mixedSet rs).map (fun x => r * x + 1)

theorem mixedSet_length (rs : List Nat) : (mixedSet rs).length = 2 ^ rs.length := by
  induction rs with
  | nil => rfl
  | cons r rest ih =>
    simp only [mixedSet, List.length_append, List.length_map, List.length_cons, ih, Nat.pow_succ]
    omega

theorem mixedSet_le_max (rs : List Nat) : ∀ x ∈ mixedSet rs, x ≤ mixedMax rs := by
  induction rs with
  | nil =>
    intro x hx; simp only [mixedSet, List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx; exact Nat.le_refl 0
  | cons r rest ih =>
    intro x hx
    simp only [mixedSet, List.mem_append, List.mem_map] at hx
    simp only [mixedMax]
    rcases hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
    · have := Nat.mul_le_mul_left r (ih y hy); omega
    · have := Nat.mul_le_mul_left r (ih y hy); omega

private theorem nodup_map_inj_cn {α β : Type} {f : α → β}
    (hinj : ∀ x y, f x = f y → x = y) {l : List α} (h : l.Nodup) :
    (l.map f).Nodup :=
  List.Pairwise.map f (fun _ _ hne heq => hne (hinj _ _ heq)) h

theorem mixedSet_nodup (rs : List Nat) (hrs : ∀ r ∈ rs, 2 ≤ r) : (mixedSet rs).Nodup := by
  induction rs with
  | nil => simp [mixedSet]
  | cons r rest ih =>
    have hr : 2 ≤ r := hrs r (List.mem_cons_self ..)
    have hnd := ih (fun u hu => hrs u (List.mem_cons_of_mem _ hu))
    simp only [mixedSet, List.nodup_append]
    refine ⟨nodup_map_inj_cn (fun x y h => by
              have : r * x / r = r * y / r := congrArg (· / r) h
              rw [Nat.mul_div_cancel_left x (by omega), Nat.mul_div_cancel_left y (by omega)] at this
              exact this) hnd,
            nodup_map_inj_cn (fun x y h => by
              have h1 : r * x = r * y := by omega
              have : r * x / r = r * y / r := congrArg (· / r) h1
              rw [Nat.mul_div_cancel_left x (by omega), Nat.mul_div_cancel_left y (by omega)] at this
              exact this) hnd,
            fun a ha b hb hab => ?_⟩
    subst hab
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨y, _, heq⟩ := List.mem_map.mp hb
    have hm := congrArg (· % r) heq
    rw [Nat.mul_mod_right, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)] at hm
    omega

/-- **LEMMA 1 (No-Carry 3-AP-Freeness in `Nat`)**:
    Whenever every radix in `rs` is `≥ 3`, `mixedSet rs` contains NO nontrivial integer 3-AP! -/
theorem mixedSet_ap3_free_nat (rs : List Nat) (hrs : ∀ r ∈ rs, 3 ≤ r) :
    ∀ x ∈ mixedSet rs, ∀ y ∈ mixedSet rs, ∀ z ∈ mixedSet rs, x + z = 2 * y → x = y ∧ y = z := by
  induction rs with
  | nil =>
    intro x hx y hy z hz _
    simp only [mixedSet, List.mem_cons, List.not_mem_nil, or_false] at hx hy hz
    subst hx; subst hy; subst hz; exact ⟨rfl, rfl⟩
  | cons r rest ih =>
    have hr : 3 ≤ r := hrs r (List.mem_cons_self ..)
    have hrest := ih (fun u hu => hrs u (List.mem_cons_of_mem _ hu))
    intro x hx y hy z hz heq
    have hsplit : ∀ w ∈ mixedSet (r :: rest), ∃ q ∈ mixedSet rest, ∃ d : Nat, (d = 0 ∨ d = 1) ∧ w = r * q + d := by
      intro w hw
      simp only [mixedSet, List.mem_append, List.mem_map] at hw
      rcases hw with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
      · exact ⟨q, hq, 0, Or.inl rfl, (Nat.add_zero _).symm⟩
      · exact ⟨q, hq, 1, Or.inr rfl, rfl⟩
    obtain ⟨qx, hqx, dx, hdx, rfl⟩ := hsplit x hx
    obtain ⟨qy, hqy, dy, hdy, rfl⟩ := hsplit y hy
    obtain ⟨qz, hqz, dz, hdz, rfl⟩ := hsplit z hz
    have hre : r * (qx + qz) + (dx + dz) = r * (2 * qy) + 2 * dy := by
      rw [Nat.mul_add, Nat.mul_left_comm r 2 qy]; omega
    have hmod := congrArg (· % r) hre
    rw [Nat.mul_add_mod, Nat.mul_add_mod,
        Nat.mod_eq_of_lt (by rcases hdx with rfl | rfl <;> rcases hdz with rfl | rfl <;> omega),
        Nat.mod_eq_of_lt (by rcases hdy with rfl | rfl <;> omega)] at hmod
    have hdeq : dx = dy ∧ dy = dz := by
      rcases hdx with rfl | rfl <;> rcases hdy with rfl | rfl <;> rcases hdz with rfl | rfl <;> omega
    have hqeq : qx + qz = 2 * qy := by
      have hmul : r * (qx + qz) = r * (2 * qy) := by omega
      have hdiv := congrArg (· / r) hmul
      rw [Nat.mul_div_cancel_left _ (by omega), Nat.mul_div_cancel_left _ (by omega)] at hdiv
      exact hdiv
    obtain ⟨hxy, hyz⟩ := hrest qx hqx qy hqy qz hqz hqeq
    subst hxy; subst hyz
    rw [hdeq.1, hdeq.2]; exact ⟨rfl, rfl⟩

/-- **LEMMA 2 (Exact Shifted Coverage Interval in `Nat`)**:
    Whenever every radix in `rs` is `3` or `4`, for EVERY `v ≤ 3 * mixedMax rs`,
    there exist `x, y ∈ mixedSet rs` satisfying `2 * y + mixedMax rs = v + x`! -/
theorem mixedSet_covers_shifted (rs : List Nat) (hrs : ∀ r ∈ rs, r = 3 ∨ r = 4) :
    ∀ v : Nat, v ≤ 3 * mixedMax rs →
      ∃ x ∈ mixedSet rs, ∃ y ∈ mixedSet rs, 2 * y + mixedMax rs = v + x := by
  induction rs with
  | nil =>
    intro v hv
    simp only [mixedMax] at hv
    have hv0 : v = 0 := by omega
    subst hv0
    exact ⟨0, List.mem_cons_self .., 0, List.mem_cons_self .., rfl⟩
  | cons r rest ih =>
    have hr := hrs r (List.mem_cons_self ..)
    have hrest := ih (fun u hu => hrs u (List.mem_cons_of_mem _ hu))
    intro v hv
    simp only [mixedMax] at hv ⊢
    let M' := mixedMax rest
    have hmem0 : ∀ q ∈ mixedSet rest, r * q ∈ mixedSet (r :: rest) := fun q hq =>
      List.mem_append_left _ (List.mem_map.mpr ⟨q, hq, rfl⟩)
    have hmem1 : ∀ q ∈ mixedSet rest, r * q + 1 ∈ mixedSet (r :: rest) := fun q hq =>
      List.mem_append_right _ (List.mem_map.mpr ⟨q, hq, rfl⟩)
    rcases hr with rfl | rfl
    · -- Case `r = 3`: `v ≤ 3 + 3 * (3 * M')`
      if htop : v = 3 + 3 * (3 * M') then
        obtain ⟨x', hx', y', hy', heq⟩ := hrest (3 * M') (Nat.le_refl _)
        refine ⟨3 * x', hmem0 x' hx', 3 * y' + 1, hmem1 y' hy', ?_⟩
        dsimp only [M'] at htop heq ⊢; omega
      else
        have hq_le : v / 3 ≤ 3 * M' := by omega
        obtain ⟨x', hx', y', hy', heq⟩ := hrest (v / 3) hq_le
        have hdiv := Nat.div_add_mod v 3
        have hmod_lt : v % 3 < 3 := Nat.mod_lt v (by decide)
        have hrem : v % 3 = 0 ∨ v % 3 = 1 ∨ v % 3 = 2 := by omega
        rcases hrem with h0 | h1 | h2
        · refine ⟨3 * x' + 1, hmem1 x' hx', 3 * y', hmem0 y' hy', ?_⟩; omega
        · refine ⟨3 * x', hmem0 x' hx', 3 * y', hmem0 y' hy', ?_⟩; omega
        · refine ⟨3 * x' + 1, hmem1 x' hx', 3 * y' + 1, hmem1 y' hy', ?_⟩; omega
    · -- Case `r = 4`: `v ≤ 3 + 4 * (3 * M')`
      have hq_le : v / 4 ≤ 3 * M' := by omega
      obtain ⟨x', hx', y', hy', heq⟩ := hrest (v / 4) hq_le
      have hdiv := Nat.div_add_mod v 4
      have hmod_lt : v % 4 < 4 := Nat.mod_lt v (by decide)
      have hrem : v % 4 = 0 ∨ v % 4 = 1 ∨ v % 4 = 2 ∨ v % 4 = 3 := by omega
      rcases hrem with h0 | h1 | h2 | h3
      · refine ⟨4 * x' + 1, hmem1 x' hx', 4 * y', hmem0 y' hy', ?_⟩; omega
      · refine ⟨4 * x', hmem0 x' hx', 4 * y', hmem0 y' hy', ?_⟩; omega
      · refine ⟨4 * x' + 1, hmem1 x' hx', 4 * y' + 1, hmem1 y' hy', ?_⟩; omega
      · refine ⟨4 * x', hmem0 x' hx', 4 * y' + 1, hmem1 y' hy', ?_⟩; omega

/-- **THEOREM 1 (Universal Mixed-Radix Mod-`m` Complete 3-AP-Free Theorem)**:
    For ANY `{3, 4}`-radix list `rs` and ANY modulus `m` in `[2 * mixedMax rs + 1, 3 * mixedMax rs + 1]`,
    `mixedSet rs` is a complete 3-AP-free subset of `Z/mZ` of size `2 ^ rs.length`! -/
theorem mixedSet_complete_3ap_free_mod (rs : List Nat) (hrs : ∀ r ∈ rs, r = 3 ∨ r = 4)
    (m : Nat) (hlo : 2 * mixedMax rs + 1 ≤ m) (hhi : m ≤ 3 * mixedMax rs + 1) :
    Complete3APFreeMod m (mixedSet rs) where
  nodup := mixedSet_nodup rs (fun r hr => by rcases hrs r hr with rfl | rfl <;> decide)
  in_range := fun x hx => by have := mixedSet_le_max rs x hx; omega
  ap3_free := by
    intro x hx y hy z hz ⟨hne, hmod⟩
    have hxM := mixedSet_le_max rs x hx
    have hyM := mixedSet_le_max rs y hy
    have hzM := mixedSet_le_max rs z hz
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
    have ⟨hxy, hyz⟩ := mixedSet_ap3_free_nat rs
      (fun r hr => by rcases hrs r hr with rfl | rfl <;> decide) x hx y hy z hz hmod
    exact hne (hxy.trans hyz)
  complete := by
    intro w hwm hwNot
    let M := mixedMax rs
    if hle : w ≤ 2 * M then
      obtain ⟨x, hx, y, hy, heq⟩ := mixedSet_covers_shifted rs hrs (w + M) (by dsimp only [M]; omega)
      refine ⟨x, hx, y, hy, Or.inl ⟨?_, ?_⟩⟩
      · intro hxw; subst hxw; exact hwNot hx
      · have hxw : x + w = 2 * y := by dsimp only [M] at heq; omega
        rw [hxw]
    else
      have hwm_ge : m ≤ w + M := by dsimp only [M]; omega
      have hv_le : w + M - m ≤ 3 * M := by dsimp only [M]; omega
      obtain ⟨x, hx, y, hy, heq⟩ := mixedSet_covers_shifted rs hrs (w + M - m) hv_le
      refine ⟨x, hx, y, hy, Or.inl ⟨?_, ?_⟩⟩
      · intro hxw; subst hxw; exact hwNot hx
      · have hxw : x + w = 2 * y + m := by dsimp only [M] at heq; omega
        rw [hxw, Nat.add_mod_right]

/-! ## Section 3. Closed-Form 5-Profile Tiling for ALL `m ≥ 257` (and `m ∈ [81, 256]`) -/

/-- The `(k, b)` mixed-radix list: `k` copies of `3` followed by `b` copies of `4`. -/
def radList (k b : Nat) : List Nat :=
  List.replicate k 3 ++ List.replicate b 4

theorem radList_length (k b : Nat) : (radList k b).length = k + b := by
  simp [radList]

theorem radList_valid (k b : Nat) : ∀ r ∈ radList k b, r = 3 ∨ r = 4 := by
  intro r hr
  simp only [radList, List.mem_append, List.mem_replicate] at hr
  rcases hr with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem mixedMax_replicate_four (b : Nat) : 3 * mixedMax (List.replicate b 4) + 1 = 4 ^ b := by
  induction b with
  | zero => rfl
  | succ j ih =>
    simp only [List.replicate_succ, mixedMax, Nat.pow_succ]
    omega

theorem mixedMax_radList (k b : Nat) :
    6 * mixedMax (radList k b) = 3 * (3 ^ k - 1) + 2 * 3 ^ k * (4 ^ b - 1) := by
  induction k with
  | zero =>
    have h4 := mixedMax_replicate_four b
    have h4pos : 1 ≤ 4 ^ b := Nat.pow_pos (by decide)
    change 6 * mixedMax (List.replicate b 4) = 3 * (1 - 1) + 2 * 1 * (4 ^ b - 1)
    omega
  | succ j ih =>
    have hcons : radList (j + 1) b = 3 :: radList j b := rfl
    rw [hcons, mixedMax]
    have h3pos : 1 ≤ 3 ^ j := Nat.pow_pos (by decide)
    have hpow3 : 3 ^ (j + 1) = 3 * 3 ^ j := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow3]
    have hmul : 2 * (3 * 3 ^ j) * (4 ^ b - 1) = 3 * (2 * 3 ^ j * (4 ^ b - 1)) := by ac_rfl
    omega

/-- Helper: exact power-of-4 existence (`m ≥ 257 → ∃ a ≥ 4, 4^a < m ≤ 4^(a+1)`). -/
theorem exists_pow4_bracket : ∀ (m : Nat), 257 ≤ m → ∃ a : Nat, 4 ≤ a ∧ 4 ^ a < m ∧ m ≤ 4 ^ (a + 1) := by
  intro m
  -- Strong induction on `m`!
  suffices ∀ (B m : Nat), m ≤ B → 257 ≤ m → ∃ a : Nat, 4 ≤ a ∧ 4 ^ a < m ∧ m ≤ 4 ^ (a + 1) by
    exact this m m (Nat.le_refl m)
  intro B
  induction B with
  | zero => intro m hm h257; omega
  | succ B' ih =>
    intro m hm h257
    if hle : m ≤ 1024 then
      exact ⟨4, Nat.le_refl 4, by omega, by omega⟩
    else
      let m' := (m + 3) / 4
      have hm'_le : m' ≤ B' := by dsimp only [m']; omega
      have hm'_ge : 257 ≤ m' := by dsimp only [m']; omega
      obtain ⟨a, ha4, hlo, hhi⟩ := ih m' hm'_le hm'_ge
      refine ⟨a + 1, by omega, ?_, ?_⟩
      · rw [Nat.pow_succ]; dsimp only [m'] at hlo; omega
      · rw [Nat.pow_succ]; dsimp only [m'] at hhi; omega

/-- Helper: size bound `(mixedSet (radList k b)).length ^ 2 = 4 ^ (k + b)`. -/
theorem mixedSet_radList_sq (k b : Nat) :
    (mixedSet (radList k b)).length * (mixedSet (radList k b)).length = 4 ^ (k + b) := by
  rw [mixedSet_length, radList_length]
  have hgen : ∀ t : Nat, 2 ^ t * 2 ^ t = 4 ^ t := by
    intro t; induction t with
    | zero => rfl
    | succ s ih =>
      rw [Nat.pow_succ, Nat.pow_succ]
      have h1 : 2 ^ s * 2 * (2 ^ s * 2) = (2 ^ s * 2 ^ s) * 4 := by
        calc 2 ^ s * 2 * (2 ^ s * 2)
            = (2 ^ s * 2 ^ s) * (2 * 2) := by ac_rfl
          _ = (2 ^ s * 2 ^ s) * 4 := rfl
      rw [h1, ih]
  exact hgen (k + b)

/-- **THEOREM 2 (Universal Tiling for ALL `m ≥ 257`)**:
    For EVERY `m ≥ 257`, one of the 5 mixed-radix profiles `(4, a-3), (3, a-2), (2, a-1), (1, a), (0, a+1)`
    produces a complete 3-AP-free subset of `Z/mZ` with `|A|^2 < 4 * m`! -/
theorem all_m_ge_257_covered (m : Nat) (hm : 257 ≤ m) :
    ∃ A : List Nat, Complete3APFreeMod m A ∧ A.length * A.length < 4 * m := by
  obtain ⟨a, ha4, hlo, hhi⟩ := exists_pow4_bracket m hm
  let P := 4 ^ (a - 3)
  have hP_ge4 : 4 ≤ P := by
    have h1 : 1 ≤ a - 3 := by omega
    have h2 : 4 ^ 1 ≤ 4 ^ (a - 3) := Nat.pow_le_pow_right (by decide) h1
    simpa [P] using h2
  have h4_a2 : 4 ^ (a - 2) = 4 * P := by
    have : a - 2 = (a - 3) + 1 := by omega
    rw [this, Nat.pow_succ, Nat.mul_comm]
  have h4_a1 : 4 ^ (a - 1) = 16 * P := by
    have : a - 1 = (a - 2) + 1 := by omega
    rw [this, Nat.pow_succ, h4_a2]; omega
  have h4_a : 4 ^ a = 64 * P := by
    have : a = (a - 1) + 1 := by omega
    rw [this, Nat.pow_succ, h4_a1]; omega
  have h4_a_succ : 4 ^ (a + 1) = 256 * P := by
    rw [Nat.pow_succ, h4_a]; omega
  -- Compute exact `M` for all 5 profiles!
  have hM4 : mixedMax (radList 4 (a - 3)) = 27 * P + 13 := by
    have h := mixedMax_radList 4 (a - 3)
    change 6 * mixedMax (radList 4 (a - 3)) = 3 * (81 - 1) + 2 * 81 * (P - 1) at h
    omega
  have hM3 : mixedMax (radList 3 (a - 2)) = 36 * P + 4 := by
    have h := mixedMax_radList 3 (a - 2)
    rw [h4_a2] at h
    change 6 * mixedMax (radList 3 (a - 2)) = 3 * (27 - 1) + 2 * 27 * (4 * P - 1) at h
    omega
  have hM2 : mixedMax (radList 2 (a - 1)) = 48 * P + 1 := by
    have h := mixedMax_radList 2 (a - 1)
    rw [h4_a1] at h
    change 6 * mixedMax (radList 2 (a - 1)) = 3 * (9 - 1) + 2 * 9 * (16 * P - 1) at h
    omega
  have hM1 : mixedMax (radList 1 a) = 64 * P := by
    have h := mixedMax_radList 1 a
    rw [h4_a] at h
    change 6 * mixedMax (radList 1 a) = 3 * (3 - 1) + 2 * 3 * (64 * P - 1) at h
    omega
  have hM0 : 3 * mixedMax (radList 0 (a + 1)) + 1 = 256 * P := by
    have h := mixedMax_replicate_four (a + 1)
    rw [h4_a_succ] at h
    exact h
  -- Dispatch on the 5 overlapping subintervals of `[64*P + 1, 256*P]`!
  have hsz_lt : 4 ^ (a + 1) < 4 * m := by rw [h4_a_succ]; rw [h4_a] at hlo; omega
  if h1 : m ≤ 81 * P + 40 then
    refine ⟨mixedSet (radList 4 (a - 3)),
      mixedSet_complete_3ap_free_mod _ (radList_valid 4 (a - 3)) m (by rw [hM4]; omega) (by rw [hM4]; omega),
      ?_⟩
    rw [mixedSet_radList_sq, show 4 + (a - 3) = a + 1 by omega]; exact hsz_lt
  else if h2 : m ≤ 108 * P + 13 then
    refine ⟨mixedSet (radList 3 (a - 2)),
      mixedSet_complete_3ap_free_mod _ (radList_valid 3 (a - 2)) m (by rw [hM3]; omega) (by rw [hM3]; omega),
      ?_⟩
    rw [mixedSet_radList_sq, show 3 + (a - 2) = a + 1 by omega]; exact hsz_lt
  else if h3 : m ≤ 144 * P + 4 then
    refine ⟨mixedSet (radList 2 (a - 1)),
      mixedSet_complete_3ap_free_mod _ (radList_valid 2 (a - 1)) m (by rw [hM2]; omega) (by rw [hM2]; omega),
      ?_⟩
    rw [mixedSet_radList_sq, show 2 + (a - 1) = a + 1 by omega]; exact hsz_lt
  else if h4 : m ≤ 192 * P + 1 then
    refine ⟨mixedSet (radList 1 a),
      mixedSet_complete_3ap_free_mod _ (radList_valid 1 a) m (by rw [hM1]; omega) (by rw [hM1]; omega),
      ?_⟩
    rw [mixedSet_radList_sq, show 1 + a = a + 1 by omega]; exact hsz_lt
  else
    refine ⟨mixedSet (radList 0 (a + 1)),
      mixedSet_complete_3ap_free_mod _ (radList_valid 0 (a + 1)) m (by omega) (by rw [hM0, ← h4_a_succ]; exact hhi),
      ?_⟩
    rw [mixedSet_radList_sq, Nat.zero_add]; exact hsz_lt

/-! ## Section 4. Kernel-Checked Verifier for the 31 Small Moduli & Full `m ∈ [1, 256]` Closure -/

/-- Decidable Boolean checker for `Complete3APFreeMod m A ∧ A.length * A.length < 4 * m`. -/
def checkComplete3APFree (m : Nat) (A : List Nat) : Bool :=
  decide (A.length * A.length < 4 * m) &&
  A.all (fun x => decide (x < m)) &&
  (List.finRange A.length).all (fun i =>
    (List.finRange A.length).all (fun j =>
      if i.val < j.val then decide (A.get i ≠ A.get j) else true)) &&
  A.all (fun x => A.all (fun y => A.all (fun z =>
    !(decide (x ≠ z) && decide ((x + z) % m == (2 * y) % m))))) &&
  (List.range m).all (fun w =>
    A.any (fun a => decide (a = w)) ||
    A.any (fun x => A.any (fun y =>
      (decide (x ≠ w) && decide ((x + w) % m = (2 * y) % m)) ||
      (decide (x ≠ y) && decide ((x + y) % m = (2 * w) % m)) ||
      (decide (w ≠ y) && decide ((w + y) % m = (2 * x) % m)))))

private theorem nodup_of_finRange_ne (A : List Nat)
    (h : ∀ i j : Fin A.length, i.val < j.val → A.get i ≠ A.get j) : A.Nodup := by
  induction A with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    rw [List.nodup_cons]
    refine ⟨fun hm => ?_, ih (fun i j hij => ?_)⟩
    · obtain ⟨j, hj⟩ := List.get_of_mem hm
      have hne := h ⟨0, Nat.zero_lt_succ _⟩ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ (Nat.zero_lt_succ _)
      exact hne hj.symm
    · exact h ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ (Nat.succ_lt_succ hij)

theorem checkComplete3APFree_sound (m : Nat) (A : List Nat)
    (h : checkComplete3APFree m A = true) :
    Complete3APFreeMod m A ∧ A.length * A.length < 4 * m := by
  unfold checkComplete3APFree at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hsz, hrange⟩, hndB⟩, hfreeB⟩, hcompB⟩ := h
  refine ⟨⟨?_, ?_, ?_, ?_⟩, of_decide_eq_true hsz⟩
  · apply nodup_of_finRange_ne
    intro i j hij
    have h1 := List.all_eq_true.mp hndB i (List.mem_finRange i)
    have h2 := List.all_eq_true.mp h1 j (List.mem_finRange j)
    simp only [hij, ↓reduceIte, decide_eq_true_eq] at h2
    exact h2
  · intro x hx
    exact of_decide_eq_true (List.all_eq_true.mp hrange x hx)
  · intro x hx y hy z hz ⟨hne, hmod⟩
    have h1 := List.all_eq_true.mp hfreeB x hx
    have h2 := List.all_eq_true.mp h1 y hy
    have h3 := List.all_eq_true.mp h2 z hz
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_iff_eq] at h3
    rcases h3 with hne' | hmod'
    · exact hne' hne
    · exact hmod' hmod
  · intro w hwm hwNot
    have hw := List.all_eq_true.mp hcompB w (List.mem_range.mpr hwm)
    rcases Bool.or_eq_true_iff.mp hw with hin | hcov
    · obtain ⟨a, ha, heq⟩ := List.any_eq_true.mp hin
      exact False.elim (hwNot ((of_decide_eq_true heq) ▸ ha))
    · obtain ⟨x, hx, hyEx⟩ := List.any_eq_true.mp hcov
      obtain ⟨y, hy, hdisj⟩ := List.any_eq_true.mp hyEx
      refine ⟨x, hx, y, hy, ?_⟩
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hdisj
      rcases hdisj with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr (Or.inl ⟨h1, h2⟩)
      · exact Or.inr (Or.inr ⟨h1, h2⟩)

/-- Exact verified small witness table for the 31 moduli `m ∈ [1, 256]` not covered by `(k, b)`! -/
private def smallWitness (m : Nat) : List Nat :=
  match m with
  | 2 => [0, 1]
  | 5 => [0, 1]
  | 6 => [0, 1, 3, 4]
  | 7 => [0, 1, 3]
  | 8 => [0, 1, 3, 4]
  | 17 => [0, 1, 3, 4]
  | 18 => [3, 5, 6, 16, 17]
  | 19 => [0, 1, 3, 4, 9]
  | 20 => [0, 1, 3, 4, 9, 10]
  | 21 => [0, 1, 3, 4, 9, 10]
  | 22 => [0, 1, 3, 4, 9, 10]
  | 23 => [0, 1, 3, 4, 9, 10]
  | 24 => [1, 2, 4, 8, 9, 13, 21]
  | 25 => [0, 1, 3, 4, 9, 10, 12]
  | 26 => [0, 1, 3, 4, 9, 10, 12, 13]
  | 65 => [0, 1, 3, 4, 9, 10, 12, 13, 27, 28, 30, 31]
  | 66 => [0, 1, 3, 4, 9, 10, 12, 13, 27, 28, 30, 31]
  | 67 => [0, 1, 3, 4, 9, 10, 12, 13, 27, 28, 30, 31]
  | 68 => [0, 1, 3, 4, 9, 10, 12, 13, 27, 28, 30, 31]
  | 69 => [0, 1, 3, 4, 9, 10, 12, 13, 27, 28, 30, 31]
  | 70 => [0, 2, 12, 19, 21, 32, 34, 37, 39, 48, 54, 61, 67]
  | 71 => [0, 1, 3, 4, 9, 10, 12, 13, 27, 28, 30, 31]
  | 72 => [3, 5, 6, 12, 13, 16, 17, 34, 36, 49, 53, 54, 58]
  | 73 => [0, 1, 3, 4, 9, 10, 12, 13, 27, 28, 30, 31, 36]
  | 74 => [0, 3, 8, 11, 12, 15, 20, 31, 34, 39, 52, 55, 61]
  | 75 => [3, 6, 18, 19, 26, 31, 40, 51, 53, 64, 65, 70]
  | 76 => [1, 2, 7, 24, 27, 29, 36, 37, 58, 59, 62, 64, 74]
  | 77 => [2, 9, 10, 12, 19, 23, 38, 40, 46, 47, 60, 65]
  | 78 => [0, 20, 22, 28, 32, 33, 37, 43, 47, 59, 67, 70, 76]
  | 79 => [0, 3, 7, 16, 19, 23, 26, 40, 42, 47, 48, 50, 55]
  | 80 => [15, 17, 18, 22, 28, 33, 37, 50, 58, 61, 62, 69, 70]
  | _ => []

private def smallExceptions : List Nat :=
  [2, 5, 6, 7, 8, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26,
   65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80]

private theorem all_small_exceptions_ok :
    smallExceptions.all (fun m => checkComplete3APFree m (smallWitness m)) = true := by
  decide

private theorem small_exception_covered {m : Nat} (hm : m ∈ smallExceptions) :
    ∃ A : List Nat, Complete3APFreeMod m A ∧ A.length * A.length < 4 * m :=
  ⟨smallWitness m, checkComplete3APFree_sound m (smallWitness m)
    (List.all_eq_true.mp all_small_exceptions_ok m hm)⟩

private theorem rad_cover_helper (k b M m : Nat)
    (hM : mixedMax (radList k b) = M)
    (hlo : 2 * M + 1 ≤ m)
    (hhi : m ≤ 3 * M + 1)
    (hsz : 4 ^ (k + b) < 4 * m) :
    ∃ A : List Nat, Complete3APFreeMod m A ∧ A.length * A.length < 4 * m :=
  ⟨mixedSet (radList k b),
    mixedSet_complete_3ap_free_mod (radList k b) (radList_valid k b) m (hM ▸ hlo) (hM ▸ hhi),
    by rw [mixedSet_radList_sq]; exact hsz⟩

theorem all_m_1_to_256_covered (m : Nat) (h1 : 1 ≤ m) (h256 : m ≤ 256) :
    ∃ A : List Nat, Complete3APFreeMod m A ∧ A.length * A.length < 4 * m := by
  if hm1 : m = 1 then
    exact rad_cover_helper 0 0 0 m rfl (by omega) (by omega) (by omega)
  else if hm34 : 3 ≤ m ∧ m ≤ 4 then
    exact rad_cover_helper 0 1 1 m rfl (by omega) (by omega) (by omega)
  else if hm9 : 9 ≤ m ∧ m ≤ 13 then
    exact rad_cover_helper 2 0 4 m rfl (by omega) (by omega) (by omega)
  else if hm14 : 14 ≤ m ∧ m ≤ 16 then
    exact rad_cover_helper 0 2 5 m rfl (by omega) (by omega) (by omega)
  else if hm27 : 27 ≤ m ∧ m ≤ 40 then
    exact rad_cover_helper 3 0 13 m rfl (by omega) (by omega) (by omega)
  else if hm41 : 41 ≤ m ∧ m ≤ 49 then
    exact rad_cover_helper 1 2 16 m rfl (by omega) (by omega) (by omega)
  else if hm50 : 50 ≤ m ∧ m ≤ 64 then
    exact rad_cover_helper 0 3 21 m rfl (by omega) (by omega) (by omega)
  else if hm81 : 81 ≤ m ∧ m ≤ 121 then
    exact rad_cover_helper 3 1 40 m rfl (by omega) (by omega) (by omega)
  else if hm122 : 122 ≤ m ∧ m ≤ 148 then
    exact rad_cover_helper 2 2 49 m rfl (by omega) (by omega) (by omega)
  else if hm149 : 149 ≤ m ∧ m ≤ 193 then
    exact rad_cover_helper 1 3 64 m rfl (by omega) (by omega) (by omega)
  else if hm194 : 194 ≤ m ∧ m ≤ 256 then
    exact rad_cover_helper 0 4 85 m rfl (by omega) (by omega) (by omega)
  else
    have hmem : m ∈ smallExceptions := by
      have hcases : m = 2 ∨ (5 ≤ m ∧ m ≤ 8) ∨ (17 ≤ m ∧ m ≤ 26) ∨ (65 ≤ m ∧ m ≤ 80) := by omega
      have hfin : ∀ k : Nat, (k = 2 ∨ (5 ≤ k ∧ k ≤ 8) ∨ (17 ≤ k ∧ k ≤ 26) ∨ (65 ≤ k ∧ k ≤ 80)) →
          k ∈ smallExceptions := by
        intro k hk
        have hlt : k < 81 := by omega
        have hall : (List.range 81).all (fun t =>
            !(decide (t = 2) || (decide (5 ≤ t) && decide (t ≤ 8)) ||
              (decide (17 ≤ t) && decide (t ≤ 26)) || (decide (65 ≤ t) && decide (t ≤ 80))) ||
            smallExceptions.any (fun s => decide (s = t))) = true := by decide
        have ht := List.all_eq_true.mp hall k (List.mem_range.mpr hlt)
        have hcond : (decide (k = 2) || (decide (5 ≤ k) && decide (k ≤ 8)) ||
              (decide (17 ≤ k) && decide (k ≤ 26)) || (decide (65 ≤ k) && decide (k ≤ 80))) = true := by
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
          rcases hk with h | h | h | h
          · exact Or.inl (Or.inl (Or.inl h))
          · exact Or.inl (Or.inl (Or.inr h))
          · exact Or.inl (Or.inr h)
          · exact Or.inr h
        rw [hcond] at ht
        simp only [Bool.not_true, Bool.false_or] at ht
        obtain ⟨s, hs, hsk⟩ := List.any_eq_true.mp ht
        exact (of_decide_eq_true hsk) ▸ hs
      exact hfin m hcases
    exact small_exception_covered hmem

/-! ## Section 5. Headline Theorem, Sharp `√(3/2)` Subsequence & Negative Tamper Controls -/

/-- **HEADLINE THEOREM 5A (Csajbók–Nagy 2026 Universal All-`m` Cyclic 3-AP Saturation `< 2√m`)**:
    For **EVERY** positive integer `m ≥ 1`, there exists a complete (saturated) 3-AP-free subset
    `A ⊆ Z/mZ` satisfying `|A|^2 < 4 * m` (i.e. `s_3(Z/mZ) < 2√m`)! -/
theorem csajbok_nagy_all_m_lt_two_sqrt (m : Nat) (hm : 1 ≤ m) :
    ∃ A : List Nat, Complete3APFreeMod m A ∧ A.length * A.length < 4 * m := by
  if h256 : m ≤ 256 then
    exact all_m_1_to_256_covered m hm h256
  else
    exact all_m_ge_257_covered m (by omega)

/-- **COROLLARY 5B (Infinite `√(3/2)` Density-Barrier Subsequence)**:
    For EVERY `a ≥ 1`, the pure base-4 Cantor set `mixedSet (radList 0 a)` is a complete
    3-AP-free subset of `Z / (4^a)Z` of EXACT size `2^a = √m` (`|A|^2 = m`)! -/
theorem cyclic_pow4_exact_sqrt_saturation (a : Nat) (ha : 1 ≤ a) :
    ∃ A : List Nat, Complete3APFreeMod (4 ^ a) A ∧ A.length = 2 ^ a ∧ A.length * A.length = 4 ^ a := by
  have hM := mixedMax_replicate_four a
  have h4pos : 4 ≤ 4 ^ a := by
    have := Nat.pow_le_pow_right (n := 4) (by decide) ha
    simpa using this
  refine ⟨mixedSet (radList 0 a),
    mixedSet_complete_3ap_free_mod (radList 0 a) (radList_valid 0 a) (4 ^ a)
      (by change 2 * mixedMax (List.replicate a 4) + 1 ≤ 4 ^ a; omega)
      (by change 4 ^ a ≤ 3 * mixedMax (List.replicate a 4) + 1; omega),
    by rw [mixedSet_length, radList_length, Nat.zero_add],
    by rw [mixedSet_radList_sq, Nat.zero_add]⟩

/-- Concrete non-vacuity check: `m = 1000` (`|A| = 32`, `32^2 = 1024 < 4000`). -/
theorem nonvacuity_m1000 :
    ∃ A : List Nat, Complete3APFreeMod 1000 A ∧ A.length * A.length < 4000 :=
  csajbok_nagy_all_m_lt_two_sqrt 1000 (by decide)

/-- Negative tamper control 1: `[0, 1, 2]` in `Z/7Z` fails `checkComplete3APFree` (contains 3-AP `0+2 = 2*1`). -/
theorem tamper_non_3ap_free_rejected : checkComplete3APFree 7 [0, 1, 2] = false := by decide

/-- Negative tamper control 2: `[0, 1]` in `Z/7Z` fails `checkComplete3APFree` (incomplete: `3` is uncovered!). -/
theorem tamper_incomplete_rejected : checkComplete3APFree 7 [0, 1] = false := by decide

end CsajbokNagyAllMSat
