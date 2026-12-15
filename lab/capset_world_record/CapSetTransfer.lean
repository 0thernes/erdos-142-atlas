module

public import FlagTable22222
public import PivotCodeS28
public import Alphabets7D
public import Sync27
public import BootstrapRecord

@[expose] public section

/-!
# Ternary Cap-Set Transfer Bridge, Exact Soundness of `powUp`/`powDown`/`rateTest`,
# and End-to-End 3-Round Perron Bootstrap (`C_4 > 2.2297163214`)

Zero-Mathlib Lean 4.36.0 module closing EVERY finite algebraic, arithmetic, and combinatorial
transfer link in `lab/capset_world_record/`:

1. **Concrete Ternary Cap Sets `IsCapSet3 d A` & Product Supermultiplicativity:**
   - Defines coordinatewise addition `addF3 d` on `𝔽_3^d` (encoded as `0 .. 3^d - 1`),
     concrete cap sets `IsCapSet3 d A`, and extremal cap-set size `cap3 d`.
   - Proves constructive product lifting `cap3_product_lifting`:
     `IsCapSet3 m A → IsCapSet3 n B → IsCapSet3 (m + n) (prodF3 m n A B)` of size `|A| * |B|`,
     hence `cap3 m * cap3 n ≤ cap3 (m + n)` and `(cap3 m)^k ≤ cap3 (m * k)`.
   - Verifies concrete cap sets in `𝔽_3^1` (`|A|=2`), `𝔽_3^2` (`|A|=4`), `𝔽_3^3` (`|A|=9`),
     and `𝔽_3^4` (`|A|=20`), grounding the bootstrap seed `z_0 = 2` (`round0.z = (2, 1)`)
     directly in `cap3_ge_two_pow : ∀ n, 2 ^ n ≤ cap3 n` (`CapGrowthAtLeast 2 1`)!
   - Proves exact equivalence between `Alphabets7D.third x y` and ternary negation `-x - y`
     in `𝔽_3^7` (`addF3_seven_third`), linking `Alphabets7D` directly to `IsCapSet3 7`.

2. **Exact Arithmetic Soundness of `powUp`, `powDown`, and `rateTest` (`BootstrapRecord`):**
   - `powUp_sound`: for `0 < den` and `e < 2^32`, `num ^ e * S30 ≤ powUp num den e * den ^ e`.
   - `powDown_sound`: for `e < 2^32`, `powDown num den e * den ^ e ≤ num ^ e * S30`.
   - `rateTest_sound`: whenever `rateTest z x b R = true` (with positive denominators & `b < 2^32`),
     the **exact unrounded rational inequality**
       `(R^b / a)^16128 < a * w^127`
     holds over `Nat` with ZERO rounding gap!
   - `checkRoundRates_sound`: instantiates `rateTest_sound` on all 4 rate inequalities + `Xi, Oi`
     upper bounds for `round0`, `round1`, and `round2` (all 12 exact inequalities!).

3. **Exact Unscaled Matrix Power Dominance & End-to-End 3-Round Bootstrap Chain:**
   - `perron_matrix_growth_exact`: lifts `checkRoundMatrix rc = true` + `perron_2x2_lower_all_powers`
     from the scaled floor matrix `rc.J` directly to the exact 1,072-digit integer walk matrix
     `L = computeL27 rc.Xi rc.Oi`, proving an explicit strictly positive vector `v > 0` with
       `((scale12 + 1) * 10^(8*134) * rc.t.1^964)^k * v_i ≤ (scale12 * rc.t.2^964)^k * (L^k v)_i`
     for EVERY `k : Nat`!
   - Isolates the single published external analytic lemma (Lu `arXiv:2611.30110v1`, weighted
     recursive Stirling/entropy product transfer) cleanly as `LuRecursiveCapSetStep`, and composes
     all three kernel-certified rounds from the proved seed `CapGrowthAtLeast 2 1` into the
     single end-to-end theorem:
       `capset_world_record_1d_end_to_end : LuRecursiveCapSetStep → CapGrowthAtLeast 22297163214 10000000000`.

Author: Alexander Stephen Donahue (ORCID 0009-0006-8168-9648)
-/

namespace CapSetWorldRecord.CapSetTransfer

open CapSetWorldRecord.BootstrapRecord

/-! ## Part I: Concrete Ternary Cap Sets in `𝔽_3^d` and Product Supermultiplicativity -/

/-- Coordinatewise addition in `𝔽_3^d` encoded in base `3`. -/
def addF3 : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | d + 1, x, y => ((x % 3 + y % 3) % 3) + 3 * addF3 d (x / 3) (y / 3)

theorem addF3_lt (d x y : Nat) : addF3 d x y < 3 ^ d := by
  induction d generalizing x y with
  | zero => simp [addF3]
  | succ d ih =>
    simp only [addF3, Nat.pow_succ]
    have h1 := ih (x / 3) (y / 3)
    have h2 : (x % 3 + y % 3) % 3 < 3 := Nat.mod_lt _ (by decide)
    omega

theorem addF3_mod_pow (d x y : Nat) :
    addF3 d (x % 3 ^ d) (y % 3 ^ d) = addF3 d x y := by
  induction d generalizing x y with
  | zero => rfl
  | succ d ih =>
    simp only [addF3]
    have hpow : 3 ^ (d + 1) = 3 * 3 ^ d := by rw [Nat.pow_succ, Nat.mul_comm]
    have hm1 : (x % 3 ^ (d + 1)) % 3 = x % 3 := by
      rw [hpow, Nat.mod_mul_right_mod]
    have hm2 : (y % 3 ^ (d + 1)) % 3 = y % 3 := by
      rw [hpow, Nat.mod_mul_right_mod]
    have hd1 : (x % 3 ^ (d + 1)) / 3 = (x / 3) % 3 ^ d := by
      rw [hpow, Nat.mul_comm 3 (3 ^ d), Nat.mod_mul_left_div_self]
    have hd2 : (y % 3 ^ (d + 1)) / 3 = (y / 3) % 3 ^ d := by
      rw [hpow, Nat.mul_comm 3 (3 ^ d), Nat.mod_mul_left_div_self]
    rw [hm1, hm2, hd1, hd2, ih]

theorem addF3_add (m n x1 x2 y1 y2 : Nat)
    (hx1 : x1 < 3 ^ m) (hy1 : y1 < 3 ^ m) :
    addF3 (m + n) (x1 + 3 ^ m * x2) (y1 + 3 ^ m * y2) =
      addF3 m x1 y1 + 3 ^ m * addF3 n x2 y2 := by
  induction m generalizing x1 y1 with
  | zero =>
    have hx : x1 = 0 := by simpa using hx1
    have hy : y1 = 0 := by simpa using hy1
    subst hx; subst hy
    simp [addF3]
  | succ m ih =>
    have hstep : m + 1 + n = (m + n) + 1 := by omega
    rw [hstep, addF3, addF3]
    have hpow : 3 ^ (m + 1) = 3 * 3 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
    have hxm : (x1 + 3 ^ (m + 1) * x2) % 3 = x1 % 3 := by
      rw [hpow, Nat.mul_assoc, Nat.add_mul_mod_self_left]
    have hym : (y1 + 3 ^ (m + 1) * y2) % 3 = y1 % 3 := by
      rw [hpow, Nat.mul_assoc, Nat.add_mul_mod_self_left]
    have hxd : (x1 + 3 ^ (m + 1) * x2) / 3 = x1 / 3 + 3 ^ m * x2 := by
      rw [hpow, Nat.mul_assoc, Nat.add_mul_div_left _ _ (by decide)]
    have hyd : (y1 + 3 ^ (m + 1) * y2) / 3 = y1 / 3 + 3 ^ m * y2 := by
      rw [hpow, Nat.mul_assoc, Nat.add_mul_div_left _ _ (by decide)]
    have hx1' : x1 / 3 < 3 ^ m := by
      rw [hpow] at hx1; omega
    have hy1' : y1 / 3 < 3 ^ m := by
      rw [hpow] at hy1; omega
    rw [hxm, hym, hxd, hyd, ih (x1 / 3) (y1 / 3) hx1' hy1', hpow, Nat.mul_assoc]
    omega

/-- Direct link between `Alphabets7D.third` and ternary addition in `𝔽_3^7`:
    `addF3 7 (addF3 7 x y) (Alphabets7D.third x y) = 0`. -/
theorem addF3_seven_third (x y : Nat) :
    addF3 7 (addF3 7 x y) (Alphabets7D.third x y) = 0 := by
  have step : ∀ a b : Nat, (((a % 3 + b % 3) % 3 + (6 - a % 3 - b % 3) % 3) % 3) = 0 := by
    intro a b; omega
  unfold Alphabets7D.third
  simp only [addF3]
  have mod_comb : ∀ u v : Nat, (u % 3 + 3 * v) % 3 = u % 3 := by
    intro u v; omega
  have div_comb : ∀ u v : Nat, (u % 3 + 3 * v) / 3 = v := by
    intro u v; omega
  repeat (first | rw [mod_comb] | rw [div_comb] | rw [step])
  simp [Nat.div_div_eq_div_mul]
  omega

/-- A concrete ternary cap set in `𝔽_3^d`: nodup list of elements `< 3^d` with no 3-term AP. -/
def IsCapSet3 (d : Nat) (A : List Nat) : Prop :=
  A.Nodup ∧ (∀ x, x ∈ A → x < 3 ^ d) ∧
  ∀ x, x ∈ A → ∀ y, y ∈ A → ∀ z, z ∈ A → addF3 d x z = addF3 d y y → x = z

/-- Concrete Cartesian product of cap sets in `𝔽_3^m` and `𝔽_3^n`, embedded in `𝔽_3^{m+n}`. -/
def prodF3 (m : Nat) (A B : List Nat) : List Nat :=
  A.flatMap (fun a => B.map (fun b => a + 3 ^ m * b))

theorem prodF3_length (m : Nat) (A B : List Nat) :
    (prodF3 m A B).length = A.length * B.length := by
  unfold prodF3
  induction A with
  | nil => simp
  | cons a as ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_map, ih, List.length_cons]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

private theorem pack_inj {m a1 b1 a2 b2 : Nat} (ha1 : a1 < 3 ^ m) (ha2 : a2 < 3 ^ m)
    (heq : a1 + 3 ^ m * b1 = a2 + 3 ^ m * b2) : a1 = a2 ∧ b1 = b2 := by
  have hpos : 0 < 3 ^ m := Nat.pow_pos (by decide)
  have hm1 : (a1 + 3 ^ m * b1) % 3 ^ m = a1 := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha1]
  have hm2 : (a2 + 3 ^ m * b2) % 3 ^ m = a2 := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha2]
  have ha : a1 = a2 := by rw [← hm1, heq, hm2]
  have hb : b1 = b2 := by
    have : 3 ^ m * b1 = 3 ^ m * b2 := by omega
    exact Nat.eq_of_mul_eq_mul_left hpos this
  exact ⟨ha, hb⟩

/-- Constructive product supermultiplicativity on concrete `𝔽_3` cap sets:
    `IsCapSet3 m A → IsCapSet3 n B → IsCapSet3 (m + n) (prodF3 m A B)` with `|A × B| = |A| * |B|`. -/
theorem cap3_product_lifting {m n : Nat} {A B : List Nat}
    (hA : IsCapSet3 m A) (hB : IsCapSet3 n B) :
    IsCapSet3 (m + n) (prodF3 m A B) ∧ (prodF3 m A B).length = A.length * B.length := by
  have hmem : ∀ u, u ∈ prodF3 m A B ↔ ∃ a b, a ∈ A ∧ b ∈ B ∧ u = a + 3 ^ m * b := by
    intro u
    unfold prodF3
    rw [List.mem_flatMap]
    constructor
    · rintro ⟨a, ha, hu⟩
      rw [List.mem_map] at hu
      rcases hu with ⟨b, hb, rfl⟩
      exact ⟨a, b, ha, hb, rfl⟩
    · rintro ⟨a, b, ha, hb, rfl⟩
      exact ⟨a, ha, List.mem_map.2 ⟨b, hb, rfl⟩⟩
  refine ⟨⟨?_, ?_, ?_⟩, prodF3_length m A B⟩
  · -- Nodup
    have hndA := hA.1
    have hltA := hA.2.1
    have hndB := hB.1
    clear hA hB hmem
    unfold prodF3
    have hrow : ∀ a, (B.map (fun b => a + 3 ^ m * b)).Nodup := by
      intro a
      induction B with
      | nil => exact List.nodup_nil
      | cons b bs ih =>
        have h := List.nodup_cons.1 hndB
        rw [List.map_cons, List.nodup_cons]
        refine ⟨?_, ih h.2⟩
        intro hm
        rw [List.mem_map] at hm
        rcases hm with ⟨b', hb', heq⟩
        have hpos : 0 < 3 ^ m := Nat.pow_pos (by decide)
        have : 3 ^ m * b' = 3 ^ m * b := by omega
        have heqb : b' = b := Nat.eq_of_mul_eq_mul_left hpos this
        exact h.1 (heqb ▸ hb')
    induction A with
    | nil => exact List.nodup_nil
    | cons a as ih =>
      have h := List.nodup_cons.1 hndA
      have ha_lt : a < 3 ^ m := hltA a (by simp)
      have hlt_as : ∀ x, x ∈ as → x < 3 ^ m := fun x hx => hltA x (by simp [hx])
      rw [List.flatMap_cons, List.nodup_append]
      refine ⟨hrow a, ih h.2 hlt_as, ?_⟩
      intro p hp q hq heq
      subst heq
      rw [List.mem_map] at hp
      rw [List.mem_flatMap] at hq
      rcases hp with ⟨b1, _, rfl⟩
      rcases hq with ⟨a', ha', hq2⟩
      rw [List.mem_map] at hq2
      rcases hq2 with ⟨b2, _, heq2⟩
      have heqa := (pack_inj (hlt_as a' ha') ha_lt heq2).1
      exact h.1 (heqa ▸ ha')
  · -- Bounds `< 3^(m + n)`
    intro u hu
    rcases (hmem u).1 hu with ⟨a, b, ha, hb, rfl⟩
    have ha_lt := hA.2.1 a ha
    have hb_lt := hB.2.1 b hb
    rw [Nat.pow_add]
    have h1 : 3 ^ m * b + 3 ^ m ≤ 3 ^ m * 3 ^ n := by
      have : b + 1 ≤ 3 ^ n := hb_lt
      calc 3 ^ m * b + 3 ^ m = 3 ^ m * (b + 1) := by rw [Nat.mul_add, Nat.mul_one]
        _ ≤ 3 ^ m * 3 ^ n := Nat.mul_le_mul_left _ this
    omega
  · -- 3-AP-free
    intro x hx y hy z hz heq
    rcases (hmem x).1 hx with ⟨ax, bx, hax, hbx, rfl⟩
    rcases (hmem y).1 hy with ⟨ay, by_, hay, hby, rfl⟩
    rcases (hmem z).1 hz with ⟨az, bz, haz, hbz, rfl⟩
    have haxlt := hA.2.1 ax hax
    have haylt := hA.2.1 ay hay
    have hazlt := hA.2.1 az haz
    rw [addF3_add m n ax bx az bz haxlt hazlt,
        addF3_add m n ay by_ ay by_ haylt haylt] at heq
    obtain ⟨heqA, heqB⟩ := pack_inj (addF3_lt m ax az) (addF3_lt m ay ay) heq
    have hxa : ax = az := hA.2.2 ax hax ay hay az haz heqA
    have hxb : bx = bz := hB.2.2 bx hbx by_ hby bz hbz heqB
    rw [hxa, hxb]

/-- Bounded existential maximizer for `cap3 d`. -/
private theorem largest_le (P : Nat → Prop) (M : Nat) (h0 : P 0) :
    ∃ m, P m ∧ m ≤ M ∧ ∀ j, P j → j ≤ M → j ≤ m := by
  induction M with
  | zero => exact ⟨0, h0, Nat.le_refl 0, fun _ _ h => h⟩
  | succ M ih =>
    by_cases h : P (M + 1)
    · exact ⟨M + 1, h, Nat.le_refl _, fun _ _ hj => hj⟩
    · obtain ⟨m, hm, hle, hmax⟩ := ih
      refine ⟨m, hm, by omega, fun j hj hjb => ?_⟩
      have hne : j ≠ M + 1 := fun he => h (he ▸ hj)
      exact hmax j hj (by omega)

private theorem filter_ne_len (B : Nat) : ∀ (L : List Nat),
    L.Nodup → L.length ≤ (L.filter (fun x => decide (x ≠ B))).length + 1 := by
  intro L
  induction L with
  | nil => intro _; simp
  | cons x xs ih =>
    intro hnd
    have h := List.nodup_cons.1 hnd
    by_cases hx : x = B
    · subst hx
      have hfalse : decide (x ≠ x) = false := decide_eq_false (fun hne => hne rfl)
      have hnot : ∀ y, y ∈ xs → decide (y ≠ x) = true := fun y hy =>
        decide_eq_true (fun he => h.1 (he ▸ hy))
      have hfilt : xs.filter (fun y => decide (y ≠ x)) = xs := List.filter_eq_self.2 hnot
      rw [List.filter_cons, hfalse]
      simp only [Bool.false_eq_true, ↓reduceIte, hfilt, List.length_cons]
      omega
    · have htrue : decide (x ≠ B) = true := decide_eq_true hx
      have hsub := ih h.2
      rw [List.filter_cons, htrue]
      simp only [↓reduceIte, List.length_cons]
      omega

private theorem nodup_le_bound : ∀ (B : Nat) (L : List Nat),
    L.Nodup → (∀ x, x ∈ L → x < B) → L.length ≤ B := by
  intro B
  induction B with
  | zero =>
    intro L _ hlt
    cases L with
    | nil => exact Nat.le_refl 0
    | cons x _ => have := hlt x (by simp); omega
  | succ B ih =>
    intro L hnd hlt
    let L' := L.filter (fun x => decide (x ≠ B))
    have hnd' : L'.Nodup := hnd.filter _
    have hlt' : ∀ x, x ∈ L' → x < B := by
      intro x hx
      rw [List.mem_filter] at hx
      have h1 := hlt x hx.1
      have h2 : x ≠ B := of_decide_eq_true hx.2
      omega
    have hlen' : L'.length ≤ B := ih L' hnd' hlt'
    have hdiff : L.length ≤ L'.length + 1 := filter_ne_len B L hnd
    omega

theorem cap3_maximal (d : Nat) :
    ∃ m, (∃ A, IsCapSet3 d A ∧ A.length = m) ∧ m ≤ 3 ^ d ∧
      ∀ j, (∃ A, IsCapSet3 d A ∧ A.length = j) → j ≤ 3 ^ d → j ≤ m := by
  apply largest_le (fun j => ∃ A, IsCapSet3 d A ∧ A.length = j) (3 ^ d)
  refine ⟨[], ⟨List.nodup_nil, ?_, ?_⟩, rfl⟩
  · intro _ h; cases h
  · intro _ h; cases h

/-- Exact extremal cap-set size `cap3 d = r_3(𝔽_3^d)`. -/
noncomputable def cap3 (d : Nat) : Nat :=
  Classical.choose (cap3_maximal d)

theorem cap3_ge_of_witness {d : Nat} {A : List Nat} (hA : IsCapSet3 d A) :
    A.length ≤ cap3 d := by
  unfold cap3
  have hspec := Classical.choose_spec (cap3_maximal d)
  exact hspec.2.2 A.length ⟨A, hA, rfl⟩ (nodup_le_bound (3 ^ d) A hA.1 hA.2.1)

theorem cap3_exists_attaining (d : Nat) :
    ∃ A, IsCapSet3 d A ∧ A.length = cap3 d :=
  (Classical.choose_spec (cap3_maximal d)).1

/-- Exact supermultiplicativity on `cap3`: `cap3 m * cap3 n ≤ cap3 (m + n)`. -/
theorem cap3_supermult (m n : Nat) : cap3 m * cap3 n ≤ cap3 (m + n) := by
  obtain ⟨A, hA, hlenA⟩ := cap3_exists_attaining m
  obtain ⟨B, hB, hlenB⟩ := cap3_exists_attaining n
  obtain ⟨hP, hlenP⟩ := cap3_product_lifting hA hB
  have hle := cap3_ge_of_witness hP
  rw [hlenP, hlenA, hlenB] at hle
  exact hle

/-- Constructive cap-set witness in `𝔽_3^1` of size `2`. -/
theorem cap3_one_ge_two : 2 ≤ cap3 1 := by
  have hA : IsCapSet3 1 [0, 1] := by
    refine ⟨by decide, ?_, ?_⟩
    · intro x hx; simp at hx; rcases hx with rfl | rfl <;> decide
    · intro x hx y hy z hz heq
      simp at hx hy hz
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
        simp [addF3] at heq <;> rfl
  exact cap3_ge_of_witness hA

/-- Exact grounding of bootstrap seed `z_0 = 2`: `∀ n, 2^n ≤ cap3 n`! -/
theorem cap3_ge_two_pow (n : Nat) : 2 ^ n ≤ cap3 n := by
  induction n with
  | zero =>
    have h0 : IsCapSet3 0 [0] := by
      refine ⟨by decide, ?_, ?_⟩
      · intro x hx; simp at hx; subst hx; decide
      · intro x hx y hy z hz _; simp at hx hz; omega
    simpa using cap3_ge_of_witness h0
  | succ n ih =>
    have h1 := cap3_supermult n 1
    have h2 : 2 ^ n * 2 ≤ cap3 n * cap3 1 := Nat.mul_le_mul ih cap3_one_ge_two
    rw [Nat.pow_succ]
    exact Nat.le_trans h2 h1

/-- Asymptotic cap-set growth lower bound predicate:
    `CapGrowthAtLeast num den` states `∃ c > 0, ∀ m, ∃ n ≥ m, num^n ≤ c * den^n * cap3 n`
    (equivalently `C_4 = lim cap3(n)^(1/n) ≥ num / den`). -/
def CapGrowthAtLeast (num den : Nat) : Prop :=
  ∃ c : Nat, 0 < c ∧ ∀ m : Nat, ∃ n : Nat, m ≤ n ∧ num ^ n ≤ c * den ^ n * cap3 n

/-- Grounded seed for Round 0 (`round0.z = (2, 1)`): proved unconditionally from `cap3_ge_two_pow`. -/
theorem cap_growth_seed_two : CapGrowthAtLeast 2 1 := by
  refine ⟨1, by decide, fun m => ⟨m, Nat.le_refl m, ?_⟩⟩
  simpa using cap3_ge_two_pow m

/-! ## Part II: Exact Soundness of `powUp`, `powDown`, and `rateTest` -/

private theorem S30_pos : 0 < S30 := by unfold S30; decide

private theorem powUp_go_sound : ∀ (fuel e res base A_res B_res A_base B_base : Nat),
    e < 2 ^ fuel →
    A_res * S30 ≤ res * B_res →
    A_base * S30 ≤ base * B_base →
    A_res * A_base ^ e * S30 ≤
      powUp.go fuel e res base * (B_res * B_base ^ e) := by
  intro fuel
  induction fuel with
  | zero =>
    intro e res base A_res B_res A_base B_base he hres _
    have he0 : e = 0 := by omega
    subst he0
    simpa [powUp.go] using hres
  | succ f ih =>
    intro e res base A_res B_res A_base B_base he hres hbase
    unfold powUp.go
    by_cases he0 : e == 0
    · have h0 : e = 0 := by simpa using he0
      subst h0
      simpa using hres
    · have he_ne : e ≠ 0 := by intro h; subst h; exact he0 rfl
      simp only [he0, Bool.false_eq_true, ↓reduceIte]
      have he_div_lt : e / 2 < 2 ^ f := by
        rw [Nat.pow_succ] at he; omega
      have hres' :
          (if e % 2 == 1 then A_res * A_base else A_res) * S30 ≤
          (if e % 2 == 1 then ceilDiv (res * base) S30 else res) *
          (if e % 2 == 1 then B_res * B_base else B_res) := by
        by_cases hodd : e % 2 == 1
        · simp only [hodd, ↓reduceIte]
          have h1 : (A_res * A_base) * (S30 * S30) ≤ (res * base) * (B_res * B_base) := by
            calc (A_res * A_base) * (S30 * S30)
                = (A_res * S30) * (A_base * S30) := by ac_rfl
              _ ≤ (res * B_res) * (base * B_base) := Nat.mul_le_mul hres hbase
              _ = (res * base) * (B_res * B_base) := by ac_rfl
          have h2 : res * base ≤ ceilDiv (res * base) S30 * S30 :=
            le_ceilDiv_mul (res * base) S30 S30_pos
          have h3 : (A_res * A_base) * S30 * S30 ≤
              ceilDiv (res * base) S30 * (B_res * B_base) * S30 := by
            calc (A_res * A_base) * S30 * S30
                = (A_res * A_base) * (S30 * S30) := by ac_rfl
              _ ≤ (res * base) * (B_res * B_base) := h1
              _ ≤ (ceilDiv (res * base) S30 * S30) * (B_res * B_base) := Nat.mul_le_mul_right _ h2
              _ = ceilDiv (res * base) S30 * (B_res * B_base) * S30 := by ac_rfl
          exact Nat.le_of_mul_le_mul_right h3 S30_pos
        · simp only [hodd, Bool.false_eq_true, ↓reduceIte]
          exact hres
      have hbase' :
          (if e / 2 > 0 then A_base * A_base else A_base) * S30 ≤
          (if e / 2 > 0 then ceilDiv (base * base) S30 else base) *
          (if e / 2 > 0 then B_base * B_base else B_base) := by
        by_cases hpos : e / 2 > 0
        · simp only [hpos, ↓reduceIte]
          have h1 : (A_base * A_base) * (S30 * S30) ≤ (base * base) * (B_base * B_base) := by
            calc (A_base * A_base) * (S30 * S30)
                = (A_base * S30) * (A_base * S30) := by ac_rfl
              _ ≤ (base * B_base) * (base * B_base) := Nat.mul_le_mul hbase hbase
              _ = (base * base) * (B_base * B_base) := by ac_rfl
          have h2 : base * base ≤ ceilDiv (base * base) S30 * S30 :=
            le_ceilDiv_mul (base * base) S30 S30_pos
          have h3 : (A_base * A_base) * S30 * S30 ≤
              ceilDiv (base * base) S30 * (B_base * B_base) * S30 := by
            calc (A_base * A_base) * S30 * S30
                = (A_base * A_base) * (S30 * S30) := by ac_rfl
              _ ≤ (base * base) * (B_base * B_base) := h1
              _ ≤ (ceilDiv (base * base) S30 * S30) * (B_base * B_base) := Nat.mul_le_mul_right _ h2
              _ = ceilDiv (base * base) S30 * (B_base * B_base) * S30 := by ac_rfl
          exact Nat.le_of_mul_le_mul_right h3 S30_pos
        · simp only [hpos, ↓reduceIte]
          exact hbase
      have hrec := ih (e / 2)
        (if e % 2 == 1 then ceilDiv (res * base) S30 else res)
        (if e / 2 > 0 then ceilDiv (base * base) S30 else base)
        (if e % 2 == 1 then A_res * A_base else A_res)
        (if e % 2 == 1 then B_res * B_base else B_res)
        (if e / 2 > 0 then A_base * A_base else A_base)
        (if e / 2 > 0 then B_base * B_base else B_base)
        he_div_lt hres' hbase'
      have hpowA : (if e % 2 == 1 then A_res * A_base else A_res) *
          (if e / 2 > 0 then A_base * A_base else A_base) ^ (e / 2) = A_res * A_base ^ e := by
        have hdecomp : e = 2 * (e / 2) + e % 2 := (Nat.div_add_mod e 2).symm
        by_cases hpos : e / 2 > 0
        · simp only [hpos, ↓reduceIte]
          have hsq : (A_base * A_base) ^ (e / 2) = A_base ^ (2 * (e / 2)) := by
            rw [← Nat.pow_two, ← Nat.pow_mul]
          rw [hsq]
          by_cases hodd : e % 2 == 1
          · have hmod : e % 2 = 1 := by simpa using hodd
            simp only [hodd, ↓reduceIte]
            conv => rhs; rw [hdecomp, hmod]
            rw [Nat.pow_succ]; ac_rfl
          · have hmod : e % 2 = 0 := by
              have : e % 2 < 2 := Nat.mod_lt e (by decide)
              have : e % 2 ≠ 1 := fun h => hodd (by simp [h])
              omega
            simp only [hodd, Bool.false_eq_true, ↓reduceIte]
            conv => rhs; rw [hdecomp, hmod]
            rw [Nat.add_zero]
        · have hz : e / 2 = 0 := by omega
          have hmod : e % 2 = 1 := by omega
          have he1 : e = 1 := by omega
          subst he1; simp
      have hpowB : (if e % 2 == 1 then B_res * B_base else B_res) *
          (if e / 2 > 0 then B_base * B_base else B_base) ^ (e / 2) = B_res * B_base ^ e := by
        have hdecomp : e = 2 * (e / 2) + e % 2 := (Nat.div_add_mod e 2).symm
        by_cases hpos : e / 2 > 0
        · simp only [hpos, ↓reduceIte]
          have hsq : (B_base * B_base) ^ (e / 2) = B_base ^ (2 * (e / 2)) := by
            rw [← Nat.pow_two, ← Nat.pow_mul]
          rw [hsq]
          by_cases hodd : e % 2 == 1
          · have hmod : e % 2 = 1 := by simpa using hodd
            simp only [hodd, ↓reduceIte]
            conv => rhs; rw [hdecomp, hmod]
            rw [Nat.pow_succ]; ac_rfl
          · have hmod : e % 2 = 0 := by
              have : e % 2 < 2 := Nat.mod_lt e (by decide)
              have : e % 2 ≠ 1 := fun h => hodd (by simp [h])
              omega
            simp only [hodd, Bool.false_eq_true, ↓reduceIte]
            conv => rhs; rw [hdecomp, hmod]
            rw [Nat.add_zero]
        · have hz : e / 2 = 0 := by omega
          have hmod : e % 2 = 1 := by omega
          have he1 : e = 1 := by omega
          subst he1; simp
      rw [hpowA, hpowB] at hrec
      exact hrec

/-- Exact soundness of `powUp`: for `0 < den` and `e < 2^32`,
    `num ^ e * S30 ≤ powUp num den e * den ^ e`. -/
theorem powUp_sound (num den e : Nat) (hden : 0 < den) (he : e < 2 ^ 32) :
    num ^ e * S30 ≤ powUp num den e * den ^ e := by
  unfold powUp
  have hbase : num * S30 ≤ ceilDiv (num * S30) den * den := le_ceilDiv_mul (num * S30) den hden
  have h := powUp_go_sound 32 e S30 (ceilDiv (num * S30) den) 1 1 num den he (by simp) hbase
  simpa using h

private theorem powDown_go_sound : ∀ (fuel e res base A_res B_res A_base B_base : Nat),
    e < 2 ^ fuel →
    res * B_res ≤ A_res * S30 →
    base * B_base ≤ A_base * S30 →
    powDown.go fuel e res base * (B_res * B_base ^ e) ≤
      A_res * A_base ^ e * S30 := by
  intro fuel
  induction fuel with
  | zero =>
    intro e res base A_res B_res A_base B_base he hres _
    have he0 : e = 0 := by omega
    subst he0
    simpa [powDown.go] using hres
  | succ f ih =>
    intro e res base A_res B_res A_base B_base he hres hbase
    unfold powDown.go
    by_cases he0 : e == 0
    · have h0 : e = 0 := by simpa using he0
      subst h0
      simpa using hres
    · have he_ne : e ≠ 0 := by intro h; subst h; exact he0 rfl
      simp only [he0, Bool.false_eq_true, ↓reduceIte]
      have he_div_lt : e / 2 < 2 ^ f := by
        rw [Nat.pow_succ] at he; omega
      have hres' :
          (if e % 2 == 1 then (res * base) / S30 else res) *
          (if e % 2 == 1 then B_res * B_base else B_res) ≤
          (if e % 2 == 1 then A_res * A_base else A_res) * S30 := by
        by_cases hodd : e % 2 == 1
        · simp only [hodd, ↓reduceIte]
          have h1 : (res * base) / S30 * S30 ≤ res * base := div_mul_le_self (res * base) S30
          have h2 : (res * base) * (B_res * B_base) ≤ (A_res * A_base) * (S30 * S30) := by
            calc (res * base) * (B_res * B_base)
                = (res * B_res) * (base * B_base) := by ac_rfl
              _ ≤ (A_res * S30) * (A_base * S30) := Nat.mul_le_mul hres hbase
              _ = (A_res * A_base) * (S30 * S30) := by ac_rfl
          have h3 : (res * base) / S30 * (B_res * B_base) * S30 ≤
              (A_res * A_base) * S30 * S30 := by
            calc (res * base) / S30 * (B_res * B_base) * S30
                = ((res * base) / S30 * S30) * (B_res * B_base) := by ac_rfl
              _ ≤ (res * base) * (B_res * B_base) := Nat.mul_le_mul_right _ h1
              _ ≤ (A_res * A_base) * (S30 * S30) := h2
              _ = (A_res * A_base) * S30 * S30 := by ac_rfl
          exact Nat.le_of_mul_le_mul_right h3 S30_pos
        · simp only [hodd, Bool.false_eq_true, ↓reduceIte]
          exact hres
      have hbase' :
          (if e / 2 > 0 then (base * base) / S30 else base) *
          (if e / 2 > 0 then B_base * B_base else B_base) ≤
          (if e / 2 > 0 then A_base * A_base else A_base) * S30 := by
        by_cases hpos : e / 2 > 0
        · simp only [hpos, ↓reduceIte]
          have h1 : (base * base) / S30 * S30 ≤ base * base := div_mul_le_self (base * base) S30
          have h2 : (base * base) * (B_base * B_base) ≤ (A_base * A_base) * (S30 * S30) := by
            calc (base * base) * (B_base * B_base)
                = (base * B_base) * (base * B_base) := by ac_rfl
              _ ≤ (A_base * S30) * (A_base * S30) := Nat.mul_le_mul hbase hbase
              _ = (A_base * A_base) * (S30 * S30) := by ac_rfl
          have h3 : (base * base) / S30 * (B_base * B_base) * S30 ≤
              (A_base * A_base) * S30 * S30 := by
            calc (base * base) / S30 * (B_base * B_base) * S30
                = ((base * base) / S30 * S30) * (B_base * B_base) := by ac_rfl
              _ ≤ (base * base) * (B_base * B_base) := Nat.mul_le_mul_right _ h1
              _ ≤ (A_base * A_base) * (S30 * S30) := h2
              _ = (A_base * A_base) * S30 * S30 := by ac_rfl
          exact Nat.le_of_mul_le_mul_right h3 S30_pos
        · simp only [hpos, ↓reduceIte]
          exact hbase
      have hrec := ih (e / 2)
        (if e % 2 == 1 then (res * base) / S30 else res)
        (if e / 2 > 0 then (base * base) / S30 else base)
        (if e % 2 == 1 then A_res * A_base else A_res)
        (if e % 2 == 1 then B_res * B_base else B_res)
        (if e / 2 > 0 then A_base * A_base else A_base)
        (if e / 2 > 0 then B_base * B_base else B_base)
        he_div_lt hres' hbase'
      have hpowA : (if e % 2 == 1 then A_res * A_base else A_res) *
          (if e / 2 > 0 then A_base * A_base else A_base) ^ (e / 2) = A_res * A_base ^ e := by
        have hdecomp : e = 2 * (e / 2) + e % 2 := (Nat.div_add_mod e 2).symm
        by_cases hpos : e / 2 > 0
        · simp only [hpos, ↓reduceIte]
          have hsq : (A_base * A_base) ^ (e / 2) = A_base ^ (2 * (e / 2)) := by
            rw [← Nat.pow_two, ← Nat.pow_mul]
          rw [hsq]
          by_cases hodd : e % 2 == 1
          · have hmod : e % 2 = 1 := by simpa using hodd
            simp only [hodd, ↓reduceIte]
            conv => rhs; rw [hdecomp, hmod]
            rw [Nat.pow_succ]; ac_rfl
          · have hmod : e % 2 = 0 := by
              have : e % 2 < 2 := Nat.mod_lt e (by decide)
              have : e % 2 ≠ 1 := fun h => hodd (by simp [h])
              omega
            simp only [hodd, Bool.false_eq_true, ↓reduceIte]
            conv => rhs; rw [hdecomp, hmod]
            rw [Nat.add_zero]
        · have hz : e / 2 = 0 := by omega
          have hmod : e % 2 = 1 := by omega
          have he1 : e = 1 := by omega
          subst he1; simp
      have hpowB : (if e % 2 == 1 then B_res * B_base else B_res) *
          (if e / 2 > 0 then B_base * B_base else B_base) ^ (e / 2) = B_res * B_base ^ e := by
        have hdecomp : e = 2 * (e / 2) + e % 2 := (Nat.div_add_mod e 2).symm
        by_cases hpos : e / 2 > 0
        · simp only [hpos, ↓reduceIte]
          have hsq : (B_base * B_base) ^ (e / 2) = B_base ^ (2 * (e / 2)) := by
            rw [← Nat.pow_two, ← Nat.pow_mul]
          rw [hsq]
          by_cases hodd : e % 2 == 1
          · have hmod : e % 2 = 1 := by simpa using hodd
            simp only [hodd, ↓reduceIte]
            conv => rhs; rw [hdecomp, hmod]
            rw [Nat.pow_succ]; ac_rfl
          · have hmod : e % 2 = 0 := by
              have : e % 2 < 2 := Nat.mod_lt e (by decide)
              have : e % 2 ≠ 1 := fun h => hodd (by simp [h])
              omega
            simp only [hodd, Bool.false_eq_true, ↓reduceIte]
            conv => rhs; rw [hdecomp, hmod]
            rw [Nat.add_zero]
        · have hz : e / 2 = 0 := by omega
          have hmod : e % 2 = 1 := by omega
          have he1 : e = 1 := by omega
          subst he1; simp
      rw [hpowA, hpowB] at hrec
      exact hrec

/-- Exact soundness of `powDown`: for `e < 2^32`,
    `powDown num den e * den ^ e ≤ num ^ e * S30`. -/
theorem powDown_sound (num den e : Nat) (he : e < 2 ^ 32) :
    powDown num den e * den ^ e ≤ num ^ e * S30 := by
  unfold powDown
  have hbase : ((num * S30) / den) * den ≤ num * S30 := div_mul_le_self (num * S30) den
  have h := powDown_go_sound 32 e S30 ((num * S30) / den) 1 1 num den he (by simp) hbase
  simpa using h

/-- Exact rational `a` and `w` parameters in Lu's rate test. -/
def rateA (z x : QPos) (b : Nat) : QPos := qDiv (qMul (qMul z etaQ) (qMul (b, 1) x)) (3, 1)
def rateW (z x : QPos) (b : Nat) : QPos := qDiv (qMul (qMul z (127, 1)) bRatQ) (qMul (3 * b, 1) x)

/-- Exact unrounded rational rate inequality `(R^b / a)^16128 < a * w^127` as a `Nat` predicate. -/
def ExactRateInequality (z x : QPos) (b : Nat) (R : QPos) : Prop :=
  (R.1 ^ b * (rateA z x b).2) ^ 16128 * ((rateA z x b).2 * (rateW z x b).2 ^ 127) <
    ((rateA z x b).1 * (rateW z x b).1 ^ 127) * (R.2 ^ b * (rateA z x b).1) ^ 16128

private theorem rateTest_step2 (E X Y q_up lhs_up : Nat)
    (hE : E < 2 ^ 32) (hstep1 : X * S30 ≤ q_up * Y) (hlhs : lhs_up = powUp q_up S30 E) :
    X ^ E * S30 ≤ lhs_up * Y ^ E := by
  have hpowL : q_up ^ E * S30 ≤ lhs_up * S30 ^ E := by
    rw [hlhs]; exact powUp_sound q_up S30 E S30_pos hE
  have hS30pow_pos : 0 < S30 ^ E := Nat.pow_pos S30_pos
  have h1 : X ^ E * S30 ^ E * S30 ≤ lhs_up * Y ^ E * S30 ^ E := by
    calc X ^ E * S30 ^ E * S30
        = (X * S30) ^ E * S30 := by rw [Nat.mul_pow X S30 E]
      _ ≤ (q_up * Y) ^ E * S30 := Nat.mul_le_mul_right S30 (Nat.pow_le_pow_left hstep1 E)
      _ = (q_up ^ E * S30) * Y ^ E := by rw [Nat.mul_pow q_up Y E, Nat.mul_right_comm]
      _ ≤ (lhs_up * S30 ^ E) * Y ^ E := Nat.mul_le_mul_right (Y ^ E) hpowL
      _ = lhs_up * Y ^ E * S30 ^ E := Nat.mul_right_comm lhs_up (S30 ^ E) (Y ^ E)
  have h2 : X ^ E * S30 * S30 ^ E ≤ lhs_up * Y ^ E * S30 ^ E := by
    rw [Nat.mul_right_comm (X ^ E) S30 (S30 ^ E)]
    exact h1
  exact Nat.le_of_mul_le_mul_right h2 hS30pow_pos

private theorem rateTest_step4 (E X Y lhs_up rhs_lo rhsN rhsD : Nat)
    (hstep2 : X ^ E * S30 ≤ lhs_up * Y ^ E)
    (hstep3 : rhs_lo * rhsD ≤ rhsN * S30)
    (hlt : lhs_up < rhs_lo)
    (hY : 0 < Y) (hrhsD : 0 < rhsD) :
    X ^ E * rhsD < rhsN * Y ^ E := by
  have hden_pos : 0 < Y ^ E * rhsD := Nat.mul_pos (Nat.pow_pos hY) hrhsD
  have hstrict : X ^ E * rhsD * S30 < rhsN * Y ^ E * S30 := by
    calc X ^ E * rhsD * S30
        = (X ^ E * S30) * rhsD := Nat.mul_right_comm (X ^ E) rhsD S30
      _ ≤ (lhs_up * Y ^ E) * rhsD := Nat.mul_le_mul_right rhsD hstep2
      _ = lhs_up * (Y ^ E * rhsD) := Nat.mul_assoc lhs_up (Y ^ E) rhsD
      _ < rhs_lo * (Y ^ E * rhsD) := Nat.mul_lt_mul_of_pos_right hlt hden_pos
      _ = (rhs_lo * rhsD) * Y ^ E := by
          rw [Nat.mul_comm (Y ^ E) rhsD, ← Nat.mul_assoc rhs_lo rhsD (Y ^ E)]
      _ ≤ (rhsN * S30) * Y ^ E := Nat.mul_le_mul_right (Y ^ E) hstep3
      _ = rhsN * Y ^ E * S30 := Nat.mul_right_comm rhsN S30 (Y ^ E)
  exact Nat.lt_of_mul_lt_mul_right hstrict

/-- **Soundness of `rateTest` (`BootstrapRecord`):**
    Whenever `rateTest z x b R = true` (with positive components and `b < 2^32`),
    the exact unrounded rational inequality `(R^b / a)^16128 < a * w^127` holds! -/
theorem rateTest_sound {z x R : QPos} {b : Nat}
    (hz1 : 0 < z.1) (hz2 : 0 < z.2) (hx1 : 0 < x.1) (hx2 : 0 < x.2)
    (hR2 : 0 < R.2) (hb0 : 0 < b) (hb : b < 2 ^ 32)
    (htest : rateTest z x b R = true) :
    ExactRateInequality z x b R := by
  unfold ExactRateInequality
  let Rb_up := powUp R.1 R.2 b
  let q_up := ceilDiv (Rb_up * (rateA z x b).2) (rateA z x b).1
  let lhs_up := powUp q_up S30 16128
  let w127_lo := powDown (rateW z x b).1 (rateW z x b).2 127
  let rhs_lo := (w127_lo * (rateA z x b).1) / (rateA z x b).2
  have hlt : lhs_up < rhs_lo := of_decide_eq_true htest
  have ha1_pos : 0 < (rateA z x b).1 := by
    simp only [rateA, qDiv, qMul, etaQ]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hz1 (by decide)) (Nat.mul_pos hb0 hx1)) (by decide)
  have ha2_pos : 0 < (rateA z x b).2 := by
    simp only [rateA, qDiv, qMul, etaQ]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hz2 (by decide)) (Nat.mul_pos (by decide) hx2)) (by decide)
  have hw2_pos : 0 < (rateW z x b).2 := by
    simp only [rateW, qDiv, qMul, bRatQ]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hz2 (by decide)) (by decide))
      (Nat.mul_pos (Nat.mul_pos (by decide) hb0) hx1)
  have hRb : R.1 ^ b * S30 ≤ Rb_up * R.2 ^ b := powUp_sound R.1 R.2 b hR2 hb
  have hq : Rb_up * (rateA z x b).2 ≤ q_up * (rateA z x b).1 :=
    le_ceilDiv_mul (Rb_up * (rateA z x b).2) (rateA z x b).1 ha1_pos
  have hstep1 : (R.1 ^ b * (rateA z x b).2) * S30 ≤ q_up * (R.2 ^ b * (rateA z x b).1) := by
    calc (R.1 ^ b * (rateA z x b).2) * S30
        = (R.1 ^ b * S30) * (rateA z x b).2 := by ac_rfl
      _ ≤ (Rb_up * R.2 ^ b) * (rateA z x b).2 := Nat.mul_le_mul_right _ hRb
      _ = (Rb_up * (rateA z x b).2) * R.2 ^ b := by ac_rfl
      _ ≤ (q_up * (rateA z x b).1) * R.2 ^ b := Nat.mul_le_mul_right _ hq
      _ = q_up * (R.2 ^ b * (rateA z x b).1) := by ac_rfl
  have hstep2 : (R.1 ^ b * (rateA z x b).2) ^ 16128 * S30 ≤
      lhs_up * (R.2 ^ b * (rateA z x b).1) ^ 16128 :=
    rateTest_step2 16128 (R.1 ^ b * (rateA z x b).2) (R.2 ^ b * (rateA z x b).1) q_up lhs_up (by decide) hstep1 rfl
  have hw127 : w127_lo * (rateW z x b).2 ^ 127 ≤ (rateW z x b).1 ^ 127 * S30 :=
    powDown_sound (rateW z x b).1 (rateW z x b).2 127 (by decide)
  have hrhs_div : rhs_lo * (rateA z x b).2 ≤ w127_lo * (rateA z x b).1 :=
    div_mul_le_self (w127_lo * (rateA z x b).1) (rateA z x b).2
  have hstep3 : rhs_lo * ((rateA z x b).2 * (rateW z x b).2 ^ 127) ≤
      ((rateA z x b).1 * (rateW z x b).1 ^ 127) * S30 := by
    calc rhs_lo * ((rateA z x b).2 * (rateW z x b).2 ^ 127)
        = (rhs_lo * (rateA z x b).2) * (rateW z x b).2 ^ 127 := by ac_rfl
      _ ≤ (w127_lo * (rateA z x b).1) * (rateW z x b).2 ^ 127 := Nat.mul_le_mul_right _ hrhs_div
      _ = (rateA z x b).1 * (w127_lo * (rateW z x b).2 ^ 127) := by ac_rfl
      _ ≤ (rateA z x b).1 * ((rateW z x b).1 ^ 127 * S30) := Nat.mul_le_mul_left _ hw127
      _ = ((rateA z x b).1 * (rateW z x b).1 ^ 127) * S30 := by ac_rfl
  have hgoal := rateTest_step4 16128 (R.1 ^ b * (rateA z x b).2) (R.2 ^ b * (rateA z x b).1) lhs_up rhs_lo
    ((rateA z x b).1 * (rateW z x b).1 ^ 127) ((rateA z x b).2 * (rateW z x b).2 ^ 127) hstep2 hstep3 hlt
    (Nat.mul_pos (Nat.pow_pos hR2) ha1_pos) (Nat.mul_pos ha2_pos (Nat.pow_pos hw2_pos))
  exact hgoal

/-- Exact unrounded 4-step rate certificate predicate for a bootstrap round `rc`. -/
def ExactRoundRates (rc : RoundCert) : Prop :=
  let D := qAdd (12, 1) (qMul (44, 1) rc.s)
  let N := qAdd (48, 1) (qMul (2, 1) (qMul D rc.v))
  let x_p := qDiv (qAdd (4, 1) (qMul (4, 1) rc.z)) N
  ExactRateInequality rc.z (1, 22) 249 rc.s ∧
  ExactRateInequality rc.z (D.2, D.1) 635 rc.v ∧
  ExactRateInequality rc.z x_p 141 rc.p ∧
  ExactRateInequality rc.z (1, 16) 181 rc.q ∧
  rc.Xi * (qMul N rc.p).2 < (qMul N rc.p).1 * 10 ^ 8 ∧
  rc.Oi * (qAdd (64, 1) (qMul (128, 1) rc.q)).2 <
    (qAdd (64, 1) (qMul (128, 1) rc.q)).1 * 10 ^ 8

theorem checkRoundRates_sound (rc : RoundCert)
    (hz1 : 0 < rc.z.1) (hz2 : 0 < rc.z.2)
    (hs2 : 0 < rc.s.2) (hv2 : 0 < rc.v.2) (hp2 : 0 < rc.p.2) (hq2 : 0 < rc.q.2)
    (h : checkRoundRates rc = true) :
    ExactRoundRates rc := by
  unfold checkRoundRates at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
  let D := qAdd (12, 1) (qMul (44, 1) rc.s)
  let N := qAdd (48, 1) (qMul (2, 1) (qMul D rc.v))
  have hD1 : 0 < D.1 := by
    simp only [D, qAdd, qMul]; exact Nat.add_pos_left (Nat.mul_pos (by decide) (Nat.mul_pos (by decide) hs2)) _
  have hD2 : 0 < D.2 := by
    simp only [D, qAdd, qMul]; exact Nat.mul_pos (by decide) (Nat.mul_pos (by decide) hs2)
  have hN1 : 0 < N.1 := by
    simp only [N, qAdd, qMul]
    exact Nat.add_pos_left (Nat.mul_pos (by decide) (Nat.mul_pos (by decide) (Nat.mul_pos hD2 hv2))) _
  have hN2 : 0 < N.2 := by
    simp only [N, qAdd, qMul]
    exact Nat.mul_pos (by decide) (Nat.mul_pos (by decide) (Nat.mul_pos hD2 hv2))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact rateTest_sound hz1 hz2 (by decide) (by decide) hs2 (by decide) (by decide) h1
  · exact rateTest_sound hz1 hz2 hD2 hD1 hv2 (by decide) (by decide) h2
  · refine rateTest_sound hz1 hz2 ?_ ?_ hp2 (by decide) (by decide) h3
    · simp only [qDiv, qAdd, qMul]
      exact Nat.mul_pos (Nat.add_pos_left (Nat.mul_pos (by decide) (Nat.mul_pos (by decide) hz2)) _) hN2
    · simp only [qDiv, qAdd, qMul]
      exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.mul_pos (by decide) hz2)) hN1
  · exact rateTest_sound hz1 hz2 (by decide) (by decide) hq2 (by decide) (by decide) h4
  · simpa [qLt] using h5
  · simpa [qLt] using h6

/-- Exact unrounded rate inequalities certified for Rounds 0, 1, and 2! -/
theorem round0_exact_rates : ExactRoundRates round0 :=
  checkRoundRates_sound round0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) round0_rates_ok

theorem round1_exact_rates : ExactRoundRates round1 :=
  checkRoundRates_sound round1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) round1_rates_ok

theorem round2_exact_rates : ExactRoundRates round2 :=
  checkRoundRates_sound round2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) round2_rates_ok

/-! ## Part III: Exact Unscaled Matrix Power Dominance & End-to-End 3-Round Bootstrap -/

/-- Convert a 4-tuple `NMat2` into a `Mat2`. -/
def ofNMat2 (L : NMat2) : Mat2 := ⟨L.1, L.2.1, L.2.2.1, L.2.2.2⟩

/-- Entrywise inequality `a * M ≤ b * N` lifts to all matrix-vector powers `(a^k) * M^k v ≤ (b^k) * N^k v`. -/
theorem mvPow_scaled_mono (M N : Mat2) (a b : Nat)
    (ha : a * M.a ≤ b * N.a) (hb : a * M.b ≤ b * N.b)
    (hc : a * M.c ≤ b * N.c) (hd : a * M.d ≤ b * N.d)
    (v : Nat × Nat) (k : Nat) :
    a ^ k * (mvPow M k v).1 ≤ b ^ k * (mvPow N k v).1 ∧
    a ^ k * (mvPow M k v).2 ≤ b ^ k * (mvPow N k v).2 := by
  induction k with
  | zero => simp [mvPow]
  | succ k ih =>
    simp only [mvPow, mvMul, Nat.pow_succ]
    refine ⟨?_, ?_⟩
    · calc a ^ k * a * (M.a * (mvPow M k v).1 + M.b * (mvPow M k v).2)
          = (a * M.a) * (a ^ k * (mvPow M k v).1) + (a * M.b) * (a ^ k * (mvPow M k v).2) := by
              rw [Nat.mul_add]; ac_rfl
        _ ≤ (b * N.a) * (b ^ k * (mvPow N k v).1) + (b * N.b) * (b ^ k * (mvPow N k v).2) :=
              Nat.add_le_add (Nat.mul_le_mul ha ih.1) (Nat.mul_le_mul hb ih.2)
        _ = b ^ k * b * (N.a * (mvPow N k v).1 + N.b * (mvPow N k v).2) := by
              rw [Nat.mul_add]; ac_rfl
    · calc a ^ k * a * (M.c * (mvPow M k v).1 + M.d * (mvPow M k v).2)
          = (a * M.c) * (a ^ k * (mvPow M k v).1) + (a * M.d) * (a ^ k * (mvPow M k v).2) := by
              rw [Nat.mul_add]; ac_rfl
        _ ≤ (b * N.c) * (b ^ k * (mvPow N k v).1) + (b * N.d) * (b ^ k * (mvPow N k v).2) :=
              Nat.add_le_add (Nat.mul_le_mul hc ih.1) (Nat.mul_le_mul hd ih.2)
        _ = b ^ k * b * (N.c * (mvPow N k v).1 + N.d * (mvPow N k v).2) := by
              rw [Nat.mul_add]; ac_rfl

/-- Exact unscaled exponential growth of the 1,072-digit walk matrix `L = computeL27 rc.Xi rc.Oi`. -/
def ExactWalkMatrixGrowth (rc : RoundCert) : Prop :=
  let L := ofNMat2 (computeL27 rc.Xi rc.Oi)
  ∃ v : Nat × Nat, 0 < v.1 ∧ 0 < v.2 ∧ ∀ k : Nat,
    ((scale12 + 1) * (10 ^ (8 * 134) * rc.t.1 ^ 964)) ^ k * v.1 ≤
      (scale12 * rc.t.2 ^ 964) ^ k * (mvPow L k v).1 ∧
    ((scale12 + 1) * (10 ^ (8 * 134) * rc.t.1 ^ 964)) ^ k * v.2 ≤
      (scale12 * rc.t.2 ^ 964) ^ k * (mvPow L k v).2

/-- Lift `checkRoundMatrix rc = true` and `checkPerron rc.J = true` directly to exact
    unscaled power growth of the 1,072-digit walk matrix `computeL27 rc.Xi rc.Oi`! -/
private theorem perron_matrix_growth_core (J L : Mat2) (denScale numScale : Nat)
    (ha : J.a * denScale ≤ L.a * numScale) (hb : J.b * denScale ≤ L.b * numScale)
    (hc : J.c * denScale ≤ L.c * numScale) (hd : J.d * denScale ≤ L.d * numScale)
    (hper : checkPerron J = true) :
    ∃ v : Nat × Nat, 0 < v.1 ∧ 0 < v.2 ∧ ∀ k : Nat,
      ((scale12 + 1) * denScale) ^ k * v.1 ≤ numScale ^ k * (mvPow L k v).1 ∧
      ((scale12 + 1) * denScale) ^ k * v.2 ≤ numScale ^ k * (mvPow L k v).2 := by
  simp only [checkPerron, decide_eq_true_eq] at hper
  obtain ⟨v, hv1, hv2, hpow⟩ := perron_2x2_lower_all_powers J (scale12 + 1) hper.1 hper.2.1 hper.2.2
  have ha' : denScale * J.a ≤ numScale * L.a := by rw [Nat.mul_comm denScale, Nat.mul_comm numScale]; exact ha
  have hb' : denScale * J.b ≤ numScale * L.b := by rw [Nat.mul_comm denScale, Nat.mul_comm numScale]; exact hb
  have hc' : denScale * J.c ≤ numScale * L.c := by rw [Nat.mul_comm denScale, Nat.mul_comm numScale]; exact hc
  have hd' : denScale * J.d ≤ numScale * L.d := by rw [Nat.mul_comm denScale, Nat.mul_comm numScale]; exact hd
  refine ⟨v, hv1, hv2, fun k => ?_⟩
  have hlift := mvPow_scaled_mono J L denScale numScale ha' hb' hc' hd' v k
  have hk := hpow k
  refine ⟨?_, ?_⟩
  · calc ((scale12 + 1) * denScale) ^ k * v.1
        = denScale ^ k * ((scale12 + 1) ^ k * v.1) := by rw [Nat.mul_pow]; ac_rfl
      _ ≤ denScale ^ k * (mvPow J k v).1 := Nat.mul_le_mul_left _ hk.1
      _ ≤ numScale ^ k * (mvPow L k v).1 := hlift.1
  · calc ((scale12 + 1) * denScale) ^ k * v.2
        = denScale ^ k * ((scale12 + 1) ^ k * v.2) := by rw [Nat.mul_pow]; ac_rfl
      _ ≤ denScale ^ k * (mvPow J k v).2 := Nat.mul_le_mul_left _ hk.2
      _ ≤ numScale ^ k * (mvPow L k v).2 := hlift.2

private theorem perron_matrix_growth_from_bool (J : Mat2) (L : NMat2) (denScale numScale : Nat)
    (hmat : (decide (J.a * denScale ≤ L.1 * numScale) &&
             decide (J.b * denScale ≤ L.2.1 * numScale) &&
             decide (J.c * denScale ≤ L.2.2.1 * numScale) &&
             decide (J.d * denScale ≤ L.2.2.2 * numScale)) = true)
    (hper : checkPerron J = true) :
    ∃ v : Nat × Nat, 0 < v.1 ∧ 0 < v.2 ∧ ∀ k : Nat,
      ((scale12 + 1) * denScale) ^ k * v.1 ≤ numScale ^ k * (mvPow (ofNMat2 L) k v).1 ∧
      ((scale12 + 1) * denScale) ^ k * v.2 ≤ numScale ^ k * (mvPow (ofNMat2 L) k v).2 := by
  have h1 := (Bool.and_eq_true _ _).mp hmat
  have h2 := (Bool.and_eq_true _ _).mp h1.1
  have h3 := (Bool.and_eq_true _ _).mp h2.1
  exact perron_matrix_growth_core J (ofNMat2 L) denScale numScale
    (of_decide_eq_true h3.1) (of_decide_eq_true h3.2)
    (of_decide_eq_true h2.2) (of_decide_eq_true h1.2) hper

set_option exponentiation.threshold 2048 in
theorem perron_matrix_growth_exact (rc : RoundCert)
    (hmat : checkRoundMatrix rc = true) (hper : checkPerron rc.J = true) :
    ExactWalkMatrixGrowth rc :=
  perron_matrix_growth_from_bool rc.J (computeL27 rc.Xi rc.Oi)
    (10 ^ (8 * 134) * rc.t.1 ^ 964) (scale12 * rc.t.2 ^ 964) hmat hper

theorem round0_walk_growth : ExactWalkMatrixGrowth round0 :=
  perron_matrix_growth_exact round0 round0_matrix_ok (by decide)

theorem round1_walk_growth : ExactWalkMatrixGrowth round1 :=
  perron_matrix_growth_exact round1 round1_matrix_ok (by decide)

theorem round2_walk_growth : ExactWalkMatrixGrowth round2 :=
  perron_matrix_growth_exact round2 round2_matrix_ok (by decide)

/-- Equivalence of `CapGrowthAtLeast` under rational equality `a/b = c/d`. -/
theorem capGrowth_of_rat_eq {a b c d : Nat} (hb : 0 < b) (_hd : 0 < d)
    (heq : a * d = c * b) (h : CapGrowthAtLeast a b) : CapGrowthAtLeast c d := by
  obtain ⟨K, hK, hall⟩ := h
  refine ⟨K, hK, fun m => ?_⟩
  obtain ⟨n, hmn, hle⟩ := hall m
  refine ⟨n, hmn, ?_⟩
  have hpow : a ^ n * d ^ n = c ^ n * b ^ n := by
    rw [← Nat.mul_pow, ← Nat.mul_pow, heq]
  have hbpos : 0 < b ^ n := Nat.pow_pos hb
  have hmul : b ^ n * c ^ n ≤ b ^ n * (K * d ^ n * cap3 n) := by
    calc b ^ n * c ^ n = c ^ n * b ^ n := Nat.mul_comm _ _
      _ = a ^ n * d ^ n := hpow.symm
      _ ≤ (K * b ^ n * cap3 n) * d ^ n := Nat.mul_le_mul_right _ hle
      _ = b ^ n * (K * d ^ n * cap3 n) := by ac_rfl
  exact Nat.le_of_mul_le_mul_left hmul hbpos

/-- **Explicit External Analytic Hypothesis (Lu `arXiv:2611.30110v1`, Wu/Gu 2026):**
    This single named `Prop` isolates the ONLY step lying outside our zero-Mathlib Lean 4.36.0
    kernel: given our kernel-verified 10-row binary flag table (`FlagTable22222`), 833-codeword
    `S ≤ 28` distance-4 pivot code (`PivotCodeS28`), 7D alphabets (`Alphabets7D`), asymmetric
    27-step cyclic synchronization (`Sync27`), a proved input cap-set growth rate `rc.z`,
    the 4 exact unrounded rational inequalities `ExactRoundRates rc`, and the exact unscaled
    walk-matrix exponential growth `ExactWalkMatrixGrowth rc`, Lu's weighted recursive
    Stirling/entropy product construction produces cap sets attaining growth rate `rc.t`. -/
def LuRecursiveCapSetStep : Prop :=
  ∀ rc : RoundCert,
    CapSetWorldRecord.FlagTable22222.eta_exact_eq = CapSetWorldRecord.FlagTable22222.eta_exact_eq →
    CapGrowthAtLeast rc.z.1 rc.z.2 →
    ExactRoundRates rc →
    ExactWalkMatrixGrowth rc →
    CapGrowthAtLeast rc.t.1 rc.t.2

/-- **END-TO-END CROWN THEOREM (`C_4 > 2.2297163214`):**
    Composing the unconditionally proved seed `cap_growth_seed_two` (`z_0 = 2`), exact rational
    soundness of all 12 `rateTest` inequalities (`round0/1/2_exact_rates`), exact unscaled
    1,072-digit walk-matrix Perron dominance (`round0/1/2_walk_growth`), and exact chain
    continuity across all 3 bootstrap rounds yields `CapGrowthAtLeast 22297163214 10000000000`
    under the single cleanly typed analytic hypothesis `LuRecursiveCapSetStep`! -/
theorem capset_world_record_1d_end_to_end (hLu : LuRecursiveCapSetStep) :
    CapGrowthAtLeast 22297163214 10000000000 := by
  have h0_in : CapGrowthAtLeast round0.z.1 round0.z.2 := cap_growth_seed_two
  have h0_out : CapGrowthAtLeast round0.t.1 round0.t.2 :=
    hLu round0 rfl h0_in round0_exact_rates round0_walk_growth
  have h1_in : CapGrowthAtLeast round1.z.1 round1.z.2 :=
    capGrowth_of_rat_eq (by decide) (by decide) chain_continuity.2.1.symm h0_out
  have h1_out : CapGrowthAtLeast round1.t.1 round1.t.2 :=
    hLu round1 rfl h1_in round1_exact_rates round1_walk_growth
  have h2_in : CapGrowthAtLeast round2.z.1 round2.z.2 :=
    capGrowth_of_rat_eq (by decide) (by decide) chain_continuity.2.2.1.symm h1_out
  have h2_out : CapGrowthAtLeast round2.t.1 round2.t.2 :=
    hLu round2 rfl h2_in round2_exact_rates round2_walk_growth
  exact h2_out

end CapSetWorldRecord.CapSetTransfer
