import IntervalMaximum

/-!
# Uniform `k`-Independent Saturation Incidence, Universal Prime-Base Lifting, and Sub-`N^{4/5}` Infinite `k = 5` Saturation Upper Bounds (`P5 Q10`)

Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`, standard Lean 4 axioms strictly
within `[propext, Classical.choice, Quot.sound]` (with the `k5_base43_sub_four_fifths` and
negative-control theorems in `[propext, Quot.sound]` only) Lean 4.35.0 formalization advancing
**Open Problem `P5 Q10`
(Opposite Erdős #142 / Saturation Numbers `s_k(N)`)** on BOTH the lower-bound and upper-bound fronts:

## Main Machine-Checked Theorems

1. **Uniform `k`-Independent 4-Term Incidence & Energy Bounds (ALL `k ≥ 4`, ALL `N : Nat`):**
   - `k_ge_4_uniform_four_term_incidence`: For EVERY `k ≥ 4`, EVERY `N`, and EVERY inclusion-maximal
     `k`-AP-free subset `A ⊆ [0, N)`:
     $$N \;\le\; |A| + 2 \cdot T_{1,1}(A) + T_{1,2}(A) + T_{2,1}(A).$$
     Strictly eliminates the factor `k` in `SaturationSuperSqrt.k_ge_4_triple_incidence`
     (universal constant `4` independent of `k`!).
   - `k_ge_4_uniform_energy_lower`: For EVERY `k ≥ 4`, EVERY `N`, and EVERY inclusion-maximal
     `k`-AP-free `A ⊆ [0, N)`:
     $$(N - |A|)^2 \;\le\; 16 \cdot |A| \cdot \max\bigl(E_{1,1}(A),\; E_{2,1}(A)\bigr),$$
     eliminating all `k`-dependence in the additive-energy constant as well.

2. **Universal General-Slot Signed Carry-Free Base-`b` Saturation Lifting (`base_generator_saturation_lift`):**
   For ANY base `b ≥ 2`, ANY `k ≥ 3`, ANY slot `s < k`, and ANY digit set `G ⊆ [0, b)` (`G.Nodup`)
   that is cyclically `k`-AP-free mod `b` and admits a signed carry-free slot-`s` step `δ : Nat → Int`
   for every missing digit `r ∈ [0, b) \ G`, the base-`b` digit-product set `digitSet b G t` is
   inclusion-maximal `k`-AP-free in `[0, b^t)` of exact cardinality `|G|^t` for EVERY `t : Nat`:
   $$s_k(b^t) \;\le\; |G|^t \qquad (\forall t \in \mathbb{N}).$$

3. **Universal Prime-Base `p = k + 1` Saturation Theorem (`prime_k_plus_one_saturation`):**
   For EVERY `k ≥ 3` such that `k + 1` is prime and EVERY `t : Nat`, taking `G = {1, ..., k - 1}`
   in base `p = k + 1` yields:
   $$s_k\bigl((k + 1)^t\bigr) \;\le\; (k - 1)^t.$$
   Simultaneously proves infinite sublinear upper bounds for `k = 4` (`3^t / 5^t`), `k = 6` (`5^t / 7^t`),
   `k = 10` (`9^t / 11^t`), `k = 12` (`11^t / 13^t`), `k = 16` (`15^t / 17^t`), `k = 18` (`17^t / 19^t`), ...

4. **Breaking Composite `k + 1 = 6`: First Infinite Sub-`N^{4/5}` `k = 5` Saturation Upper Bounds:**
   Since `6 = 2 * 3` is composite, `{1, 2, 3, 4}^2` in base `6` contains the 5-AP `{7, 10, 13, 16, 19}`
   (`neg_control_base6_k5_fails`). Instantiating `base_generator_saturation_lift` on our
   CaDiCaL-discovered prime-base `k = 5` generators gives four increasingly sharp infinite families:
   - `k5_base23_saturation`: `s_5(23^t) ≤ 13^t` (`N^{0.818037}`)
   - `k5_base31_saturation`: `s_5(31^t) ≤ 16^t` (`N^{0.807396}`)
   - `k5_base37_saturation`: `s_5(37^t) ≤ 18^t` (`N^{0.800453}`)
   - `k5_base43_saturation`: `s_5(43^t) ≤ 20^t` (`N^{0.796483}`), together with
     `k5_base43_sub_four_fifths`: `(20^t)^5 < (43^t)^4` for all `t ≥ 1` (strictly `< N^{4/5}`!).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PrimeBaseSaturation

open Erdos142Patched

/-! ## Section 1. Inclusion-Maximal `k`-AP-Free Sets & Constructive List Helpers -/

/-- `A` is an inclusion-maximal `k`-AP-free subset of `[0, N)`. -/
def IsMaximalAPFree (k N : Nat) (A : List Nat) : Prop :=
  IntervalAdmissible k N A ∧
  ∀ x : Nat, x < N → x ∉ A →
    ∃ a d : Nat, 0 < d ∧ ∀ i : Nat, i < k → a + i * d ∈ x :: A

/-- Constructive pigeonhole: if `L₁` is `Nodup` and `L₁ ⊆ L₂`, then `L₁.length ≤ L₂.length`. -/
theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] : ∀ (L₁ L₂ : List α),
    L₁.Nodup → (∀ x, x ∈ L₁ → x ∈ L₂) → L₁.length ≤ L₂.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, L₂, hnod, hsub => by
    have ⟨hx_not_xs, hnod_xs⟩ := List.nodup_cons.mp hnod
    have hxL2 : x ∈ L₂ := hsub x (List.mem_cons_self ..)
    let L2' := L₂.erase x
    have hsub' : ∀ y, y ∈ xs → y ∈ L2' := by
      intro y hy
      have hyne : y ≠ x := fun h => hx_not_xs (h ▸ hy)
      exact (List.mem_erase_of_ne hyne).mpr (hsub y (List.mem_cons_of_mem x hy))
    have hih := nodup_length_le_of_subset xs L2' hnod_xs hsub'
    have herase : L2'.length + 1 = L₂.length := by
      dsimp only [L2']
      rw [List.length_erase_of_mem hxL2]
      have hpos : 0 < L₂.length := List.length_pos_of_mem hxL2
      omega
    simp only [List.length_cons]
    omega

/-- Constructive bounded search: if `¬ (∀ i < k, P i)` where `P` is decidable,
    then `∃ i < k, ¬ P i`. -/
theorem exists_not_of_not_forall_lt (k : Nat) (P : Nat → Prop) [∀ i, Decidable (P i)]
    (h : ¬ ∀ i, i < k → P i) : ∃ i, i < k ∧ ¬ P i := by
  induction k with
  | zero => exact False.elim (h (fun i hi => by omega))
  | succ m ih =>
    if hm : P m then
      have h' : ¬ ∀ i, i < m → P i := by
        intro hall
        apply h
        intro i hi
        if him : i = m then subst him; exact hm else exact hall i (by omega)
      obtain ⟨i, hi, hni⟩ := ih h'
      exact ⟨i, by omega, hni⟩
    else
      exact ⟨m, Nat.lt_succ_self m, hm⟩

/-! ## Section 2. Uniform `k`-Independent 4-Term Incidence & Additive-Energy Lower Bounds (ALL `k ≥ 4`) -/

/-- All ordered triples `(a, b, c) ∈ A^3` with `a < b < c` and gap ratio `(p, q)`:
    `q * (b - a) = p * (c - b)`. -/
def gapTriples (p q : Nat) (A : List Nat) : List (Nat × Nat × Nat) :=
  A.flatMap (fun a =>
    (A.filter (fun b => a < b)).flatMap (fun b =>
      (A.filter (fun c => b < c && q * (b - a) == p * (c - b))).map (fun c => (a, b, c))))

theorem mem_gapTriples {p q : Nat} {A : List Nat} {a b c : Nat} :
    (a, b, c) ∈ gapTriples p q A ↔
      a ∈ A ∧ b ∈ A ∧ c ∈ A ∧ a < b ∧ b < c ∧ q * (b - a) = p * (c - b) := by
  unfold gapTriples
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq]
  constructor
  · rintro ⟨a', ha', b', ⟨hb', hab⟩, c', ⟨hc', hbc, hrat⟩, heq⟩
    injection heq with e1 e2
    injection e2 with e21 e22
    subst e1; subst e21; subst e22
    exact ⟨ha', hb', hc', hab, hbc, hrat⟩
  · rintro ⟨ha, hb, hc, hab, hbc, hrat⟩
    exact ⟨a, ha, b, ⟨hb, hab⟩, c, ⟨hc, hbc, hrat⟩, rfl⟩

def T11 (A : List Nat) : Nat := (gapTriples 1 1 A).length
def T12 (A : List Nat) : Nat := (gapTriples 1 2 A).length
def T21 (A : List Nat) : Nat := (gapTriples 2 1 A).length

/-- The four deterministic site-recovery maps for ALL `k ≥ 4`. -/
def leftExt  (t : Nat × Nat × Nat) : Nat := 2 * t.1 - t.2.1
def rightExt (t : Nat × Nat × Nat) : Nat := 2 * t.2.2 - t.2.1
def mid12    (t : Nat × Nat × Nat) : Nat := 2 * t.2.1 - t.1
def mid21    (t : Nat × Nat × Nat) : Nat := t.1 + (t.2.2 - t.2.1)

/-- **HEADLINE THEOREM 1A — UNIFORM `k`-INDEPENDENT 4-TERM INCIDENCE BOUND (ALL `k ≥ 4`):**
    For EVERY `k ≥ 4`, EVERY `N : Nat`, and EVERY inclusion-maximal `k`-AP-free subset `A ⊆ [0, N)`:
    $$N \;\le\; |A| + 2 \cdot T_{1,1}(A) + T_{1,2}(A) + T_{2,1}(A).$$
    Strictly eliminates the factor `k` in `SaturationSuperSqrt.k_ge_4_triple_incidence`. -/
theorem k_ge_4_uniform_four_term_incidence {k N : Nat} (hk : 4 ≤ k) {A : List Nat}
    (hmax : IsMaximalAPFree k N A) :
    N ≤ A.length + 2 * T11 A + T12 A + T21 A := by
  let cover : List Nat :=
    A ++ (gapTriples 1 1 A).map leftExt ++ (gapTriples 1 1 A).map rightExt ++
      (gapTriples 1 2 A).map mid12 ++ (gapTriples 2 1 A).map mid21
  have hsub : ∀ x, x ∈ List.range N → x ∈ cover := by
    intro x hx
    have hxN : x < N := List.mem_range.mp hx
    if hxA : x ∈ A then
      dsimp only [cover]
      simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl hxA)))
    else
      obtain ⟨a, d, hd, hterms⟩ := hmax.2 x hxN hxA
      have hnotAll : ¬ ∀ i, i < k → a + i * d ∈ A := hmax.1.2.2 a d hd
      obtain ⟨s, hsk, hsNotA⟩ := exists_not_of_not_forall_lt k (fun i => a + i * d ∈ A) hnotAll
      have hxs : a + s * d = x := by
        rcases List.mem_cons.mp (hterms s hsk) with h | h
        · exact h
        · exact False.elim (hsNotA h)
      have hmemA : ∀ i, i < k → i ≠ s → a + i * d ∈ A := by
        intro i hik hne
        rcases List.mem_cons.mp (hterms i hik) with heq | hA
        · have : a + i * d = a + s * d := heq.trans hxs.symm
          have : i * d = s * d := by omega
          have : i = s := Nat.eq_of_mul_eq_mul_right hd this
          exact False.elim (hne this)
        · exact hA
      dsimp only [cover]
      simp only [List.mem_append, List.mem_map]
      if hs0 : s = 0 then
        subst hs0
        left; left; left; right
        refine ⟨(a + d, a + 2 * d, a + 3 * d), mem_gapTriples.mpr ?_, ?_⟩
        · exact ⟨by simpa [Nat.one_mul] using hmemA 1 (by omega) (by omega),
                 hmemA 2 (by omega) (by omega),
                 hmemA 3 (by omega) (by omega), by omega, by omega, by omega⟩
        · unfold leftExt; dsimp only; simp only [Nat.zero_mul, Nat.add_zero] at hxs; omega
      else if hs1 : s = 1 then
        subst hs1
        right
        refine ⟨(a, a + 2 * d, a + 3 * d), mem_gapTriples.mpr ?_, ?_⟩
        · exact ⟨by simpa using hmemA 0 (by omega) (by omega),
                 hmemA 2 (by omega) (by omega),
                 hmemA 3 (by omega) (by omega), by omega, by omega, by omega⟩
        · unfold mid21; dsimp only; simp only [Nat.one_mul] at hxs; omega
      else if hs2 : s = 2 then
        subst hs2
        left; right
        refine ⟨(a, a + d, a + 3 * d), mem_gapTriples.mpr ?_, ?_⟩
        · exact ⟨by simpa using hmemA 0 (by omega) (by omega),
                 by simpa [Nat.one_mul] using hmemA 1 (by omega) (by omega),
                 hmemA 3 (by omega) (by omega), by omega, by omega, by omega⟩
        · unfold mid12; dsimp only; omega
      else
        have hs3 : 3 ≤ s := by omega
        left; left; right
        refine ⟨(a + (s - 3) * d, a + (s - 2) * d, a + (s - 1) * d), mem_gapTriples.mpr ?_, ?_⟩
        · have h1 : (s - 3) * d + d = (s - 2) * d := by rw [← Nat.succ_mul]; congr 1; omega
          have h2 : (s - 2) * d + d = (s - 1) * d := by rw [← Nat.succ_mul]; congr 1; omega
          exact ⟨hmemA (s - 3) (by omega) (by omega),
                 hmemA (s - 2) (by omega) (by omega),
                 hmemA (s - 1) (by omega) (by omega), by omega, by omega, by omega⟩
        · unfold rightExt; dsimp only
          have h2 : (s - 2) * d + d = (s - 1) * d := by rw [← Nat.succ_mul]; congr 1; omega
          have h3 : (s - 1) * d + d = s * d := by rw [← Nat.succ_mul]; congr 1; omega
          omega
  have hle := nodup_length_le_of_subset (List.range N) cover List.nodup_range hsub
  simp only [cover, List.length_range, List.length_append, List.length_map] at hle
  unfold T11 T12 T21
  omega

/-- Additive energy `E_{p,q}(A) = #{(a, b, c, d) ∈ A^4 : p*a + q*b = p*c + q*d}`. -/
def energyPQ (p q : Nat) (A : List Nat) : Nat :=
  (A.flatMap (fun a => A.flatMap (fun b => A.flatMap (fun c =>
    A.filter (fun d => p * a + q * b == p * c + q * d))))).length

def sumNat {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => f x + sumNat f xs

theorem sumNat_cauchy_schwarz {α : Type} (f : α → Nat) (l : List α) :
    (sumNat f l) * (sumNat f l) ≤ l.length * sumNat (fun x => f x * f x) l := by
  induction l with
  | nil => simp [sumNat]
  | cons x xs ih =>
    simp only [sumNat, List.length_cons]
    have hcross : ∀ a : Nat, 2 * a * sumNat f xs ≤ xs.length * (a * a) + sumNat (fun y => f y * f y) xs := by
      intro a
      clear ih
      induction xs with
      | nil => simp [sumNat]
      | cons y ys ihy =>
        simp only [sumNat, List.length_cons]
        have hsq : 2 * a * f y ≤ a * a + f y * f y := by
          have : (0 : Int) ≤ ((a : Int) - (f y : Int)) * ((a : Int) - (f y : Int)) := by
            if h : (f y : Int) ≤ (a : Int) then
              exact Int.mul_nonneg (by omega) (by omega)
            else
              have hneg : 0 ≤ -((a : Int) - (f y : Int)) := by omega
              have hsq' := Int.mul_nonneg hneg hneg
              rw [Int.neg_mul_neg] at hsq'
              exact hsq'
          rw [Int.sub_mul, Int.mul_sub, Int.mul_sub] at this
          have hcm : (f y : Int) * (a : Int) = (a : Int) * (f y : Int) := Int.mul_comm _ _
          rw [hcm] at this
          have h1 : ((2 * a * f y : Nat) : Int) = 2 * ((a : Int) * (f y : Int)) := by
            simp only [Int.natCast_mul]; ac_rfl
          have h2 : ((a * a : Nat) : Int) = (a : Int) * (a : Int) := Int.natCast_mul _ _
          have h3 : ((f y * f y : Nat) : Int) = (f y : Int) * (f y : Int) := Int.natCast_mul _ _
          omega
        have hmul1 : 2 * a * (f y + sumNat f ys) = 2 * a * f y + 2 * a * sumNat f ys :=
          Nat.mul_add (2 * a) (f y) (sumNat f ys)
        have hmul2 : (ys.length + 1) * (a * a) = ys.length * (a * a) + a * a := by
          rw [Nat.add_mul, Nat.one_mul]
        rw [hmul1, hmul2]
        exact Nat.le_trans (Nat.add_le_add hsq ihy) (by omega)
    have hcr := hcross (f x)
    have hL : (f x + sumNat f xs) * (f x + sumNat f xs) =
        f x * f x + 2 * f x * sumNat f xs + sumNat f xs * sumNat f xs := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      have h1 : sumNat f xs * f x = f x * sumNat f xs := Nat.mul_comm _ _
      have h2 : 2 * f x * sumNat f xs = f x * sumNat f xs + f x * sumNat f xs := by
        rw [Nat.mul_assoc, Nat.two_mul]
      omega
    have hR : (xs.length + 1) * (f x * f x + sumNat (fun y => f y * f y) xs) =
        f x * f x + xs.length * (f x * f x) + sumNat (fun y => f y * f y) xs +
        xs.length * sumNat (fun y => f y * f y) xs := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_add]; omega
    rw [hL, hR]; omega

theorem length_flatMap_eq_sumNat {α β : Type} (f : α → List β) (l : List α) :
    (l.flatMap f).length = sumNat (fun x => (f x).length) l := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons, List.length_append, sumNat, ih]

theorem nodup_map_of_inj {α β : Type} {f : α → β} (hinj : ∀ x y, f x = f y → x = y) :
    ∀ (l : List α), l.Nodup → (l.map f).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp h
    refine List.nodup_cons.mpr ⟨fun hm => ?_, nodup_map_of_inj hinj xs hxs⟩
    obtain ⟨y, hy, heq⟩ := List.mem_map.mp hm
    exact hx (hinj y x heq ▸ hy)

theorem gapTriples_nodup (p q : Nat) (A : List Nat) (hA : A.Nodup) : (gapTriples p q A).Nodup := by
  unfold gapTriples
  have h1 : ∀ (xs : List Nat), xs.Nodup →
      (xs.flatMap (fun a => (A.filter (fun b => a < b)).flatMap (fun b =>
        (A.filter (fun c => b < c && q * (b - a) == p * (c - b))).map (fun c => (a, b, c))))).Nodup := by
    intro xs hxs
    induction xs with
    | nil => exact List.nodup_nil
    | cons x tl iht =>
      obtain ⟨hx, htl⟩ := List.nodup_cons.mp hxs
      simp only [List.flatMap_cons]
      rw [List.nodup_append]
      refine ⟨?_, iht htl, ?_⟩
      · have h2 : ∀ (ys : List Nat), ys.Nodup →
            (ys.flatMap (fun b =>
              (A.filter (fun c => b < c && q * (b - x) == p * (c - b))).map (fun c => (x, b, c)))).Nodup := by
          intro ys hys
          induction ys with
          | nil => exact List.nodup_nil
          | cons y ytl ihy =>
            obtain ⟨hy, hytl⟩ := List.nodup_cons.mp hys
            simp only [List.flatMap_cons]
            rw [List.nodup_append]
            refine ⟨nodup_map_of_inj (fun c1 c2 h => by injection h with _ e2; injection e2) _ (hA.filter _),
                    ihy hytl, ?_⟩
            intro u hu v hv heq; subst heq
            obtain ⟨c1, _, hc1⟩ := List.mem_map.mp hu
            obtain ⟨b2, hb2, hm2⟩ := List.mem_flatMap.mp hv
            obtain ⟨c2, _, hc2⟩ := List.mem_map.mp hm2
            rw [← hc1] at hc2; injection hc2 with _ e2; injection e2 with e21 _
            subst e21; exact hy hb2
        exact h2 _ (hA.filter _)
      · intro u hu v hv heq; subst heq
        obtain ⟨b1, _, hm1⟩ := List.mem_flatMap.mp hu
        obtain ⟨c1, _, hc1⟩ := List.mem_map.mp hm1
        obtain ⟨a2, ha2, hm2⟩ := List.mem_flatMap.mp hv
        obtain ⟨b2, _, hm3⟩ := List.mem_flatMap.mp hm2
        obtain ⟨c2, _, hc2⟩ := List.mem_map.mp hm3
        rw [← hc1] at hc2; injection hc2 with e1 _
        subst e1; exact hx ha2
  exact h1 A hA

theorem sq_sum_fibers_le_energyPQ (p q : Nat) (A : List Nat) (hA : A.Nodup) (hpq : 0 < p + q) :
    sumNat (fun b =>
      let cnt := (A.flatMap (fun a => A.filter (fun c => p * a + q * c == (p + q) * b))).length
      cnt * cnt) A ≤ energyPQ p q A := by
  let L_rhs : List (Nat × Nat × Nat × Nat) :=
    A.flatMap (fun a => A.flatMap (fun c => A.flatMap (fun a' =>
      (A.filter (fun c' => p * a + q * c == p * a' + q * c')).map (fun c' => (a, c, a', c')))))
  have hlen_rhs : L_rhs.length = energyPQ p q A := by
    unfold energyPQ
    dsimp only [L_rhs]
    simp only [length_flatMap_eq_sumNat, List.length_map]
  let fiber : Nat → List (Nat × Nat) := fun b =>
    A.flatMap (fun a => (A.filter (fun c => p * a + q * c == (p + q) * b)).map (fun c => (a, c)))
  have hfiber_len : ∀ b, (fiber b).length =
      (A.flatMap (fun a => A.filter (fun c => p * a + q * c == (p + q) * b))).length := by
    intro b; dsimp only [fiber]; simp only [length_flatMap_eq_sumNat, List.length_map]
  let L_lhs : List (Nat × Nat × Nat × Nat) :=
    A.flatMap (fun b =>
      (fiber b).flatMap (fun p1 => (fiber b).map (fun p2 => (p1.1, p1.2, p2.1, p2.2))))
  have hlen_lhs : L_lhs.length = sumNat (fun b => (fiber b).length * (fiber b).length) A := by
    dsimp only [L_lhs]
    rw [length_flatMap_eq_sumNat]
    refine congrArg (fun f => sumNat f A) ?_
    funext b
    rw [length_flatMap_eq_sumNat]
    have hconst : ∀ (xs : List (Nat × Nat)) (m : Nat), sumNat (fun _ => m) xs = xs.length * m := by
      intro xs m
      induction xs with
      | nil => simp [sumNat]
      | cons _ tl iht => simp only [sumNat, List.length_cons, iht, Nat.add_mul, Nat.one_mul]; omega
    simp only [List.length_map]
    exact hconst (fiber b) (fiber b).length
  have hfiber_nodup : ∀ b, (fiber b).Nodup := by
    intro b
    have hflat : ∀ (xs : List Nat), xs.Nodup →
        (xs.flatMap (fun a => (A.filter (fun c => p * a + q * c == (p + q) * b)).map (fun c => (a, c)))).Nodup := by
      intro xs hxs
      induction xs with
      | nil => exact List.nodup_nil
      | cons x tl iht =>
        obtain ⟨hx, htl⟩ := List.nodup_cons.mp hxs
        simp only [List.flatMap_cons]
        rw [List.nodup_append]
        refine ⟨nodup_map_of_inj (fun c1 c2 h => by injection h) _ (hA.filter _), iht htl, ?_⟩
        intro u hu v hv heq; subst heq
        obtain ⟨c1, _, hc1⟩ := List.mem_map.mp hu
        obtain ⟨a2, ha2, hm2⟩ := List.mem_flatMap.mp hv
        obtain ⟨c2, _, hc2⟩ := List.mem_map.mp hm2
        have : x = a2 := by rw [← hc1] at hc2; injection hc2 with e1 _; exact e1.symm
        subst this; exact hx ha2
    exact hflat A hA
  have hmem_fiber : ∀ b a c, (a, c) ∈ fiber b ↔ a ∈ A ∧ c ∈ A ∧ p * a + q * c = (p + q) * b := by
    intro b a c
    dsimp only [fiber]
    simp only [List.mem_flatMap, List.mem_map, List.mem_filter, beq_iff_eq]
    constructor
    · rintro ⟨a', ha', c', ⟨hc', heq1⟩, heq2⟩
      injection heq2 with e1 e2; subst e1; subst e2
      exact ⟨ha', hc', heq1⟩
    · rintro ⟨ha, hc, heq1⟩
      exact ⟨a, ha, c, ⟨hc, heq1⟩, rfl⟩
  have hlhs_nodup : L_lhs.Nodup := by
    have hprod_nodup : ∀ (xs : List (Nat × Nat)), xs.Nodup →
        ∀ (ys : List (Nat × Nat)), ys.Nodup →
        (xs.flatMap (fun p1 => ys.map (fun p2 => (p1.1, p1.2, p2.1, p2.2)))).Nodup := by
      intro xs hxs ys hys
      induction xs with
      | nil => exact List.nodup_nil
      | cons x tl iht =>
        obtain ⟨hx, htl⟩ := List.nodup_cons.mp hxs
        simp only [List.flatMap_cons]
        rw [List.nodup_append]
        refine ⟨?_, iht htl, ?_⟩
        · clear hx htl iht
          induction ys with
          | nil => exact List.nodup_nil
          | cons y ytl ihy =>
            obtain ⟨hy, hytl⟩ := List.nodup_cons.mp hys
            refine List.nodup_cons.mpr ⟨fun hm => ?_, ihy hytl⟩
            obtain ⟨z, hz, heq⟩ := List.mem_map.mp hm
            injection heq with _ e2; injection e2 with _ e3; injection e3 with e4 e5
            have : z = y := Prod.ext e4 e5
            subst this; exact hy hz
        · intro u hu v hv heq; subst heq
          obtain ⟨p2, _, hp2⟩ := List.mem_map.mp hu
          obtain ⟨q1, hq1, hm2⟩ := List.mem_flatMap.mp hv
          obtain ⟨q2, _, hq2⟩ := List.mem_map.mp hm2
          rw [← hp2] at hq2
          injection hq2 with e1 e2; injection e2 with e21 _
          have : x = q1 := Prod.ext e1.symm e21.symm
          subst this; exact hx hq1
    have houter : ∀ (bs : List Nat), bs.Nodup →
        (bs.flatMap (fun b => (fiber b).flatMap (fun p1 => (fiber b).map (fun p2 => (p1.1, p1.2, p2.1, p2.2))))).Nodup := by
      intro bs hbs
      induction bs with
      | nil => exact List.nodup_nil
      | cons b tl iht =>
        obtain ⟨hb, htl⟩ := List.nodup_cons.mp hbs
        simp only [List.flatMap_cons]
        rw [List.nodup_append]
        refine ⟨hprod_nodup (fiber b) (hfiber_nodup b) (fiber b) (hfiber_nodup b), iht htl, ?_⟩
        intro u hu v hv heq; subst heq
        obtain ⟨p1, hp1, hm1⟩ := List.mem_flatMap.mp hu
        obtain ⟨p2, _, hp2⟩ := List.mem_map.mp hm1
        obtain ⟨b2, hb2, hm2⟩ := List.mem_flatMap.mp hv
        obtain ⟨q1, hq1, hm3⟩ := List.mem_flatMap.mp hm2
        obtain ⟨q2, _, hq2⟩ := List.mem_map.mp hm3
        rw [← hp2] at hq2
        injection hq2 with e1 e2; injection e2 with e21 _
        have heq1 : q1 = p1 := Prod.ext e1 e21
        subst heq1
        have h1 := (hmem_fiber b q1.1 q1.2).mp hp1
        have h2 := (hmem_fiber b2 q1.1 q1.2).mp hq1
        have hmul : (p + q) * b = (p + q) * b2 := h1.2.2.symm.trans h2.2.2
        have hbeq : b = b2 := Nat.eq_of_mul_eq_mul_left hpq hmul
        subst hbeq; exact hb hb2
    exact houter A hA
  have hsub : ∀ x, x ∈ L_lhs → x ∈ L_rhs := by
    intro x hx
    obtain ⟨b, _, hm1⟩ := List.mem_flatMap.mp hx
    obtain ⟨p1, hp1, hm2⟩ := List.mem_flatMap.mp hm1
    obtain ⟨p2, hp2, rfl⟩ := List.mem_map.mp hm2
    obtain ⟨ha1, hc1, he1⟩ := (hmem_fiber b p1.1 p1.2).mp hp1
    obtain ⟨ha2, hc2, he2⟩ := (hmem_fiber b p2.1 p2.2).mp hp2
    dsimp only [L_rhs]
    simp only [List.mem_flatMap, List.mem_map, List.mem_filter, beq_iff_eq]
    exact ⟨p1.1, ha1, p1.2, hc1, p2.1, ha2, p2.2, ⟨hc2, he1.trans he2.symm⟩, rfl⟩
  have hle := nodup_length_le_of_subset L_lhs L_rhs hlhs_nodup hsub
  rw [hlen_lhs, hlen_rhs] at hle
  have hcg : sumNat (fun b =>
      let cnt := (A.flatMap (fun a => A.filter (fun c => p * a + q * c == (p + q) * b))).length
      cnt * cnt) A = sumNat (fun b => (fiber b).length * (fiber b).length) A := by
    refine congrArg (fun f => sumNat f A) ?_
    funext b; dsimp only; rw [hfiber_len b]
  rw [hcg]; exact hle

theorem T11_sq_le_energy (A : List Nat) (hA : A.Nodup) :
    T11 A * T11 A ≤ A.length * energyPQ 1 1 A := by
  let cnt : Nat → Nat := fun b =>
    (A.flatMap (fun a => A.filter (fun c => 1 * a + 1 * c == (1 + 1) * b))).length
  have hle_sum : T11 A ≤ sumNat cnt A := by
    let R : List (Nat × Nat × Nat) :=
      A.flatMap (fun b => A.flatMap (fun a =>
        (A.filter (fun c => 1 * a + 1 * c == (1 + 1) * b)).map (fun c => (a, b, c))))
    have hRlen : R.length = sumNat cnt A := by
      dsimp only [R, cnt]
      rw [length_flatMap_eq_sumNat]
      refine congrArg (fun f => sumNat f A) ?_
      funext b; simp only [length_flatMap_eq_sumNat, List.length_map]
    have hsub : ∀ t, t ∈ gapTriples 1 1 A → t ∈ R := by
      rintro ⟨a, b, c⟩ ht
      obtain ⟨ha, hb, hc, hab, hbc, hrat⟩ := mem_gapTriples.mp ht
      dsimp only [R]
      simp only [List.mem_flatMap, List.mem_map, List.mem_filter, beq_iff_eq]
      exact ⟨b, hb, a, ha, c, ⟨hc, by omega⟩, rfl⟩
    have hle := nodup_length_le_of_subset (gapTriples 1 1 A) R (gapTriples_nodup 1 1 A hA) hsub
    rw [hRlen] at hle; exact hle
  exact Nat.le_trans (Nat.mul_le_mul hle_sum hle_sum)
    (Nat.le_trans (sumNat_cauchy_schwarz cnt A)
      (Nat.mul_le_mul_left A.length (sq_sum_fibers_le_energyPQ 1 1 A hA (by decide))))

theorem T12_sq_le_energy (A : List Nat) (hA : A.Nodup) :
    T12 A * T12 A ≤ A.length * energyPQ 2 1 A := by
  let cnt : Nat → Nat := fun b =>
    (A.flatMap (fun a => A.filter (fun c => 2 * a + 1 * c == (2 + 1) * b))).length
  have hle_sum : T12 A ≤ sumNat cnt A := by
    let R : List (Nat × Nat × Nat) :=
      A.flatMap (fun b => A.flatMap (fun a =>
        (A.filter (fun c => 2 * a + 1 * c == (2 + 1) * b)).map (fun c => (a, b, c))))
    have hRlen : R.length = sumNat cnt A := by
      dsimp only [R, cnt]
      rw [length_flatMap_eq_sumNat]
      refine congrArg (fun f => sumNat f A) ?_
      funext b; simp only [length_flatMap_eq_sumNat, List.length_map]
    have hsub : ∀ t, t ∈ gapTriples 1 2 A → t ∈ R := by
      rintro ⟨a, b, c⟩ ht
      obtain ⟨ha, hb, hc, hab, hbc, hrat⟩ := mem_gapTriples.mp ht
      dsimp only [R]
      simp only [List.mem_flatMap, List.mem_map, List.mem_filter, beq_iff_eq]
      exact ⟨b, hb, a, ha, c, ⟨hc, by omega⟩, rfl⟩
    have hle := nodup_length_le_of_subset (gapTriples 1 2 A) R (gapTriples_nodup 1 2 A hA) hsub
    rw [hRlen] at hle; exact hle
  exact Nat.le_trans (Nat.mul_le_mul hle_sum hle_sum)
    (Nat.le_trans (sumNat_cauchy_schwarz cnt A)
      (Nat.mul_le_mul_left A.length (sq_sum_fibers_le_energyPQ 2 1 A hA (by decide))))

theorem T21_sq_le_energy (A : List Nat) (hA : A.Nodup) :
    T21 A * T21 A ≤ A.length * energyPQ 2 1 A := by
  let cnt : Nat → Nat := fun b =>
    (A.flatMap (fun c => A.filter (fun a => 2 * c + 1 * a == (2 + 1) * b))).length
  have hle_sum : T21 A ≤ sumNat cnt A := by
    let R : List (Nat × Nat × Nat) :=
      A.flatMap (fun b => A.flatMap (fun c =>
        (A.filter (fun a => 2 * c + 1 * a == (2 + 1) * b)).map (fun a => (a, b, c))))
    have hRlen : R.length = sumNat cnt A := by
      dsimp only [R, cnt]
      rw [length_flatMap_eq_sumNat]
      refine congrArg (fun f => sumNat f A) ?_
      funext b; simp only [length_flatMap_eq_sumNat, List.length_map]
    have hsub : ∀ t, t ∈ gapTriples 2 1 A → t ∈ R := by
      rintro ⟨a, b, c⟩ ht
      obtain ⟨ha, hb, hc, hab, hbc, hrat⟩ := mem_gapTriples.mp ht
      dsimp only [R]
      simp only [List.mem_flatMap, List.mem_map, List.mem_filter, beq_iff_eq]
      exact ⟨b, hb, c, hc, a, ⟨ha, by omega⟩, rfl⟩
    have hle := nodup_length_le_of_subset (gapTriples 2 1 A) R (gapTriples_nodup 2 1 A hA) hsub
    rw [hRlen] at hle; exact hle
  exact Nat.le_trans (Nat.mul_le_mul hle_sum hle_sum)
    (Nat.le_trans (sumNat_cauchy_schwarz cnt A)
      (Nat.mul_le_mul_left A.length (sq_sum_fibers_le_energyPQ 2 1 A hA (by decide))))

/-- **HEADLINE THEOREM 1B — UNIFORM `k`-INDEPENDENT ADDITIVE-ENERGY LOWER BOUND (ALL `k ≥ 4`):**
    For EVERY `k ≥ 4`, EVERY `N : Nat`, and EVERY inclusion-maximal `k`-AP-free subset `A ⊆ [0, N)`:
    $$(N - |A|)^2 \;\le\; 16 \cdot |A| \cdot \max\bigl(E_{1,1}(A),\; E_{2,1}(A)\bigr).$$ -/
theorem k_ge_4_uniform_energy_lower {k N : Nat} (hk : 4 ≤ k) {A : List Nat}
    (hmax : IsMaximalAPFree k N A) :
    (N - A.length) * (N - A.length) ≤
      16 * A.length * max (energyPQ 1 1 A) (energyPQ 2 1 A) := by
  have hinc := k_ge_4_uniform_four_term_incidence hk hmax
  have hdiff : N - A.length ≤ 2 * T11 A + T12 A + T21 A := by omega
  have hsq1 := Nat.mul_le_mul hdiff hdiff
  have hcs4 : ∀ x y z : Nat, (2 * x + y + z) * (2 * x + y + z) ≤ 8 * (x * x) + 4 * (y * y) + 4 * (z * z) := by
    intro x y z
    have h1 : (0 : Int) ≤ (2 * (x : Int) - (y : Int) - (z : Int)) * (2 * (x : Int) - (y : Int) - (z : Int)) := by
      if h : (0 : Int) ≤ 2 * (x : Int) - (y : Int) - (z : Int) then
        exact Int.mul_nonneg h h
      else
        have hneg : 0 ≤ -(2 * (x : Int) - (y : Int) - (z : Int)) := by omega
        have := Int.mul_nonneg hneg hneg; rw [Int.neg_mul_neg] at this; exact this
    have h2 : (0 : Int) ≤ ((y : Int) - (z : Int)) * ((y : Int) - (z : Int)) := by
      if h : (0 : Int) ≤ (y : Int) - (z : Int) then
        exact Int.mul_nonneg h h
      else
        have hneg : 0 ≤ -((y : Int) - (z : Int)) := by omega
        have := Int.mul_nonneg hneg hneg; rw [Int.neg_mul_neg] at this; exact this
    have hid :
        ((8 * (x * x) + 4 * (y * y) + 4 * (z * z) : Nat) : Int) -
        (((2 * x + y + z) * (2 * x + y + z) : Nat) : Int) =
        (2 * (x : Int) - (y : Int) - (z : Int)) * (2 * (x : Int) - (y : Int) - (z : Int)) +
        2 * (((y : Int) - (z : Int)) * ((y : Int) - (z : Int))) := by
      simp only [Int.natCast_add, Int.natCast_mul]
      have p_yz : (z : Int) * (y : Int) = (y : Int) * (z : Int) := Int.mul_comm _ _
      have eL : (2 * (x : Int) + (y : Int) + (z : Int)) * (2 * (x : Int) + (y : Int) + (z : Int)) =
          4 * ((x : Int) * (x : Int)) + (y : Int) * (y : Int) + (z : Int) * (z : Int) +
          4 * ((x : Int) * (y : Int)) + 4 * ((x : Int) * (z : Int)) + 2 * ((y : Int) * (z : Int)) := by
        rw [Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add,
            Int.mul_add, Int.mul_add]
        have m1 : 2 * (x : Int) * (2 * (x : Int)) = 4 * ((x : Int) * (x : Int)) := by ac_rfl
        have m2 : 2 * (x : Int) * (y : Int) = 2 * ((x : Int) * (y : Int)) := by ac_rfl
        have m3 : 2 * (x : Int) * (z : Int) = 2 * ((x : Int) * (z : Int)) := by ac_rfl
        have m4 : (y : Int) * (2 * (x : Int)) = 2 * ((x : Int) * (y : Int)) := by ac_rfl
        have m5 : (z : Int) * (2 * (x : Int)) = 2 * ((x : Int) * (z : Int)) := by ac_rfl
        rw [m1, m2, m3, m4, m5, p_yz]; omega
      have eR1 : (2 * (x : Int) - (y : Int) - (z : Int)) * (2 * (x : Int) - (y : Int) - (z : Int)) =
          4 * ((x : Int) * (x : Int)) + (y : Int) * (y : Int) + (z : Int) * (z : Int) -
          4 * ((x : Int) * (y : Int)) - 4 * ((x : Int) * (z : Int)) + 2 * ((y : Int) * (z : Int)) := by
        rw [Int.sub_mul, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub,
            Int.mul_sub, Int.mul_sub]
        have m1 : 2 * (x : Int) * (2 * (x : Int)) = 4 * ((x : Int) * (x : Int)) := by ac_rfl
        have m2 : 2 * (x : Int) * (y : Int) = 2 * ((x : Int) * (y : Int)) := by ac_rfl
        have m3 : 2 * (x : Int) * (z : Int) = 2 * ((x : Int) * (z : Int)) := by ac_rfl
        have m4 : (y : Int) * (2 * (x : Int)) = 2 * ((x : Int) * (y : Int)) := by ac_rfl
        have m5 : (z : Int) * (2 * (x : Int)) = 2 * ((x : Int) * (z : Int)) := by ac_rfl
        rw [m1, m2, m3, m4, m5, p_yz]; omega
      have eR2 : ((y : Int) - (z : Int)) * ((y : Int) - (z : Int)) =
          (y : Int) * (y : Int) - 2 * ((y : Int) * (z : Int)) + (z : Int) * (z : Int) := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, p_yz]; omega
      change 8 * ((x : Int) * (x : Int)) + 4 * ((y : Int) * (y : Int)) + 4 * ((z : Int) * (z : Int)) -
             (2 * (x : Int) + (y : Int) + (z : Int)) * (2 * (x : Int) + (y : Int) + (z : Int)) = _
      rw [eL, eR1, eR2]
      omega
    omega
  have hsq2 := hcs4 (T11 A) (T12 A) (T21 A)
  have hE11 := T11_sq_le_energy A hmax.1.1
  have hE12 := T12_sq_le_energy A hmax.1.1
  have hE21 := T21_sq_le_energy A hmax.1.1
  let M := max (energyPQ 1 1 A) (energyPQ 2 1 A)
  have h1 : T11 A * T11 A ≤ A.length * M := Nat.le_trans hE11 (Nat.mul_le_mul_left _ (Nat.le_max_left _ _))
  have h2 : T12 A * T12 A ≤ A.length * M := Nat.le_trans hE12 (Nat.mul_le_mul_left _ (Nat.le_max_right _ _))
  have h3 : T21 A * T21 A ≤ A.length * M := Nat.le_trans hE21 (Nat.mul_le_mul_left _ (Nat.le_max_right _ _))
  have hcomb : 8 * (T11 A * T11 A) + 4 * (T12 A * T12 A) + 4 * (T21 A * T21 A) ≤ 16 * A.length * M := by
    have e : 16 * A.length * M = 16 * (A.length * M) := Nat.mul_assoc 16 A.length M
    omega
  exact Nat.le_trans hsq1 (Nat.le_trans hsq2 hcomb)

/-! ## Section 3. Universal General-Slot Signed Carry-Free Base-`b` Saturation Lifting -/

/-- Base-`b` digit-product set `G^t ⊆ [0, b^t)`. -/
def digitSet (b : Nat) (G : List Nat) : Nat → List Nat
  | 0 => [0]
  | t + 1 => (digitSet b G t).flatMap (fun q => G.map (fun r => b * q + r))

theorem digitSet_length (b : Nat) (G : List Nat) (t : Nat) :
    (digitSet b G t).length = G.length ^ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [digitSet, length_flatMap_eq_sumNat, List.length_map, Nat.pow_succ]
    have hconst : ∀ (xs : List Nat) (m : Nat), sumNat (fun _ => m) xs = xs.length * m := by
      intro xs m
      induction xs with
      | nil => simp [sumNat]
      | cons _ tl iht => simp only [sumNat, List.length_cons, iht, Nat.add_mul, Nat.one_mul]; omega
    rw [hconst, ih]

theorem digitSet_lt {b : Nat} {G : List Nat} (hG : ∀ r, r ∈ G → r < b) (t : Nat) :
    ∀ x, x ∈ digitSet b G t → x < b ^ t := by
  induction t with
  | zero =>
    intro x hx
    simp only [digitSet, List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx; simp
  | succ t ih =>
    intro x hx
    simp only [digitSet, List.mem_flatMap, List.mem_map] at hx
    obtain ⟨q, hq, r, hr, rfl⟩ := hx
    have hqt := ih q hq
    have hrb := hG r hr
    have hpow : b ^ (t + 1) = b * b ^ t := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow]
    have hmul : b * (q + 1) ≤ b * (b ^ t) := Nat.mul_le_mul_left b hqt
    rw [Nat.mul_add, Nat.mul_one] at hmul
    omega

theorem digitSet_nodup {b : Nat} {G : List Nat} (hGnod : G.Nodup) (hGlt : ∀ r, r ∈ G → r < b) (t : Nat) :
    (digitSet b G t).Nodup := by
  induction t with
  | zero => exact List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩
  | succ t ih =>
    simp only [digitSet]
    have hflat : ∀ (qs : List Nat), qs.Nodup →
        (qs.flatMap (fun q => G.map (fun r => b * q + r))).Nodup := by
      intro qs hqs
      induction qs with
      | nil => exact List.nodup_nil
      | cons q qtl ihq =>
        obtain ⟨hq, hqtl⟩ := List.nodup_cons.mp hqs
        simp only [List.flatMap_cons]
        rw [List.nodup_append]
        refine ⟨nodup_map_of_inj (fun r1 r2 heq => by omega) G hGnod, ihq hqtl, ?_⟩
        · intro u hu v hv heq; subst heq
          obtain ⟨r1, hr1, h1⟩ := List.mem_map.mp hu
          obtain ⟨q2, hq2, hm2⟩ := List.mem_flatMap.mp hv
          obtain ⟨r2, hr2, h2⟩ := List.mem_map.mp hm2
          have hr1b := hGlt r1 hr1
          have hr2b := hGlt r2 hr2
          have hbpos : 0 < b := by omega
          have heq12 : b * q + r1 = b * q2 + r2 := h1.trans h2.symm
          have hqeq : q = q2 := by
            have hd1 : (b * q + r1) / b = q := by
              rw [Nat.mul_add_div hbpos, Nat.div_eq_of_lt hr1b, Nat.add_zero]
            have hd2 : (b * q2 + r2) / b = q2 := by
              rw [Nat.mul_add_div hbpos, Nat.div_eq_of_lt hr2b, Nat.add_zero]
            rw [← hd1, ← hd2, heq12]
          subst hqeq; exact hq hq2
    exact hflat (digitSet b G t) ih

theorem mem_digitSet_succ_iff {b : Nat} (hb : 0 < b) {G : List Nat} (hGlt : ∀ r, r ∈ G → r < b)
    (t x : Nat) :
    x ∈ digitSet b G (t + 1) ↔ x / b ∈ digitSet b G t ∧ x % b ∈ G := by
  simp only [digitSet, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨q, hq, r, hr, rfl⟩
    have hrb := hGlt r hr
    have hdiv : (b * q + r) / b = q := by
      rw [Nat.mul_add_div hb, Nat.div_eq_of_lt hrb, Nat.add_zero]
    have hmod : (b * q + r) % b = r := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrb]
    rw [hdiv, hmod]; exact ⟨hq, hr⟩
  · rintro ⟨hq, hr⟩
    exact ⟨x / b, hq, x % b, hr, Nat.div_add_mod x b⟩

/-- Cyclic `k`-AP-freeness modulo `b`: no nonzero residue step `0 < r < b` yields a mod-`b` `k`-AP in `G`. -/
def CyclicAPFree (k b : Nat) (G : List Nat) : Prop :=
  ∀ a r : Nat, 0 < r → r < b → ¬ (∀ i : Nat, i < k → (a + i * r) % b ∈ G)

/-- `digitSet b G t` is `k`-AP-free for every `t : Nat` whenever `k ≥ 2`, `b ≥ 2`, and `G` is
    cyclically `k`-AP-free mod `b`. -/
theorem digitSet_apFree {k b : Nat} (hk : 2 ≤ k) (hb : 2 ≤ b) {G : List Nat}
    (hGlt : ∀ r, r ∈ G → r < b) (hcyc : CyclicAPFree k b G) :
    ∀ t : Nat, APFreeList k (digitSet b G t) := by
  have hbpos : 0 < b := by omega
  intro t
  induction t with
  | zero =>
    intro a d hd hterms
    have h0 := hterms 0 (by omega)
    have h1 := hterms 1 (by omega)
    simp only [digitSet, List.mem_cons, List.not_mem_nil, or_false] at h0 h1
    omega
  | succ t ih =>
    intro a d hd hterms
    if hdiv : d % b = 0 then
      -- d = b * (d / b) with 0 < d / b: project to digitSet b G t by dividing by b!
      have hd' : 0 < d / b := by
        have hdm := Nat.div_add_mod d b
        rw [hdiv, Nat.add_zero] at hdm
        cases hq : d / b with
        | zero => rw [hq, Nat.mul_zero] at hdm; omega
        | succ _ => exact Nat.succ_pos _
      apply ih (a / b) (d / b) hd'
      intro i hik
      have hmem := (mem_digitSet_succ_iff hbpos hGlt t (a + i * d)).mp (hterms i hik)
      have hdiv_eq : (a + i * d) / b = a / b + i * (d / b) := by
        have hd_eq : d = b * (d / b) := by
          have hdm := Nat.div_add_mod d b; rw [hdiv, Nat.add_zero] at hdm; exact hdm.symm
        have ha_eq : a = b * (a / b) + a % b := (Nat.div_add_mod a b).symm
        have hrew : a + i * d = b * (a / b + i * (d / b)) + a % b := by
          calc a + i * d
              = (b * (a / b) + a % b) + i * (b * (d / b)) := by rw [← ha_eq, ← hd_eq]
            _ = b * (a / b) + b * (i * (d / b)) + a % b := by
                have : i * (b * (d / b)) = b * (i * (d / b)) := by ac_rfl
                omega
            _ = b * (a / b + i * (d / b)) + a % b := by rw [Nat.mul_add]
        rw [hrew, Nat.mul_add_div hbpos, Nat.div_eq_of_lt (Nat.mod_lt a hbpos), Nat.add_zero]
      rw [← hdiv_eq]; exact hmem.1
    else
      -- 0 < d % b < b: digit 0 gives a cyclic k-AP mod b inside G!
      have hr_pos : 0 < d % b := by omega
      have hr_lt : d % b < b := Nat.mod_lt d hbpos
      apply hcyc a (d % b) hr_pos hr_lt
      intro i hik
      have hmem := (mem_digitSet_succ_iff hbpos hGlt t (a + i * d)).mp (hterms i hik)
      have hmod_eq : (a + i * (d % b)) % b = (a + i * d) % b := by
        rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
      rw [hmod_eq]; exact hmem.2

/-- Signed carry-free slot-`s` saturation condition for digit set `G ⊆ [0, b)`. -/
def SignedSlotSaturated (k b s : Nat) (G : List Nat) (δ : Nat → Int) : Prop :=
  ∀ r : Nat, r < b → r ∉ G →
    δ r ≠ 0 ∧
    ∀ i : Nat, i < k → i ≠ s →
      0 ≤ (r : Int) + ((i : Int) - (s : Int)) * δ r ∧
      (r : Int) + ((i : Int) - (s : Int)) * δ r < (b : Int) ∧
      ((r : Int) + ((i : Int) - (s : Int)) * δ r).toNat ∈ G

/-- Recursive base-`b` signed carry-free step constructed digit-by-digit from `x`. -/
def liftStep (b : Nat) (G : List Nat) (δ : Nat → Int) : Nat → Nat → Int
  | 0, _ => 0
  | t + 1, x => (b : Int) * liftStep b G δ t (x / b) + (if x % b ∈ G then 0 else δ (x % b))

theorem signedSlotSaturated_step_bound {k b s : Nat} (hk : 3 ≤ k) (hs : s < k)
    {G : List Nat} {δ : Nat → Int} (hsat : SignedSlotSaturated k b s G δ)
    {r : Nat} (hr : r < b) (hrG : r ∉ G) :
    -(b : Int) < δ r ∧ δ r < (b : Int) := by
  have ⟨_, hall⟩ := hsat r hr hrG
  if hs0 : s = 0 then
    have h1 := hall 1 (by omega) (by omega)
    subst hs0; simp only [Int.natCast_zero, Int.sub_zero] at h1
    omega
  else
    have h0 := hall (s - 1) (by omega) (by omega)
    have hsub : ((s - 1 : Nat) : Int) - (s : Int) = -1 := by omega
    rw [hsub] at h0
    have hneg : (-1 : Int) * δ r = -δ r := by omega
    rw [hneg] at h0
    omega

theorem liftStep_nonzero {k b s : Nat} (hk : 3 ≤ k) (hb : 2 ≤ b) (hs : s < k)
    {G : List Nat} {δ : Nat → Int}
    (hGlt : ∀ r, r ∈ G → r < b) (hsat : SignedSlotSaturated k b s G δ) :
    ∀ t x, x < b ^ t → x ∉ digitSet b G t → liftStep b G δ t x ≠ 0 := by
  have hbpos : 0 < b := by omega
  intro t
  induction t with
  | zero =>
    intro x hx hnot
    change x < 1 at hx
    have hx0 : x = 0 := by omega
    subst hx0; exact False.elim (hnot (by simp [digitSet]))
  | succ t ih =>
    intro x hx hnot
    unfold liftStep
    if hrem : x % b ∈ G then
      simp only [hrem, ↓reduceIte, Int.add_zero]
      have hq_not : x / b ∉ digitSet b G t := by
        intro hq
        exact hnot ((mem_digitSet_succ_iff hbpos hGlt t x).mpr ⟨hq, hrem⟩)
      have hq_lt : x / b < b ^ t := by
        rw [Nat.pow_succ, Nat.mul_comm] at hx
        exact Nat.div_lt_of_lt_mul hx
      have hne := ih (x / b) hq_lt hq_not
      intro hmul0
      rcases Int.mul_eq_zero.mp hmul0 with h1 | h2
      · omega
      · exact hne h2
    else
      simp only [hrem, ↓reduceIte]
      have hrb : x % b < b := Nat.mod_lt x hbpos
      have ⟨hdne, _⟩ := hsat (x % b) hrb hrem
      have hbd := signedSlotSaturated_step_bound hk hs hsat hrb hrem
      intro heq0
      have hmul : (b : Int) * liftStep b G δ t (x / b) = -δ (x % b) := by omega
      have hbd2 : -(b : Int) < (b : Int) * liftStep b G δ t (x / b) ∧
                  (b : Int) * liftStep b G δ t (x / b) < (b : Int) := by omega
      -- Since b ≥ 2, |b * q| < b forces q = 0, contradicting δ ≠ 0!
      have hq0 : liftStep b G δ t (x / b) = 0 := by
        if hp : 1 ≤ liftStep b G δ t (x / b) then
          have := Int.mul_le_mul_of_nonneg_left hp (show (0 : Int) ≤ (b : Int) by omega)
          rw [Int.mul_one] at this; omega
        else if hn : liftStep b G δ t (x / b) ≤ -1 then
          have := Int.mul_le_mul_of_nonneg_left hn (show (0 : Int) ≤ (b : Int) by omega)
          have hneg1 : (b : Int) * (-1) = -(b : Int) := by omega
          rw [hneg1] at this; omega
        else
          omega
      rw [hq0, Int.mul_zero] at hmul; omega

theorem liftStep_in_digitSet {k b s : Nat} (hb : 2 ≤ b) {G : List Nat} {δ : Nat → Int}
    (hGlt : ∀ r, r ∈ G → r < b) (hsat : SignedSlotSaturated k b s G δ) :
    ∀ t x, x < b ^ t → ∀ i, i < k → i ≠ s →
      0 ≤ (x : Int) + ((i : Int) - (s : Int)) * liftStep b G δ t x ∧
      (x : Int) + ((i : Int) - (s : Int)) * liftStep b G δ t x < ((b ^ t : Nat) : Int) ∧
      ((x : Int) + ((i : Int) - (s : Int)) * liftStep b G δ t x).toNat ∈ digitSet b G t := by
  have hbpos : 0 < b := by omega
  intro t
  induction t with
  | zero =>
    intro x hx i _ _
    simp only [Nat.pow_zero] at hx
    have hx0 : x = 0 := by omega
    subst hx0
    simp only [liftStep, Int.natCast_zero, Int.mul_zero, Int.add_zero, Nat.pow_zero,
      Int.natCast_one, Int.toNat_zero, digitSet, List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨by decide, by decide, trivial⟩
  | succ t ih =>
    intro x hx i hik hne
    have hq_lt : x / b < b ^ t := by
      rw [Nat.pow_succ, Nat.mul_comm] at hx
      exact Nat.div_lt_of_lt_mul hx
    have hrb : x % b < b := Nat.mod_lt x hbpos
    obtain ⟨hq_lo, hq_hi, hq_mem⟩ := ih (x / b) hq_lt i hik hne
    -- Split on whether x % b ∈ G (step 0) or x % b ∉ G (step δ (x % b)):
    have hdig :
        let d0 := if x % b ∈ G then (0 : Int) else δ (x % b)
        0 ≤ ((x % b : Nat) : Int) + ((i : Int) - (s : Int)) * d0 ∧
        ((x % b : Nat) : Int) + ((i : Int) - (s : Int)) * d0 < (b : Int) ∧
        (((x % b : Nat) : Int) + ((i : Int) - (s : Int)) * d0).toNat ∈ G := by
      if hrG : x % b ∈ G then
        simp only [hrG, ↓reduceIte, Int.mul_zero, Int.add_zero, Int.toNat_natCast]
        exact ⟨Int.natCast_nonneg _, by omega, trivial⟩
      else
        simp only [hrG, ↓reduceIte]
        exact (hsat (x % b) hrb hrG).2 i hik hne
    obtain ⟨hr_lo, hr_hi, hr_mem⟩ := hdig
    let d0 : Int := if x % b ∈ G then 0 else δ (x % b)
    let Q : Int := ((x / b : Nat) : Int) + ((i : Int) - (s : Int)) * liftStep b G δ t (x / b)
    let R : Int := ((x % b : Nat) : Int) + ((i : Int) - (s : Int)) * d0
    have hdecomp : (x : Int) + ((i : Int) - (s : Int)) * liftStep b G δ (t + 1) x = (b : Int) * Q + R := by
      unfold liftStep
      dsimp only [Q, R, d0]
      have hx_eq : (x : Int) = (b : Int) * ((x / b : Nat) : Int) + ((x % b : Nat) : Int) := by
        rw [← Int.natCast_mul, ← Int.natCast_add, Nat.div_add_mod]
      rw [hx_eq, Int.mul_add, Int.mul_add]
      have hcomm : ((i : Int) - (s : Int)) * ((b : Int) * liftStep b G δ t (x / b)) =
          (b : Int) * (((i : Int) - (s : Int)) * liftStep b G δ t (x / b)) := by ac_rfl
      rw [hcomm]; omega
    rw [hdecomp]
    have hq_lo' : 0 ≤ Q := hq_lo
    have hq_hi' : Q < ((b ^ t : Nat) : Int) := hq_hi
    have hr_lo' : 0 ≤ R := hr_lo
    have hr_hi' : R < (b : Int) := hr_hi
    have hlo : 0 ≤ (b : Int) * Q + R := by
      have h1 := Int.mul_nonneg (show (0 : Int) ≤ (b : Int) by omega) hq_lo'
      omega
    have hhi : (b : Int) * Q + R < ((b ^ (t + 1) : Nat) : Int) := by
      have hq1 : Q + 1 ≤ ((b ^ t : Nat) : Int) := by omega
      have hmul := Int.mul_le_mul_of_nonneg_left hq1 (show (0 : Int) ≤ (b : Int) by omega)
      rw [Int.mul_add, Int.mul_one] at hmul
      have hpow : ((b ^ (t + 1) : Nat) : Int) = (b : Int) * ((b ^ t : Nat) : Int) := by
        rw [Nat.pow_succ, Nat.mul_comm, Int.natCast_mul]
      omega
    refine ⟨hlo, hhi, ?_⟩
    have hnat : ((b : Int) * Q + R).toNat = b * Q.toNat + R.toNat := by
      have hQeq : (Q.toNat : Int) = Q := Int.toNat_of_nonneg hq_lo'
      have hReq : (R.toNat : Int) = R := Int.toNat_of_nonneg hr_lo'
      have hBeq : (((b : Int) * Q + R).toNat : Int) = (b : Int) * Q + R := Int.toNat_of_nonneg hlo
      have hcast : ((b * Q.toNat + R.toNat : Nat) : Int) = (b : Int) * Q + R := by
        rw [Int.natCast_add, Int.natCast_mul, hQeq, hReq]
      omega
    rw [hnat, mem_digitSet_succ_iff hbpos hGlt t]
    have hRlt : R.toNat < b := by
      have hReq : (R.toNat : Int) = R := Int.toNat_of_nonneg hr_lo'
      omega
    have hdiv : (b * Q.toNat + R.toNat) / b = Q.toNat := by
      rw [Nat.mul_add_div hbpos, Nat.div_eq_of_lt hRlt, Nat.add_zero]
    have hmod : (b * Q.toNat + R.toNat) % b = R.toNat := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hRlt]
    rw [hdiv, hmod]
    exact ⟨hq_mem, hr_mem⟩

/-- **HEADLINE THEOREM 2 — UNIVERSAL GENERAL-SLOT SIGNED CARRY-FREE SATURATION LIFTING:**
    For ANY `k ≥ 3`, ANY base `b ≥ 2`, ANY slot `s < k`, ANY `Nodup` digit set `G ⊆ [0, b)`
    that is cyclically `k`-AP-free mod `b` and signed-slot-`s` saturated via `δ`, and EVERY `t : Nat`,
    `digitSet b G t` is inclusion-maximal `k`-AP-free in `[0, b^t)` of exact cardinality `|G|^t`:
    $$s_k(b^t) \;\le\; |G|^t \qquad (\forall t \in \mathbb{N}).$$ -/
theorem base_generator_saturation_lift {k b s : Nat} (hk : 3 ≤ k) (hb : 2 ≤ b) (hs : s < k)
    {G : List Nat} {δ : Nat → Int}
    (hGnod : G.Nodup) (hGlt : ∀ r, r ∈ G → r < b)
    (hcyc : CyclicAPFree k b G) (hsat : SignedSlotSaturated k b s G δ)
    (t : Nat) :
    IsMaximalAPFree k (b ^ t) (digitSet b G t) ∧ (digitSet b G t).length = G.length ^ t := by
  refine ⟨⟨⟨digitSet_nodup hGnod hGlt t, digitSet_lt hGlt t, digitSet_apFree (by omega) hb hGlt hcyc t⟩, ?_⟩,
          digitSet_length b G t⟩
  intro x hx hnot
  let D : Int := liftStep b G δ t x
  have hDne : D ≠ 0 := liftStep_nonzero hk hb hs hGlt hsat t x hx hnot
  if hDpos : 0 < D then
    -- Positive step: a = x - s * D, d = D.toNat > 0, slot s hits x!
    let d : Nat := D.toNat
    have hd_pos : 0 < d := by dsimp only [d]; omega
    have hd_cast : (d : Int) = D := Int.toNat_of_nonneg (by omega)
    have ha_lo : 0 ≤ (x : Int) - (s : Int) * D := by
      if hs0 : s = 0 then
        subst hs0; simp only [Int.natCast_zero, Int.zero_mul, Int.sub_zero]; exact Int.natCast_nonneg _
      else
        have h0 := (liftStep_in_digitSet hb hGlt hsat t x hx 0 (by omega) (by omega)).1
        change 0 ≤ (x : Int) + ((0 : Int) - (s : Int)) * D at h0
        have : ((0 : Int) - (s : Int)) * D = -((s : Int) * D) := by rw [Int.zero_sub, Int.neg_mul]
        omega
    let a : Nat := ((x : Int) - (s : Int) * D).toNat
    have ha_cast : (a : Int) = (x : Int) - (s : Int) * D := Int.toNat_of_nonneg ha_lo
    refine ⟨a, d, hd_pos, fun i hik => ?_⟩
    have hterm_cast : ((a + i * d : Nat) : Int) = (x : Int) + ((i : Int) - (s : Int)) * D := by
      rw [Int.natCast_add, Int.natCast_mul, ha_cast, hd_cast, Int.sub_mul]; omega
    if his : i = s then
      subst his
      have heq : a + i * d = x := by
        simp only [Int.sub_self, Int.zero_mul, Int.add_zero] at hterm_cast; omega
      rw [heq]; exact List.mem_cons_self ..
    else
      obtain ⟨hlo, _, hmem⟩ := liftStep_in_digitSet hb hGlt hsat t x hx i hik his
      have heq : a + i * d = ((x : Int) + ((i : Int) - (s : Int)) * D).toNat := by
        have h1 := Int.toNat_of_nonneg hlo
        omega
      rw [heq]; exact List.mem_cons_of_mem x hmem
  else
    -- Negative step D < 0: reverse the AP! d = (-D).toNat > 0, a = x + (k - 1 - s) * D, slot (k - 1 - s) hits x!
    have hDneg : D < 0 := by omega
    let d : Nat := (-D).toNat
    have hd_pos : 0 < d := by dsimp only [d]; omega
    have hd_cast : (d : Int) = -D := Int.toNat_of_nonneg (by omega)
    have ha_lo : 0 ≤ (x : Int) + ((k - 1 - s : Nat) : Int) * D := by
      if hsk : s = k - 1 then
        have : k - 1 - s = 0 := by omega
        rw [this]; simp only [Int.natCast_zero, Int.zero_mul, Int.add_zero]; exact Int.natCast_nonneg _
      else
        have hk1 := (liftStep_in_digitSet hb hGlt hsat t x hx (k - 1) (by omega) (by omega)).1
        have hsub : ((k - 1 : Nat) : Int) - (s : Int) = ((k - 1 - s : Nat) : Int) := by omega
        rw [hsub] at hk1; exact hk1
    let a : Nat := ((x : Int) + ((k - 1 - s : Nat) : Int) * D).toNat
    have ha_cast : (a : Int) = (x : Int) + ((k - 1 - s : Nat) : Int) * D := Int.toNat_of_nonneg ha_lo
    refine ⟨a, d, hd_pos, fun i hik => ?_⟩
    -- Map i ↦ i' = k - 1 - i: then a + i * d = x + (i' - s) * D!
    let i' : Nat := k - 1 - i
    have hterm_cast : ((a + i * d : Nat) : Int) = (x : Int) + ((i' : Int) - (s : Int)) * D := by
      rw [Int.natCast_add, Int.natCast_mul, ha_cast, hd_cast]
      have h1 : (i : Int) * (-D) = -((i : Int) * D) := Int.mul_neg _ _
      have h2 : ((k - 1 - s : Nat) : Int) - (i : Int) = (i' : Int) - (s : Int) := by dsimp only [i']; omega
      rw [h1, ← h2, Int.sub_mul]; omega
    if his : i' = s then
      have heq : a + i * d = x := by
        rw [his, Int.sub_self, Int.zero_mul, Int.add_zero] at hterm_cast; omega
      rw [heq]; exact List.mem_cons_self ..
    else
      obtain ⟨hlo, _, hmem⟩ := liftStep_in_digitSet hb hGlt hsat t x hx i' (by dsimp only [i']; omega) his
      have heq : a + i * d = ((x : Int) + ((i' : Int) - (s : Int)) * D).toNat := by
        have h1 := Int.toNat_of_nonneg hlo
        omega
      rw [heq]; exact List.mem_cons_of_mem x hmem

/-! ## Section 4. Universal Prime-Base `p = k + 1` Theorem (`s_k((k+1)^t) ≤ (k-1)^t`) -/

/-- Elementary primality predicate (zero Mathlib). -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Zero-Mathlib Euclid's Lemma via `Nat.gcd`: if `p` is prime and `p ∣ a * b`, then `p ∣ a ∨ p ∣ b`. -/
theorem IsPrime.dvd_mul {p a b : Nat} (hp : IsPrime p) (hdvd : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  have hgd : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
  rcases hp.2 (Nat.gcd p a) hgd with h1 | hp_eq
  · right
    have hmul : Nat.gcd (p * b) (a * b) = Nat.gcd p a * b := Nat.gcd_mul_right p b a
    rw [h1, Nat.one_mul] at hmul
    rw [← hmul]
    exact Nat.dvd_gcd (Nat.dvd_mul_right p b) hdvd
  · left
    rw [← hp_eq]; exact Nat.gcd_dvd_right p a

/-- Digit list `[1, 2, ..., k - 1]`. -/
def middleDigits (k : Nat) : List Nat :=
  (List.range (k - 1)).map (fun i => i + 1)

theorem mem_middleDigits {k r : Nat} : r ∈ middleDigits k ↔ 1 ≤ r ∧ r ≤ k - 1 := by
  unfold middleDigits
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; omega
  · rintro ⟨h1, h2⟩; exact ⟨r - 1, by omega, by omega⟩

theorem middleDigits_length (k : Nat) : (middleDigits k).length = k - 1 := by
  unfold middleDigits; simp

theorem middleDigits_nodup (k : Nat) : (middleDigits k).Nodup := by
  unfold middleDigits
  exact nodup_map_of_inj (fun i j heq => by omega) _ List.nodup_range

/-- **HEADLINE THEOREM 3 — UNIVERSAL PRIME-BASE `(k + 1)` SATURATION UPPER BOUND:**
    For EVERY `k ≥ 3` such that `p = k + 1` is prime and EVERY `t : Nat`,
    `digitSet (k + 1) [1, ..., k - 1] t` is inclusion-maximal `k`-AP-free in `[0, (k + 1)^t)`
    of exact cardinality `(k - 1)^t`, proving:
    $$s_k\bigl((k + 1)^t\bigr) \;\le\; (k - 1)^t \qquad (\forall t \in \mathbb{N}).$$ -/
theorem prime_k_plus_one_saturation {k : Nat} (hk : 3 ≤ k) (hprime : IsPrime (k + 1)) (t : Nat) :
    IsMaximalAPFree k ((k + 1) ^ t) (digitSet (k + 1) (middleDigits k) t) ∧
    (digitSet (k + 1) (middleDigits k) t).length = (k - 1) ^ t := by
  let p := k + 1
  let G := middleDigits k
  have hGlt : ∀ r, r ∈ G → r < p := fun r hr => by
    have := mem_middleDigits.mp hr; dsimp only [p]; omega
  -- 1. Cyclic k-AP-free mod p: by Euclid's lemma, {(a + i * r) % p : i < k} are k distinct
  --    elements of Z/pZ, which cannot fit inside G of length k - 1!
  have hcyc : CyclicAPFree k p G := by
    intro a r hr0 hrp hall
    let L : List Nat := (List.range k).map (fun i => (a + i * r) % p)
    have hLnod : L.Nodup := by
      have haux : ∀ n, n ≤ k → ((List.range n).map (fun i => (a + i * r) % p)).Nodup := by
        intro n hn
        induction n with
        | zero => exact List.nodup_nil
        | succ m ih =>
          rw [List.range_succ, List.map_append, List.map_singleton, List.nodup_append]
          refine ⟨ih (by omega), List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩, ?_⟩
          intro u hu v hv heq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          subst hv; subst heq
          obtain ⟨i, hi, heq_mod⟩ := List.mem_map.mp hu
          have him : i < m := List.mem_range.mp hi
          -- (a + i * r) % p = (a + m * r) % p → p ∣ (m - i) * r!
          have hdvd : p ∣ (m - i) * r := by
            have hdiff : (a + m * r) = (a + i * r) + (m - i) * r := by
              rw [Nat.sub_mul]; have : i * r ≤ m * r := Nat.mul_le_mul_right r (by omega); omega
            have hmod0 : ((m - i) * r) % p = 0 := by
              have h1 : (a + m * r) % p = ((a + i * r) % p + ((m - i) * r) % p) % p := by
                rw [hdiff, Nat.add_mod]
              rw [← heq_mod] at h1
              have hlt1 : (a + i * r) % p < p := Nat.mod_lt _ (by dsimp only [p]; omega)
              have hlt2 : ((m - i) * r) % p < p := Nat.mod_lt _ (by dsimp only [p]; omega)
              -- If (x + y) % p = x with x < p and y < p, then y = 0!
              if hsum : (a + i * r) % p + ((m - i) * r) % p < p then
                rw [Nat.mod_eq_of_lt hsum] at h1; omega
              else
                have hge : p ≤ (a + i * r) % p + ((m - i) * r) % p := by omega
                have hlt2p : (a + i * r) % p + ((m - i) * r) % p < p + p := by omega
                have hsub : ((a + i * r) % p + ((m - i) * r) % p) % p =
                            (a + i * r) % p + ((m - i) * r) % p - p := by
                  rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
                rw [hsub] at h1; omega
            exact Nat.dvd_of_mod_eq_zero hmod0
          rcases hprime.dvd_mul hdvd with hd1 | hd2
          · have hlt : m - i < p := by dsimp only [p]; omega
            have hpos : 0 < m - i := by omega
            have hle := Nat.le_of_dvd hpos hd1
            omega
          · have hle := Nat.le_of_dvd hr0 hd2
            omega
      exact haux k (Nat.le_refl k)
    have hsub : ∀ x, x ∈ L → x ∈ G := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      exact hall i (List.mem_range.mp hi)
    have hle := nodup_length_le_of_subset L G hLnod hsub
    simp only [L, List.length_map, List.length_range, G, middleDigits_length] at hle
    omega
  -- 2. Signed carry-free slot-0 saturation: r = 0 uses δ = +1; r = k uses δ = -1!
  let δ : Nat → Int := fun r => if r = 0 then 1 else -1
  have hsat : SignedSlotSaturated k p 0 G δ := by
    intro r hrp hrG
    have hr0k : r = 0 ∨ r = k := by
      if h0 : r = 0 then exact Or.inl h0
      else if hk' : r = k then exact Or.inr hk'
      else
        exact False.elim (hrG (mem_middleDigits.mpr ⟨by omega, by dsimp only [p] at hrp; omega⟩))
    rcases hr0k with hr0 | hrk
    · subst hr0
      refine ⟨by decide, fun i hik hi0 => ?_⟩
      dsimp only [δ, p]
      simp only [↓reduceIte, Int.natCast_zero, Int.sub_zero, Int.zero_add, Int.mul_one, Int.toNat_natCast]
      exact ⟨Int.natCast_nonneg _, by omega, mem_middleDigits.mpr ⟨by omega, by omega⟩⟩
    · rw [hrk]
      have hk0 : k ≠ 0 := by omega
      refine ⟨by dsimp only [δ]; simp [hk0], fun i hik hi0 => ?_⟩
      dsimp only [δ, p]
      simp only [hk0, ↓reduceIte, Int.natCast_zero, Int.sub_zero]
      have hmul : (i : Int) * (-1) = -(i : Int) := by omega
      rw [hmul]
      have hlo : 0 ≤ (k : Int) + -(i : Int) := by omega
      have hto : ((k : Int) + -(i : Int)).toNat = k - i := by
        have h1 := Int.toNat_of_nonneg hlo; omega
      rw [hto]
      exact ⟨hlo, by omega, mem_middleDigits.mpr ⟨by omega, by omega⟩⟩
  have hmain := base_generator_saturation_lift hk (by dsimp only [p]; omega) (by omega)
    (middleDigits_nodup k) hGlt hcyc hsat t
  rw [middleDigits_length] at hmain
  exact hmain

/-! ## Section 5. Executable Generator Checker, Composite `k + 1 = 6` Breakdown, & Sub-`N^{4/5}` `k = 5` Bounds -/

def allBelow : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n + 1, f => f n && allBelow n f

def anyBelow : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | n + 1, f => f n || anyBelow n f

theorem allBelow_true_iff (n : Nat) (f : Nat → Bool) :
    allBelow n f = true ↔ ∀ i, i < n → f i = true := by
  induction n with
  | zero => simp only [allBelow, true_iff]; intro i hi; omega
  | succ m ih =>
    simp only [allBelow, Bool.and_eq_true, ih]
    constructor
    · intro ⟨hm, hall⟩ i hi
      if h : i = m then subst h; exact hm else exact hall i (by omega)
    · intro hall
      exact ⟨hall m (Nat.lt_succ_self m), fun i hi => hall i (Nat.lt_succ_of_lt hi)⟩

theorem anyBelow_true_iff (n : Nat) (f : Nat → Bool) :
    anyBelow n f = true ↔ ∃ i, i < n ∧ f i = true := by
  induction n with
  | zero => simp only [anyBelow, Bool.false_eq_true, false_iff]; rintro ⟨i, hi, _⟩; omega
  | succ m ih =>
    simp only [anyBelow, Bool.or_eq_true, ih]
    constructor
    · intro h
      rcases h with hm | ⟨i, hi, fi⟩
      · exact ⟨m, Nat.lt_succ_self m, hm⟩
      · exact ⟨i, Nat.lt_succ_of_lt hi, fi⟩
    · rintro ⟨i, hi, fi⟩
      if h : i = m then subst h; exact Or.inl fi else exact Or.inr ⟨i, by omega, fi⟩

def isNodupBool : List Nat → Bool
  | [] => true
  | x :: xs => !xs.elem x && isNodupBool xs

theorem isNodupBool_sound : ∀ l : List Nat, isNodupBool l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [isNodupBool, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨fun hm => ?_, isNodupBool_sound xs h.2⟩
    have := List.elem_eq_true_of_mem hm; rw [this] at h; cases h.1

/-- Check whether nonzero signed step `δ : Int` saturates digit `r` in slot `s` of a `k`-AP in `[0, b)`. -/
def stepWorks (k b s : Nat) (G : List Nat) (r : Nat) (δ : Int) : Bool :=
  (δ != 0) &&
  allBelow k (fun i =>
    if i == s then true
    else
      let v : Int := (r : Int) + ((i : Int) - (s : Int)) * δ
      decide (0 ≤ v) && decide (v < (b : Int)) && G.elem v.toNat)

/-- Search signed steps `±1, ±2, ..., ±(b - 1)` for a slot-`s` carry-free saturation witness of `r`. -/
def findStepGo (k b s : Nat) (G : List Nat) (r : Nat) : Nat → Option Int
  | 0 => none
  | d + 1 =>
    let dp : Int := (d + 1 : Nat)
    if stepWorks k b s G r dp then some dp
    else if stepWorks k b s G r (-dp) then some (-dp)
    else findStepGo k b s G r d

def findStep (k b s : Nat) (G : List Nat) (r : Nat) : Int :=
  match findStepGo k b s G r b with
  | some δ => δ
  | none => 0

theorem findStepGo_sound (k b s : Nat) (G : List Nat) (r : Nat) :
    ∀ n δ, findStepGo k b s G r n = some δ → stepWorks k b s G r δ = true := by
  intro n
  induction n with
  | zero => intro _ h; cases h
  | succ d ih =>
    intro δ h
    unfold findStepGo at h
    cases h1 : stepWorks k b s G r ((d + 1 : Nat) : Int) with
    | true =>
      simp only [h1, ↓reduceIte, Option.some.injEq] at h
      subst h; exact h1
    | false =>
      simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
      cases h2 : stepWorks k b s G r (-((d + 1 : Nat) : Int)) with
      | true =>
        simp only [h2, ↓reduceIte, Option.some.injEq] at h
        subst h; exact h2
      | false =>
        simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
        exact ih δ h

/-- Pure boolean certificate checker for `(k, b, s, G)` saturation generators. -/
def checkGenerator (k b s : Nat) (G : List Nat) : Bool :=
  decide (3 ≤ k) && decide (2 ≤ b) && decide (s < k) &&
  isNodupBool G &&
  G.all (fun r => decide (r < b)) &&
  allBelow b (fun a => allBelow b (fun r =>
    if r == 0 then true else anyBelow k (fun i => !G.elem ((a + i * r) % b)))) &&
  allBelow b (fun r => G.elem r || (findStepGo k b s G r b).isSome)

theorem checkGenerator_sound {k b s : Nat} {G : List Nat}
    (hchk : checkGenerator k b s G = true) (t : Nat) :
    IsMaximalAPFree k (b ^ t) (digitSet b G t) ∧ (digitSet b G t).length = G.length ^ t := by
  unfold checkGenerator at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨hk, hb⟩, hs⟩, hnodB⟩, hltB⟩, hcycB⟩, hsatB⟩ := hchk
  have hnod : G.Nodup := isNodupBool_sound G hnodB
  have hlt : ∀ r, r ∈ G → r < b := fun r hr => by
    have := List.all_eq_true.mp hltB r hr; simpa using this
  have hcyc : CyclicAPFree k b G := by
    intro a r hr0 hrb hall
    have ha := (allBelow_true_iff b _).mp hcycB (a % b) (Nat.mod_lt a (by omega))
    have hr := (allBelow_true_iff b _).mp ha r hrb
    have hrne : (r == 0) = false := by cases h : (r == 0) with | false => rfl | true => simp at h; omega
    simp only [hrne, Bool.false_eq_true, ↓reduceIte] at hr
    obtain ⟨i, hik, hnotG⟩ := (anyBelow_true_iff k _).mp hr
    have hmod : (a % b + i * r) % b = (a + i * r) % b := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [hmod] at hnotG
    have hel := List.elem_eq_true_of_mem (hall i hik)
    rw [hel] at hnotG
    cases hnotG
  have hsat : SignedSlotSaturated k b s G (findStep k b s G) := by
    intro r hrb hrG
    have hr := (allBelow_true_iff b _).mp hsatB r hrb
    have hrel : G.elem r = false := by
      cases h : G.elem r with
      | false => rfl
      | true => exact False.elim (hrG (List.mem_of_elem_eq_true h))
    simp only [hrel, Bool.false_or] at hr
    unfold findStep
    cases hopt : findStepGo k b s G r b with
    | none => rw [hopt] at hr; cases hr
    | some δ =>
      have hsw := findStepGo_sound k b s G r b δ hopt
      unfold stepWorks at hsw
      simp only [Bool.and_eq_true] at hsw
      refine ⟨(by intro h0; subst h0; cases hsw.1), fun i hik his => ?_⟩
      have hi := (allBelow_true_iff k _).mp hsw.2 i hik
      have hneB : (i == s) = false := by cases h : (i == s) with | false => rfl | true => simp at h; exact False.elim (his h)
      simp only [hneB, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hi
      exact ⟨hi.1.1, hi.1.2, List.mem_of_elem_eq_true hi.2⟩
  exact base_generator_saturation_lift hk hb hs hnod hlt hcyc hsat t

/-- Helper: check `IsPrime p` by pure kernel trial division. -/
def isPrimeBool (p : Nat) : Bool :=
  decide (2 ≤ p) && allBelow p (fun d => if d ≤ 1 then true else p % d != 0)

theorem isPrimeBool_sound {p : Nat} (h : isPrimeBool p = true) : IsPrime p := by
  unfold isPrimeBool at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1, fun d hdvd => ?_⟩
  have hle : d ≤ p := Nat.le_of_dvd (by omega) hdvd
  if hd1 : d ≤ 1 then
    cases hd0 : d with
    | zero => rw [hd0] at hdvd; obtain ⟨q, hq⟩ := hdvd; omega
    | succ m => left; omega
  else if hdp : d = p then
    exact Or.inr hdp
  else
    have hchk := (allBelow_true_iff p _).mp h.2 d (by omega)
    simp only [hd1, ↓reduceIte] at hchk
    have hmod : p % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
    simp [hmod] at hchk

/-! ### Explicit Prime-Base `p = k + 1` Infinite Families (`k = 4, 6, 10, 12, 16, 18`) -/

theorem k4_base5_saturation (t : Nat) :
    IsMaximalAPFree 4 (5 ^ t) (digitSet 5 (middleDigits 4) t) ∧
    (digitSet 5 (middleDigits 4) t).length = 3 ^ t :=
  prime_k_plus_one_saturation (by decide) (isPrimeBool_sound (p := 5) (by decide)) t

theorem k6_base7_saturation (t : Nat) :
    IsMaximalAPFree 6 (7 ^ t) (digitSet 7 (middleDigits 6) t) ∧
    (digitSet 7 (middleDigits 6) t).length = 5 ^ t :=
  prime_k_plus_one_saturation (by decide) (isPrimeBool_sound (p := 7) (by decide)) t

theorem k10_base11_saturation (t : Nat) :
    IsMaximalAPFree 10 (11 ^ t) (digitSet 11 (middleDigits 10) t) ∧
    (digitSet 11 (middleDigits 10) t).length = 9 ^ t :=
  prime_k_plus_one_saturation (by decide) (isPrimeBool_sound (p := 11) (by decide)) t

theorem k12_base13_saturation (t : Nat) :
    IsMaximalAPFree 12 (13 ^ t) (digitSet 13 (middleDigits 12) t) ∧
    (digitSet 13 (middleDigits 12) t).length = 11 ^ t :=
  prime_k_plus_one_saturation (by decide) (isPrimeBool_sound (p := 13) (by decide)) t

theorem k16_base17_saturation (t : Nat) :
    IsMaximalAPFree 16 (17 ^ t) (digitSet 17 (middleDigits 16) t) ∧
    (digitSet 17 (middleDigits 16) t).length = 15 ^ t :=
  prime_k_plus_one_saturation (by decide) (isPrimeBool_sound (p := 17) (by decide)) t

theorem k18_base19_saturation (t : Nat) :
    IsMaximalAPFree 18 (19 ^ t) (digitSet 19 (middleDigits 18) t) ∧
    (digitSet 19 (middleDigits 18) t).length = 17 ^ t :=
  prime_k_plus_one_saturation (by decide) (isPrimeBool_sound (p := 19) (by decide)) t

/-! ### Breaking Composite `k + 1 = 6`: Four Infinite Sublinear `k = 5` Families Down to `< N^{4/5}`! -/

def G5_23 : List Nat := [3, 5, 6, 7, 9, 10, 12, 13, 14, 16, 17, 20, 22]
def G5_31 : List Nat := [3, 6, 7, 9, 11, 12, 13, 14, 17, 18, 19, 20, 22, 24, 25, 28]
def G5_37 : List Nat := [3, 4, 5, 6, 9, 11, 12, 13, 14, 17, 18, 19, 20, 22, 25, 26, 27, 28]
def G5_43 : List Nat := [5, 7, 8, 9, 11, 15, 16, 17, 18, 20, 21, 23, 24, 25, 26, 30, 32, 33, 34, 36]

/-- **First Infinite `k = 5` Saturation Upper Bound (base 23):** `s_5(23^t) ≤ 13^t` (`≈ N^{0.818037}`). -/
theorem k5_base23_saturation (t : Nat) :
    IsMaximalAPFree 5 (23 ^ t) (digitSet 23 G5_23 t) ∧
    (digitSet 23 G5_23 t).length = 13 ^ t :=
  checkGenerator_sound (k := 5) (b := 23) (s := 0) (G := G5_23) (by decide) t

/-- **Improved Infinite `k = 5` Saturation Upper Bound (base 31):** `s_5(31^t) ≤ 16^t` (`≈ N^{0.807396}`). -/
theorem k5_base31_saturation (t : Nat) :
    IsMaximalAPFree 5 (31 ^ t) (digitSet 31 G5_31 t) ∧
    (digitSet 31 G5_31 t).length = 16 ^ t :=
  checkGenerator_sound (k := 5) (b := 31) (s := 0) (G := G5_31) (by decide) t

/-- **Improved Infinite `k = 5` Saturation Upper Bound (base 37):** `s_5(37^t) ≤ 18^t` (`≈ N^{0.800453}`). -/
theorem k5_base37_saturation (t : Nat) :
    IsMaximalAPFree 5 (37 ^ t) (digitSet 37 G5_37 t) ∧
    (digitSet 37 G5_37 t).length = 18 ^ t :=
  checkGenerator_sound (k := 5) (b := 37) (s := 0) (G := G5_37) (by decide) t

/-- **HEADLINE THEOREM 4 — SUB-`N^{4/5}` INFINITE `k = 5` SATURATION UPPER BOUND (BASE 43):**
    For EVERY `t : Nat`, `digitSet 43 G5_43 t` is inclusion-maximal `5`-AP-free in `[0, 43^t)`
    of exact cardinality `20^t ≈ (43^t)^{0.796483}`! -/
theorem k5_base43_saturation (t : Nat) :
    IsMaximalAPFree 5 (43 ^ t) (digitSet 43 G5_43 t) ∧
    (digitSet 43 G5_43 t).length = 20 ^ t :=
  checkGenerator_sound (k := 5) (b := 43) (s := 0) (G := G5_43) (by decide) t

/-- Strictly sub-`N^{4/5}` exponent proof: `(20^t)^5 < (43^t)^4` for EVERY `t ≥ 1`
    (since `20^5 = 3,200,000 < 3,418,801 = 43^4`)! -/
theorem k5_base43_sub_four_fifths (t : Nat) (ht : 1 ≤ t) :
    (20 ^ t) ^ 5 < (43 ^ t) ^ 4 := by
  have hpow_lt : ∀ a b n : Nat, 1 ≤ n → 0 < a → a < b → a ^ n < b ^ n := by
    intro a b n hn ha hab
    induction n with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero => simpa using hab
      | succ r =>
        have ihm := ih (by omega)
        rw [Nat.pow_succ, Nat.pow_succ]
        have h1 : a ^ (r + 1) * a < a ^ (r + 1) * b := Nat.mul_lt_mul_of_pos_left hab (Nat.pow_pos ha)
        have h2 : a ^ (r + 1) * b ≤ b ^ (r + 1) * b := Nat.mul_le_mul_right b (Nat.le_of_lt ihm)
        exact Nat.lt_of_lt_of_le h1 h2
  have h1 : (20 ^ t) ^ 5 = (20 ^ 5) ^ t := by rw [← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul]
  have h2 : (43 ^ t) ^ 4 = (43 ^ 4) ^ t := by rw [← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul]
  rw [h1, h2]
  exact hpow_lt (20 ^ 5) (43 ^ 4) t ht (by decide) (by decide)

/-! ## Section 6. Non-Vacuity & Negative Controls -/

/-- Negative control 1: `k = 3` genuinely violates the `k ≥ 4` 4-term incidence bound!
    On `N = 4`, `A = [1, 2]` is inclusion-maximal `3`-AP-free with `T11 = T12 = T21 = 0`,
    yet `4 > 2 + 0`. -/
theorem neg_control_k3_violates_four_term :
    IsMaximalAPFree 3 4 [1, 2] ∧
    ¬ (4 ≤ [1, 2].length + 2 * T11 [1, 2] + T12 [1, 2] + T21 [1, 2]) := by
  refine ⟨⟨⟨by decide, by decide, ?_⟩, ?_⟩, by decide⟩
  · intro a d hd hterms
    have h0 := hterms 0 (by decide)
    have h1 := hterms 1 (by decide)
    have h2 := hterms 2 (by decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false, Nat.zero_mul, Nat.add_zero, Nat.one_mul] at h0 h1 h2
    omega
  · intro x hx hnot
    have hx03 : x = 0 ∨ x = 3 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hnot; omega
    rcases hx03 with rfl | rfl
    · refine ⟨0, 1, by decide, fun i hi => ?_⟩
      have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl <;> decide
    · refine ⟨1, 1, by decide, fun i hi => ?_⟩
      have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl <;> decide

/-- Negative control 2: composite base `b = 6` (`k = 5`) breaks `middleDigits 5 = [1, 2, 3, 4]`!
    The 5-AP `{7, 10, 13, 16, 19}` (`a = 7, d = 3`) lies entirely inside `digitSet 6 [1,2,3,4] 2`,
    proving why composite `k + 1 = 6` obstructs the prime-base construction! -/
theorem neg_control_base6_k5_fails :
    ¬ APFreeList 5 (digitSet 6 (middleDigits 5) 2) := by
  intro hap
  apply hap 7 3 (by decide)
  intro i hi
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;> decide

#print axioms k_ge_4_uniform_four_term_incidence
#print axioms k_ge_4_uniform_energy_lower
#print axioms base_generator_saturation_lift
#print axioms prime_k_plus_one_saturation
#print axioms k6_base7_saturation
#print axioms k10_base11_saturation
#print axioms k5_base23_saturation
#print axioms k5_base31_saturation
#print axioms k5_base37_saturation
#print axioms k5_base43_saturation
#print axioms k5_base43_sub_four_fifths
#print axioms neg_control_k3_violates_four_term
#print axioms neg_control_base6_k5_fails

end PrimeBaseSaturation
