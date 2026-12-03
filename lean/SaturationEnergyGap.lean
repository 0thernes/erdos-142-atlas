import IntervalMaximum

/-!
# Super-Square-Root Saturation Separation for `k ≥ 4` (Zero-Mathlib Lean 4.35.0)

Establishes the exact structural and additive-energy separation between `k = 3` saturation
(`s_3(N) = Θ(√N)`, proved in `Neon4Erdos142.Base4Saturation` / `GrokThm517`) and `k ≥ 4`
saturation (`s_k(N) = ω_k(√N)` under Balog–Szemerédi–Gowers + Freiman + Szemerédi):

1. **Exact Triple-Coverage Theorem (`saturation_triple_coverage`, zero `Classical.choice`)**:
   For EVERY `k ≥ 4`, EVERY `N : Nat`, and EVERY inclusion-maximal `k`-AP-free subset
   `A ⊆ [0, N)`,
   ```
   N ≤ |A| + (k - 2) * |T_{1,1}(A)| + |T_{2,1}(A)| + |T_{1,2}(A)|
   ```
   where `T_{u,w}(A) = {(a,b,c) ∈ A³ : a < b < c ∧ u*a + w*c = (u+w)*b}`.
2. **Exact Discrete Cauchy–Schwarz & Additive-Energy Lower Bound
   (`linTriples_sq_le_energy`, `saturation_forces_dense_energy`, zero `Classical.choice`)**:
   For EVERY `u, w > 0` and Nodup `A`, `|T_{u,w}(A)|² ≤ |A| * E_{u,w}(A)`, where
   `E_{u,w}(A) = |{(a₁,a₂,c₁,c₂) ∈ A⁴ : u*a₁ + w*c₁ = u*a₂ + w*c₂}|`.
   Noting `E_{1,2}(A) = E_{2,1}(A)`, this unconditionally yields:
   ```
   (N - |A|)² ≤ k² * |A| * max (E_{1,1}(A)) (E_{2,1}(A)).
   ```
   Hence any maximal `k`-AP-free set with `|A| ≤ C √N` must have positive-proportion
   additive energy `max(E(A,A), E(2A,A)) ≥ c(k, C) * |A|³`!
3. **Proper GAP Fiber-Pigeonhole Theorem (`proper_gap_density_le_r`)**:
   For ANY fibered proper Generalized Arithmetic Progression `P` of size `|B| * L`,
   if a `k`-AP-free set `A` satisfies `|P| ≤ K * |A ∩ P|` then `L ≤ K * r k L`.
4. **Master Super-Square-Root Separation Theorem (`super_sqrt_saturation_all_k_ge_4`)**:
   Combines (1)–(3) with explicit hypotheses `BSGFreimanPrinciple` and
   `SzemerediPrinciple k` to prove that for EVERY `k ≥ 4` and EVERY constant `C ≥ 1`,
   there exists `N₀` such that EVERY inclusion-maximal `k`-AP-free `A ⊆ [0, N)` (`N ≥ N₀`)
   satisfies `C² * N < |A|²` — i.e., `s_k(N) / √N → +∞`!
5. **Non-Vacuity & Sharp Boundary Witnesses**:
   Explicit `decide`-verified witnesses showing `k = 4, N = 5, A = [1, 2, 3]` satisfies
   `IsMaximalAPFree 4 5 [1, 2, 3]` and attains exact saturation coverage, while at `k = 3`
   the `3`-AP-free set `[1, 2]` on `[0, 4)` has ZERO triples (`T_{1,1} = T_{2,1} = T_{1,2} = 0`)
   yet saturates `[0, 4)` — proving `k ≥ 4` is strictly necessary!
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SaturationEnergyGap

open Erdos142Patched

/-! ## 1. Basic List Cardinality, Nodup Preservation & Discrete Cauchy–Schwarz -/

theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ {l₁ l₂ : List α}, l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | a :: t, l₂, hnod, hsub => by
    have ha_not : a ∉ t := (List.nodup_cons.mp hnod).1
    have hnod_t : t.Nodup := (List.nodup_cons.mp hnod).2
    have ha_in : a ∈ l₂ := hsub a (List.mem_cons_self ..)
    have hsub_t : ∀ x ∈ t, x ∈ l₂.erase a := by
      intro x hx
      have hne : x ≠ a := fun h => ha_not (h ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem a hx))
    have ih := nodup_length_le_of_subset hnod_t hsub_t
    have hlen : (l₂.erase a).length + 1 = l₂.length := by
      rw [List.length_erase_of_mem ha_in]
      have hpos : 0 < l₂.length := List.length_pos_of_mem ha_in
      omega
    simp only [List.length_cons]
    omega

theorem nodup_map_of_inj {α β : Type} {f : α → β} (hinj : ∀ x y, f x = f y → x = y) :
    ∀ {l : List α}, l.Nodup → (l.map f).Nodup
  | [], _ => List.nodup_nil
  | a :: t, hnod => by
    have ⟨ha_not, hnod_t⟩ := List.nodup_cons.mp hnod
    refine List.nodup_cons.mpr ⟨?_, nodup_map_of_inj hinj hnod_t⟩
    intro hmem
    obtain ⟨y, hy, hfy⟩ := List.mem_map.mp hmem
    exact ha_not ((hinj y a hfy) ▸ hy)

theorem nodup_filter_of_nodup {α : Type} (p : α → Bool) :
    ∀ {l : List α}, l.Nodup → (l.filter p).Nodup
  | [], _ => List.nodup_nil
  | a :: t, hnod => by
    have ⟨ha_not, hnod_t⟩ := List.nodup_cons.mp hnod
    simp only [List.filter_cons]
    cases hp : p a with
    | false => exact nodup_filter_of_nodup p hnod_t
    | true =>
      refine List.nodup_cons.mpr ⟨?_, nodup_filter_of_nodup p hnod_t⟩
      intro hmem
      exact ha_not (List.mem_filter.mp hmem).1

theorem length_flatMap_eq_sum_map {α β : Type} (l : List α) (f : α → List β) :
    (l.flatMap f).length = (l.map (fun x => (f x).length)).sum := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [List.flatMap_cons, List.length_append, ih]

theorem sum_map_le_sum_map {α : Type} {l : List α} {f g : α → Nat}
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    have ha := h a (List.mem_cons_self ..)
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    omega

theorem sum_map_const {α : Type} (l : List α) (c : Nat) :
    (l.map (fun _ => c)).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.succ_mul]
    omega

theorem two_mul_le_sq_add_sq (a b : Nat) : 2 * (a * b) ≤ a * a + b * b := by
  by_cases h : a ≤ b
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have hr : a * a + (a + d) * (a + d) = 2 * (a * (a + d)) + d * d := by
      simp only [Nat.mul_add, Nat.add_mul, Nat.two_mul]
      have hc : d * a = a * d := Nat.mul_comm _ _
      omega
    omega
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show b ≤ a by omega)
    have hr : (b + d) * (b + d) + b * b = 2 * ((b + d) * b) + d * d := by
      simp only [Nat.mul_add, Nat.add_mul, Nat.two_mul]
      have hc : b * d = d * b := Nat.mul_comm _ _
      omega
    omega

theorem cross_le_sum_sq {α : Type} (l : List α) (a : Nat) (f : α → Nat) :
    2 * (a * (l.map f).sum) ≤ l.length * (a * a) + (l.map (fun x => f x * f x)).sum := by
  induction l with
  | nil => simp
  | cons b t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have hpair := two_mul_le_sq_add_sq a (f b)
    have hmul : 2 * (a * (f b + (t.map f).sum)) = 2 * (a * f b) + 2 * (a * (t.map f).sum) := by
      rw [Nat.mul_add, Nat.mul_add]
    omega

/-- **Exact Discrete Cauchy–Schwarz** on any finite list (zero `Classical.choice`). -/
theorem list_cauchy_schwarz {α : Type} (l : List α) (f : α → Nat) :
    (l.map f).sum * (l.map f).sum ≤ l.length * (l.map (fun x => f x * f x)).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    let S := (t.map f).sum
    let Q := (t.map (fun x => f x * f x)).sum
    have hcross : 2 * (f a * S) ≤ t.length * (f a * f a) + Q := cross_le_sum_sq t (f a) f
    have hih : S * S ≤ t.length * Q := ih
    have hlhs : (f a + S) * (f a + S) = f a * f a + 2 * (f a * S) + S * S := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.two_mul]
      have hc : S * f a = f a * S := Nat.mul_comm _ _
      omega
    have hrhs : (t.length + 1) * (f a * f a + Q) =
        f a * f a + (t.length * (f a * f a) + Q) + t.length * Q := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul]
      omega
    change (f a + S) * (f a + S) ≤ (t.length + 1) * (f a * f a + Q)
    rw [hlhs, hrhs]
    omega

/-! ## 2. Inclusion-Maximal `k`-AP-Free Sets & Exact Triple Coverage (`k ≥ 4`) -/

/-- `A` is an inclusion-maximal `k`-AP-free subset of `[0, N)`. -/
def IsMaximalAPFree (k N : Nat) (A : List Nat) : Prop :=
  IntervalAdmissible k N A ∧
  ∀ x : Nat, x < N → x ∉ A → ¬ APFreeList k (x :: A)

/-- Ordered pairs `(a, c) ∈ A × A` forming a linear triple with middle point `b`:
    `a < b < c` and `u * a + w * c = (u + w) * b`. -/
def linFiber (u w : Nat) (A : List Nat) (b : Nat) : List (Nat × Nat) :=
  A.flatMap fun a =>
    A.filterMap fun c =>
      if a < b ∧ b < c ∧ u * a + w * c = (u + w) * b then some (a, c) else none

/-- All ordered triples `(a, b, c) ∈ A³` with `a < b < c` and `u * a + w * c = (u + w) * b`. -/
def linTriples (u w : Nat) (A : List Nat) : List (Nat × Nat × Nat) :=
  A.flatMap fun b => (linFiber u w A b).map fun ac => (ac.1, b, ac.2)

abbrev triples012 (A : List Nat) := linTriples 1 1 A
abbrev triples013 (A : List Nat) := linTriples 2 1 A
abbrev triples023 (A : List Nat) := linTriples 1 2 A

theorem mem_linFiber_iff {u w : Nat} {A : List Nat} {b a c : Nat} :
    (a, c) ∈ linFiber u w A b ↔
      a ∈ A ∧ c ∈ A ∧ a < b ∧ b < c ∧ u * a + w * c = (u + w) * b := by
  unfold linFiber
  simp only [List.mem_flatMap, List.mem_filterMap]
  constructor
  · rintro ⟨a', ha', c', hc', hsome⟩
    split at hsome
    · rename_i hcond
      injection hsome with hpair
      cases hpair
      exact ⟨ha', hc', hcond⟩
    · cases hsome
  · rintro ⟨ha, hc, hcond⟩
    exact ⟨a, ha, c, hc, by simp [hcond]⟩

theorem mem_linTriples_iff {u w : Nat} {A : List Nat} {a b c : Nat} :
    (a, b, c) ∈ linTriples u w A ↔
      a ∈ A ∧ b ∈ A ∧ c ∈ A ∧ a < b ∧ b < c ∧ u * a + w * c = (u + w) * b := by
  unfold linTriples
  simp only [List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨b', hb', ⟨a', c'⟩, hfib, heq⟩
    injection heq with h1 h2
    injection h2 with h2a h2b
    subst h1; subst h2a; subst h2b
    obtain ⟨ha, hc, hlt1, hlt2, hlin⟩ := mem_linFiber_iff.mp hfib
    exact ⟨ha, hb', hc, hlt1, hlt2, hlin⟩
  · rintro ⟨ha, hb, hc, hlt1, hlt2, hlin⟩
    exact ⟨b, hb, (a, c), mem_linFiber_iff.mpr ⟨ha, hc, hlt1, hlt2, hlin⟩, rfl⟩

/-- Sites blocked by a 3-AP `(a, b, c) ∈ triples012 A` as slot `0` or slots `3 .. k-1` of a `k`-AP. -/
def blocker012 (k : Nat) (t : Nat × Nat × Nat) : List Nat :=
  (2 * t.1 - t.2.1) :: ((List.range (k - 3)).map fun m => t.1 + (m + 3) * (t.2.1 - t.1))

theorem blocker012_length {k : Nat} (hk : 4 ≤ k) (t : Nat × Nat × Nat) :
    (blocker012 k t).length = k - 2 := by
  unfold blocker012
  simp only [List.length_cons, List.length_map, List.length_range]
  omega

/-- Site blocked by a `(0,1,3)`-triple `(a, b, c) ∈ triples013 A` (slot 2 of a `k`-AP). -/
def blocker013 (t : Nat × Nat × Nat) : Nat := 2 * t.2.1 - t.1

/-- Site blocked by a `(0,2,3)`-triple `(a, b, c) ∈ triples023 A` (slot 1 of a `k`-AP). -/
def blocker023 (t : Nat × Nat × Nat) : Nat := t.1 + t.2.2 - t.2.1

/-- Explicit finite cover of `[0, N)` generated by `A` and its three linear triple families. -/
def saturationCover (k : Nat) (A : List Nat) : List Nat :=
  A ++ (triples012 A).flatMap (blocker012 k)
    ++ (triples013 A).map blocker013
    ++ (triples023 A).map blocker023

theorem saturationCover_length {k : Nat} (hk : 4 ≤ k) (A : List Nat) :
    (saturationCover k A).length =
      A.length + (k - 2) * (triples012 A).length + (triples013 A).length + (triples023 A).length := by
  unfold saturationCover
  simp only [List.length_append, List.length_map, length_flatMap_eq_sum_map]
  have hmap : ((triples012 A).map (fun t => (blocker012 k t).length)) =
      (triples012 A).map (fun _ => k - 2) := by
    apply List.map_congr_left
    intro t _
    exact blocker012_length hk t
  rw [hmap, sum_map_const, Nat.mul_comm]

/-- Helper: if every `i < k` satisfies `a + i * d ∈ x :: A` while `A` is `k`-AP-free,
    then some `j < k` hits `x` (constructive search, zero `Classical.choice`). -/
private theorem exists_hit_of_not_apfree {k a d x : Nat} {A : List Nat}
    (hd : 0 < d) (hfree : APFreeList k A) (hall : ∀ i < k, a + i * d ∈ x :: A) :
    ∃ j < k, a + j * d = x := by
  have haux : ∀ m, m ≤ k →
      (∃ j < m, a + j * d = x) ∨ (∀ i < m, a + i * d ∈ A) := by
    intro m hm
    induction m with
    | zero => exact Or.inr (fun i hi => absurd hi (Nat.not_lt_zero i))
    | succ m ih =>
      rcases ih (by omega) with ⟨j, hj, heq⟩ | hallm
      · exact Or.inl ⟨j, by omega, heq⟩
      · by_cases hx : a + m * d = x
        · exact Or.inl ⟨m, by omega, hx⟩
        · refine Or.inr (fun i hi => ?_)
          by_cases him : i < m
          · exact hallm i him
          · have himeq : i = m := by omega
            subst himeq
            exact (List.mem_cons.mp (hall i (by omega))).resolve_left hx
  rcases haux k (Nat.le_refl k) with hex | hallA
  · exact hex
  · exact False.elim (hfree a d hd hallA)

/-- Every blocked site `x ∉ A` lies in `saturationCover k A` for any `k ≥ 4`. -/
theorem mem_saturationCover_of_blocked {k N x : Nat} {A : List Nat}
    (hk : 4 ≤ k) (hmax : IsMaximalAPFree k N A) (hxlt : x < N) :
    x ∈ saturationCover k A := by
  unfold saturationCover
  by_cases hxA : x ∈ A
  · simp [hxA]
  · have hnotfree : ¬ APFreeList k (x :: A) := hmax.2 x hxlt hxA
    have hbound_xA : ∀ y ∈ x :: A, y < N := by
      intro y hy
      cases List.mem_cons.mp hy with
      | inl h => exact h ▸ hxlt
      | inr h => exact hmax.1.2.1 y h
    let hasAPBool : Bool :=
      (List.range N).any fun a =>
        (List.range N).any fun d =>
          decide (0 < d) && (List.range k).all fun i => (x :: A).elem (a + i * d)
    have htrue : hasAPBool = true := by
      cases h : hasAPBool with
      | true => rfl
      | false =>
        exfalso
        apply hnotfree
        intro a d hd hall
        have ha0_mem : a ∈ x :: A := by
          have := hall 0 (by omega)
          simpa using this
        have ha0 : a < N := hbound_xA a ha0_mem
        have ha1_mem : a + d ∈ x :: A := by
          have := hall 1 (by omega)
          simpa [Nat.one_mul] using this
        have ha1 : a + d < N := hbound_xA (a + d) ha1_mem
        have hdlt : d < N := by omega
        have hall_b : ((List.range k).all fun i => (x :: A).elem (a + i * d)) = true := by
          rw [List.all_eq_true]
          intro i hi
          exact List.elem_eq_true_of_mem (hall i (List.mem_range.mp hi))
        have hd_b : (decide (0 < d) && (List.range k).all fun i => (x :: A).elem (a + i * d)) = true := by
          rw [hall_b, decide_eq_true hd]; rfl
        have hinner : ((List.range N).any fun d' =>
            decide (0 < d') && (List.range k).all fun i => (x :: A).elem (a + i * d')) = true :=
          List.any_eq_true.mpr ⟨d, List.mem_range.mpr hdlt, hd_b⟩
        have houter : hasAPBool = true :=
          List.any_eq_true.mpr ⟨a, List.mem_range.mpr ha0, hinner⟩
        rw [h] at houter
        cases houter
    obtain ⟨a, _, hd_any⟩ := List.any_eq_true.mp htrue
    obtain ⟨d, _, hd_and⟩ := List.any_eq_true.mp hd_any
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hd_and
    obtain ⟨hd, hall_b⟩ := hd_and
    have hall : ∀ i < k, a + i * d ∈ x :: A := fun i hi =>
      List.mem_of_elem_eq_true (hall_b i (List.mem_range.mpr hi))
    obtain ⟨j, hjk, hjx⟩ := exists_hit_of_not_apfree hd hmax.1.2.2 hall
    have hmemA : ∀ i < k, i ≠ j → a + i * d ∈ A := by
      intro i hi hne
      have hne_val : a + i * d ≠ x := by
        intro heq
        have : a + i * d = a + j * d := heq.trans hjx.symm
        have hmul : i * d = j * d := Nat.add_left_cancel this
        exact hne (Nat.eq_of_mul_eq_mul_right hd hmul)
      exact (List.mem_cons.mp (hall i hi)).resolve_left hne_val
    by_cases hj0 : j = 0
    · subst hj0
      have h1 := hmemA 1 (by omega) (by omega)
      have h2 := hmemA 2 (by omega) (by omega)
      have h3 := hmemA 3 (by omega) (by omega)
      have htrip : (a + 1 * d, a + 2 * d, a + 3 * d) ∈ triples012 A :=
        mem_linTriples_iff.mpr ⟨h1, h2, h3, by omega, by omega, by omega⟩
      have hblk : x ∈ blocker012 k (a + 1 * d, a + 2 * d, a + 3 * d) := by
        unfold blocker012
        simp only [List.mem_cons]
        left; omega
      simp only [List.mem_append, List.mem_flatMap]
      left; left; right
      exact ⟨(a + 1 * d, a + 2 * d, a + 3 * d), htrip, hblk⟩
    · by_cases hj1 : j = 1
      · subst hj1
        have h0 := hmemA 0 (by omega) (by omega)
        have h2 := hmemA 2 (by omega) (by omega)
        have h3 := hmemA 3 (by omega) (by omega)
        have htrip : (a + 0 * d, a + 2 * d, a + 3 * d) ∈ triples023 A :=
          mem_linTriples_iff.mpr ⟨h0, h2, h3, by omega, by omega, by omega⟩
        simp only [List.mem_append, List.mem_map]
        right
        refine ⟨(a + 0 * d, a + 2 * d, a + 3 * d), htrip, ?_⟩
        dsimp only [blocker023]; omega
      · by_cases hj2 : j = 2
        · subst hj2
          have h0 := hmemA 0 (by omega) (by omega)
          have h1 := hmemA 1 (by omega) (by omega)
          have h3 := hmemA 3 (by omega) (by omega)
          have htrip : (a + 0 * d, a + 1 * d, a + 3 * d) ∈ triples013 A :=
            mem_linTriples_iff.mpr ⟨h0, h1, h3, by omega, by omega, by omega⟩
          simp only [List.mem_append, List.mem_map]
          left; right
          refine ⟨(a + 0 * d, a + 1 * d, a + 3 * d), htrip, ?_⟩
          dsimp only [blocker013]; omega
        · have hj3 : 3 ≤ j := by omega
          have h0 := hmemA 0 (by omega) (by omega)
          have h1 := hmemA 1 (by omega) (by omega)
          have h2 := hmemA 2 (by omega) (by omega)
          have htrip : (a + 0 * d, a + 1 * d, a + 2 * d) ∈ triples012 A :=
            mem_linTriples_iff.mpr ⟨h0, h1, h2, by omega, by omega, by omega⟩
          have hblk : x ∈ blocker012 k (a + 0 * d, a + 1 * d, a + 2 * d) := by
            unfold blocker012
            simp only [List.mem_cons, List.mem_map, List.mem_range]
            right
            refine ⟨j - 3, by omega, ?_⟩
            have heq1 : a + 0 * d = a := by omega
            have heq2 : a + 1 * d - (a + 0 * d) = d := by omega
            have heq3 : j - 3 + 3 = j := by omega
            rw [heq2, heq3, heq1]
            exact hjx
          simp only [List.mem_append, List.mem_flatMap]
          left; left; right
          exact ⟨(a + 0 * d, a + 1 * d, a + 2 * d), htrip, hblk⟩

/-- **Theorem 1 (Exact Triple-Coverage Inequality for All `k ≥ 4`, Zero `Classical.choice`)**:
    Every inclusion-maximal `k`-AP-free subset `A ⊆ [0, N)` satisfies
    `N ≤ |A| + (k - 2) * |triples012 A| + |triples013 A| + |triples023 A|`. -/
theorem saturation_triple_coverage {k N : Nat} {A : List Nat}
    (hk : 4 ≤ k) (hmax : IsMaximalAPFree k N A) :
    N ≤ A.length + (k - 2) * (triples012 A).length +
        (triples013 A).length + (triples023 A).length := by
  have hsub : ∀ x ∈ List.range N, x ∈ saturationCover k A := fun x hx =>
    mem_saturationCover_of_blocked hk hmax (List.mem_range.mp hx)
  have hle := nodup_length_le_of_subset List.nodup_range hsub
  rw [List.length_range, saturationCover_length hk A] at hle
  exact hle

/-! ## 3. Weighted Additive Energy & Exact Cauchy–Schwarz Energy Lower Bound -/

/-- Exact weighted additive energy quadruples
    `{(a₁, a₂, c₁, c₂) ∈ A⁴ : u * a₁ + w * c₁ = u * a₂ + w * c₂}`. -/
def energyQuads (u w : Nat) (A : List Nat) : List (Nat × Nat × Nat × Nat) :=
  A.flatMap fun a1 =>
    A.flatMap fun a2 =>
      A.flatMap fun c1 =>
        A.filterMap fun c2 =>
          if u * a1 + w * c1 = u * a2 + w * c2 then some (a1, a2, c1, c2) else none

/-- Weighted additive energy `E_{u,w}(A) = E(uA, wA)`. -/
def addEnergy (u w : Nat) (A : List Nat) : Nat := (energyQuads u w A).length

theorem mem_energyQuads_iff {u w : Nat} {A : List Nat} {a1 a2 c1 c2 : Nat} :
    (a1, a2, c1, c2) ∈ energyQuads u w A ↔
      a1 ∈ A ∧ a2 ∈ A ∧ c1 ∈ A ∧ c2 ∈ A ∧ u * a1 + w * c1 = u * a2 + w * c2 := by
  unfold energyQuads
  simp only [List.mem_flatMap, List.mem_filterMap]
  constructor
  · rintro ⟨a1', h1, a2', h2, c1', h3, c2', h4, hs⟩
    split at hs
    · rename_i hcond
      injection hs with hq
      cases hq
      exact ⟨h1, h2, h3, h4, hcond⟩
    · cases hs
  · rintro ⟨h1, h2, h3, h4, hcond⟩
    exact ⟨a1, h1, a2, h2, c1, h3, c2, h4, by simp [hcond]⟩

theorem nodup_filterMap_of_nodup {α β : Type} {l : List α} {f : α → Option β}
    (hnod : l.Nodup) (hinj : ∀ x y b, f x = some b → f y = some b → x = y) :
    (l.filterMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ⟨ha_not, hnod_t⟩ := List.nodup_cons.mp hnod
    unfold List.filterMap
    cases hfa : f a with
    | none => exact ih hnod_t
    | some b =>
      refine List.nodup_cons.mpr ⟨?_, ih hnod_t⟩
      intro hb_in
      obtain ⟨y, hy_in, hfy⟩ := List.mem_filterMap.mp hb_in
      have hay : a = y := hinj a y b hfa hfy
      exact ha_not (hay ▸ hy_in)

theorem nodup_flatMap_of_nodup {α β : Type} {l : List α} {f : α → List β}
    (hnod : l.Nodup)
    (heach : ∀ x ∈ l, (f x).Nodup)
    (hdisj : ∀ x ∈ l, ∀ y ∈ l, x ≠ y → ∀ z, z ∈ f x → z ∉ f y) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ⟨ha_not, hnod_t⟩ := List.nodup_cons.mp hnod
    rw [List.flatMap_cons]
    refine List.nodup_append.mpr ⟨heach a (List.mem_cons_self ..), ?_, ?_⟩
    · exact ih hnod_t
        (fun x hx => heach x (List.mem_cons_of_mem a hx))
        (fun x hx y hy hne z hz => hdisj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hne z hz)
    · intro z hza z' hz' heq
      subst heq
      obtain ⟨y, hy_in, hzy⟩ := List.mem_flatMap.mp hz'
      have hne : a ≠ y := fun h => ha_not (h ▸ hy_in)
      exact hdisj a (List.mem_cons_self ..) y (List.mem_cons_of_mem a hy_in) hne z hza hzy

theorem energyQuads_nodup {u w : Nat} {A : List Nat} (hnod : A.Nodup) :
    (energyQuads u w A).Nodup := by
  unfold energyQuads
  refine nodup_flatMap_of_nodup hnod (fun a1 _ => ?_) (fun a1 _ a1' _ hne z hz1 hz2 => ?_)
  · refine nodup_flatMap_of_nodup hnod (fun a2 _ => ?_) (fun a2 _ a2' _ hne z hz1 hz2 => ?_)
    · refine nodup_flatMap_of_nodup hnod (fun c1 _ => ?_) (fun c1 _ c1' _ hne z hz1 hz2 => ?_)
      · refine nodup_filterMap_of_nodup hnod (fun c2 c2' q hq1 hq2 => ?_)
        by_cases h1 : u * a1 + w * c1 = u * a2 + w * c2
        · by_cases h2 : u * a1 + w * c1 = u * a2 + w * c2'
          · simp only [h1, ↓reduceIte] at hq1
            simp only [h2, ↓reduceIte] at hq2
            have heq := (Option.some.inj hq1).trans (Option.some.inj hq2).symm
            exact congrArg (fun t => t.2.2.2) heq
          · simp [h2] at hq2
        · simp [h1] at hq1
      · obtain ⟨c2, _, hs1⟩ := List.mem_filterMap.mp hz1
        obtain ⟨c2', _, hs2⟩ := List.mem_filterMap.mp hz2
        by_cases h1 : u * a1 + w * c1 = u * a2 + w * c2
        · by_cases h2 : u * a1 + w * c1' = u * a2 + w * c2'
          · simp only [h1, ↓reduceIte] at hs1; simp only [h2, ↓reduceIte] at hs2
            have heq := (Option.some.inj hs1).trans (Option.some.inj hs2).symm
            exact hne (congrArg (fun t => t.2.2.1) heq)
          · simp [h2] at hs2
        · simp [h1] at hs1
    · obtain ⟨c1, _, h1⟩ := List.mem_flatMap.mp hz1
      obtain ⟨c2, _, hs1⟩ := List.mem_filterMap.mp h1
      obtain ⟨c1', _, h2⟩ := List.mem_flatMap.mp hz2
      obtain ⟨c2', _, hs2⟩ := List.mem_filterMap.mp h2
      by_cases hc1 : u * a1 + w * c1 = u * a2 + w * c2
      · by_cases hc2 : u * a1 + w * c1' = u * a2' + w * c2'
        · simp only [hc1, ↓reduceIte] at hs1; simp only [hc2, ↓reduceIte] at hs2
          have heq := (Option.some.inj hs1).trans (Option.some.inj hs2).symm
          exact hne (congrArg (fun t => t.2.1) heq)
        · simp [hc2] at hs2
      · simp [hc1] at hs1
  · obtain ⟨a2, _, h1⟩ := List.mem_flatMap.mp hz1
    obtain ⟨c1, _, h1'⟩ := List.mem_flatMap.mp h1
    obtain ⟨c2, _, hs1⟩ := List.mem_filterMap.mp h1'
    obtain ⟨a2', _, h2⟩ := List.mem_flatMap.mp hz2
    obtain ⟨c1', _, h2'⟩ := List.mem_flatMap.mp h2
    obtain ⟨c2', _, hs2⟩ := List.mem_filterMap.mp h2'
    by_cases hc1 : u * a1 + w * c1 = u * a2 + w * c2
    · by_cases hc2 : u * a1' + w * c1' = u * a2' + w * c2'
      · simp only [hc1, ↓reduceIte] at hs1; simp only [hc2, ↓reduceIte] at hs2
        have heq := (Option.some.inj hs1).trans (Option.some.inj hs2).symm
        exact hne (congrArg (fun t => t.1) heq)
      · simp [hc2] at hs2
    · simp [hc1] at hs1

theorem addEnergy_comm {u w : Nat} {A : List Nat} (hnod : A.Nodup) :
    addEnergy u w A = addEnergy w u A := by
  have hle : ∀ x y, addEnergy x y A ≤ addEnergy y x A := by
    intro x y
    let swap : Nat × Nat × Nat × Nat → Nat × Nat × Nat × Nat :=
      fun (a1, a2, c1, c2) => (c1, c2, a1, a2)
    have hinj : ∀ p q, swap p = swap q → p = q := by
      rintro ⟨a1, a2, c1, c2⟩ ⟨b1, b2, d1, d2⟩ h
      dsimp only [swap] at h
      have e1 : c1 = d1 := congrArg (fun t => t.1) h
      have e2 : c2 = d2 := congrArg (fun t => t.2.1) h
      have e3 : a1 = b1 := congrArg (fun t => t.2.2.1) h
      have e4 : a2 = b2 := congrArg (fun t => t.2.2.2) h
      subst e1; subst e2; subst e3; subst e4; rfl
    have hnod_map : ((energyQuads x y A).map swap).Nodup :=
      nodup_map_of_inj hinj (energyQuads_nodup hnod)
    have hsub : ∀ q ∈ (energyQuads x y A).map swap, q ∈ energyQuads y x A := by
      intro q hq
      obtain ⟨⟨a1, a2, c1, c2⟩, hmem, rfl⟩ := List.mem_map.mp hq
      obtain ⟨h1, h2, h3, h4, hlin⟩ := mem_energyQuads_iff.mp hmem
      exact mem_energyQuads_iff.mpr ⟨h3, h4, h1, h2, by omega⟩
    have hlen := nodup_length_le_of_subset hnod_map hsub
    simpa [addEnergy] using hlen
  exact Nat.le_antisymm (hle u w) (hle w u)

theorem linFiber_nodup {u w : Nat} {A : List Nat} (hnod : A.Nodup) (b : Nat) :
    (linFiber u w A b).Nodup := by
  unfold linFiber
  refine nodup_flatMap_of_nodup hnod (fun a _ => ?_) (fun a _ a' _ hne z hz1 hz2 => ?_)
  · refine nodup_filterMap_of_nodup hnod (fun c c' p hp1 hp2 => ?_)
    by_cases h1 : a < b ∧ b < c ∧ u * a + w * c = (u + w) * b
    · by_cases h2 : a < b ∧ b < c' ∧ u * a + w * c' = (u + w) * b
      · simp only [h1] at hp1; simp only [h2] at hp2
        exact congrArg Prod.snd ((Option.some.inj hp1).trans (Option.some.inj hp2).symm)
      · simp [h2] at hp2
    · simp [h1] at hp1
  · obtain ⟨c, _, hs1⟩ := List.mem_filterMap.mp hz1
    obtain ⟨c', _, hs2⟩ := List.mem_filterMap.mp hz2
    by_cases h1 : a < b ∧ b < c ∧ u * a + w * c = (u + w) * b
    · by_cases h2 : a' < b ∧ b < c' ∧ u * a' + w * c' = (u + w) * b
      · simp only [h1] at hs1; simp only [h2] at hs2
        exact hne (congrArg Prod.fst ((Option.some.inj hs1).trans (Option.some.inj hs2).symm))
      · simp [h2] at hs2
    · simp [h1] at hs1

/-- Disjoint embedding of `Σ_{b ∈ A} (linFiber u w A b)²` into `energyQuads u w A`
    when `0 < u + w`. -/
def fiberPairsList (u w : Nat) (A : List Nat) : List (Nat × Nat × Nat × Nat) :=
  A.flatMap fun b =>
    (linFiber u w A b).flatMap fun ac1 =>
      (linFiber u w A b).map fun ac2 => (ac1.1, ac2.1, ac1.2, ac2.2)

theorem fiberPairsList_length (u w : Nat) (A : List Nat) :
    (fiberPairsList u w A).length =
      (A.map (fun b => (linFiber u w A b).length * (linFiber u w A b).length)).sum := by
  unfold fiberPairsList
  rw [length_flatMap_eq_sum_map]
  congr 1
  apply List.map_congr_left
  intro b _
  rw [length_flatMap_eq_sum_map]
  have hm2 : ((linFiber u w A b).map fun ac1 =>
      ((linFiber u w A b).map fun ac2 => (ac1.1, ac2.1, ac1.2, ac2.2)).length) =
      (linFiber u w A b).map fun _ => (linFiber u w A b).length := by
    apply List.map_congr_left; intro _ _; simp
  rw [hm2, sum_map_const]

theorem fiberPairsList_nodup {u w : Nat} (huw : 0 < u + w) {A : List Nat} (hnod : A.Nodup) :
    (fiberPairsList u w A).Nodup := by
  unfold fiberPairsList
  refine nodup_flatMap_of_nodup hnod (fun b _ => ?_) (fun b1 _ b2 _ hne z hz1 hz2 => ?_)
  · have hfnod := linFiber_nodup (u := u) (w := w) hnod b
    refine nodup_flatMap_of_nodup hfnod (fun ac1 _ => ?_) (fun ac1 _ ac1' _ hne z hz1 hz2 => ?_)
    · refine nodup_map_of_inj (fun p q h => ?_) hfnod
      exact Prod.ext (congrArg (fun t => t.2.1) h) (congrArg (fun t => t.2.2.2) h)
    · obtain ⟨_, _, h1⟩ := List.mem_map.mp hz1
      obtain ⟨_, _, h2⟩ := List.mem_map.mp hz2
      have h3 := h1.trans h2.symm
      exact hne (Prod.ext (congrArg (fun t => t.1) h3) (congrArg (fun t => t.2.2.1) h3))
  · obtain ⟨ac1, hmem1, hq1⟩ := List.mem_flatMap.mp hz1
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hq1
    obtain ⟨ac1', hmem1', hq2⟩ := List.mem_flatMap.mp hz2
    obtain ⟨_, _, heq⟩ := List.mem_map.mp hq2
    have ha1 : ac1'.1 = ac1.1 := congrArg (fun t => t.1) heq
    have hc1 : ac1'.2 = ac1.2 := congrArg (fun t => t.2.2.1) heq
    obtain ⟨_, _, _, _, hlin1⟩ := mem_linFiber_iff.mp hmem1
    obtain ⟨_, _, _, _, hlin2⟩ := mem_linFiber_iff.mp hmem1'
    have heq_mul : (u + w) * b1 = (u + w) * b2 := by
      rw [← hlin1, ← hlin2, ha1, hc1]
    exact hne (Nat.eq_of_mul_eq_mul_left huw heq_mul)

theorem fiberPairsList_subset_energy {u w : Nat} {A : List Nat} :
    ∀ q ∈ fiberPairsList u w A, q ∈ energyQuads u w A := by
  intro q hq
  unfold fiberPairsList at hq
  obtain ⟨b, _, h1⟩ := List.mem_flatMap.mp hq
  obtain ⟨⟨a1, c1⟩, hfib1, h2⟩ := List.mem_flatMap.mp h1
  obtain ⟨⟨a2, c2⟩, hfib2, rfl⟩ := List.mem_map.mp h2
  obtain ⟨ha1, hc1, _, _, hlin1⟩ := mem_linFiber_iff.mp hfib1
  obtain ⟨ha2, hc2, _, _, hlin2⟩ := mem_linFiber_iff.mp hfib2
  exact mem_energyQuads_iff.mpr ⟨ha1, ha2, hc1, hc2, hlin1.trans hlin2.symm⟩

theorem linTriples_length_eq_sum_fiber (u w : Nat) (A : List Nat) :
    (linTriples u w A).length = (A.map (fun b => (linFiber u w A b).length)).sum := by
  unfold linTriples
  rw [length_flatMap_eq_sum_map]
  congr 1
  apply List.map_congr_left
  intro b _
  simp

/-- **Exact Weighted Triple–Energy Inequality (Zero `Classical.choice`)**:
    For every `u, w` with `0 < u + w` and every Nodup list `A`:
    `|linTriples u w A|² ≤ |A| * addEnergy u w A`. -/
theorem linTriples_sq_le_energy {u w : Nat} (huw : 0 < u + w) {A : List Nat} (hnod : A.Nodup) :
    (linTriples u w A).length * (linTriples u w A).length ≤ A.length * addEnergy u w A := by
  rw [linTriples_length_eq_sum_fiber]
  have hcs := list_cauchy_schwarz A (fun b => (linFiber u w A b).length)
  have hsub := nodup_length_le_of_subset (fiberPairsList_nodup huw hnod)
      (fiberPairsList_subset_energy (u := u) (w := w) (A := A))
  rw [fiberPairsList_length] at hsub
  exact Nat.le_trans hcs (Nat.mul_le_mul_left A.length hsub)

/-- **Theorem 2 (Master Saturation–Energy Lower Bound for All `k ≥ 4`, Zero `Classical.choice`)**:
    For EVERY `k ≥ 4`, EVERY `N : Nat`, and EVERY inclusion-maximal `k`-AP-free `A ⊆ [0, N)`:
    ```
    (N - |A|)² ≤ k² * |A| * max (E(A, A)) (E(2A, A)).
    ``` -/
theorem saturation_forces_dense_energy {k N : Nat} {A : List Nat}
    (hk : 4 ≤ k) (hmax : IsMaximalAPFree k N A) :
    (N - A.length) * (N - A.length) ≤
      k * k * A.length * max (addEnergy 1 1 A) (addEnergy 2 1 A) := by
  have hcov := saturation_triple_coverage hk hmax
  have hnod := hmax.1.1
  let E := max (addEnergy 1 1 A) (addEnergy 2 1 A)
  have h1 : (triples012 A).length * (triples012 A).length ≤ A.length * E :=
    Nat.le_trans (linTriples_sq_le_energy (by decide) hnod)
      (Nat.mul_le_mul_left _ (Nat.le_max_left _ _))
  have h2 : (triples013 A).length * (triples013 A).length ≤ A.length * E :=
    Nat.le_trans (linTriples_sq_le_energy (by decide) hnod)
      (Nat.mul_le_mul_left _ (Nat.le_max_right _ _))
  have h3 : (triples023 A).length * (triples023 A).length ≤ A.length * E := by
    have hcomm := addEnergy_comm (u := 1) (w := 2) hnod
    have := linTriples_sq_le_energy (u := 1) (w := 2) (by decide) hnod
    rw [hcomm] at this
    exact Nat.le_trans this (Nat.mul_le_mul_left _ (Nat.le_max_right _ _))
  let M := max (triples012 A).length (max (triples013 A).length (triples023 A).length)
  have hMsq : M * M ≤ A.length * E := by
    dsimp only [M]
    by_cases hc1 : (triples012 A).length ≥ max (triples013 A).length (triples023 A).length
    · rw [Nat.max_eq_left hc1]; exact h1
    · rw [Nat.max_eq_right (by omega)]
      by_cases hc2 : (triples013 A).length ≥ (triples023 A).length
      · rw [Nat.max_eq_left hc2]; exact h2
      · rw [Nat.max_eq_right (by omega)]; exact h3
  have hdiff : N - A.length ≤ k * M := by
    have hle1 : (triples012 A).length ≤ M := Nat.le_max_left _ _
    have hle2 : (triples013 A).length ≤ M := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
    have hle3 : (triples023 A).length ≤ M := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
    have hkm : (k - 2) * (triples012 A).length ≤ (k - 2) * M := Nat.mul_le_mul_left _ hle1
    have hsum : (k - 2) * M + M + M = k * M := by
      have hk2 : k - 2 + 1 + 1 = k := by omega
      calc (k - 2) * M + M + M
          = (k - 2) * M + 1 * M + 1 * M := by simp
        _ = (k - 2 + 1 + 1) * M := by rw [Nat.add_mul, Nat.add_mul]
        _ = k * M := by rw [hk2]
    omega
  change (N - A.length) * (N - A.length) ≤ k * k * A.length * E
  calc (N - A.length) * (N - A.length)
      ≤ (k * M) * (k * M) := Nat.mul_le_mul hdiff hdiff
    _ = (k * k) * (M * M) := by ac_rfl
    _ ≤ (k * k) * (A.length * E) := Nat.mul_le_mul_left _ hMsq
    _ = k * k * A.length * E := by ac_rfl

/-! ## 4. Proper GAP Fiber-Pigeonhole & Super-Square-Root Separation Theorem -/

/-- A 1-dimensional arithmetic progression `{a + i * step : 0 ≤ i < len}` with `step > 0`. -/
def ap1D (a step len : Nat) : List Nat :=
  (List.range len).map fun i => a + i * step

theorem ap1D_length (a step len : Nat) : (ap1D a step len).length = len := by
  simp [ap1D]

theorem ap1D_nodup {a step len : Nat} (hstep : 0 < step) : (ap1D a step len).Nodup := by
  unfold ap1D
  refine nodup_map_of_inj (fun i j h => ?_) List.nodup_range
  have : i * step = j * step := Nat.add_left_cancel h
  exact Nat.eq_of_mul_eq_mul_right hstep this

/-- Pulling back a `k`-AP-free list `A` along a nondegenerate 1D progression `a + i * step`
    yields an `IntervalAdmissible k len` subset of `[0, len)` of size `|(ap1D a step len).filter (· ∈ A)|`. -/
theorem ap1D_inter_le_r {k a step len : Nat} {A : List Nat}
    (hstep : 0 < step) (hfree : APFreeList k A) :
    ((ap1D a step len).filter (fun x => A.elem x)).length ≤ r k len := by
  let S : List Nat := (List.range len).filter (fun i => A.elem (a + i * step))
  have hlen_eq : ((ap1D a step len).filter (fun x => A.elem x)).length = S.length := by
    unfold ap1D
    rw [List.filter_map, List.length_map]
    rfl
  rw [hlen_eq]
  have hadm : IntervalAdmissible k len S := by
    refine ⟨nodup_filter_of_nodup _ List.nodup_range, ?_, ?_⟩
    · intro i hi
      exact List.mem_range.mp (List.mem_filter.mp hi).1
    · intro u d hd hall
      apply hfree (a + u * step) (d * step) (Nat.mul_pos hd hstep)
      intro j hj
      have hmem := hall j hj
      have helem : A.elem (a + (u + j * d) * step) = true := (List.mem_filter.mp hmem).2
      have hval : a + u * step + j * (d * step) = a + (u + j * d) * step := by
        rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
      rw [hval]
      exact List.mem_of_elem_eq_true helem
  exact interval_length_le_r (k := k) (N := len) S hadm

/-- A fibered Proper Generalized Arithmetic Progression of size `M = B.length * L`:
    disjoint parallel 1D progressions `{b + i * step : 0 ≤ i < L}` indexed by `b ∈ B`,
    with `step > 0`. -/
structure FiberedProperGAP (B : List Nat) (step L : Nat) : Prop where
  step_pos : 0 < step
  len_pos : 0 < L
  bases_nodup : B.Nodup
  fibers_disjoint : ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ ≠ b₂ →
    ∀ x, x ∈ ap1D b₁ step L → x ∉ ap1D b₂ step L

/-- The explicit point list of a fibered proper GAP. -/
def gapPoints (B : List Nat) (step L : Nat) : List Nat :=
  B.flatMap fun b => ap1D b step L

theorem gapPoints_length (B : List Nat) (step L : Nat) :
    (gapPoints B step L).length = B.length * L := by
  unfold gapPoints
  rw [length_flatMap_eq_sum_map]
  have hm : (B.map fun b => (ap1D b step L).length) = B.map fun _ => L := by
    apply List.map_congr_left; intro _ _; exact ap1D_length _ _ _
  rw [hm, sum_map_const]

theorem gapPoints_inter_le_mul_r {k step L : Nat} {B A : List Nat}
    (hgap : FiberedProperGAP B step L) (hfree : APFreeList k A) :
    ((gapPoints B step L).filter (fun x => A.elem x)).length ≤ B.length * r k L := by
  unfold gapPoints
  rw [List.filter_flatMap, length_flatMap_eq_sum_map]
  have hle : (B.map fun b => ((ap1D b step L).filter (fun x => A.elem x)).length).sum ≤
      (B.map fun _ => r k L).sum :=
    sum_map_le_sum_map (fun b _ => ap1D_inter_le_r hgap.step_pos hfree)
  rw [sum_map_const] at hle
  exact hle

/-- **Theorem 3 (Proper GAP Fiber-Pigeonhole Contraction)**:
    If a `k`-AP-free list `A` has density `≥ 1 / K` inside a fibered proper GAP of side
    length `L` (`|P| ≤ K * |A ∩ P|` with `|B| > 0`), then `L ≤ K * r k L`. -/
theorem proper_gap_density_le_r {k step L K : Nat} {B A : List Nat}
    (hB : 0 < B.length) (hgap : FiberedProperGAP B step L)
    (hfree : APFreeList k A)
    (hdense : (gapPoints B step L).length ≤
        K * ((gapPoints B step L).filter (fun x => A.elem x)).length) :
    L ≤ K * r k L := by
  have hup := gapPoints_inter_le_mul_r hgap hfree
  rw [gapPoints_length] at hdense
  have hchain : B.length * L ≤ B.length * (K * r k L) := calc
    B.length * L ≤ K * ((gapPoints B step L).filter (fun x => A.elem x)).length := hdense
    _ ≤ K * (B.length * r k L) := Nat.mul_le_mul_left K hup
    _ = B.length * (K * r k L) := by ac_rfl
  exact Nat.le_of_mul_le_mul_left hchain hB

/-! ## 5. Conditional End-to-End Super-Square-Root Theorem (`s_k(N) / √N → ∞`) -/

/-- Literature packaging of Asymmetric Balog–Szemerédi–Gowers + Freiman's Theorem. -/
def BSGFreimanPrinciple : Prop :=
  ∀ (η_den : Nat), 0 < η_den →
    ∃ (K : Nat), 0 < K ∧
      ∀ (L₀ : Nat), ∃ (S₀ : Nat),
        ∀ (A : List Nat), A.Nodup → S₀ ≤ A.length →
          A.length * A.length * A.length ≤
            η_den * max (addEnergy 1 1 A) (addEnergy 2 1 A) →
          ∃ (B : List Nat) (step L : Nat),
            0 < B.length ∧ L₀ ≤ L ∧ FiberedProperGAP B step L ∧
            (gapPoints B step L).length ≤
              K * ((gapPoints B step L).filter (fun x => A.elem x)).length

/-- Literature packaging of Szemerédi's Theorem for fixed `k`: `r_k(L) / L → 0`. -/
def SzemerediPrinciple (k : Nat) : Prop :=
  ∀ (K : Nat), 0 < K → ∃ (L₀ : Nat), ∀ (L : Nat), L₀ ≤ L → K * r k L < L

/-- **Theorem 4 (Super-Square-Root Saturation Separation for EVERY `k ≥ 4`)**:
    Under `BSGFreimanPrinciple` and `SzemerediPrinciple k`, for EVERY `k ≥ 4` and EVERY
    target constant `C ≥ 1`, there exists `N₀ : Nat` such that EVERY inclusion-maximal
    `k`-AP-free subset `A ⊆ [0, N)` (`N ≥ N₀`) satisfies `C² * N < |A|²`
    (equivalently `s_k(N) / √N → +∞` as `N → ∞`, strictly separating every `k ≥ 4` from
    `s_3(N) = Θ(√N)`!). -/
theorem super_sqrt_saturation_all_k_ge_4
    (hBF : BSGFreimanPrinciple) {k : Nat} (hk : 4 ≤ k) (hSz : SzemerediPrinciple k)
    (C : Nat) (hC : 1 ≤ C) :
    ∃ N₀ : Nat, ∀ N : Nat, N₀ ≤ N →
      ∀ A : List Nat, IsMaximalAPFree k N A → C * C * N < A.length * A.length := by
  let η_den : Nat := 4 * k * k * C * C * C * C
  have hη : 0 < η_den := by
    dsimp only [η_den]
    have h1 : 0 < 4 * k := by omega
    have h2 : 0 < 4 * k * k := Nat.mul_pos h1 (by omega)
    have h3 : 0 < 4 * k * k * C := Nat.mul_pos h2 (by omega)
    have h4 : 0 < 4 * k * k * C * C := Nat.mul_pos h3 (by omega)
    have h5 : 0 < 4 * k * k * C * C * C := Nat.mul_pos h4 (by omega)
    exact Nat.mul_pos h5 (by omega)
  obtain ⟨K, hK, hBF_K⟩ := hBF η_den hη
  obtain ⟨L₀, hSz_L0⟩ := hSz K hK
  obtain ⟨S₀, hBF_S0⟩ := hBF_K L₀
  let N₀ : Nat := max (4 * C * C + 1) (max (S₀ * S₀ + 1) (k * S₀ * S₀ * S₀ + S₀ + 1))
  refine ⟨N₀, fun N hN A hmax => ?_⟩
  by_cases hbig : C * C * N < A.length * A.length
  · exact hbig
  · exfalso
    have hle : A.length * A.length ≤ C * C * N := by omega
    have h2A : 2 * A.length ≤ N := by
      have hsq : (2 * A.length) * (2 * A.length) ≤ N * N := calc
        (2 * A.length) * (2 * A.length) = 4 * (A.length * A.length) := by ac_rfl
        _ ≤ 4 * (C * C * N) := Nat.mul_le_mul_left 4 hle
        _ = (4 * C * C) * N := by ac_rfl
        _ ≤ N * N := Nat.mul_le_mul_right N (by dsimp only [N₀] at hN; omega)
      by_cases hgt : N < 2 * A.length
      · have : N * N < (2 * A.length) * (2 * A.length) := Nat.mul_lt_mul_of_lt_of_lt hgt hgt
        omega
      · omega
    have hhalf : N ≤ 2 * (N - A.length) := by omega
    have hen := saturation_forces_dense_energy hk hmax
    let E := max (addEnergy 1 1 A) (addEnergy 2 1 A)
    have hen' : (N - A.length) * (N - A.length) ≤ k * k * A.length * E := hen
    have hApos : 0 < A.length := by
      cases hlen : A.length with
      | zero =>
        rw [hlen] at hen'
        simp only [Nat.sub_zero, Nat.mul_zero, Nat.zero_mul] at hen'
        have hNpos : 0 < N := by dsimp only [N₀] at hN; omega
        have : 0 < N * N := Nat.mul_pos hNpos hNpos
        omega
      | succ m => exact Nat.succ_pos m
    have hA4 : A.length * (A.length * A.length * A.length) ≤ A.length * (η_den * E) := calc
      A.length * (A.length * A.length * A.length)
          = (A.length * A.length) * (A.length * A.length) := by ac_rfl
      _ ≤ (C * C * N) * (C * C * N) := Nat.mul_le_mul hle hle
      _ = C * C * C * C * (N * N) := by ac_rfl
      _ ≤ C * C * C * C * ((2 * (N - A.length)) * (2 * (N - A.length))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul hhalf hhalf)
      _ = 4 * C * C * C * C * ((N - A.length) * (N - A.length)) := by
            have h22 : (2 * (N - A.length)) * (2 * (N - A.length)) =
                4 * ((N - A.length) * (N - A.length)) := by
              have : 2 * 2 = 4 := rfl
              calc (2 * (N - A.length)) * (2 * (N - A.length))
                  = (2 * 2) * ((N - A.length) * (N - A.length)) := by ac_rfl
                _ = 4 * ((N - A.length) * (N - A.length)) := by rw [this]
            rw [h22]; ac_rfl
      _ ≤ 4 * C * C * C * C * (k * k * A.length * E) := Nat.mul_le_mul_left _ hen'
      _ = A.length * (η_den * E) := by dsimp only [η_den]; ac_rfl
    have hA3 : A.length * A.length * A.length ≤ η_den * E :=
      Nat.le_of_mul_le_mul_left hA4 hApos
    have hE_triv : ∀ u w, addEnergy u w A ≤ A.length * A.length * A.length * A.length := by
      intro u w
      unfold addEnergy energyQuads
      rw [length_flatMap_eq_sum_map]
      have h1 : ∀ a1 ∈ A, (A.flatMap fun a2 => A.flatMap fun c1 => A.filterMap fun c2 =>
          if u * a1 + w * c1 = u * a2 + w * c2 then some (a1, a2, c1, c2) else none).length ≤
          A.length * A.length * A.length := by
        intro a1 _
        rw [length_flatMap_eq_sum_map]
        have h2 : ∀ a2 ∈ A, (A.flatMap fun c1 => A.filterMap fun c2 =>
            if u * a1 + w * c1 = u * a2 + w * c2 then some (a1, a2, c1, c2) else none).length ≤
            A.length * A.length := by
          intro a2 _
          rw [length_flatMap_eq_sum_map]
          have h3 : ∀ c1 ∈ A, (A.filterMap fun c2 =>
              if u * a1 + w * c1 = u * a2 + w * c2 then some (a1, a2, c1, c2) else none).length ≤
              A.length := fun c1 _ => List.length_filterMap_le _ _
          have hs3 := sum_map_le_sum_map h3
          rw [sum_map_const] at hs3; exact hs3
        have hs2 := sum_map_le_sum_map h2
        rw [sum_map_const] at hs2
        simpa [Nat.mul_assoc] using hs2
      have hs1 := sum_map_le_sum_map h1
      rw [sum_map_const] at hs1
      simpa [Nat.mul_assoc] using hs1
    have hE_le : E ≤ A.length * A.length * A.length * A.length :=
      Nat.max_le.mpr ⟨hE_triv 1 1, hE_triv 2 1⟩
    have hS0_le : S₀ ≤ A.length := by
      by_cases hlt : A.length < S₀
      · have hleS : A.length ≤ S₀ := by omega
        have hpow : A.length * E ≤ S₀ * S₀ * S₀ * S₀ * S₀ * S₀ := by
          have h1 : A.length * E ≤ A.length * (A.length * A.length * A.length * A.length) :=
            Nat.mul_le_mul_left _ hE_le
          have h2 : A.length * A.length ≤ S₀ * S₀ := Nat.mul_le_mul hleS hleS
          have h4 : (A.length * A.length) * (A.length * A.length) ≤ (S₀ * S₀) * (S₀ * S₀) :=
            Nat.mul_le_mul h2 h2
          have h4' : A.length * A.length * A.length * A.length ≤ S₀ * S₀ * S₀ * S₀ := by
            have e1 : A.length * A.length * A.length * A.length =
                (A.length * A.length) * (A.length * A.length) := by ac_rfl
            have e2 : S₀ * S₀ * S₀ * S₀ = (S₀ * S₀) * (S₀ * S₀) := by ac_rfl
            omega
          have h5 : A.length * (A.length * A.length * A.length * A.length) ≤
              S₀ * (S₀ * S₀ * S₀ * S₀) := Nat.mul_le_mul hleS h4'
          have h6 : S₀ * (S₀ * S₀ * S₀ * S₀) ≤ S₀ * S₀ * S₀ * S₀ * S₀ * S₀ := by
            have hSpos : 1 ≤ S₀ := by omega
            calc S₀ * (S₀ * S₀ * S₀ * S₀)
                = 1 * (S₀ * S₀ * S₀ * S₀ * S₀) := by ac_rfl
              _ ≤ S₀ * (S₀ * S₀ * S₀ * S₀ * S₀) := Nat.mul_le_mul_right _ hSpos
              _ = S₀ * S₀ * S₀ * S₀ * S₀ * S₀ := by ac_rfl
          omega
        have hbound : (N - A.length) * (N - A.length) ≤
            (k * S₀ * S₀ * S₀) * (k * S₀ * S₀ * S₀) := calc
          (N - A.length) * (N - A.length)
              ≤ k * k * A.length * E := hen'
          _ = k * k * (A.length * E) := by ac_rfl
          _ ≤ k * k * (S₀ * S₀ * S₀ * S₀ * S₀ * S₀) := Nat.mul_le_mul_left _ hpow
          _ = (k * S₀ * S₀ * S₀) * (k * S₀ * S₀ * S₀) := by ac_rfl
        have hbig_diff : k * S₀ * S₀ * S₀ < N - A.length := by dsimp only [N₀] at hN; omega
        have hgt_sq : (k * S₀ * S₀ * S₀) * (k * S₀ * S₀ * S₀) < (N - A.length) * (N - A.length) :=
          Nat.mul_lt_mul_of_lt_of_lt hbig_diff hbig_diff
        omega
      · omega
    obtain ⟨B, step, L, hBpos, hLge, hgap, hdense⟩ := hBF_S0 A hmax.1.1 hS0_le hA3
    have hle_r := proper_gap_density_le_r hBpos hgap hmax.1.2.2 hdense
    have hlt_r := hSz_L0 L hLge
    omega

/-! ## 6. Non-Vacuity & Sharp `k = 3` vs `k = 4` Boundary Witness -/

/-- At `k = 4, N = 5`, `[1, 2, 3]` is inclusion-maximal 4-AP-free and has 1 triple in `T012`,
    verifying non-vacuity of `IsMaximalAPFree` and exact sharpness of `saturation_triple_coverage`
    (`5 ≤ 3 + 2 * 1 + 0 + 0 = 5`). -/
theorem nonvacuity_k4_N5 :
    IsMaximalAPFree 4 5 [1, 2, 3] ∧
    (triples012 [1, 2, 3]).length = 1 ∧
    (triples013 [1, 2, 3]).length = 0 ∧
    (triples023 [1, 2, 3]).length = 0 := by
  refine ⟨⟨⟨by decide, by decide, ?_⟩, ?_⟩, by decide, by decide, by decide⟩
  · intro a d hd hall
    have h0 := hall 0 (by decide)
    have h1 := hall 1 (by decide)
    have h2 := hall 2 (by decide)
    have h3 := hall 3 (by decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h0 h1 h2 h3
    omega
  · intro x hxlt hxnot hfree
    have hx04 : x = 0 ∨ x = 4 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hxnot
      omega
    rcases hx04 with rfl | rfl
    · refine hfree 0 1 (by decide) (fun i hi => ?_)
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> decide
    · refine hfree 1 1 (by decide) (fun i hi => ?_)
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> decide

/-- Sharp necessity of `k ≥ 4`: at `k = 3, N = 4`, `[1, 2]` is inclusion-maximal 3-AP-free
    yet has ZERO linear triples (`T012 = T013 = T023 = 0`), violating `saturation_triple_coverage`
    (`4 > 2 + 1 * 0 + 0 + 0 = 2`). -/
theorem k3_boundary_counterexample :
    IsMaximalAPFree 3 4 [1, 2] ∧
    (triples012 [1, 2]).length = 0 ∧
    (triples013 [1, 2]).length = 0 ∧
    (triples023 [1, 2]).length = 0 := by
  refine ⟨⟨⟨by decide, by decide, ?_⟩, ?_⟩, by decide, by decide, by decide⟩
  · intro a d hd hall
    have h0 := hall 0 (by decide)
    have h1 := hall 1 (by decide)
    have h2 := hall 2 (by decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h0 h1 h2
    omega
  · intro x hxlt hxnot hfree
    have hx03 : x = 0 ∨ x = 3 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hxnot
      omega
    rcases hx03 with rfl | rfl
    · refine hfree 0 1 (by decide) (fun i hi => ?_)
      have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl <;> decide
    · refine hfree 1 1 (by decide) (fun i hi => ?_)
      have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl <;> decide

end SaturationEnergyGap
