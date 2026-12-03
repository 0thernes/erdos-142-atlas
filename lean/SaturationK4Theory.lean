import LeanLRAT

/-!
# Pillar D: k-AP Saturation Theory, Universal Lower Barriers (D.1–D.2), and `LeanLRAT` Soundness Bridge

Zero-Mathlib, zero-`native_decide` Lean 4.35.0 formalization proving:
- **Theorem D.1 (`saturation_lower_sqrt_all_k_ge_4`):** For EVERY `k ≥ 4`, EVERY `N : Nat`,
  and EVERY maximal `k`-AP-free subset `S ⊆ [0..N-1]`:
  `N ≤ (CardN N S) ^ 2` (i.e. `s_k(N) ≥ ⌈√N⌉`, via the surjection `[0..N-1] ⊆ 2S - S`).
- **Theorem D.2 (`saturation_k3_lower_all_N`):** For EVERY `N : Nat` and EVERY maximal
  3-AP-free subset `S ⊆ [0..N-1]`:
  `2 * N ≤ 3 * (CardN N S) ^ 2 - CardN N S` (exact `√(2/3)` vs `1` structural separation between `k = 3` and `k ≥ 4`).
- **Witness & `LeanLRAT` Soundness Bridges:** `checkMaximalAP4Witness_sound` and `sat4_lrat_sound`
  (using `LeanLRAT.sinz_at_most_lits_extend`, reflection symmetry `x_0 ∨ ¬x_{N-1}`, and `LeanLRAT.lrat_unsat_sound`).
-/

set_option autoImplicit false
set_option exponentiation.threshold 4096
set_option maxRecDepth 200000
set_option maxHeartbeats 1000000

namespace SaturationK4

/-! ## 1. Literal Definitions of Maximal `k`-AP-Free Sets and Saturation -/

def APFreeN (N k : Nat) (S : Nat → Bool) : Prop :=
  ∀ a d : Nat, 0 < d → a + (k - 1) * d < N →
    ¬ (∀ t < k, S (a + t * d) = true)

def MaximalKAPFree (N k : Nat) (S : Nat → Bool) : Prop :=
  APFreeN N k S ∧
  ∀ u < N, S u = false →
    ∃ a d j : Nat, 0 < d ∧ a + (k - 1) * d < N ∧ j < k ∧ a + j * d = u ∧
      ∀ t < k, t ≠ j → S (a + t * d) = true

def CardN (N : Nat) (S : Nat → Bool) : Nat :=
  ((List.range N).filter S).length

def ExactSatK (N k m : Nat) : Prop :=
  (∃ S : Nat → Bool, MaximalKAPFree N k S ∧ CardN N S = m) ∧
  (∀ S : Nat → Bool, MaximalKAPFree N k S → m ≤ CardN N S)

/-! ## 2. Universal Pigeonhole & Exact Algebraic Barriers (Theorems D.1 & D.2) -/

private theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ (A B : List α), A.Nodup → (∀ x ∈ A, x ∈ B) → A.length ≤ B.length
  | [], _, _, _ => Nat.zero_le _
  | a :: as, B, hnd, hsub => by
    rw [List.nodup_cons] at hnd
    have haB : a ∈ B := hsub a List.mem_cons_self
    have hsub' : ∀ x ∈ as, x ∈ B.erase a := by
      intro x hx
      have hxa : x ≠ a := fun h => hnd.1 (h ▸ hx)
      exact (List.mem_erase_of_ne hxa).mpr (hsub x (List.mem_cons_of_mem a hx))
    have hrec := nodup_length_le_of_subset as (B.erase a) hnd.2 hsub'
    have hlen : (B.erase a).length + 1 = B.length := by
      have := List.length_erase_of_mem haB
      have hpos : 0 < B.length := List.length_pos_of_mem haB
      omega
    simp only [List.length_cons]
    omega

private theorem map_inj_nodup {α β : Type} {f : α → β} (hinj : ∀ x y, f x = f y → x = y) :
    ∀ {L : List α}, L.Nodup → (L.map f).Nodup
  | [], _ => List.nodup_nil
  | a :: as, hnd => by
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, map_inj_nodup hinj hnd.2⟩
    intro hm
    obtain ⟨y, hy, heq⟩ := List.mem_map.mp hm
    exact hnd.1 (hinj y a heq ▸ hy)

private theorem flatMap_map_length {α β γ : Type} (L : List α) (M : List β) (f : α → β → γ) :
    (L.flatMap (fun x => M.map (fun y => f x y))).length = L.length * M.length := by
  induction L with
  | nil => simp
  | cons a as ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_map, ih, List.length_cons]
    rw [Nat.succ_mul, Nat.add_comm]

/-- **HEADLINE THEOREM D.1 (Universal Exact Square-Root Saturation Barrier for ALL `k ≥ 4`, ALL `N`):**
    For every maximal `k`-AP-free subset `S ⊆ [0..N-1]` (`k ≥ 4`), `[0..N-1] ⊆ 2S - S`,
    and therefore `N ≤ |S|^2` (equivalently `s_k(N) ≥ ⌈√N⌉`)! -/
theorem saturation_lower_sqrt_all_k_ge_4 {k N : Nat} (hk : 4 ≤ k) {S : Nat → Bool}
    (hM : MaximalKAPFree N k S) :
    N ≤ CardN N S * CardN N S := by
  let L := (List.range N).filter S
  let img : List Int := L.flatMap (fun x : Nat => L.map (fun y : Nat => 2 * (y : Int) - (x : Int)))
  have hlen : img.length = CardN N S * CardN N S := flatMap_map_length L L _
  have hnd : ((List.range N).map (fun u : Nat => (u : Int))).Nodup :=
    map_inj_nodup (fun _ _ h => by omega) List.nodup_range
  have hsub : ∀ z ∈ (List.range N).map (fun u : Nat => (u : Int)), z ∈ img := by
    intro z hz
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hz
    have huN : u < N := List.mem_range.mp hu
    cases hSu : S u with
    | true =>
      have huL : u ∈ L := List.mem_filter.mpr ⟨hu, hSu⟩
      dsimp only [img]
      rw [List.mem_flatMap]
      exact ⟨u, huL, List.mem_map.mpr ⟨u, huL, by omega⟩⟩
    | false =>
      obtain ⟨a, d, j, hd, hlt, hjk, hju, hall⟩ := hM.2 u huN hSu
      by_cases hj2 : 2 ≤ j
      · let x := a + (j - 2) * d
        let y := a + (j - 1) * d
        have hxN : x < N := by
          have : (j - 2) * d ≤ (k - 1) * d := Nat.mul_le_mul_right d (by omega); omega
        have hyN : y < N := by
          have : (j - 1) * d ≤ (k - 1) * d := Nat.mul_le_mul_right d (by omega); omega
        have hxL : x ∈ L := List.mem_filter.mpr ⟨List.mem_range.mpr hxN, hall (j - 2) (by omega) (by omega)⟩
        have hyL : y ∈ L := List.mem_filter.mpr ⟨List.mem_range.mpr hyN, hall (j - 1) (by omega) (by omega)⟩
        have heq : 2 * (y : Int) - (x : Int) = (u : Int) := by
          have h1 : x + 2 * d = u := by
            dsimp only [x]; rw [← hju]
            have : (j - 2) * d + 2 * d = j * d := by rw [← Nat.add_mul]; congr 1; omega
            omega
          have h2 : y + d = u := by
            dsimp only [y]; rw [← hju]
            have : (j - 1) * d + 1 * d = j * d := by rw [← Nat.add_mul]; congr 1; omega
            omega
          omega
        dsimp only [img]
        rw [List.mem_flatMap]
        exact ⟨x, hxL, List.mem_map.mpr ⟨y, hyL, heq⟩⟩
      · let x := a + (j + 2) * d
        let y := a + (j + 1) * d
        have hxN : x < N := by
          have : (j + 2) * d ≤ (k - 1) * d := Nat.mul_le_mul_right d (by omega); omega
        have hyN : y < N := by
          have : (j + 1) * d ≤ (k - 1) * d := Nat.mul_le_mul_right d (by omega); omega
        have hxL : x ∈ L := List.mem_filter.mpr ⟨List.mem_range.mpr hxN, hall (j + 2) (by omega) (by omega)⟩
        have hyL : y ∈ L := List.mem_filter.mpr ⟨List.mem_range.mpr hyN, hall (j + 1) (by omega) (by omega)⟩
        have heq : 2 * (y : Int) - (x : Int) = (u : Int) := by
          have h1 : u + 2 * d = x := by
            dsimp only [x]; rw [← hju]
            have : j * d + 2 * d = (j + 2) * d := by rw [← Nat.add_mul]
            omega
          have h2 : u + d = y := by
            dsimp only [y]; rw [← hju]
            have : j * d + 1 * d = (j + 1) * d := by rw [← Nat.add_mul]
            omega
          omega
        dsimp only [img]
        rw [List.mem_flatMap]
        exact ⟨x, hxL, List.mem_map.mpr ⟨y, hyL, heq⟩⟩
  have hle := nodup_length_le_of_subset ((List.range N).map (fun u : Nat => (u : Int))) img hnd hsub
  rw [List.length_map, List.length_range, hlen] at hle
  exact hle

private theorem strict_pairs_double_length :
    ∀ L : List Nat, L.Nodup →
      2 * (L.flatMap (fun x => L.filter (fun y => decide (x < y)))).length = L.length * (L.length - 1)
  | [], _ => rfl
  | a :: as, hnd => by
    rw [List.nodup_cons] at hnd
    have hrec := strict_pairs_double_length as hnd.2
    have hsplit : ∀ b ∈ as, a ≠ b := fun b hb heq => hnd.1 (heq ▸ hb)
    have hcnt : (as.filter (fun y => decide (a < y))).length +
                (as.filter (fun y => decide (y < a))).length = as.length := by
      have hgen : ∀ M : List Nat, (∀ b ∈ M, a ≠ b) →
          (M.filter (fun y => decide (a < y))).length + (M.filter (fun y => decide (y < a))).length = M.length := by
        intro M hne
        induction M with
        | nil => rfl
        | cons b bs ih =>
          have hb := hne b List.mem_cons_self
          have hrecM := ih (fun c hc => hne c (List.mem_cons_of_mem b hc))
          simp only [List.filter_cons, List.length_cons]
          by_cases hab : a < b
          · have hba : ¬ (b < a) := by omega
            simp [hab, hba]; omega
          · have hba : b < a := by omega
            simp [hab, hba]; omega
      exact hgen as hsplit
    have htail : (as.flatMap (fun x => (a :: as).filter (fun y => decide (x < y)))).length =
        (as.filter (fun y => decide (y < a))).length +
        (as.flatMap (fun x => as.filter (fun y => decide (x < y)))).length := by
      have hgen : ∀ M : List Nat,
          (M.flatMap (fun x => (a :: as).filter (fun y => decide (x < y)))).length =
          (M.filter (fun x => decide (x < a))).length +
          (M.flatMap (fun x => as.filter (fun y => decide (x < y)))).length := by
        intro M
        induction M with
        | nil => rfl
        | cons b bs ih =>
          rw [List.flatMap_cons, List.flatMap_cons, List.filter_cons, List.length_append, List.length_append, ih]
          by_cases hba : b < a
          · simp only [decide_eq_true hba, ↓reduceIte, List.filter_cons, List.length_cons]; omega
          · simp only [decide_eq_false hba, Bool.false_eq_true, ↓reduceIte, List.filter_cons]; omega
      exact hgen as
    have hhead : ((a :: as).filter (fun y => decide (a < y))).length =
        (as.filter (fun y => decide (a < y))).length := by
      simp
    rw [List.flatMap_cons, List.length_append, hhead, htail]
    simp only [List.length_cons, Nat.add_sub_cancel]
    have hmul : (as.length + 1) * as.length = as.length * (as.length - 1) + 2 * as.length := by
      cases as with
      | nil => rfl
      | cons _ ts =>
        simp only [List.length_cons, Nat.add_sub_cancel]
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_one]; omega
    omega

private theorem flatMap_triple_length (L : List Nat) (f : Nat → Nat → List Int)
    (hf : ∀ x y, (f x y).length = 3) :
    (L.flatMap (fun x => (L.filter (fun y => decide (x < y))).flatMap (fun y => f x y))).length =
      3 * (L.flatMap (fun x => L.filter (fun y => decide (x < y)))).length := by
  have hinner : ∀ (M : List Nat) (g : Nat → List Int), (∀ y, (g y).length = 3) →
      (M.flatMap g).length = 3 * M.length := by
    intro M g hg
    induction M with
    | nil => rfl
    | cons a as ih => simp only [List.flatMap_cons, List.length_append, hg, ih, List.length_cons]; omega
  have hgen : ∀ M : List Nat,
      (M.flatMap (fun x => (L.filter (fun y => decide (x < y))).flatMap (fun y => f x y))).length =
      3 * (M.flatMap (fun x => L.filter (fun y => decide (x < y)))).length := by
    intro M
    induction M with
    | nil => rfl
    | cons a as ih =>
      simp only [List.flatMap_cons, List.length_append, hinner _ _ (hf a), ih]
      omega
  exact hgen L

/-- **HEADLINE THEOREM D.2 (Universal Exact 3-AP Saturation Barrier for ALL `N`):**
    For every maximal 3-AP-free subset `S ⊆ [0..N-1]`, `2 * N ≤ 3 * |S|^2 - |S|`
    (i.e. `s_3(N) ≥ (1 + √(1 + 24N)) / 3 ~ √(2N/3)`, strictly separated from `√N` for all `k ≥ 4`). -/
theorem saturation_k3_lower_all_N {N : Nat} {S : Nat → Bool}
    (hM : MaximalKAPFree N 3 S) :
    2 * N ≤ 3 * (CardN N S * CardN N S) - CardN N S := by
  let L := (List.range N).filter S
  have hLnd : L.Nodup := List.nodup_range.sublist List.filter_sublist
  let f3 : Nat → Nat → List Int := fun x y =>
    [2 * (2 * (x : Int) - (y : Int)), 2 * (2 * (y : Int) - (x : Int)), (x : Int) + (y : Int)]
  let img3 : List Int :=
    L.map (fun x : Nat => 2 * (x : Int)) ++
    L.flatMap (fun x : Nat => (L.filter (fun y : Nat => decide (x < y))).flatMap (fun y : Nat => f3 x y))
  have hnd : ((List.range N).map (fun u : Nat => 2 * (u : Int))).Nodup :=
    map_inj_nodup (fun _ _ h => by omega) List.nodup_range
  have hsub : ∀ z ∈ (List.range N).map (fun u : Nat => 2 * (u : Int)), z ∈ img3 := by
    intro z hz
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hz
    have huN : u < N := List.mem_range.mp hu
    cases hSu : S u with
    | true =>
      dsimp only [img3]
      exact List.mem_append_left _ (List.mem_map.mpr ⟨u, List.mem_filter.mpr ⟨hu, hSu⟩, rfl⟩)
    | false =>
      obtain ⟨a, d, j, hd, hlt, hjk, hju, hall⟩ := hM.2 u huN hSu
      dsimp only [img3]
      apply List.mem_append_right
      rw [List.mem_flatMap]
      have hjc : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases hjc with rfl | rfl | rfl
      · -- u = a; x = a + d, y = a + 2*d
        let x := a + d; let y := a + 2 * d
        have hxL : x ∈ L := List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), by simpa using hall 1 (by omega) (by omega)⟩
        have hyL : y ∈ L := List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), hall 2 (by omega) (by omega)⟩
        refine ⟨x, hxL, List.mem_flatMap.mpr ⟨y, List.mem_filter.mpr ⟨hyL, decide_eq_true (by omega)⟩, ?_⟩⟩
        dsimp only [f3]
        have heq : 2 * (2 * (x : Int) - (y : Int)) = 2 * (u : Int) := by omega
        rw [← heq]; exact List.mem_cons_self ..
      · -- u = a + d; x = a, y = a + 2*d
        let x := a; let y := a + 2 * d
        have hxL : x ∈ L := List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), by simpa using hall 0 (by omega) (by omega)⟩
        have hyL : y ∈ L := List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), hall 2 (by omega) (by omega)⟩
        refine ⟨x, hxL, List.mem_flatMap.mpr ⟨y, List.mem_filter.mpr ⟨hyL, decide_eq_true (by omega)⟩, ?_⟩⟩
        dsimp only [f3]
        have heq : (x : Int) + (y : Int) = 2 * (u : Int) := by omega
        rw [← heq]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · -- u = a + 2*d; x = a, y = a + d
        let x := a; let y := a + d
        have hxL : x ∈ L := List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), by simpa using hall 0 (by omega) (by omega)⟩
        have hyL : y ∈ L := List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), by simpa using hall 1 (by omega) (by omega)⟩
        refine ⟨x, hxL, List.mem_flatMap.mpr ⟨y, List.mem_filter.mpr ⟨hyL, decide_eq_true (by omega)⟩, ?_⟩⟩
        dsimp only [f3]
        have heq : 2 * (2 * (y : Int) - (x : Int)) = 2 * (u : Int) := by omega
        rw [← heq]; exact List.mem_cons_of_mem _ List.mem_cons_self
  have hle := nodup_length_le_of_subset _ img3 hnd hsub
  rw [List.length_map, List.length_range] at hle
  have hlen3 : img3.length = L.length + 3 * (L.flatMap (fun x => L.filter (fun y => decide (x < y)))).length := by
    dsimp only [img3]
    rw [List.length_append, List.length_map, flatMap_triple_length L f3 (fun _ _ => rfl)]
  have hpairs := strict_pairs_double_length L hLnd
  have hsq : L.length * L.length = L.length * (L.length - 1) + L.length := by
    cases hll : L.length with
    | zero => rfl
    | succ m =>
      simp only [Nat.add_sub_cancel]
      rw [Nat.mul_succ]
  change N ≤ img3.length at hle
  change 2 * N ≤ 3 * (L.length * L.length) - L.length
  omega

/-! ## 3. Exact 4-AP Maximal Witness Verifier -/

def memListN (W : List Nat) (x : Nat) : Bool := W.any (fun y => y == x)

def all4APs (N : Nat) : List (Nat × Nat) :=
  (List.range N).flatMap fun a =>
    (List.range N).flatMap fun d =>
      if 0 < d && a + 3 * d < N then [(a, d)] else []

def checkMaximalAP4Witness (N m : Nat) (W : List Nat) : Bool :=
  let S := memListN W
  let aps := all4APs N
  (CardN N S == m) &&
  aps.all (fun (a, d) => !(S a && S (a + d) && S (a + 2 * d) && S (a + 3 * d))) &&
  (List.range N).all (fun u =>
    S u || aps.any (fun (a, d) =>
      (a == u && S (a + d) && S (a + 2 * d) && S (a + 3 * d)) ||
      (a + d == u && S a && S (a + 2 * d) && S (a + 3 * d)) ||
      (a + 2 * d == u && S a && S (a + d) && S (a + 3 * d)) ||
      (a + 3 * d == u && S a && S (a + d) && S (a + 2 * d))))

private theorem mem_all4APs_iff {N a d : Nat} :
    (a, d) ∈ all4APs N ↔ 0 < d ∧ a + 3 * d < N := by
  unfold all4APs
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨a', _, h2⟩
    rw [List.mem_flatMap] at h2
    obtain ⟨d', _, h3⟩ := h2
    split at h3
    · rename_i hc
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h3
      rcases h3 with ⟨rfl, rfl⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact hc
    · simp at h3
  · rintro ⟨hd, hlt⟩
    refine ⟨a, List.mem_range.mpr (by omega), ?_⟩
    rw [List.mem_flatMap]
    refine ⟨d, List.mem_range.mpr (by omega), ?_⟩
    have hc : (decide (0 < d) && decide (a + 3 * d < N)) = true := by
      rw [decide_eq_true hd, decide_eq_true hlt]; rfl
    simp [hc]

theorem checkMaximalAP4Witness_sound {N m : Nat} {W : List Nat}
    (h : checkMaximalAP4Witness N m W = true) :
    ∃ S : Nat → Bool, MaximalKAPFree N 4 S ∧ CardN N S = m := by
  unfold checkMaximalAP4Witness at h
  dsimp only at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨hcard, hfree⟩, hmax⟩ := h
  refine ⟨memListN W, ⟨?_, ?_⟩, hcard⟩
  · intro a d hd hlt hall
    have hc := hfree (a, d) (mem_all4APs_iff.mpr ⟨hd, hlt⟩)
    have h0 := hall 0 (by omega)
    have h1 := hall 1 (by omega)
    have h2 := hall 2 (by omega)
    have h3 := hall 3 (by omega)
    simp at h0 h1 h2 h3
    simp [h0, h1, h2, h3] at hc
  · intro u huN hSu
    have hu := hmax u (List.mem_range.mpr huN)
    rw [hSu, Bool.false_or, List.any_eq_true] at hu
    obtain ⟨⟨a, d⟩, had, hcond⟩ := hu
    have ⟨hd, hlt⟩ := mem_all4APs_iff.mp had
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hcond
    rcases hcond with (((⟨⟨⟨rfl, h1⟩, h2⟩, h3⟩ | ⟨⟨⟨rfl, h0⟩, h2⟩, h3⟩) | ⟨⟨⟨rfl, h0⟩, h1⟩, h3⟩) | ⟨⟨⟨rfl, h0⟩, h1⟩, h2⟩)
    · refine ⟨a, d, 0, hd, hlt, by omega, by omega, fun t ht hne => ?_⟩
      have tc : t = 1 ∨ t = 2 ∨ t = 3 := by omega
      rcases tc with rfl | rfl | rfl <;> simpa using ‹_›
    · refine ⟨a, d, 1, hd, hlt, by omega, by omega, fun t ht hne => ?_⟩
      have tc : t = 0 ∨ t = 2 ∨ t = 3 := by omega
      rcases tc with rfl | rfl | rfl <;> simpa using ‹_›
    · refine ⟨a, d, 2, hd, hlt, by omega, by omega, fun t ht hne => ?_⟩
      have tc : t = 0 ∨ t = 1 ∨ t = 3 := by omega
      rcases tc with rfl | rfl | rfl <;> simpa using ‹_›
    · refine ⟨a, d, 3, hd, hlt, by omega, by omega, fun t ht hne => ?_⟩
      have tc : t = 0 ∨ t = 1 ∨ t = 2 := by omega
      rcases tc with rfl | rfl | rfl <;> simpa using ‹_›

/-! ## 4. Exact `LeanLRAT` Soundness Bridge for `s_4(N) ≥ m` (Matching `build_s4_lrat.py` Bit-for-Bit!) -/

def ap4FreeClauses (N : Nat) : List LeanLRAT.Clause :=
  (all4APs N).map fun (a, d) =>
    [LeanLRAT.negLit a, LeanLRAT.negLit (a + d), LeanLRAT.negLit (a + 2 * d), LeanLRAT.negLit (a + 3 * d)]

def ap4WitBinaryAux (idx : Nat) : List (Nat × Nat) → List LeanLRAT.Clause
  | [] => []
  | (a, d) :: rest =>
    let b := a + d; let c := a + 2 * d; let e := a + 3 * d
    let p0 := idx; let p1 := idx + 1; let p2 := idx + 2; let p3 := idx + 3
    [ [LeanLRAT.negLit p0, LeanLRAT.posLit b],
      [LeanLRAT.negLit p0, LeanLRAT.posLit c],
      [LeanLRAT.negLit p0, LeanLRAT.posLit e],
      [LeanLRAT.negLit p1, LeanLRAT.posLit a],
      [LeanLRAT.negLit p1, LeanLRAT.posLit c],
      [LeanLRAT.negLit p1, LeanLRAT.posLit e],
      [LeanLRAT.negLit p2, LeanLRAT.posLit a],
      [LeanLRAT.negLit p2, LeanLRAT.posLit b],
      [LeanLRAT.negLit p2, LeanLRAT.posLit e],
      [LeanLRAT.negLit p3, LeanLRAT.posLit a],
      [LeanLRAT.negLit p3, LeanLRAT.posLit b],
      [LeanLRAT.negLit p3, LeanLRAT.posLit c] ] ++
    ap4WitBinaryAux (idx + 4) rest

def ap4IncLitsAux (u idx : Nat) : List (Nat × Nat) → List LeanLRAT.Lit
  | [] => []
  | (a, d) :: rest =>
    let b := a + d; let c := a + 2 * d; let e := a + 3 * d
    (if a == u then [LeanLRAT.posLit idx] else []) ++
    (if b == u then [LeanLRAT.posLit (idx + 1)] else []) ++
    (if c == u then [LeanLRAT.posLit (idx + 2)] else []) ++
    (if e == u then [LeanLRAT.posLit (idx + 3)] else []) ++
    ap4IncLitsAux u (idx + 4) rest

def sat4CNF (N maxSize : Nat) : List LeanLRAT.Clause :=
  let aps := all4APs N
  let nextVar := N + 4 * aps.length
  let symCl : List LeanLRAT.Clause := if 2 ≤ N then [[LeanLRAT.posLit 0, LeanLRAT.negLit (N - 1)]] else []
  let lits := (List.range N).map LeanLRAT.posLit
  ap4FreeClauses N ++
  ap4WitBinaryAux N aps ++
  ((List.range N).map fun u => LeanLRAT.posLit u :: ap4IncLitsAux u N aps) ++
  symCl ++
  LeanLRAT.sinzAtMostLits lits maxSize nextVar

private theorem maximalAP4_rev {N : Nat} {S : Nat → Bool} (hM : MaximalKAPFree N 4 S) :
    MaximalKAPFree N 4 (fun x => if x < N then S (N - 1 - x) else false) ∧
    CardN N (fun x => if x < N then S (N - 1 - x) else false) = CardN N S := by
  let S' : Nat → Bool := fun x => if x < N then S (N - 1 - x) else false
  have hS' : ∀ x < N, S' x = S (N - 1 - x) := fun x hx => by dsimp only [S']; simp [hx]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro a d hd hlt hall
    apply hM.1 (N - 1 - (a + 3 * d)) d hd (by omega)
    intro t ht
    have hidx : a + (3 - t) * d < N := by
      have : (3 - t) * d ≤ 3 * d := Nat.mul_le_mul_right d (by omega); omega
    have hval : S' (a + (3 - t) * d) = true := hall (3 - t) (by omega)
    rw [hS' _ hidx] at hval
    have heq : N - 1 - (a + (3 - t) * d) = N - 1 - (a + 3 * d) + t * d := by
      have : (3 - t) * d + t * d = 3 * d := by rw [← Nat.add_mul]; congr 1; omega
      omega
    rwa [heq] at hval
  · intro u huN hSu'
    change S' u = false at hSu'
    rw [hS' u huN] at hSu'
    obtain ⟨a, d, j, hd, hlt, hjk, hju, hall⟩ := hM.2 (N - 1 - u) (by omega) hSu'
    refine ⟨N - 1 - (a + 3 * d), d, 3 - j, hd, by omega, by omega, ?_, ?_⟩
    · have : (3 - j) * d + j * d = 3 * d := by rw [← Nat.add_mul]; congr 1; omega
      omega
    · intro t ht hne
      have hidx : N - 1 - (a + 3 * d) + t * d < N := by
        have : t * d ≤ 3 * d := Nat.mul_le_mul_right d (by omega); omega
      change S' (N - 1 - (a + 3 * d) + t * d) = true
      rw [hS' _ hidx]
      have heq : N - 1 - (N - 1 - (a + 3 * d) + t * d) = a + (3 - t) * d := by
        have : (3 - t) * d + t * d = 3 * d := by rw [← Nat.add_mul]; congr 1; omega
        omega
      rw [heq]
      exact hall (3 - t) (by omega) (by omega)
  · -- CardN S' = CardN S via reflection bijection on List.range N
    unfold CardN
    have hperm : (((List.range N).filter S').map (fun x => N - 1 - x)).Perm ((List.range N).filter S) := by
      have hnd1 : (((List.range N).filter S').map (fun x => N - 1 - x)).Nodup := by
        have hnd0 : ((List.range N).filter S').Nodup := List.nodup_range.sublist List.filter_sublist
        have hgen : ∀ M : List Nat, M.Nodup → (∀ x ∈ M, x < N) → (M.map (fun x => N - 1 - x)).Nodup := by
          intro M
          induction M with
          | nil => intro _ _; exact List.nodup_nil
          | cons z zs ih =>
            intro hnd hlt
            rw [List.nodup_cons] at hnd
            rw [List.map_cons, List.nodup_cons]
            refine ⟨?_, ih hnd.2 (fun x hx => hlt x (List.mem_cons_of_mem z hx))⟩
            intro hm
            obtain ⟨y, hy, heq⟩ := List.mem_map.mp hm
            have hzN := hlt z List.mem_cons_self
            have hyN := hlt y (List.mem_cons_of_mem z hy)
            have : y = z := by omega
            subst this; exact hnd.1 hy
        exact hgen _ hnd0 (fun x hx => List.mem_range.mp (List.mem_filter.mp hx).1)
      have hnd2 : ((List.range N).filter S).Nodup := List.nodup_range.sublist List.filter_sublist
      rw [List.perm_ext_iff_of_nodup hnd1 hnd2]
      intro y
      simp only [List.mem_map, List.mem_filter, List.mem_range]
      constructor
      · rintro ⟨x, ⟨hx, hSx'⟩, rfl⟩
        rw [hS' x hx] at hSx'
        exact ⟨by omega, hSx'⟩
      · rintro ⟨hy, hSy⟩
        refine ⟨N - 1 - y, ⟨by omega, ?_⟩, by omega⟩
        rw [hS' (N - 1 - y) (by omega)]
        have : N - 1 - (N - 1 - y) = y := by omega
        rwa [this]
    rw [← hperm.length_eq, List.length_map]

private def witValAux (S : Nat → Bool) (idx : Nat) : List (Nat × Nat) → Nat → Bool
  | [], _ => false
  | (a, d) :: rest, v =>
    let b := a + d; let c := a + 2 * d; let e := a + 3 * d
    if v == idx then S b && S c && S e
    else if v == idx + 1 then S a && S c && S e
    else if v == idx + 2 then S a && S b && S e
    else if v == idx + 3 then S a && S b && S c
    else witValAux S (idx + 4) rest v

private theorem witValAux_lt {S : Nat → Bool} :
    ∀ (aps : List (Nat × Nat)) (idx v : Nat), v < idx → witValAux S idx aps v = false
  | [], _, _, _ => rfl
  | (a, d) :: rest, idx, v, hv => by
    unfold witValAux
    have h0 : (v == idx) = false := beq_false_of_ne (by omega)
    have h1 : (v == idx + 1) = false := beq_false_of_ne (by omega)
    have h2 : (v == idx + 2) = false := beq_false_of_ne (by omega)
    have h3 : (v == idx + 3) = false := beq_false_of_ne (by omega)
    simp only [h0, h1, h2, h3, Bool.false_eq_true, ↓reduceIte]
    exact witValAux_lt rest (idx + 4) v (by omega)

private theorem witValAux_cons_gt (S : Nat → Bool) (a d idx v : Nat) (rest : List (Nat × Nat))
    (hv : idx + 4 ≤ v) :
    witValAux S idx ((a, d) :: rest) v = witValAux S (idx + 4) rest v := by
  conv => lhs; unfold witValAux
  have h0 : (v == idx) = false := beq_false_of_ne (by omega)
  have h1 : (v == idx + 1) = false := beq_false_of_ne (by omega)
  have h2 : (v == idx + 2) = false := beq_false_of_ne (by omega)
  have h3 : (v == idx + 3) = false := beq_false_of_ne (by omega)
  simp only [h0, h1, h2, h3, Bool.false_eq_true, ↓reduceIte]

private theorem eval_ap4WitBinaryAux {N : Nat} (S : Nat → Bool) (α : Nat → Bool)
    (hbase : ∀ x < N, α x = S x) :
    ∀ (aps : List (Nat × Nat)) (idx : Nat),
      N ≤ idx →
      (∀ p ∈ aps, p.1 + 3 * p.2 < N) →
      (∀ v, idx ≤ v → v < idx + 4 * aps.length → α v = witValAux S idx aps v) →
      LeanLRAT.evalCNF α (ap4WitBinaryAux idx aps) = true
  | [], _, _, _, _ => rfl
  | (a, d) :: rest, idx, hidx, hlt, hα => by
    unfold ap4WitBinaryAux
    rw [LeanLRAT.evalCNF_append]
    have hlt0 : a + 3 * d < N := hlt (a, d) List.mem_cons_self
    have ha : α a = S a := hbase a (by omega)
    have hb : α (a + d) = S (a + d) := hbase (a + d) (by omega)
    have hc : α (a + 2 * d) = S (a + 2 * d) := hbase (a + 2 * d) (by omega)
    have he : α (a + 3 * d) = S (a + 3 * d) := hbase (a + 3 * d) (by omega)
    have hp0 : α idx = (S (a + d) && S (a + 2 * d) && S (a + 3 * d)) := by
      have h := hα idx (by omega) (by simp only [List.length_cons]; omega)
      rw [h]; simp [witValAux]
    have hp1 : α (idx + 1) = (S a && S (a + 2 * d) && S (a + 3 * d)) := by
      have h := hα (idx + 1) (by omega) (by simp only [List.length_cons]; omega)
      rw [h]; unfold witValAux
      have hne0 : (idx + 1 == idx) = false := beq_false_of_ne (by omega)
      simp [hne0]
    have hp2 : α (idx + 2) = (S a && S (a + d) && S (a + 3 * d)) := by
      have h := hα (idx + 2) (by omega) (by simp only [List.length_cons]; omega)
      rw [h]; unfold witValAux
      have hne0 : (idx + 2 == idx) = false := beq_false_of_ne (by omega)
      have hne1 : (idx + 2 == idx + 1) = false := beq_false_of_ne (by omega)
      simp [hne0, hne1]
    have hp3 : α (idx + 3) = (S a && S (a + d) && S (a + 2 * d)) := by
      have h := hα (idx + 3) (by omega) (by simp only [List.length_cons]; omega)
      rw [h]; unfold witValAux
      have hne0 : (idx + 3 == idx) = false := beq_false_of_ne (by omega)
      have hne1 : (idx + 3 == idx + 1) = false := beq_false_of_ne (by omega)
      have hne2 : (idx + 3 == idx + 2) = false := beq_false_of_ne (by omega)
      simp [hne0, hne1, hne2]
    have hhead : LeanLRAT.evalCNF α [
        [LeanLRAT.negLit idx, LeanLRAT.posLit (a + d)],
        [LeanLRAT.negLit idx, LeanLRAT.posLit (a + 2 * d)],
        [LeanLRAT.negLit idx, LeanLRAT.posLit (a + 3 * d)],
        [LeanLRAT.negLit (idx + 1), LeanLRAT.posLit a],
        [LeanLRAT.negLit (idx + 1), LeanLRAT.posLit (a + 2 * d)],
        [LeanLRAT.negLit (idx + 1), LeanLRAT.posLit (a + 3 * d)],
        [LeanLRAT.negLit (idx + 2), LeanLRAT.posLit a],
        [LeanLRAT.negLit (idx + 2), LeanLRAT.posLit (a + d)],
        [LeanLRAT.negLit (idx + 2), LeanLRAT.posLit (a + 3 * d)],
        [LeanLRAT.negLit (idx + 3), LeanLRAT.posLit a],
        [LeanLRAT.negLit (idx + 3), LeanLRAT.posLit (a + d)],
        [LeanLRAT.negLit (idx + 3), LeanLRAT.posLit (a + 2 * d)]] = true := by
      simp only [LeanLRAT.evalCNF, LeanLRAT.evalClause, List.all_cons, List.all_nil,
                 List.any_cons, List.any_nil, LeanLRAT.evalLit_negLit, LeanLRAT.evalLit_posLit,
                 ha, hb, hc, he, hp0, hp1, hp2, hp3]
      cases S a <;> cases S (a + d) <;> cases S (a + 2 * d) <;> cases S (a + 3 * d) <;> rfl
    have htail := eval_ap4WitBinaryAux S α hbase rest (idx + 4) (by omega)
      (fun p hp => hlt p (List.mem_cons_of_mem _ hp))
      (fun v hv1 hv2 => by
        have h := hα v (by omega) (by simp only [List.length_cons]; omega)
        rw [h, witValAux_cons_gt S a d idx v rest hv1])
    rw [hhead, htail]; rfl

private theorem exists_true_ap4IncLitsAux {S α : Nat → Bool} {u a d j : Nat}
    (hj : j < 4) (hju : a + j * d = u) (hall : ∀ t < 4, t ≠ j → S (a + t * d) = true) :
    ∀ (aps : List (Nat × Nat)) (idx : Nat),
      (a, d) ∈ aps →
      (∀ v, idx ≤ v → v < idx + 4 * aps.length → α v = witValAux S idx aps v) →
      ∃ l ∈ ap4IncLitsAux u idx aps, LeanLRAT.evalLit α l = true
  | [], _, hmem, _ => by cases hmem
  | (a', d') :: rest, idx, hmem, hα => by
    unfold ap4IncLitsAux
    rcases List.mem_cons.mp hmem with heq | hrest
    · injection heq with ha' hd'; subst ha'; subst hd'
      have hjc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases hjc with rfl | rfl | rfl | rfl
      · have h0 : a = u := by omega
        have h1 : S (a + d) = true := by simpa using hall 1 (by omega) (by omega)
        have h2 := hall 2 (by omega) (by omega)
        have h3 := hall 3 (by omega) (by omega)
        refine ⟨LeanLRAT.posLit idx, ?_, ?_⟩
        · simp [h0]
        · rw [LeanLRAT.evalLit_posLit, hα idx (by omega) (by simp only [List.length_cons]; omega)]
          simp [witValAux, h1, h2, h3]
      · have h0 : a + d = u := by omega
        have ha0 : S a = true := by simpa using hall 0 (by omega) (by omega)
        have h2 := hall 2 (by omega) (by omega)
        have h3 := hall 3 (by omega) (by omega)
        refine ⟨LeanLRAT.posLit (idx + 1), ?_, ?_⟩
        · simp [h0]
        · rw [LeanLRAT.evalLit_posLit, hα (idx + 1) (by omega) (by simp only [List.length_cons]; omega)]
          unfold witValAux
          have hne0 : (idx + 1 == idx) = false := beq_false_of_ne (by omega)
          simp [hne0, ha0, h2, h3]
      · have h0 : a + 2 * d = u := by omega
        have ha0 : S a = true := by simpa using hall 0 (by omega) (by omega)
        have h1 : S (a + d) = true := by simpa using hall 1 (by omega) (by omega)
        have h3 := hall 3 (by omega) (by omega)
        refine ⟨LeanLRAT.posLit (idx + 2), ?_, ?_⟩
        · simp [h0]
        · rw [LeanLRAT.evalLit_posLit, hα (idx + 2) (by omega) (by simp only [List.length_cons]; omega)]
          unfold witValAux
          have hne0 : (idx + 2 == idx) = false := beq_false_of_ne (by omega)
          have hne1 : (idx + 2 == idx + 1) = false := beq_false_of_ne (by omega)
          simp [hne0, hne1, ha0, h1, h3]
      · have h0 : a + 3 * d = u := by omega
        have ha0 : S a = true := by simpa using hall 0 (by omega) (by omega)
        have h1 : S (a + d) = true := by simpa using hall 1 (by omega) (by omega)
        have h2 := hall 2 (by omega) (by omega)
        refine ⟨LeanLRAT.posLit (idx + 3), ?_, ?_⟩
        · simp [h0]
        · rw [LeanLRAT.evalLit_posLit, hα (idx + 3) (by omega) (by simp only [List.length_cons]; omega)]
          unfold witValAux
          have hne0 : (idx + 3 == idx) = false := beq_false_of_ne (by omega)
          have hne1 : (idx + 3 == idx + 1) = false := beq_false_of_ne (by omega)
          have hne2 : (idx + 3 == idx + 2) = false := beq_false_of_ne (by omega)
          simp [hne0, hne1, hne2, ha0, h1, h2]
    · obtain ⟨l, hl, hev⟩ := exists_true_ap4IncLitsAux (α := α) hj hju hall rest (idx + 4) hrest
        (fun v hv1 hv2 => by
          have h := hα v (by omega) (by simp only [List.length_cons]; omega)
          rw [h, witValAux_cons_gt S a' d' idx v rest hv1])
      exact ⟨l, List.mem_append_right _ hl, hev⟩

/-- **Exact `LeanLRAT` Soundness Bridge for 4-AP Saturation Lower Bounds (`s_4(N) ≥ maxSize + 1`):** -/
theorem sat4_lrat_sound {N maxSize numVars : Nat} {steps : List LeanLRAT.LRATStep}
    (hcheck : LeanLRAT.checkLRAT numVars (sat4CNF N maxSize) steps = true) :
    ∀ S : Nat → Bool, MaximalKAPFree N 4 S → maxSize + 1 ≤ CardN N S := by
  intro S hM
  by_cases hge : maxSize + 1 ≤ CardN N S
  · exact hge
  · exfalso
    -- Apply reflection symmetry if needed so S' satisfies x_0 v ~x_{N-1}!
    have ⟨S', hM', hcard', hsym⟩ :
        ∃ S' : Nat → Bool, MaximalKAPFree N 4 S' ∧ CardN N S' = CardN N S ∧
          (2 ≤ N → S' 0 = true ∨ S' (N - 1) = false) := by
      by_cases h2 : 2 ≤ N
      · cases h0 : S 0 with
        | true => exact ⟨S, hM, rfl, fun _ => Or.inl h0⟩
        | false =>
          cases hlast : S (N - 1) with
          | false => exact ⟨S, hM, rfl, fun _ => Or.inr hlast⟩
          | true =>
            obtain ⟨hMr, hcr⟩ := maximalAP4_rev hM
            refine ⟨fun x => if x < N then S (N - 1 - x) else false, hMr, hcr, fun _ => Or.inl ?_⟩
            have h0N : 0 < N := by omega
            simp [h0N, hlast]
      · exact ⟨S, hM, rfl, fun h => absurd h h2⟩
    let aps := all4APs N
    let nextVar := N + 4 * aps.length
    let α0 : Nat → Bool := fun v => if v < N then S' v else witValAux S' N aps v
    let lits := (List.range N).map LeanLRAT.posLit
    have hcap : LeanLRAT.countTrueLits α0 lits ≤ maxSize := by
      unfold LeanLRAT.countTrueLits
      have hlen : (lits.filter (LeanLRAT.evalLit α0)).length = CardN N S' := by
        unfold CardN lits
        rw [List.filter_map, List.length_map]
        congr 1; apply List.filter_congr
        intro i hi
        have hiN := List.mem_range.mp hi
        dsimp only [Function.comp, α0]
        rw [LeanLRAT.evalLit_posLit]
        simp [hiN]
      rw [hlen, hcard']; omega
    have hdisj : ∀ l ∈ lits, LeanLRAT.litVar l < nextVar ∨
        nextVar + LeanLRAT.sinzAuxCount lits.length maxSize ≤ LeanLRAT.litVar l := by
      intro l hl
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hl
      have hiN := List.mem_range.mp hi
      left
      unfold LeanLRAT.litVar LeanLRAT.posLit
      omega
    obtain ⟨α', hagree, hsinz⟩ := LeanLRAT.sinz_at_most_lits_extend α0 lits maxSize nextVar hcap hdisj
    have hagree_low : ∀ v < nextVar, α' v = α0 v := fun v hv => hagree v (Or.inl hv)
    have hbase : ∀ x < N, α' x = S' x := by
      intro x hx
      rw [hagree_low x (by omega)]
      dsimp only [α0]; simp [hx]
    have hwit : ∀ v, N ≤ v → v < N + 4 * aps.length → α' v = witValAux S' N aps v := by
      intro v hv1 hv2
      rw [hagree_low v (by omega)]
      dsimp only [α0]
      have hnot : ¬ (v < N) := by omega
      simp [hnot]
    have hfree_cnf : LeanLRAT.evalCNF α' (ap4FreeClauses N) = true := by
      rw [LeanLRAT.evalCNF_iff]
      intro c hc
      obtain ⟨⟨a, d⟩, had, rfl⟩ := List.mem_map.mp hc
      have ⟨hd, hlt⟩ := mem_all4APs_iff.mp had
      rw [LeanLRAT.evalClause_iff]
      cases h0 : S' a with
      | false => exact ⟨LeanLRAT.negLit a, by simp, by rw [LeanLRAT.evalLit_negLit, hbase a (by omega), h0]; rfl⟩
      | true =>
        cases h1 : S' (a + d) with
        | false => exact ⟨LeanLRAT.negLit (a + d), by simp, by rw [LeanLRAT.evalLit_negLit, hbase (a + d) (by omega), h1]; rfl⟩
        | true =>
          cases h2 : S' (a + 2 * d) with
          | false => exact ⟨LeanLRAT.negLit (a + 2 * d), by simp, by rw [LeanLRAT.evalLit_negLit, hbase (a + 2 * d) (by omega), h2]; rfl⟩
          | true =>
            cases h3 : S' (a + 3 * d) with
            | false => exact ⟨LeanLRAT.negLit (a + 3 * d), by simp, by rw [LeanLRAT.evalLit_negLit, hbase (a + 3 * d) (by omega), h3]; rfl⟩
            | true =>
              exfalso
              apply hM'.1 a d hd hlt
              intro t ht
              have tc : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
              rcases tc with rfl | rfl | rfl | rfl <;> simpa using ‹_›
    have hbin_cnf : LeanLRAT.evalCNF α' (ap4WitBinaryAux N aps) = true :=
      eval_ap4WitBinaryAux S' α' hbase aps N (Nat.le_refl N)
        (fun p hp => (mem_all4APs_iff.mp hp).2) hwit
    have hmax_cnf : LeanLRAT.evalCNF α' ((List.range N).map fun u => LeanLRAT.posLit u :: ap4IncLitsAux u N aps) = true := by
      rw [LeanLRAT.evalCNF_iff]
      intro c hc
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hc
      have huN := List.mem_range.mp hu
      rw [LeanLRAT.evalClause_iff]
      cases hSu : S' u with
      | true =>
        exact ⟨LeanLRAT.posLit u, List.mem_cons_self .., by rw [LeanLRAT.evalLit_posLit, hbase u huN, hSu]⟩
      | false =>
        obtain ⟨a, d, j, hd, hlt, hjk, hju, hall⟩ := hM'.2 u huN hSu
        obtain ⟨l, hl, hev⟩ := exists_true_ap4IncLitsAux hjk hju hall aps N (mem_all4APs_iff.mpr ⟨hd, hlt⟩) hwit
        exact ⟨l, List.mem_cons_of_mem _ hl, hev⟩
    have hsym_cnf : LeanLRAT.evalCNF α' (if 2 ≤ N then [[LeanLRAT.posLit 0, LeanLRAT.negLit (N - 1)]] else []) = true := by
      by_cases h2 : 2 ≤ N
      · simp only [h2, ↓reduceIte, LeanLRAT.evalCNF, LeanLRAT.evalClause, List.all_cons, List.all_nil,
                   List.any_cons, List.any_nil, LeanLRAT.evalLit_posLit, LeanLRAT.evalLit_negLit,
                   hbase 0 (by omega), hbase (N - 1) (by omega)]
        rcases hsym h2 with h0 | hlast
        · simp [h0]
        · simp [hlast]
      · simp [h2, LeanLRAT.evalCNF]
    have hsat : LeanLRAT.evalCNF α' (sat4CNF N maxSize) = true := by
      unfold sat4CNF
      dsimp only
      rw [LeanLRAT.evalCNF_append, LeanLRAT.evalCNF_append, LeanLRAT.evalCNF_append, LeanLRAT.evalCNF_append,
          hfree_cnf, hbin_cnf, hmax_cnf, hsym_cnf, hsinz]
      rfl
    exact LeanLRAT.lrat_unsat_sound numVars (sat4CNF N maxSize) steps hcheck α' hsat

end SaturationK4
