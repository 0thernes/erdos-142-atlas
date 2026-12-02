import IntervalMaximum

/-!
# Suffix-Pruned Exact `r_3(N)` Table (`0 ≤ N ≤ 44`) in Core Lean 4

Zero-Mathlib, zero-`native_decide`, low-memory kernel-checked exact computation of
`Erdos142Patched.r 3 N` for every `0 ≤ N ≤ 44` (OEIS A003002), reaching the
cutoff-envelope equality boundary `N = 44`.

Compared to the Mathlib-based `GrokMaxCardEnumTable16..24` enumeration (which required
7.22–11.14 GiB RSS per length to reach `N = 24`), this module proves once that
translation-invariant suffix upper-bound pruning (`r 3 (N - pos) < need`) is sound
for `IntervalAdmissible 3`, eliminating Mathlib overhead and extending the kernel-checked
exact table by +20 lengths to `N = 44` in seconds and under a few hundred MB of RAM.
-/

namespace MaxCardBitmask

open Erdos142Patched

/-! ### 1. Basic `r` step lemma and witness verifier -/

theorem r_succ_le_add_one (k N : Nat) : r k (N + 1) ≤ r k N + 1 := by
  conv => lhs; unfold r
  split <;> omega

/-- Check that `xs` is strictly increasing (hence `Nodup`), bounded by `N`, and 3-AP-free. -/
def isStrictlyInc : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && isStrictlyInc (b :: rest)

def check3APFreeList (S : List Nat) : Bool :=
  S.all (fun a =>
    S.all (fun b =>
      if a < b then !(S.elem (2 * b - a)) else true))

def checkWitness3 (N : Nat) (S : List Nat) : Bool :=
  isStrictlyInc S && S.all (fun x => decide (x < N)) && check3APFreeList S

private theorem mem_tail_gt_of_strictlyInc {a x : Nat} {xs : List Nat}
    (h : isStrictlyInc (a :: xs) = true) (hx : x ∈ xs) : a < x := by
  induction xs generalizing a with
  | nil => simp at hx
  | cons b rest ih =>
    unfold isStrictlyInc at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    cases List.mem_cons.mp hx with
    | inl heq => subst heq; exact h.1
    | inr hmem => exact Nat.lt_trans h.1 (ih h.2 hmem)

private theorem nodup_of_strictlyInc {S : List Nat} (h : isStrictlyInc S = true) : S.Nodup := by
  induction S with
  | nil => simp
  | cons a xs ih =>
    rw [List.nodup_cons]
    refine ⟨fun hmem => Nat.lt_irrefl a (mem_tail_gt_of_strictlyInc h hmem), ?_⟩
    cases xs with
    | nil => simp
    | cons b rest =>
      unfold isStrictlyInc at h
      simp only [Bool.and_eq_true] at h
      exact ih h.2

theorem witness_lower {N : Nat} {S : List Nat}
    (h : checkWitness3 N S = true) : S.length ≤ r 3 N := by
  unfold checkWitness3 at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨hinc, hlt⟩, hap⟩
  apply interval_length_le_r 3 N S
  refine ⟨nodup_of_strictlyInc hinc, hlt, ?_⟩
  intro a d hd hall
  have h0 : a ∈ S := by simpa using hall 0 (by decide)
  have h1 : a + d ∈ S := by simpa using hall 1 (by decide)
  have h2 : a + 2 * d ∈ S := by simpa using hall 2 (by decide)
  unfold check3APFreeList at hap
  simp only [List.all_eq_true] at hap
  have hcheck := hap a h0 (a + d) h1
  have hab : a < a + d := by omega
  simp only [hab, ↓reduceIte, Bool.not_eq_true'] at hcheck
  have h2eq : 2 * (a + d) - a = a + 2 * d := by omega
  rw [h2eq] at hcheck
  have helem : S.elem (a + 2 * d) = true := List.elem_eq_true_of_mem h2
  rw [helem] at hcheck
  cases hcheck

/-! ### 2. Suffix-pruned exact upper-bound checker -/

/-- Check that adding `pos` (with `pos > b` for all `b ∈ chosen`) creates no 3-AP
    ending at `pos` with two elements of `chosen`. -/
def canAdd3 (chosen : List Nat) (pos : Nat) : Bool :=
  chosen.all (fun b =>
    if 2 * b ≥ pos ∧ b < pos then !(chosen.elem (2 * b - pos)) else true)

/-- Exhaustive branch-and-bound refutation that `[pos, pos + rem)` contains a subset `ext`
    of size `≥ need` such that `ext ++ chosen` is 3-AP-free, using certified suffix caps
    `caps[m] ≥ r 3 m` for every `m < caps.length`. -/
def noExt3 (caps : List Nat) : Nat → Nat → Nat → List Nat → Bool
  | _, _, 0, _ => false
  | _, 0, _ + 1, _ => true
  | pos, rem + 1, need, chosen =>
    if caps.getD (rem + 1) (rem + 1) < need then true
    else
      let bInc :=
        if canAdd3 chosen pos then
          noExt3 caps (pos + 1) rem (need - 1) (pos :: chosen)
        else true
      bInc && noExt3 caps (pos + 1) rem need chosen

/-- Soundness predicate on a prefix table `caps`: `caps[m] ≥ r 3 m` for all `m < caps.length`. -/
def CapsSound (caps : List Nat) : Prop :=
  ∀ m, m < caps.length → r 3 m ≤ caps.getD m m

private theorem nodup_map_sub {pos : Nat} {ext : List Nat}
    (hnod : ext.Nodup) (hlo : ∀ x ∈ ext, pos ≤ x) :
    (ext.map (· - pos)).Nodup := by
  induction ext with
  | nil => simp
  | cons a xs ih =>
    rw [List.nodup_cons] at hnod
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnod.2 (fun x hx => hlo x (List.mem_cons_of_mem a hx))⟩
    intro hmem
    obtain ⟨b, hb, hsub⟩ := List.mem_map.mp hmem
    have ha : pos ≤ a := hlo a (List.mem_cons_self ..)
    have hbp : pos ≤ b := hlo b (List.mem_cons_of_mem a hb)
    have heq : b = a := by omega
    subst heq
    exact hnod.1 hb

private theorem shift_admissible {pos rem : Nat} {ext chosen : List Nat}
    (hnod : ext.Nodup)
    (hlo : ∀ x ∈ ext, pos ≤ x)
    (hhi : ∀ x ∈ ext, x < pos + rem)
    (hap : APFreeList 3 (ext ++ chosen)) :
    IntervalAdmissible 3 rem (ext.map (· - pos)) := by
  refine ⟨nodup_map_sub hnod hlo, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    have := hlo x hx
    have := hhi x hx
    omega
  · intro a d hd hall
    apply hap (a + pos) d hd
    intro i hi
    have hy := hall i hi
    obtain ⟨x, hx, hsub⟩ := List.mem_map.mp hy
    have hxp := hlo x hx
    have heq : a + pos + i * d = x := by omega
    rw [heq]
    exact List.mem_append_left chosen hx

private theorem nodup_le_range {m : Nat} {S : List Nat}
    (hnod : S.Nodup) (hlt : ∀ x ∈ S, x < m) : S.length ≤ m := by
  have hsub : S.length ≤ (List.range m).length := by
    have hperm : ∀ x ∈ S, x ∈ List.range m := fun x hx => List.mem_range.mpr (hlt x hx)
    -- Every nodup sublist of elements in `List.range m` has length ≤ m
    have hgen : ∀ (A B : List Nat), A.Nodup → (∀ x ∈ A, x ∈ B) → A.length ≤ B.length := by
      intro A
      induction A with
      | nil => intro _ _ _; exact Nat.zero_le _
      | cons a as ih =>
        intro B hnodA hsubA
        rw [List.nodup_cons] at hnodA
        have haB : a ∈ B := hsubA a (List.mem_cons_self ..)
        have hsub' : ∀ x ∈ as, x ∈ B.erase a := by
          intro x hx
          have hne : x ≠ a := fun heq => hnodA.1 (heq ▸ hx)
          exact List.mem_erase_of_ne hne |>.mpr (hsubA x (List.mem_cons_of_mem a hx))
        have hih := ih (B.erase a) hnodA.2 hsub'
        rw [List.length_erase_of_mem haB] at hih
        have hpos : 0 < B.length := List.length_pos_of_mem haB
        simp only [List.length_cons]
        omega
    exact hgen S (List.range m) hnod hperm
  simpa using hsub

/-- **Master Soundness of Suffix-Pruned Backtracking.**
    If `caps` upper-bounds `r 3 m` for all `m < caps.length` and `noExt3` returns `true`,
    then no valid extension of size `≥ need` exists in `[pos, pos + rem)`. -/
theorem noExt3_sound {caps : List Nat} (hcaps : CapsSound caps) :
    ∀ (rem pos need : Nat) (chosen : List Nat),
      noExt3 caps pos rem need chosen = true →
      ∀ (ext : List Nat),
        ext.Nodup →
        (∀ x ∈ ext, pos ≤ x) →
        (∀ x ∈ ext, x < pos + rem) →
        need ≤ ext.length →
        APFreeList 3 (ext ++ chosen) →
        False := by
  intro rem
  induction rem with
  | zero =>
    intro pos need chosen hok ext _ hlo hhi hlen _
    cases need with
    | zero => simp [noExt3] at hok
    | succ k =>
      cases ext with
      | nil => simp at hlen
      | cons x _ =>
        have := hlo x (List.mem_cons_self ..)
        have := hhi x (List.mem_cons_self ..)
        omega
  | succ rem ih =>
    intro pos need chosen hok ext hnod hlo hhi hlen hap
    cases need with
    | zero => simp [noExt3] at hok
    | succ k =>
      unfold noExt3 at hok
      by_cases hprune : caps.getD (rem + 1) (rem + 1) < k + 1
      · -- Pruned by suffix bound `r 3 (rem + 1) ≤ caps.getD (rem + 1) (rem + 1) < k + 1`
        have hadm := shift_admissible hnod hlo hhi hap
        have hlen_map : (ext.map (· - pos)).length = ext.length := List.length_map ..
        by_cases hlt : rem + 1 < caps.length
        · have hr := interval_length_le_r 3 (rem + 1) _ hadm
          have hcap := hcaps (rem + 1) hlt
          omega
        · have hget : caps.getD (rem + 1) (rem + 1) = rem + 1 := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
          have hcard := nodup_le_range hadm.1 hadm.2.1
          omega
      · simp only [hprune, ↓reduceIte, Bool.and_eq_true] at hok
        rcases hok with ⟨hinc_ok, hexc_ok⟩
        by_cases hpos : pos ∈ ext
        · -- `pos` is chosen in `ext`: then `canAdd3 chosen pos` MUST be `true`
          have hcan : canAdd3 chosen pos = true := by
            cases hca : canAdd3 chosen pos with
            | true => rfl
            | false =>
              exfalso
              unfold canAdd3 at hca
              simp only [List.all_eq_false] at hca
              obtain ⟨b, hb, hbad⟩ := hca
              by_cases hcond : 2 * b ≥ pos ∧ b < pos
              · have ha_mem : 2 * b - pos ∈ chosen := by
                  simpa [hcond] using hbad
                apply hap (2 * b - pos) (pos - b) (by omega)
                intro i hi
                have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
                rcases hi3 with rfl | rfl | rfl
                · simp only [Nat.zero_mul, Nat.add_zero]
                  exact List.mem_append_right ext ha_mem
                · have : 2 * b - pos + 1 * (pos - b) = b := by omega
                  rw [this]
                  exact List.mem_append_right ext hb
                · have : 2 * b - pos + 2 * (pos - b) = pos := by omega
                  rw [this]
                  exact List.mem_append_left chosen hpos
              · simp [hcond] at hbad
          rw [hcan] at hinc_ok
          simp only [↓reduceIte] at hinc_ok
          let ext' := ext.erase pos
          have hnod' : ext'.Nodup := List.Nodup.erase pos hnod
          have hlo' : ∀ x ∈ ext', pos + 1 ≤ x := by
            intro x hx
            obtain ⟨hne, hmem⟩ := hnod.mem_erase_iff.mp hx
            have := hlo x hmem
            omega
          have hhi' : ∀ x ∈ ext', x < pos + 1 + rem := by
            intro x hx
            have := hhi x (List.mem_of_mem_erase hx)
            omega
          have hlen' : k ≤ ext'.length := by
            dsimp only [ext']
            rw [List.length_erase_of_mem hpos]
            omega
          have hap' : APFreeList 3 (ext' ++ (pos :: chosen)) := by
            intro a d hd hall
            apply hap a d hd
            intro i hi
            have hm := hall i hi
            rcases List.mem_append.mp hm with hL | hR
            · exact List.mem_append_left chosen (List.mem_of_mem_erase hL)
            · rcases List.mem_cons.mp hR with rfl | hC
              · exact List.mem_append_left chosen hpos
              · exact List.mem_append_right ext hC
          exact ih (pos + 1) k (pos :: chosen) hinc_ok ext' hnod' hlo' hhi' hlen' hap'
        · -- `pos ∉ ext`: recurse on `(pos + 1, rem, k + 1, chosen)`
          have hlo' : ∀ x ∈ ext, pos + 1 ≤ x := by
            intro x hx
            have hne : x ≠ pos := fun heq => hpos (heq ▸ hx)
            have := hlo x hx
            omega
          have hhi' : ∀ x ∈ ext, x < pos + 1 + rem := by
            intro x hx
            have := hhi x hx
            omega
          exact ih (pos + 1) (k + 1) chosen hexc_ok ext hnod hlo' hhi' hlen hap

/-- Upper bound `r 3 N ≤ target` from a checked `noExt3` run. -/
theorem upper_of_noExt3 {caps : List Nat} (hcaps : CapsSound caps)
    {N target : Nat}
    (hok : noExt3 caps 0 N (target + 1) [] = true) :
    r 3 N ≤ target := by
  obtain ⟨S, hadm, hsize⟩ := interval_r_attained (k := 3) (by decide) N
  by_cases hle : r 3 N ≤ target
  · exact hle
  · exfalso
    apply noExt3_sound hcaps N 0 (target + 1) [] hok S hadm.1
      (fun _ _ => Nat.zero_le _)
      (fun x hx => by simpa using hadm.2.1 x hx)
      (by omega)
      (by simpa using hadm.2.2)

/-- Extending a sound `caps` list by one newly proved exact value `r 3 N = v`. -/
theorem capsSound_append {caps : List Nat} {N v : Nat}
    (hcaps : CapsSound caps) (hlen : caps.length = N) (hv : r 3 N = v) :
    CapsSound (caps ++ [v]) := by
  intro m hm
  rw [List.length_append, List.length_singleton] at hm
  by_cases hlt : m < caps.length
  · have h1 := hcaps m hlt
    have hget : (caps ++ [v]).getD m m = caps.getD m m := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_left hlt]
    rw [hget]
    exact h1
  · have heq : m = caps.length := by omega
    subst heq
    have hget : (caps ++ [v]).getD caps.length caps.length = v := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _)]
      simp
    rw [hget, hlen, hv]
    exact Nat.le_refl v

theorem capsSound_nil : CapsSound [] := fun _ hm => by simp at hm

/-! ### 3. Exact `r 3 N` table for `0 ≤ N ≤ 44` (OEIS A003002) -/

set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

private theorem exact_jump {N v : Nat} {W : List Nat}
    (hprev : r 3 N = v)
    (hw : checkWitness3 (N + 1) W = true)
    (hlen : W.length = v + 1) :
    r 3 (N + 1) = v + 1 := by
  have hlo : v + 1 ≤ r 3 (N + 1) := hlen ▸ witness_lower hw
  have hhi : r 3 (N + 1) ≤ v + 1 := hprev ▸ r_succ_le_add_one 3 N
  omega

private theorem exact_plateau {N v : Nat} {caps : List Nat}
    (hprev : r 3 N = v)
    (hcaps : CapsSound caps)
    (hok : noExt3 caps 0 (N + 1) (v + 1) [] = true) :
    r 3 (N + 1) = v := by
  have hlo : v ≤ r 3 (N + 1) := hprev ▸ r_le_succ 3 N
  have hhi : r 3 (N + 1) ≤ v := upper_of_noExt3 hcaps hok
  omega

theorem r3_0 : r 3 0 = 0 := rfl
private theorem cs0 : CapsSound [0] := capsSound_append capsSound_nil rfl r3_0

theorem r3_1 : r 3 1 = 1 := r_three_one
private theorem cs1 : CapsSound [0, 1] := capsSound_append cs0 rfl r3_1
theorem r3_2 : r 3 2 = 2 := exact_jump r3_1 (W := [0, 1]) (by decide) rfl
private theorem cs2 : CapsSound [0, 1, 2] := capsSound_append cs1 rfl r3_2

theorem r3_3 : r 3 3 = 2 := exact_plateau r3_2 cs2 (by decide)
private theorem cs3 : CapsSound [0, 1, 2, 2] := capsSound_append cs2 rfl r3_3

theorem r3_4 : r 3 4 = 3 := exact_jump r3_3 (W := [0, 1, 3]) (by decide) rfl
private theorem cs4 : CapsSound [0, 1, 2, 2, 3] := capsSound_append cs3 rfl r3_4

theorem r3_5 : r 3 5 = 4 := exact_jump r3_4 (W := [0, 1, 3, 4]) (by decide) rfl
private theorem cs5 : CapsSound [0, 1, 2, 2, 3, 4] := capsSound_append cs4 rfl r3_5

theorem r3_6 : r 3 6 = 4 := exact_plateau r3_5 cs5 (by decide)
private theorem cs6 : CapsSound [0, 1, 2, 2, 3, 4, 4] := capsSound_append cs5 rfl r3_6

theorem r3_7 : r 3 7 = 4 := exact_plateau r3_6 cs6 (by decide)
private theorem cs7 : CapsSound [0, 1, 2, 2, 3, 4, 4, 4] := capsSound_append cs6 rfl r3_7

theorem r3_8 : r 3 8 = 4 := exact_plateau r3_7 cs7 (by decide)
private theorem cs8 : CapsSound [0, 1, 2, 2, 3, 4, 4, 4, 4] := capsSound_append cs7 rfl r3_8

theorem r3_9 : r 3 9 = 5 := exact_jump r3_8 (W := [0, 1, 3, 7, 8]) (by decide) rfl
private theorem cs9 : CapsSound [0, 1, 2, 2, 3, 4, 4, 4, 4, 5] := capsSound_append cs8 rfl r3_9

theorem r3_10 : r 3 10 = 5 := exact_plateau r3_9 cs9 (by decide)
private theorem cs10 : CapsSound [0, 1, 2, 2, 3, 4, 4, 4, 4, 5, 5] := capsSound_append cs9 rfl r3_10

theorem r3_11 : r 3 11 = 6 := exact_jump r3_10 (W := [0, 1, 3, 4, 9, 10]) (by decide) rfl
private theorem cs11 : CapsSound [0, 1, 2, 2, 3, 4, 4, 4, 4, 5, 5, 6] := capsSound_append cs10 rfl r3_11

theorem r3_12 : r 3 12 = 6 := exact_plateau r3_11 cs11 (by decide)
private theorem cs12 : CapsSound [0, 1, 2, 2, 3, 4, 4, 4, 4, 5, 5, 6, 6] := capsSound_append cs11 rfl r3_12

theorem r3_13 : r 3 13 = 7 := exact_jump r3_12 (W := [0, 1, 3, 4, 9, 10, 12]) (by decide) rfl
private theorem cs13 : CapsSound [0, 1, 2, 2, 3, 4, 4, 4, 4, 5, 5, 6, 6, 7] := capsSound_append cs12 rfl r3_13

theorem r3_14 : r 3 14 = 8 := exact_jump r3_13 (W := [0, 1, 3, 4, 9, 10, 12, 13]) (by decide) rfl
private theorem cs14 : CapsSound [0, 1, 2, 2, 3, 4, 4, 4, 4, 5, 5, 6, 6, 7, 8] := capsSound_append cs13 rfl r3_14

theorem r3_15 : r 3 15 = 8 := exact_plateau r3_14 cs14 (by decide)
private theorem cs15 : CapsSound [0, 1, 2, 2, 3, 4, 4, 4, 4, 5, 5, 6, 6, 7, 8, 8] := capsSound_append cs14 rfl r3_15

theorem r3_16 : r 3 16 = 8 := exact_plateau r3_15 cs15 (by decide)
private theorem cs16 : CapsSound [0, 1, 2, 2, 3, 4, 4, 4, 4, 5, 5, 6, 6, 7, 8, 8, 8] := capsSound_append cs15 rfl r3_16

theorem r3_17 : r 3 17 = 8 := exact_plateau r3_16 cs16 (by decide)
private theorem cs17 : CapsSound [0, 1, 2, 2, 3, 4, 4, 4, 4, 5, 5, 6, 6, 7, 8, 8, 8, 8] := capsSound_append cs16 rfl r3_17

theorem r3_18 : r 3 18 = 8 := exact_plateau r3_17 cs17 (by decide)
private theorem cs18 : CapsSound [0, 1, 2, 2, 3, 4, 4, 4, 4, 5, 5, 6, 6, 7, 8, 8, 8, 8, 8] := capsSound_append cs17 rfl r3_18

theorem r3_19 : r 3 19 = 8 := exact_plateau r3_18 cs18 (by decide)
private theorem cs19 : CapsSound [0, 1, 2, 2, 3, 4, 4, 4, 4, 5, 5, 6, 6, 7, 8, 8, 8, 8, 8, 8] := capsSound_append cs18 rfl r3_19

theorem r3_20 : r 3 20 = 9 := exact_jump r3_19 (W := [0, 1, 5, 6, 8, 13, 14, 17, 19]) (by decide) rfl
private theorem cs20 : CapsSound [0, 1, 2, 2, 3, 4, 4, 4, 4, 5, 5, 6, 6, 7, 8, 8, 8, 8, 8, 8, 9] := capsSound_append cs19 rfl r3_20

theorem r3_21 : r 3 21 = 9 := exact_plateau r3_20 cs20 (by decide)
private theorem cs21 : CapsSound [0, 1, 2, 2, 3, 4, 4, 4, 4, 5, 5, 6, 6, 7, 8, 8, 8, 8, 8, 8, 9, 9] := capsSound_append cs20 rfl r3_21

theorem r3_22 : r 3 22 = 9 := exact_plateau r3_21 cs21 (by decide)
private theorem cs22 : CapsSound [0, 1, 2, 2, 3, 4, 4, 4, 4, 5, 5, 6, 6, 7, 8, 8, 8, 8, 8, 8, 9, 9, 9] := capsSound_append cs21 rfl r3_22

theorem r3_23 : r 3 23 = 9 := exact_plateau r3_22 cs22 (by decide)
private theorem cs23 : CapsSound [0, 1, 2, 2, 3, 4, 4, 4, 4, 5, 5, 6, 6, 7, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9] := capsSound_append cs22 rfl r3_23

theorem r3_24 : r 3 24 = 10 := exact_jump r3_23 (W := [0, 1, 4, 6, 10, 15, 17, 18, 22, 23]) (by decide) rfl
private theorem cs24 : CapsSound [0, 1, 2, 2, 3, 4, 4, 4, 4, 5, 5, 6, 6, 7, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 10] := capsSound_append cs23 rfl r3_24

theorem r3_25 : r 3 25 = 10 := exact_plateau r3_24 cs24 (by decide)
private theorem cs25 : CapsSound [0, 1, 2, 2, 3, 4, 4, 4, 4, 5, 5, 6, 6, 7, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 10, 10] := capsSound_append cs24 rfl r3_25

theorem r3_26 : r 3 26 = 11 := exact_jump r3_25 (W := [0, 1, 4, 6, 10, 15, 17, 18, 22, 23, 25]) (by decide) rfl
private theorem cs26 : CapsSound [0, 1, 2, 2, 3, 4, 4, 4, 4, 5, 5, 6, 6, 7, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 10, 10, 11] := capsSound_append cs25 rfl r3_26

theorem r3_27 : r 3 27 = 11 := exact_plateau r3_26 cs26 (by decide)
private theorem cs27 : CapsSound [0, 1, 2, 2, 3, 4, 4, 4, 4, 5, 5, 6, 6, 7, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 10, 10, 11, 11] := capsSound_append cs26 rfl r3_27

theorem r3_28 : r 3 28 = 11 := exact_plateau r3_27 cs27 (by decide)
private theorem cs28 : CapsSound [0, 1, 2, 2, 3, 4, 4, 4, 4, 5, 5, 6, 6, 7, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 10, 10, 11, 11, 11] := capsSound_append cs27 rfl r3_28

theorem r3_29 : r 3 29 = 11 := exact_plateau r3_28 cs28 (by decide)
private theorem cs29 : CapsSound [0, 1, 2, 2, 3, 4, 4, 4, 4, 5, 5, 6, 6, 7, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 10, 10, 11, 11, 11, 11] := capsSound_append cs28 rfl r3_29

theorem r3_30 : r 3 30 = 12 := exact_jump r3_29 (W := [0, 2, 3, 7, 8, 10, 19, 21, 22, 26, 27, 29]) (by decide) rfl
private theorem cs30 : CapsSound [0, 1, 2, 2, 3, 4, 4, 4, 4, 5, 5, 6, 6, 7, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 10, 10, 11, 11, 11, 11, 12] := capsSound_append cs29 rfl r3_30

theorem r3_31 : r 3 31 = 12 := exact_plateau r3_30 cs30 (by decide)
private theorem cs31 : CapsSound [0, 1, 2, 2, 3, 4, 4, 4, 4, 5, 5, 6, 6, 7, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 10, 10, 11, 11, 11, 11, 12, 12] := capsSound_append cs30 rfl r3_31

theorem r3_32 : r 3 32 = 13 := exact_jump r3_31 (W := [0, 1, 3, 7, 8, 10, 18, 21, 22, 25, 27, 30, 31]) (by decide) rfl
private theorem cs32 : CapsSound [0, 1, 2, 2, 3, 4, 4, 4, 4, 5, 5, 6, 6, 7, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 10, 10, 11, 11, 11, 11, 12, 12, 13] := capsSound_append cs31 rfl r3_32

theorem r3_33 : r 3 33 = 13 := exact_plateau r3_32 cs32 (by decide)
private theorem cs33 : CapsSound [0, 1, 2, 2, 3, 4, 4, 4, 4, 5, 5, 6, 6, 7, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 10, 10, 11, 11, 11, 11, 12, 12, 13, 13] := capsSound_append cs32 rfl r3_33

theorem r3_34 : r 3 34 = 13 := exact_plateau r3_33 cs33 (by decide)
private theorem cs34 : CapsSound [0, 1, 2, 2, 3, 4, 4, 4, 4, 5, 5, 6, 6, 7, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 10, 10, 11, 11, 11, 11, 12, 12, 13, 13, 13] := capsSound_append cs33 rfl r3_34

theorem r3_35 : r 3 35 = 13 := exact_plateau r3_34 cs34 (by decide)
private theorem cs35 : CapsSound [0, 1, 2, 2, 3, 4, 4, 4, 4, 5, 5, 6, 6, 7, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 10, 10, 11, 11, 11, 11, 12, 12, 13, 13, 13, 13] := capsSound_append cs34 rfl r3_35

theorem r3_36 : r 3 36 = 14 := exact_jump r3_35 (W := [0, 1, 3, 7, 8, 12, 20, 22, 25, 26, 29, 31, 34, 35]) (by decide) rfl
private theorem cs36 : CapsSound [0, 1, 2, 2, 3, 4, 4, 4, 4, 5, 5, 6, 6, 7, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 10, 10, 11, 11, 11, 11, 12, 12, 13, 13, 13, 13, 14] := capsSound_append cs35 rfl r3_36

theorem r3_37 : r 3 37 = 14 := exact_plateau r3_36 cs36 (by decide)
private theorem cs37 : CapsSound [0, 1, 2, 2, 3, 4, 4, 4, 4, 5, 5, 6, 6, 7, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 10, 10, 11, 11, 11, 11, 12, 12, 13, 13, 13, 13, 14, 14] := capsSound_append cs36 rfl r3_37

theorem r3_38 : r 3 38 = 14 := exact_plateau r3_37 cs37 (by decide)
private theorem cs38 : CapsSound [0, 1, 2, 2, 3, 4, 4, 4, 4, 5, 5, 6, 6, 7, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 10, 10, 11, 11, 11, 11, 12, 12, 13, 13, 13, 13, 14, 14, 14] := capsSound_append cs37 rfl r3_38

theorem r3_39 : r 3 39 = 14 := exact_plateau r3_38 cs38 (by decide)
private theorem cs39 : CapsSound [0, 1, 2, 2, 3, 4, 4, 4, 4, 5, 5, 6, 6, 7, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 10, 10, 11, 11, 11, 11, 12, 12, 13, 13, 13, 13, 14, 14, 14, 14] := capsSound_append cs38 rfl r3_39

theorem r3_40 : r 3 40 = 15 := exact_jump r3_39 (W := [0, 1, 3, 4, 9, 10, 12, 13, 27, 28, 30, 31, 36, 37, 39]) (by decide) rfl
private theorem cs40 : CapsSound [0, 1, 2, 2, 3, 4, 4, 4, 4, 5, 5, 6, 6, 7, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 10, 10, 11, 11, 11, 11, 12, 12, 13, 13, 13, 13, 14, 14, 14, 14, 15] := capsSound_append cs39 rfl r3_40

theorem r3_41 : r 3 41 = 16 := exact_jump r3_40 (W := [0, 1, 3, 4, 9, 10, 12, 13, 27, 28, 30, 31, 36, 37, 39, 40]) (by decide) rfl
private theorem cs41 : CapsSound [0, 1, 2, 2, 3, 4, 4, 4, 4, 5, 5, 6, 6, 7, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 10, 10, 11, 11, 11, 11, 12, 12, 13, 13, 13, 13, 14, 14, 14, 14, 15, 16] := capsSound_append cs40 rfl r3_41

theorem r3_42 : r 3 42 = 16 := exact_plateau r3_41 cs41 (by decide)
private theorem cs42 : CapsSound [0, 1, 2, 2, 3, 4, 4, 4, 4, 5, 5, 6, 6, 7, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 10, 10, 11, 11, 11, 11, 12, 12, 13, 13, 13, 13, 14, 14, 14, 14, 15, 16, 16] := capsSound_append cs41 rfl r3_42

theorem r3_43 : r 3 43 = 16 := exact_plateau r3_42 cs42 (by decide)
private theorem cs43 : CapsSound [0, 1, 2, 2, 3, 4, 4, 4, 4, 5, 5, 6, 6, 7, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 10, 10, 11, 11, 11, 11, 12, 12, 13, 13, 13, 13, 14, 14, 14, 14, 15, 16, 16, 16] := capsSound_append cs42 rfl r3_43

theorem r3_44 : r 3 44 = 16 := exact_plateau r3_43 cs43 (by decide)

/-- Exact A003002 lookup table for `0 ≤ N ≤ 44`. -/
def a003002 : List Nat :=
  [0, 1, 2, 2, 3, 4, 4, 4, 4, 5, 5, 6, 6, 7, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 10, 10, 11, 11, 11, 11, 12, 12, 13, 13, 13, 13, 14, 14, 14, 14, 15, 16, 16, 16, 16]

/-- **Master Theorem**: `Erdos142Patched.r 3 N = a003002[N]` for EVERY `0 ≤ N ≤ 44`. -/
theorem r3_table_0_to_44 (N : Nat) (hN : N ≤ 44) :
    r 3 N = a003002.getD N 0 := by
  have hcases :
      N = 0 ∨ N = 1 ∨ N = 2 ∨ N = 3 ∨ N = 4 ∨ N = 5 ∨ N = 6 ∨ N = 7 ∨ N = 8 ∨ N = 9 ∨ N = 10 ∨ N = 11 ∨ N = 12 ∨ N = 13 ∨ N = 14 ∨ N = 15 ∨ N = 16 ∨ N = 17 ∨ N = 18 ∨ N = 19 ∨ N = 20 ∨ N = 21 ∨ N = 22 ∨ N = 23 ∨ N = 24 ∨ N = 25 ∨ N = 26 ∨ N = 27 ∨ N = 28 ∨ N = 29 ∨ N = 30 ∨ N = 31 ∨ N = 32 ∨ N = 33 ∨ N = 34 ∨ N = 35 ∨ N = 36 ∨ N = 37 ∨ N = 38 ∨ N = 39 ∨ N = 40 ∨ N = 41 ∨ N = 42 ∨ N = 43 ∨ N = 44 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact r3_0
  · exact r3_1
  · exact r3_2
  · exact r3_3
  · exact r3_4
  · exact r3_5
  · exact r3_6
  · exact r3_7
  · exact r3_8
  · exact r3_9
  · exact r3_10
  · exact r3_11
  · exact r3_12
  · exact r3_13
  · exact r3_14
  · exact r3_15
  · exact r3_16
  · exact r3_17
  · exact r3_18
  · exact r3_19
  · exact r3_20
  · exact r3_21
  · exact r3_22
  · exact r3_23
  · exact r3_24
  · exact r3_25
  · exact r3_26
  · exact r3_27
  · exact r3_28
  · exact r3_29
  · exact r3_30
  · exact r3_31
  · exact r3_32
  · exact r3_33
  · exact r3_34
  · exact r3_35
  · exact r3_36
  · exact r3_37
  · exact r3_38
  · exact r3_39
  · exact r3_40
  · exact r3_41
  · exact r3_42
  · exact r3_43
  · exact r3_44

end MaxCardBitmask
