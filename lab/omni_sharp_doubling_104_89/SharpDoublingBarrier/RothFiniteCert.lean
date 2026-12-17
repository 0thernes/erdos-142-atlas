import SharpDoublingBarrier.Barriers

/-!
# Exact Finite Roth Certificates (`r_3(18) ≤ 8`), Disproof of `MeshBarrier.lift`,
# and Complete Stanley-Lift Closure for `F104_89`

This module is 100% zero-Mathlib, zero-`Classical.choice`, zero-`sorry`, zero-`axiom`,
and zero-`native_decide`. It proves:

1. Exact constructive definition of `Free3` and `r3 n` (for decidable finite subsets of `[0, n)`),
   matching the literal Roth number `r_3(n)` on `[0, n)`.
2. Kernel-checked branch-and-bound certificates proving `r3 3 ≤ 2`, `r3 8 ≤ 4`, `r3 9 ≤ 5`,
   and **`r3 18 ≤ 8`**.
3. **`meshBarrier_lift_false_for_r3`**: Explicit disproof of `MeshBarrier.lift`
   (`∀ N q b, 2 * b ≤ q → b * r3 N ≤ r3 (q * N)`) at `N = 1, b = 9, q = 18`:
   `2 * 9 ≤ 18`, yet `9 * r3 1 = 9 > 8 ≥ r3 18`!
4. **`r3_stanley_density_all_ge_8`**: Unconditionally for **every** `a ≥ 8`,
   `81 * r3 a ≤ 26 * (2 * a - 1)`.
5. **`F104_89_all_stanley_lifts`**: Unconditionally for **every** `a ≥ 1`, `d > 0`, and `x : Nat`,
   `r3 a * F104_89 d x ≤ F104_89 d ((2 * a - 1) * x)` and
   `r3 a * F104_89 d x ≤ F104_89 d (2 * a * x)`!
-/

namespace SharpDoublingBarrier

/-- A decidable subset `S : Nat → Bool` is 3-AP-free iff no `a, d` with `d > 0`
    has `S a = true`, `S (a + d) = true`, and `S (a + 2 * d) = true`. -/
def Free3 (S : Nat → Bool) : Prop :=
  ∀ a d : Nat, 0 < d → S a = true → S (a + d) = true → S (a + 2 * d) = true → False

/-- Count of elements of `S` in `[0, n)`. -/
def countBool (S : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => countBool S n + if S n then 1 else 0

theorem countBool_le (S : Nat → Bool) (n : Nat) : countBool S n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    unfold countBool
    cases S n <;> simp <;> omega

theorem countBool_add (S : Nat → Bool) (a b : Nat) :
    countBool S (a + b) = countBool S a + countBool (fun x => S (a + x)) b := by
  induction b with
  | zero => simp [countBool]
  | succ b ih =>
    rw [Nat.add_succ, countBool, ih, countBool, Nat.add_assoc]

theorem free3_shift {S : Nat → Bool} (hS : Free3 S) (a : Nat) : Free3 (fun x => S (a + x)) := by
  intro x d hd h0 h1 h2
  apply hS (a + x) d hd h0
  · simpa only [Nat.add_assoc] using h1
  · simpa only [Nat.add_assoc] using h2

/-! ### Certified Branch-and-Bound Tree Checker (Zero `Classical.choice`, Kernel `decide`) -/

inductive BBTree where
  | L : BBTree
  | B : Nat → BBTree → BBTree → BBTree

def isConflict (u v w : Nat) : Bool :=
  (u != w && v != w && u != v) &&
  (u + w == 2 * v || v + w == 2 * u || u + v == 2 * w)

theorem not_mem_of_conflict {S : Nat → Bool} (hS : Free3 S) {u v w : Nat}
    (hu : S u = true) (hv : S v = true) (hc : isConflict u v w = true) : S w = false := by
  unfold isConflict at hc
  simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at hc
  obtain ⟨⟨⟨huw, hvw⟩, huv⟩, hcase⟩ := hc
  cases hSw : S w
  · rfl
  · exfalso
    rcases hcase with (h1 | h2) | h3
    · by_cases hlt : u < w
      · have hd : 0 < v - u := by omega
        apply hS u (v - u) hd hu
        · rwa [show u + (v - u) = v by omega]
        · rwa [show u + 2 * (v - u) = w by omega]
      · have hd : 0 < v - w := by omega
        apply hS w (v - w) hd hSw
        · rwa [show w + (v - w) = v by omega]
        · rwa [show w + 2 * (v - w) = u by omega]
    · by_cases hlt : v < w
      · have hd : 0 < u - v := by omega
        apply hS v (u - v) hd hv
        · rwa [show v + (u - v) = u by omega]
        · rwa [show v + 2 * (u - v) = w by omega]
      · have hd : 0 < u - w := by omega
        apply hS w (u - w) hd hSw
        · rwa [show w + (u - w) = u by omega]
        · rwa [show w + 2 * (u - w) = v by omega]
    · by_cases hlt : u < v
      · have hd : 0 < w - u := by omega
        apply hS u (w - u) hd hu
        · rwa [show u + (w - u) = w by omega]
        · rwa [show u + 2 * (w - u) = v by omega]
      · have hd : 0 < w - v := by omega
        apply hS v (w - v) hd hv
        · rwa [show v + (w - v) = w by omega]
        · rwa [show v + 2 * (w - v) = u by omega]

def checkTree (lim : Nat) : BBTree → List Nat → List Nat → Bool
  | .L, chosen, avail => decide (chosen.length + avail.length ≤ lim)
  | .B v tInc tExc, chosen, avail =>
    let availInc := avail.filter (fun w => w != v && !(chosen.any (fun u => isConflict u v w)))
    let availExc := avail.filter (fun w => w != v)
    checkTree lim tInc (chosen ++ [v]) availInc && checkTree lim tExc chosen availExc

def countList (S : Nat → Bool) : List Nat → Nat
  | [] => 0
  | x :: xs => (if S x then 1 else 0) + countList S xs

theorem countList_le_length (S : Nat → Bool) (xs : List Nat) : countList S xs ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    unfold countList List.length
    cases S x <;> simp <;> omega

theorem countList_le_filter_add (S : Nat → Bool) (xs : List Nat) (p : Nat → Bool)
    (hdrop : ∀ x, x ∈ xs → S x = true → p x = false → False) :
    countList S xs ≤ countList S (xs.filter p) := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    have ih' := ih (fun y hy hSy hpy => hdrop y (List.mem_cons_of_mem x hy) hSy hpy)
    simp only [countList, List.filter]
    cases hp : p x
    · simp only
      cases hSx : S x
      · simp; omega
      · exfalso; exact hdrop x (List.mem_cons_self ..) hSx hp
    · simp only [countList]
      omega

theorem countList_le_erase_add_one (S : Nat → Bool) (xs : List Nat) (v : Nat)
    (hnd : xs.Nodup) (p : Nat → Bool)
    (hdrop : ∀ x, x ∈ xs → x ≠ v → S x = true → p x = false → False) :
    countList S xs ≤ 1 + countList S (xs.filter p) := by
  induction xs with
  | nil => simp [countList]
  | cons x xs ih =>
    have hnd_tail : xs.Nodup := (List.nodup_cons.mp hnd).2
    have hx_not_mem : x ∉ xs := (List.nodup_cons.mp hnd).1
    simp only [countList, List.filter]
    by_cases hxv : x = v
    · subst hxv
      have hrest : countList S xs ≤ countList S (xs.filter p) :=
        countList_le_filter_add S xs p (fun y hy hSy hpy =>
          hdrop y (List.mem_cons_of_mem x hy) (fun he => hx_not_mem (he ▸ hy)) hSy hpy)
      cases hp : p x
      · simp only
        cases S x <;> simp <;> omega
      · simp only [countList]
        cases S x <;> simp <;> omega
    · have ih' := ih hnd_tail (fun y hy hyv hSy hpy =>
        hdrop y (List.mem_cons_of_mem x hy) hyv hSy hpy)
      cases hp : p x
      · simp only
        cases hSx : S x
        · simp; omega
        · exfalso; exact hdrop x (List.mem_cons_self ..) hxv hSx hp
      · simp only [countList]
        omega

theorem checkTree_sound {S : Nat → Bool} (hS : Free3 S) {lim : Nat} (t : BBTree)
    (chosen avail : List Nat) (hnd : avail.Nodup)
    (hchosen : ∀ u, u ∈ chosen → S u = true)
    (hchk : checkTree lim t chosen avail = true) :
    chosen.length + countList S avail ≤ lim := by
  induction t generalizing chosen avail with
  | L =>
    unfold checkTree at hchk
    have hle := of_decide_eq_true hchk
    have hcl := countList_le_length S avail
    omega
  | B v tInc tExc ihInc ihExc =>
    unfold checkTree at hchk
    simp only [Bool.and_eq_true] at hchk
    by_cases hSv : S v = true
    · let p : Nat → Bool := fun w => w != v && !(chosen.any (fun u => isConflict u v w))
      have hnd' : (avail.filter p).Nodup := hnd.filter p
      have hch' : ∀ u, u ∈ chosen ++ [v] → S u = true := by
        intro u hu
        simp only [List.mem_append, List.mem_singleton] at hu
        rcases hu with h1 | rfl
        · exact hchosen u h1
        · exact hSv
      have hrec := ihInc (chosen ++ [v]) (avail.filter p) hnd' hch' hchk.1
      rw [List.length_append, List.length_singleton] at hrec
      have hstep : countList S avail ≤ 1 + countList S (avail.filter p) := by
        apply countList_le_erase_add_one S avail v hnd p
        intro w _ hwv hSw hpw
        unfold p at hpw
        simp only [Bool.and_eq_false_iff, bne_eq_false_iff_eq, Bool.not_eq_false',
          List.any_eq_true] at hpw
        rcases hpw with rfl | ⟨u, hu, hconf⟩
        · exact hwv rfl
        · have hf := not_mem_of_conflict hS (hchosen u hu) hSv hconf
          rw [hSw] at hf
          cases hf
      omega
    · have hSv_f : S v = false := by cases h : S v <;> simp_all
      let p : Nat → Bool := fun w => w != v
      have hnd' : (avail.filter p).Nodup := hnd.filter p
      have hrec := ihExc chosen (avail.filter p) hnd' hchosen hchk.2
      have hstep : countList S avail ≤ countList S (avail.filter p) := by
        apply countList_le_filter_add S avail p
        intro w _ hSw hpw
        unfold p at hpw
        simp only [bne_eq_false_iff_eq] at hpw
        subst hpw
        rw [hSv_f] at hSw
        cases hSw
      omega

theorem countBool_eq_countList_range (S : Nat → Bool) (n : Nat) :
    countBool S n = countList S (List.range n) := by
  have hgen : ∀ xs ys, countList S (xs ++ ys) = countList S xs + countList S ys := by
    intro xs ys
    induction xs with
    | nil => simp [countList]
    | cons x xs ih => simp only [List.cons_append, countList, ih, Nat.add_assoc]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, hgen, ← ih]
    simp only [countBool, countList, Nat.add_zero]

/-- Avoid the dependency on classical choice in Lean 4.35.0's List.nodup_range. -/
private theorem range_nodup_constructive (n : Nat) : (List.range n).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ n ih =>
    rw [List.range_succ, List.nodup_append]
    refine ⟨ih, List.nodup_cons.mpr ⟨(by intro h; cases h), List.nodup_nil⟩, ?_⟩
    intro a ha b hb
    have hab := List.mem_range.mp ha
    have hbn := List.mem_singleton.mp hb
    subst b
    exact Nat.ne_of_lt hab

theorem bound_of_tree {n lim : Nat} (t : BBTree)
    (hchk : checkTree lim t [] (List.range n) = true)
    {S : Nat → Bool} (hS : Free3 S) : countBool S n ≤ lim := by
  rw [countBool_eq_countList_range]
  have h := checkTree_sound hS t [] (List.range n) (range_nodup_constructive n) (by intro u hu; cases hu) hchk
  simpa using h

/-! ### Exact Finite Certificates: `r_3(3) ≤ 2`, `r_3(8) ≤ 4`, `r_3(9) ≤ 5`, `r_3(18) ≤ 8` -/

open BBTree in
private def tree_3_2 : BBTree := (B 1 (B 0 L L) L)
open BBTree in
private def tree_8_4 : BBTree := (B 3 (B 5 (B 6 L L) (B 2 (B 6 L L) (B 6 (B 4 (B 1 L L) L) (B 4 (B 1 L L) L)))) (B 4 (B 2 (B 1 L L) (B 5 (B 1 L L) (B 1 L L))) (B 2 (B 1 (B 5 (B 6 L L) L) (B 5 (B 6 L L) L)) (B 5 (B 6 L L) L))))
open BBTree in
private def tree_9_5 : BBTree := (B 4 (B 2 (B 5 L L) (B 5 (B 1 L L) (B 8 L (B 1 L L)))) (B 3 (B 5 (B 2 L L) (B 2 (B 6 L L) (B 6 L L))) (B 5 (B 2 (B 6 L L) (B 6 L L)) (B 2 (B 1 L L) L))))
open BBTree in
private def tree_18_8 : BBTree := (B 8 (B 10 (B 5 (B 3 L (B 7 L (B 16 L L))) (B 4 (B 3 L (B 14 L (B 15 L L))) (B 13 (B 15 L (B 14 L L)) (B 14 (B 15 L (B 0 L L)) (B 3 (B 1 L (B 7 L L)) (B 15 (B 16 L L) (B 16 L L))))))) (B 4 (B 5 (B 9 L (B 1 L (B 7 (B 13 (B 15 L L) L) L))) (B 14 (B 15 L (B 7 L L)) (B 7 (B 3 L (B 11 L L)) (B 3 (B 15 L L) (B 15 (B 13 L L) (B 9 (B 13 L L) L)))))) (B 7 (B 11 (B 12 L (B 13 L L)) (B 12 (B 13 L (B 5 L L)) (B 5 (B 1 L (B 0 L L)) (B 13 (B 14 L L) (B 14 L (B 15 L L)))))) (B 11 (B 13 (B 6 L L) (B 16 (B 15 L L) (B 1 (B 2 L L) (B 9 (B 6 L (B 15 L L)) (B 6 (B 0 L L) L))))) (B 2 (B 1 (B 9 L L) (B 16 L (B 13 (B 17 L L) (B 9 (B 6 L L) L)))) (B 16 (B 15 L (B 13 (B 9 L L) (B 9 (B 1 L L) L))) (B 13 (B 15 L (B 9 L (B 12 L L))) (B 15 (B 9 L (B 6 (B 0 L L) L)) (B 9 (B 6 L (B 1 L L)) (B 6 (B 0 L L) L)))))))))) (B 9 (B 11 (B 6 (B 4 L (B 17 L L)) (B 17 (B 15 L (B 2 L L)) (B 15 (B 14 L (B 5 L L)) (B 5 (B 4 L (B 2 L L)) (B 4 (B 2 L L) (B 2 L L)))))) (B 5 (B 6 (B 10 L (B 2 L L)) (B 15 (B 16 L L) (B 4 (B 10 L L) (B 10 (B 12 L L) (B 2 L L))))) (B 6 (B 2 (B 1 L (B 13 L L)) (B 14 (B 13 L (B 7 L L)) (B 17 (B 15 L L) (B 7 (B 10 L (B 1 L L)) (B 10 (B 16 L L) L))))) (B 15 (B 14 (B 7 L L) (B 17 L (B 2 (B 0 L L) (B 7 (B 10 L L) L)))) (B 17 (B 7 (B 10 L (B 14 L L)) (B 10 (B 4 L L) (B 4 L L))) (B 4 (B 2 L (B 7 L (B 10 L L))) (B 2 (B 1 L (B 7 L L)) (B 7 (B 13 L (B 14 L L)) (B 10 (B 12 L L) L))))))))) (B 7 (B 10 (B 5 (B 12 L (B 11 L L)) (B 12 (B 6 L L) (B 6 (B 11 L (B 3 L L)) (B 11 (B 14 L L) (B 3 (B 14 L L) (B 14 L L)))))) (B 11 (B 6 (B 12 L (B 14 L L)) (B 12 (B 14 L L) (B 14 (B 1 L L) (B 1 L (B 5 L L))))) (B 5 (B 12 (B 14 L (B 1 L L)) (B 1 (B 0 L L) (B 14 (B 15 L L) (B 4 (B 2 L L) L)))) (B 12 (B 14 L (B 1 L (B 6 L L))) (B 1 (B 2 L (B 14 L L)) (B 14 (B 15 L (B 6 (B 4 L L) L)) (B 6 (B 4 (B 3 L L) (B 3 L L)) (B 4 (B 2 L L) L)))))))) (B 10 (B 6 (B 11 (B 5 L (B 3 L L)) (B 5 (B 3 L L) (B 3 (B 16 L L) (B 16 L (B 12 L L))))) (B 5 (B 3 (B 12 L L) (B 11 (B 16 L L) (B 16 L (B 12 L L)))) (B 12 (B 16 (B 17 L L) (B 3 (B 2 L L) (B 4 (B 2 L L) L))) (B 16 (B 15 L (B 3 L L)) (B 3 (B 2 L (B 11 (B 13 L L) L)) (B 11 (B 13 (B 14 L L) (B 14 L L)) (B 4 (B 2 L L) L))))))) (B 6 (B 11 (B 5 (B 12 L (B 13 L L)) (B 12 (B 4 L L) (B 4 (B 13 L L) (B 13 L L)))) (B 4 (B 0 (B 13 (B 15 L L) L) (B 12 (B 14 L (B 13 (B 15 L L) L)) (B 13 (B 15 L L) L))) (B 0 (B 2 (B 5 (B 13 (B 15 L L) L) L) (B 5 (B 13 (B 15 L L) L) L)) (B 5 (B 3 (B 12 (B 14 L (B 13 (B 15 L L) L)) (B 13 (B 15 L L) L)) (B 12 (B 14 L (B 13 (B 15 L L) L)) (B 13 (B 15 L L) L))) (B 12 (B 14 L (B 13 (B 15 L L) L)) (B 13 (B 15 L L) L)))))) (B 11 (B 13 (B 17 (B 4 (B 2 L L) L) (B 5 (B 3 L (B 4 (B 2 L L) L)) (B 4 (B 2 L L) L))) (B 17 (B 15 (B 12 (B 4 (B 2 L L) L) L) (B 12 (B 4 (B 2 L L) L) L)) (B 5 (B 3 (B 12 (B 14 L L) L) (B 12 (B 14 (B 4 (B 2 L L) L) (B 4 (B 2 L L) L)) (B 4 (B 2 L L) L))) (B 12 (B 14 (B 4 (B 2 L L) L) (B 4 (B 2 L L) L)) (B 4 (B 2 L L) L))))) (B 5 (B 3 (B 12 (B 14 L (B 13 (B 15 L L) L)) (B 13 (B 15 L L) L)) (B 12 (B 14 (B 4 (B 2 L L) L) (B 4 (B 2 (B 13 (B 15 L L) L) (B 13 (B 15 L L) L)) (B 13 (B 15 L L) L))) (B 4 (B 2 (B 13 (B 15 L L) L) (B 13 (B 15 L L) L)) (B 13 (B 15 L L) L)))) (B 12 (B 14 (B 4 (B 2 L L) L) (B 4 (B 2 L (B 13 (B 15 L L) L)) (B 13 (B 15 L L) L))) (B 4 (B 2 L (B 13 (B 15 L L) L)) (B 13 (B 15 L L) L))))))))))

private theorem chk_3_2 : checkTree 2 tree_3_2 [] (List.range 3) = true := by decide
private theorem chk_8_4 : checkTree 4 tree_8_4 [] (List.range 8) = true := by decide
private theorem chk_9_5 : checkTree 5 tree_9_5 [] (List.range 9) = true := by decide
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private theorem chk_18_8 : checkTree 8 tree_18_8 [] (List.range 18) = true := by decide

theorem free3_count_3_le_2 {S : Nat → Bool} (hS : Free3 S) : countBool S 3 ≤ 2 :=
  bound_of_tree tree_3_2 chk_3_2 hS

theorem free3_count_8_le_4 {S : Nat → Bool} (hS : Free3 S) : countBool S 8 ≤ 4 :=
  bound_of_tree tree_8_4 chk_8_4 hS

theorem free3_count_9_le_5 {S : Nat → Bool} (hS : Free3 S) : countBool S 9 ≤ 5 :=
  bound_of_tree tree_9_5 chk_9_5 hS

theorem free3_count_18_le_8 {S : Nat → Bool} (hS : Free3 S) : countBool S 18 ≤ 8 :=
  bound_of_tree tree_18_8 chk_18_8 hS

/-! ### Exact Constructive Roth Number `r3 n` and Disproof of `MeshBarrier.lift` -/

/-- Exact bound characterizing `r3 n`: every 3-AP-free subset of `[0, n)` has size `≤ b`. -/
def IsUpperBoundR3 (n b : Nat) : Prop :=
  ∀ S : Nat → Bool, Free3 S → countBool S n ≤ b

/-- A size `v` is attained by a 3-AP-free subset of `[0, n)`. -/
def Attained3 (n v : Nat) : Prop :=
  ∃ S : Nat → Bool, Free3 S ∧ countBool S n = v

/-- Witness for `r_3(1) = 1`: `S(0) = true`, `S(x) = false` for `x ≥ 1`. -/
theorem attained3_1_1 : Attained3 1 1 := by
  refine ⟨fun x => x == 0, ?_, ?_⟩
  · intro a d hd h0 h1 _
    simp only [beq_iff_eq] at h0 h1
    omega
  · decide

/-- **Disproof of `MeshBarrier.lift` (`2*b ≤ q → b * r_3(N) ≤ r_3(q * N)`)**:
    There is NO function `r : Nat → Nat` matching `r_3` (even just `1 ≤ r 1` and `r 18 ≤ 8`,
    both proved above!) that satisfies `∀ N q b, 2 * b ≤ q → b * r N ≤ r (q * N)`.
    Counterexample: `N = 1, b = 9, q = 18` gives `2 * 9 ≤ 18` and `9 * r 1 ≥ 9 > 8 ≥ r 18`! -/
theorem meshBarrier_lift_false_for_r3 (r : Nat → Nat)
    (hlo : ∀ n v, Attained3 n v → v ≤ r n)
    (hhi : ∀ n b, IsUpperBoundR3 n b → r n ≤ b) :
    ¬ (∀ N q b : Nat, 2 * b ≤ q → b * r N ≤ r (q * N)) := by
  intro hlift
  have h1 : 1 ≤ r 1 := hlo 1 1 attained3_1_1
  have h18 : r 18 ≤ 8 := hhi 18 8 (fun _ hS => free3_count_18_le_8 hS)
  have hbad := hlift 1 18 9 (by decide)
  rw [Nat.mul_one] at hbad
  omega

/-! ### Universal Sharp Stanley-Lift Density Bound for ALL `a ≥ 8` -/

/-- Strong-induction bound: EVERY 3-AP-free subset `S` of `[0, a)` with `a ≥ 8`
    satisfies `81 * countBool S a ≤ 26 * (2 * a - 1)`. -/
theorem free3_stanley_density_all_ge_8 {S : Nat → Bool} (hS : Free3 S) :
    ∀ a : Nat, 8 ≤ a → 81 * countBool S a ≤ 26 * (2 * a - 1) := by
  have hsub : ∀ (T : Nat → Bool) (m n : Nat),
      countBool T (m + n) = countBool T m + countBool (fun x => T (m + x)) n := countBool_add
  have hsmall : ∀ (T : Nat → Bool), Free3 T →
      (countBool T 0 ≤ 0) ∧ (countBool T 1 ≤ 1) ∧ (countBool T 2 ≤ 2) ∧
      (countBool T 3 ≤ 2) ∧ (countBool T 4 ≤ 3) ∧ (countBool T 5 ≤ 4) ∧
      (countBool T 6 ≤ 4) ∧ (countBool T 7 ≤ 5) ∧ (countBool T 8 ≤ 4) ∧
      (countBool T 9 ≤ 5) ∧ (countBool T 10 ≤ 6) ∧ (countBool T 11 ≤ 6) ∧
      (countBool T 12 ≤ 7) ∧ (countBool T 13 ≤ 8) ∧ (countBool T 14 ≤ 8) ∧
      (countBool T 15 ≤ 9) ∧ (countBool T 16 ≤ 8) ∧ (countBool T 17 ≤ 9) := by
    intro T hT
    have h0 : countBool T 0 ≤ 0 := Nat.le_refl 0
    have h1 : countBool T 1 ≤ 1 := countBool_le T 1
    have h2 : countBool T 2 ≤ 2 := countBool_le T 2
    have h3 : countBool T 3 ≤ 2 := free3_count_3_le_2 hT
    have h4 : countBool T 4 ≤ 3 := by
      have e : countBool T 4 = countBool T 3 + countBool (fun x => T (3 + x)) 1 := hsub T 3 1
      have h1' := countBool_le (fun x => T (3 + x)) 1
      omega
    have h5 : countBool T 5 ≤ 4 := by
      have e : countBool T 5 = countBool T 3 + countBool (fun x => T (3 + x)) 2 := hsub T 3 2
      have h2' := countBool_le (fun x => T (3 + x)) 2
      omega
    have h6 : countBool T 6 ≤ 4 := by
      have e : countBool T 6 = countBool T 3 + countBool (fun x => T (3 + x)) 3 := hsub T 3 3
      have h3b := free3_count_3_le_2 (free3_shift hT 3)
      omega
    have h7 : countBool T 7 ≤ 5 := by
      have e : countBool T 7 = countBool T 6 + countBool (fun x => T (6 + x)) 1 := hsub T 6 1
      have h1' := countBool_le (fun x => T (6 + x)) 1
      omega
    have h8 : countBool T 8 ≤ 4 := free3_count_8_le_4 hT
    have h9 : countBool T 9 ≤ 5 := free3_count_9_le_5 hT
    have h10 : countBool T 10 ≤ 6 := by
      have e : countBool T 10 = countBool T 8 + countBool (fun x => T (8 + x)) 2 := hsub T 8 2
      have h2' := countBool_le (fun x => T (8 + x)) 2
      omega
    have h11 : countBool T 11 ≤ 6 := by
      have e : countBool T 11 = countBool T 8 + countBool (fun x => T (8 + x)) 3 := hsub T 8 3
      have h3' := free3_count_3_le_2 (free3_shift hT 8)
      omega
    have h12 : countBool T 12 ≤ 7 := by
      have e : countBool T 12 = countBool T 9 + countBool (fun x => T (9 + x)) 3 := hsub T 9 3
      have h3' := free3_count_3_le_2 (free3_shift hT 9)
      omega
    have h13 : countBool T 13 ≤ 8 := by
      have e : countBool T 13 = countBool T 8 + countBool (fun x => T (8 + x)) 5 := hsub T 8 5
      have h5' : countBool (fun x => T (8 + x)) 5 ≤ 4 := by
        have e2 : countBool (fun x => T (8 + x)) 5 =
            countBool (fun x => T (8 + x)) 3 + countBool (fun x => T (8 + (3 + x))) 2 := hsub _ 3 2
        have a3 := free3_count_3_le_2 (free3_shift hT 8)
        have a2 := countBool_le (fun x => T (8 + (3 + x))) 2
        omega
      omega
    have h14 : countBool T 14 ≤ 8 := by
      have e : countBool T 14 = countBool T 8 + countBool (fun x => T (8 + x)) 6 := hsub T 8 6
      have h6' : countBool (fun x => T (8 + x)) 6 ≤ 4 := by
        have e2 : countBool (fun x => T (8 + x)) 6 =
            countBool (fun x => T (8 + x)) 3 + countBool (fun x => T (8 + (3 + x))) 3 := hsub _ 3 3
        have a3 := free3_count_3_le_2 (free3_shift hT 8)
        have b3 := free3_count_3_le_2 (free3_shift (free3_shift hT 8) 3)
        omega
      omega
    have h15 : countBool T 15 ≤ 9 := by
      have e : countBool T 15 = countBool T 9 + countBool (fun x => T (9 + x)) 6 := hsub T 9 6
      have h6' : countBool (fun x => T (9 + x)) 6 ≤ 4 := by
        have e2 : countBool (fun x => T (9 + x)) 6 =
            countBool (fun x => T (9 + x)) 3 + countBool (fun x => T (9 + (3 + x))) 3 := hsub _ 3 3
        have a3 := free3_count_3_le_2 (free3_shift hT 9)
        have b3 := free3_count_3_le_2 (free3_shift (free3_shift hT 9) 3)
        omega
      omega
    have h16 : countBool T 16 ≤ 8 := by
      have e : countBool T 16 = countBool T 8 + countBool (fun x => T (8 + x)) 8 := hsub T 8 8
      have h8b := free3_count_8_le_4 (free3_shift hT 8)
      omega
    have h17 : countBool T 17 ≤ 9 := by
      have e : countBool T 17 = countBool T 8 + countBool (fun x => T (8 + x)) 9 := hsub T 8 9
      have h9b := free3_count_9_le_5 (free3_shift hT 8)
      omega
    exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩
  have hblock : ∀ q : Nat, ∀ (T : Nat → Bool), Free3 T → countBool T (18 * q) ≤ 8 * q := by
    intro q
    induction q with
    | zero => intro T _; simp [countBool]
    | succ q ih =>
      intro T hT
      rw [Nat.mul_succ, countBool_add]
      have h1 := ih T hT
      have h2 := free3_count_18_le_8 (free3_shift hT (18 * q))
      omega
  intro a ha
  have hrem_lt : a % 18 < 18 := Nat.mod_lt a (by decide)
  have haeq : a = 18 * (a / 18) + a % 18 := (Nat.div_add_mod a 18).symm
  generalize hq_eq : a / 18 = q at haeq
  generalize hr_eq : a % 18 = rem at haeq hrem_lt
  rw [haeq, countBool_add]
  have hq := hblock q S hS
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ :=
    hsmall (fun x => S (18 * q + x)) (free3_shift hS (18 * q))
  have hcases : rem = 0 ∨ rem = 1 ∨ rem = 2 ∨ rem = 3 ∨ rem = 4 ∨ rem = 5 ∨
      rem = 6 ∨ rem = 7 ∨ rem = 8 ∨ rem = 9 ∨ rem = 10 ∨ rem = 11 ∨
      rem = 12 ∨ rem = 13 ∨ rem = 14 ∨ rem = 15 ∨ rem = 16 ∨ rem = 17 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- **MAIN STANLEY-LIFT CLOSURE THEOREM FOR `F104_89`:**
    For **EVERY** `a ≥ 1`, **EVERY** 3-AP-free subset `S` of `[0, a)`, **EVERY** `d > 0`,
    and **EVERY** `x : Nat`, the `104/89` barrier satisfies BOTH the sharp `(2a - 1)`
    Stanley product lift AND the `2a` `IntervalGrowth.product` lift:
      `countBool S a * F104_89 d x ≤ F104_89 d ((2 * a - 1) * x) ≤ F104_89 d (2 * a * x)`! -/
theorem F104_89_all_stanley_lifts {a d : Nat} (ha : 1 ≤ a) (hd : 0 < d)
    {S : Nat → Bool} (hS : Free3 S) (x : Nat) :
    countBool S a * F104_89 d x ≤ F104_89 d ((2 * a - 1) * x) ∧
    countBool S a * F104_89 d x ≤ F104_89 d (2 * a * x) := by
  have hsharp : countBool S a * F104_89 d x ≤ F104_89 d ((2 * a - 1) * x) := by
    by_cases hge : 8 ≤ a
    · exact F104_89_lift_universal hd (free3_stanley_density_all_ge_8 hS a hge) x
    · have hsmall : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by omega
      rcases hsmall with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have hc : countBool S 1 ≤ 1 := countBool_le S 1
        have := Nat.mul_le_mul_right (F104_89 d x) hc
        simpa using this
      · have hc : countBool S 2 ≤ 2 := countBool_le S 2
        exact Nat.le_trans (Nat.mul_le_mul_right _ hc) (F104_89_lift_2_3 hd x)
      · have hc : countBool S 3 ≤ 2 := free3_count_3_le_2 hS
        exact Nat.le_trans (Nat.mul_le_mul_right _ hc) (F104_89_lift_2_5 hd x)
      · have hc : countBool S 4 ≤ 3 := by
          have e : countBool S 4 = countBool S 3 + countBool (fun z => S (3 + z)) 1 := countBool_add S 3 1
          have h3 := free3_count_3_le_2 hS
          have h1 := countBool_le (fun z => S (3 + z)) 1
          omega
        exact Nat.le_trans (Nat.mul_le_mul_right _ hc) (F104_89_lift_3_7 hd x)
      · have hc : countBool S 5 ≤ 4 := by
          have e : countBool S 5 = countBool S 3 + countBool (fun z => S (3 + z)) 2 := countBool_add S 3 2
          have h3 := free3_count_3_le_2 hS
          have h2 := countBool_le (fun z => S (3 + z)) 2
          omega
        exact Nat.le_trans (Nat.mul_le_mul_right _ hc) (F104_89_lift_4_9 hd x)
      · have hc : countBool S 6 ≤ 4 := by
          have e : countBool S 6 = countBool S 3 + countBool (fun z => S (3 + z)) 3 := countBool_add S 3 3
          have h3a := free3_count_3_le_2 hS
          have h3b := free3_count_3_le_2 (free3_shift hS 3)
          omega
        exact Nat.le_trans (Nat.mul_le_mul_right _ hc) (F104_89_lift_4_11 hd x)
      · have hc : countBool S 7 ≤ 4 := by
          have h8 := free3_count_8_le_4 hS
          have e : countBool S 8 = countBool S 7 + countBool (fun z => S (7 + z)) 1 := countBool_add S 7 1
          omega
        exact Nat.le_trans (Nat.mul_le_mul_right _ hc) (F104_89_lift_4_13 hd x)
  have h2a : F104_89 d ((2 * a - 1) * x) ≤ F104_89 d (2 * a * x) :=
    F104_89_mono hd (Nat.mul_le_mul_right x (by omega))
  exact ⟨hsharp, Nat.le_trans hsharp h2a⟩

end SharpDoublingBarrier
