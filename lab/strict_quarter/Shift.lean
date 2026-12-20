import Burst
set_option autoImplicit false

namespace Strict
open Uniform

variable {m a b x y : Nat} {S B : List Nat} {rev : Bool} {A : Nat → Prop}

/-- Reflection is about the centre of the integer interval [0,18m). -/
def orient (m : Nat) (B : List Nat) (rev : Bool) : List Nat :=
  if rev then B.map (fun u => 18*m - 1 - u) else B

theorem orient_good (hB : Good B (18*m)) (rev : Bool) :
    Good (orient m B rev) (18*m) := by
  cases rev
  · exact hB
  change Good (B.map (fun u => 18*m - 1 - u)) (18*m)
  refine ⟨?_, ?_, ?_⟩
  · rw [List.Nodup, List.pairwise_map]
    exact hB.1.imp_of_mem (by
      intro u v hu hv ne
      have := hB.2.1 u hu
      have := hB.2.1 v hv
      omega)
  · intro x hx
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
    have := hB.2.1 u hu
    omega
  · intro x hx y hy z hz xy yz e
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hz
    have := hB.2.1 u hu
    have := hB.2.1 v hv
    have := hB.2.1 w hw
    exact hB.2.2 w hw v hv u hu (by omega) (by omega) (by omega)

def P (m : Nat) (B : List Nat) (rev : Bool) (t : Nat) : Nat :=
  ((orient m B rev).filter (fun u => decide (u < t))).length

theorem P_zero (m : Nat) (B : List Nat) (rev : Bool) :
    P m B rev 0 = 0 := by simp [P]

theorem P_end (hB : Good B (18*m)) (rev : Bool) :
    P m B rev (18*m) = B.length := by
  unfold P
  rw [List.filter_eq_self.mpr (fun u hu => decide_eq_true ((orient_good hB rev).2.1 u hu))]
  cases rev <;> simp [orient]

private def slice (T : List Nat) (a b : Nat) : List Nat :=
  T.filter (fun u => decide (a ≤ u ∧ u < b))

private theorem mem_slice {u : Nat} {T : List Nat} :
    u ∈ slice T a b ↔ u ∈ T ∧ a ≤ u ∧ u < b := by simp [slice]

private theorem split_length (T : List Nat) (hab : a ≤ b) :
    (T.filter (fun u => decide (u < a))).length + (slice T a b).length =
      (T.filter (fun u => decide (u < b))).length := by
  unfold slice
  induction T with
  | nil => rfl
  | cons u T ih =>
    simp at ih
    by_cases h : u < a
    · have h' : u < b := by omega
      have h'' : ¬ a ≤ u := by omega
      simp [h,h',h''] <;> omega
    · have h' : a ≤ u := by omega
      by_cases h'' : u < b <;> simp [h,h',h''] <;> omega

private theorem slice_length (m : Nat) (B : List Nat) (rev : Bool) (hab : a ≤ b) :
    (slice (orient m B rev) a b).length = P m B rev b - P m B rev a := by
  unfold P
  have := split_length (orient m B rev) hab
  omega

theorem P_mono (m : Nat) (B : List Nat) (rev : Bool) (hab : a ≤ b) :
    P m B rev a ≤ P m B rev b := by
  unfold P
  have := split_length (orient m B rev) hab
  omega

theorem P_upper (hB : Good B (18*m)) (rev : Bool) (a b : Nat) :
    P m B rev b ≤ P m B rev a + r (b-a) := by
  by_cases hab : a ≤ b
  · let T := (orient m B rev).filter (fun u => decide (u < b))
    have hg := orient_good hB rev
    have ht : Good T (a + (b-a)) := by
      rw [Nat.add_sub_of_le hab]
      refine ⟨hg.1.sublist List.filter_sublist, ?_, ?_⟩
      · exact fun _ hu => of_decide_eq_true (List.mem_filter.mp hu).2
      · intro u hu v hv w hw
        exact hg.2.2 u (List.mem_filter.mp hu).1 v (List.mem_filter.mp hv).1
          w (List.mem_filter.mp hw).1
    apply Nat.le_trans (cut a (b-a) T ht).2
    apply Nat.add_le_add_right
    unfold T P
    rw [List.filter_filter]
    apply (hg.1.sublist List.filter_sublist).length_le_of_subset
    intro u hu
    simp only [List.mem_filter, Bool.and_eq_true] at hu
    exact List.mem_filter.mpr ⟨hu.1, hu.2.1⟩
  · have := P_mono m B rev (show b ≤ a by omega)
    omega

theorem P_reflect (hB : Good B (18*m)) (hb : b ≤ 18*m) :
    P m B true b + P m B false (18*m-b) = B.length := by
  simp only [P, orient, ↓reduceIte, Bool.false_eq_true, List.filter_map, List.length_map]
  have h := hB.2.1
  clear hB
  induction B with
  | nil => rfl
  | cons u B ih =>
    have hu := h u (by simp)
    have e := ih (fun v hv => h v (by simp [hv]))
    by_cases h₁ : u < 18*m-b
    · have h₂ : ¬ 18*m - 1 - u < b := by omega
      simp [Function.comp_def,h₁,h₂] at e ⊢
      omega
    · have h₂ : 18*m - 1 - u < b := by omega
      simp [Function.comp_def,h₁,h₂] at e ⊢
      omega

theorem P_reverse (hB : Good B (18*m)) (hab : a ≤ b) (hb : b ≤ 18*m) :
    P m B true b - P m B true a =
      P m B false (18*m-a) - P m B false (18*m-b) := by
  have := P_reflect hB hb
  have := P_reflect hB (show a ≤ 18*m by omega)
  omega

/- The two slices can be shortened independently at their right ends. -/
private def pieces (m : Nat) (T : List Nat) (a x y : Nat) : List Nat :=
  slice T a (a+x) ++ slice T (a+4*m) (a+4*m+y)

private theorem mem_pieces {T : List Nat} {u : Nat} :
    u ∈ pieces m T a x y ↔
      u ∈ T ∧ ((a ≤ u ∧ u < a+x) ∨ (a+4*m ≤ u ∧ u < a+4*m+y)) := by
  rw [pieces, List.mem_append, mem_slice, mem_slice, and_or_left]

private theorem pieces_nodup {T : List Nat} (ht : T.Nodup) (hx : x ≤ m) (a y : Nat) :
    (pieces m T a x y).Nodup := by
  rw [pieces, List.Nodup, List.pairwise_append]
  refine ⟨ht.sublist (List.filter_sublist ..), ht.sublist (List.filter_sublist ..), ?_⟩
  intro u hu v hv
  have := (mem_slice.mp hu).2
  have := (mem_slice.mp hv).2
  omega

private def partialBlock (m : Nat) (S B : List Nat) (rev : Bool) (a x y : Nat) : List Nat :=
  joinBlock S ((pieces m (orient m B rev) a x y).map (fun u => u-a)) m

private theorem partial_good (hS : Good S m) (hB : Good B (18*m)) (rev : Bool) (a : Nat)
    (hx : x ≤ m) (hy : y ≤ 5*m) : Good (partialBlock m S B rev a x y) (11*m) := by
  let T := pieces m (orient m B rev) a x y
  let U := T.map (fun u => u-a)
  have hg := orient_good hB rev
  have hm : Burst.mask m U = U := by
    apply List.filter_eq_self.mpr
    intro v hv
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
    have := (mem_pieces.mp hu).2
    exact decide_eq_true (by omega)
  have gu : Good U (9*m) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [List.Nodup, show U = T.map (fun u => u-a) from rfl, List.pairwise_map]
      exact (pieces_nodup hg.1 hx a y).imp_of_mem (by
        intro u v hu hv ne
        have := (mem_pieces.mp hu).2
        have := (mem_pieces.mp hv).2
        omega)
    · intro v hv
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
      have := (mem_pieces.mp hu).2
      omega
    · intro i hi j hj k hk ij jk e
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hi
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hj
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hk
      obtain ⟨hu,lu⟩ := mem_pieces.mp hu
      obtain ⟨hv,lv⟩ := mem_pieces.mp hv
      obtain ⟨hw,lw⟩ := mem_pieces.mp hw
      exact hg.2.2 u hu v hv w hw (by omega) (by omega) (by omega)
  have g := Burst.good hS gu
  rw [Burst.add, hm] at g
  exact g

private theorem partial_length (m : Nat) (S B : List Nat) (rev : Bool) (a x y : Nat) :
    (partialBlock m S B rev a x y).length =
      S.length + (P m B rev (a+x) - P m B rev a) +
        (P m B rev (a+4*m+y) - P m B rev (a+4*m)) := by
  simp only [partialBlock, joinBlock, List.length_append, List.length_map, pieces,
    slice_length m B rev (Nat.le_add_right a x),
    slice_length m B rev (Nat.le_add_right (a+4*m) y), Nat.add_assoc S.length]

/-- Copy the two half-open windows [a,a+m) and [a+4m,a+9m) to start at 2m and 6m. -/
def combined (m : Nat) (S B : List Nat) (rev : Bool) (a : Nat) : List Nat :=
  partialBlock m S B rev a m (5*m)

theorem combined_good (hS : Good S m) (hB : Good B (18*m)) (rev : Bool) (a : Nat) :
    Good (combined m S B rev a) (11*m) :=
  partial_good hS hB rev a (Nat.le_refl _) (Nat.le_refl _)

theorem combined_subset (m : Nat) (S B : List Nat) (rev : Bool) (a : Nat) :
    S ⊆ combined m S B rev a :=
  fun _ hu => List.mem_append.mpr (.inl hu)

theorem combined_length (m : Nat) (S B : List Nat) (rev : Bool) (a : Nat) :
    (combined m S B rev a).length =
      S.length + (P m B rev (a+m) - P m B rev a) +
        (P m B rev (a+9*m) - P m B rev (a+4*m)) := by
  rw [combined, partial_length, show a+4*m+5*m = a+9*m by omega]

private theorem partial_count {n : Nat} (hS : Good S m) (hB : Good B (18*m))
    (hA : ∀ u ∈ combined m S B rev a, A u) (hx : x ≤ m) (hy : y ≤ 5*m)
    (h₁ : 2*m+x ≤ n) (h₂ : y = 0 ∨ 6*m+y ≤ n) :
    (partialBlock m S B rev a x y).length ≤ count A n := by
  classical
  unfold count
  apply (partial_good hS hB rev a hx hy).1.length_le_of_subset
  intro u hu
  rcases List.mem_append.mp hu with hs | ht
  · have := hS.2.1 u hs
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),
      decide_eq_true (hA u (combined_subset m S B rev a hs))⟩
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ht
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
  obtain ⟨hw,hw'⟩ := mem_pieces.mp hw
  refine List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), decide_eq_true (hA _ ?_)⟩
  exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨w-a,
    List.mem_map.mpr ⟨w,mem_pieces.mpr ⟨hw,by omega⟩,rfl⟩,rfl⟩))

theorem first_count (hS : Good S m) (hB : Good B (18*m))
    (hA : ∀ u ∈ combined m S B rev a, A u) (hx : x ≤ m) :
    S.length + (P m B rev (a+x) - P m B rev a) ≤ count A (2*m+x) := by
  have h := partial_count (y:=0) hS hB hA hx (Nat.zero_le _) (Nat.le_refl _) (.inl rfl)
  simpa only [partial_length, Nat.add_zero, Nat.sub_self] using h

theorem second_count (hS : Good S m) (hB : Good B (18*m))
    (hA : ∀ u ∈ combined m S B rev a, A u) (hx : x ≤ 5*m) :
    S.length + (P m B rev (a+m) - P m B rev a) +
      (P m B rev (a+4*m+x) - P m B rev (a+4*m)) ≤ count A (6*m+x) := by
  rw [← partial_length]
  exact partial_count hS hB hA (Nat.le_refl _) hx (by omega) (.inr (Nat.le_refl _))

#print axioms combined_good
#print axioms combined_length
#print axioms first_count
#print axioms second_count

end Strict
