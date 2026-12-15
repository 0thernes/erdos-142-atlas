import Std

/-! Bounded neighborhoods of the 43-site witness, in one-based coordinates.
The computational exclusion on [215] is an explicit hypothesis of transfer. -/
namespace Twelve

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def seed : List Nat :=
  [3,4,9,11,12,16,22,24,25,27,31,48,52,54,55,57,63,67,68,70,75,76,
   91,142,145,150,152,156,161,164,165,168,181,182,187,189,190,195,202,204,205,207,211]

def T := seed.map (· + 1)
def down (i : Nat) (b : Bool) (x : Nat) :=
  if b then 213 - (x - i) else x - i
def up (i : Nat) (b : Bool) (x : Nat) :=
  if b then 213 - x + i else x + i

def images : List (List Nat) :=
  [0,1,2,3].flatMap fun i => [T.map (down i false), T.map (down i true)]

def common (A B : List Nat) := (A.filter B.contains).length

def Free (A : List Nat) :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x + z = 2*y → x = z

def Valid (n k : Nat) (A : List Nat) :=
  A.length = k ∧ A.Nodup ∧ (∀ x ∈ A, 1 ≤ x ∧ x ≤ n) ∧ Free A

theorem images_count : images.length = 8 ∧ images.Nodup := by decide +kernel

theorem image_overlap {B C : List Nat} (hB : B ∈ images) (hC : C ∈ images)
    (hne : B ≠ C) : common B C ≤ 18 := by
  have h : (images.all fun X => images.all fun Y =>
      decide (X = Y ∨ common X Y ≤ 18)) = true := by decide +kernel
  exact (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h B hB) C hC)).resolve_left hne

theorem T_bounds : ∀ x ∈ T, 4 ≤ x ∧ x ≤ 212 := by
  have h : (T.all fun x => decide (4 ≤ x ∧ x ≤ 212)) = true := by decide +kernel
  exact fun x hx => of_decide_eq_true (List.all_eq_true.mp h x hx)

theorem T_free : Free T := by
  have h : (T.all fun x => T.all fun y =>
      decide (x = y ∨ 2*y < x ∨ (T.contains (2*y-x)) = false)) = true := by
    decide +kernel
  intro x hx y hy z hz heq
  have hxy := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h x hx) y hy)
  have hin : T.contains (2*y-x) = true := List.contains_iff_mem.mpr (by
    rw [show 2*y-x = z by omega]
    exact hz)
  rcases hxy with hxy | hxy | hxy
  · omega
  · omega
  · rw [hin] at hxy
    contradiction

private theorem common_le (A B C : List Nat) (ha : A.Nodup) :
    common A B + common A C ≤ A.length + common B C := by
  let p := fun x : Nat => B.contains x && C.contains x
  have bound : common A B + common A C ≤ A.length + (A.filter p).length := by
    clear ha
    induction A with
    | nil => simp [common]
    | cons a A ih =>
      unfold common at *
      cases hb : B.contains a <;> cases hc : C.contains a <;>
        simp only [List.filter_cons, p, hb, hc, Bool.false_and, Bool.true_and,
          Bool.false_eq_true, ite_false, ite_true, List.length_cons] at * <;> omega
  have sub : A.filter p ⊆ B.filter C.contains := by
    intro x hx
    have h := (List.mem_filter.mp hx).2
    have hp := Bool.and_eq_true_iff.mp h
    exact List.mem_filter.mpr ⟨List.contains_iff_mem.mp hp.1, hp.2⟩
  exact Nat.le_trans bound (Nat.add_le_add_left
    ((ha.sublist List.filter_sublist).length_le_of_subset sub) _)

theorem disjoint {A B C : List Nat} (ha : A.Nodup) (hlen : A.length = 44)
    (hB : B ∈ images) (hC : C ∈ images)
    (hb : 32 ≤ common A B) (hc : 32 ≤ common A C) : B = C := by
  by_cases h : B = C
  · exact h
  · have := image_overlap hB hC h
    have := common_le A B C ha
    omega

private theorem image_form {B : List Nat} (hB : B ∈ images) :
    ∃ i : Nat, i ≤ 3 ∧ ∃ b : Bool, B = T.map (down i b) := by
  obtain ⟨i, hi, hiB⟩ := List.mem_flatMap.mp hB
  refine ⟨i, ?_, ?_⟩
  · simp at hi
    omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hiB
    rcases hiB with h|h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩

private theorem preserve {A : List Nat} {k n : Nat} {f : Nat → Nat}
    (hlen : A.length = k) (hn : A.Nodup) (hf : Free A)
    (hr : ∀ x ∈ A, 1 ≤ f x ∧ f x ≤ n)
    (hinj : ∀ x ∈ A, ∀ y ∈ A, f x = f y → x = y)
    (hap : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, f x + f z = 2*f y → x + z = 2*y) :
    Valid n k (A.map f) := by
  refine ⟨by simpa using hlen, ?_, ?_, ?_⟩
  · unfold List.Nodup at *
    rw [List.pairwise_map]
    exact hn.imp_of_mem fun {x y} hx hy hxy he => hxy (hinj x hx y hy he)
  · intro u hu
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hu
    exact hr x hx
  · intro u hu v hv w hw he
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hu
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hv
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hw
    exact congrArg f (hf x hx y hy z hz (hap x hx y hy z hz he))

theorem images_valid {B : List Nat} (h : B ∈ images) : Valid 212 43 B := by
  obtain ⟨i,hi,b,rfl⟩ := image_form h
  refine preserve (by decide +kernel) (by decide +kernel) T_free ?_ ?_ ?_
  · intro x hx
    have := T_bounds x hx
    cases b <;> simp [down] <;> omega
  · intro x hx y hy he
    have := T_bounds x hx
    have := T_bounds y hy
    cases b <;> simp [down] at he <;> omega
  · intro x hx y hy z hz he
    have := T_bounds x hx
    have := T_bounds y hy
    have := T_bounds z hz
    cases b <;> simp [down] at he <;> omega

private theorem common_map {A B C : List Nat} {f : Nat → Nat}
    (h : ∀ x ∈ B, f x ∈ C) : common A B ≤ common (A.map f) C := by
  induction A with
  | nil => simp [common]
  | cons x A ih =>
    unfold common at *
    by_cases hx : B.contains x = true
    · have hfx := List.contains_iff_mem.mpr (h x (List.contains_iff_mem.mp hx))
      simpa only [List.map_cons, List.filter_cons, hx, hfx, ite_true, List.length_cons, Nat.succ_le_succ_iff] using ih
    · rw [List.filter_cons, ite_eq_right hx, List.map_cons, List.filter_cons]
      split
      · exact Nat.le_succ_of_le ih
      · exact ih

def NormalizedExclusion :=
  ∀ W, Valid 215 44 W → common W T ≤ 30

theorem transfer (search : NormalizedExclusion) {A B : List Nat}
    (ha : Valid 212 44 A) (hb : B ∈ images) : common A B ≤ 30 := by
  obtain ⟨i,hi,b,rfl⟩ := image_form hb
  obtain ⟨hl,hn,hr,hf⟩ := ha
  have hv : Valid 215 44 (A.map (up i b)) := by
    refine preserve hl hn hf ?_ ?_ ?_
    · intro x hx
      have := hr x hx
      cases b <;> simp [up] <;> omega
    · intro x hx y hy he
      have := hr x hx
      have := hr y hy
      cases b <;> simp [up] at he <;> omega
    · intro x hx y hy z hz he
      have := hr x hx
      have := hr y hy
      have := hr z hz
      cases b <;> simp [up] at he <;> omega
  refine Nat.le_trans (common_map ?_) (search _ hv)
  intro u hu
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hu
  have := T_bounds x hx
  have he : up i b (down i b x) = x := by cases b <;> simp [up,down] <;> omega
  rw [he]
  exact hx


/-- Exactly six ordered pairs of distinct images attain the overlap 18. -/
def exceptional : List (List Nat × List Nat) :=
  (images.flatMap fun B => images.map fun C => (B,C)).filter fun p =>
    decide (p.1 ≠ p.2 ∧ 18 ≤ common p.1 p.2)

theorem exceptional_exact : exceptional =
    [(T.map (down 0 false), T.map (down 2 true)),
     (T.map (down 0 true), T.map (down 2 false)),
     (T.map (down 1 false), T.map (down 1 true)),
     (T.map (down 1 true), T.map (down 1 false)),
     (T.map (down 2 false), T.map (down 0 true)),
     (T.map (down 2 true), T.map (down 0 false))] := by decide +kernel

theorem exceptional_mem {B C : List Nat} (hB : B ∈ images) (hC : C ∈ images)
    (hBC : B ≠ C) (h : 18 ≤ common B C) : (B,C) ∈ exceptional := by
  apply List.mem_filter.mpr
  exact ⟨List.mem_flatMap.mpr ⟨B,hB,List.mem_map.mpr ⟨C,hC,rfl⟩⟩,
    decide_eq_true ⟨hBC,h⟩⟩

theorem meet_twelve {A B C : List Nat} (ha : A.Nodup) (hlen : A.length = 44)
    (hB : B ∈ images) (hC : C ∈ images) (hne : B ≠ C)
    (hb : 31 ≤ common A B) (hc : 31 ≤ common A C) :
    common A B = 31 ∧ common A C = 31 ∧ common B C = 18 ∧ (B,C) ∈ exceptional := by
  have hh := image_overlap hB hC hne
  have hg := common_le A B C ha
  exact ⟨by omega, by omega, by omega, exceptional_mem hB hC hne (by omega)⟩

theorem unique_partner {B C D : List Nat} (h : (B,C) ∈ exceptional)
    (h' : (B,D) ∈ exceptional) : C = D := by
  have hm : (exceptional.all fun p => exceptional.all fun q =>
      decide (p.1 = q.1 → p.2 = q.2)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hm _ h) _ h') rfl

theorem no_three {A B C D : List Nat} (ha : A.Nodup) (hlen : A.length = 44)
    (hB : B ∈ images) (hC : C ∈ images) (hD : D ∈ images)
    (hne : B ≠ C) (hne' : B ≠ D)
    (hb : 31 ≤ common A B) (hc : 31 ≤ common A C) (hd : 31 ≤ common A D) :
    C = D :=
  unique_partner (meet_twelve ha hlen hB hC hne hb hc).2.2.2
    (meet_twelve ha hlen hB hD hne' hb hd).2.2.2

#print axioms exceptional_exact
#print axioms meet_twelve
#print axioms no_three

#print axioms images_count
#print axioms image_overlap
#print axioms images_valid
#print axioms disjoint
#print axioms transfer

end Twelve
