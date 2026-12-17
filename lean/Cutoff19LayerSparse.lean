import Cutoff19Steps
import Cutoff19Layer

/-! Exact sensitivity to nonconsecutive forbidden steps at lengths 27q + 15.
The delayed words have two possible short obstructions. Each obstruction
contains triples of both steps 23 and 26. Steps 24 and 25 are harmless. -/
namespace Cutoff19Layer
open CutoffDensity Cutoff19Steps StrictPrefixReduction StrictPrefixCertEngine

private abbrev P := T ++ Z 13

private theorem shift (i : Nat) : standard i = copies P i ++ T := by
  unfold standard
  induction i with
  | zero => simp [copies]
  | succ i ih =>
    rw [copies, ← List.append_assoc, ih, copies]
    simp only [P, X, List.append_assoc]

private theorem shifted (i j : Nat) :
    middle i j = copies P i ++ (T ++ [false]) ++ copies X (j+1) := by
  simp only [middle, rightWord, shift, List.append_assoc]

private theorem clip {S : Nat → Prop} {l m r : List Bool}
    (h : Avoids S (l ++ m ++ r)) : Avoids S m := by
  intro a d hd hs hit
  apply h (l.length + a) d hd hs
  intro j
  have b := hit j
  have room : a + j.val*d < m.length := by
    apply Nat.lt_of_not_ge
    intro outside
    rw [List.getElem?_eq_none outside] at b
    contradiction
  rw [List.append_assoc, Nat.add_assoc, List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left, List.getElem?_append_left room]
  exact b

private theorem blocked {S : Nat → Prop} {i j : Nat}
    (ha : Avoids S (middle i j)) (trigger : S 23 ∨ S 26) : i+j+1 = 1 := by
  rw [shifted] at ha
  cases i with
  | succ i =>
    rw [copies, Nat.add_comm j 1, copies_add X 1 j] at ha
    have short : Avoids S (P ++ T ++ [false] ++ X) := by
      apply clip (l := copies P i) (r := copies X j)
      simpa only [copies, List.nil_append, List.append_assoc] using ha
    rcases trigger with h | h
    · exact (short 13 23 (by decide) h (by decide)).elim
    · exact (short 4 26 (by decide) h (by decide)).elim
  | zero =>
    cases j with
    | zero => rfl
    | succ j =>
      rw [show j+1+1 = 2+j by omega, copies_add X 2 j] at ha
      have short : Avoids S (T ++ [false] ++ X ++ X) := by
        apply clip (l := []) (r := copies X j)
        simpa only [copies, List.nil_append, List.append_assoc] using ha
      rcases trigger with h | h
      · exact (short 9 23 (by decide) h (by decide)).elim
      · exact (short 3 26 (by decide) h (by decide)).elim

private abbrev Extra (d : Nat) := d = 24 ∨ d = 25

/-- Two copies, with length 54, contain every crossing triple of span at most 50. -/
private theorem joinExtra {l m r : List Bool} (len : 50 ≤ m.length)
    (hl : Avoids Extra (l ++ m)) (hr : Avoids Extra (m ++ r)) :
    Avoids Extra (l ++ m ++ r) := by
  intro a d hd hs hit
  by_cases left : a < l.length
  · apply hl a d hd hs
    intro j
    have jd : j.val * d ≤ 2 * 25 := Nat.mul_le_mul (by omega) (by unfold Extra at hs; omega)
    have room : a + j.val*d < (l ++ m).length := by
      rw [List.length_append]
      omega
    have b := hit j
    rw [List.getElem?_append_left room] at b
    exact b
  · apply hr (a - l.length) d hd hs
    intro j
    have b := hit j
    rw [List.append_assoc, List.getElem?_append_right (by omega),
      show a + j.val*d - l.length = a - l.length + j.val*d by omega] at b
    exact b

private abbrev Junction := (P ++ P ++ (T ++ [false])) ++ (X ++ X)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem extraJunction : Avoids Extra Junction := by
  have no : ∀ i : Fin Junction.length, ∀ d : Fin 2,
      ¬ ∀ j : Fin 3, Junction[i.val + j.val * (24 + d.val)]? = some true := by
    decide +kernel
  intro a d hd hs hits
  have room : a < Junction.length := by
    have b := hits (0 : Fin 3)
    simp only [Fin.val_zero, Nat.zero_mul, Nat.add_zero] at b
    apply Nat.lt_of_not_ge
    intro outside
    rw [List.getElem?_eq_none outside] at b
    contradiction
  rcases hs with rfl | rfl
  · exact no ⟨a, room⟩ 0 hits
  · exact no ⟨a, room⟩ 1 hits

private theorem standardExtra (q : Nat) : Avoids Extra (standard q) := by
  have h := class_legal (Nat.le_refl 26) (q := q) (w := rightWord q) (.inr (.inl rfl))
  intro a d hd hs
  exact admissible_prefix (u := standard q) h a d hd (by unfold Extra at hs; omega)

private theorem extraMiddle (i j : Nat) : Avoids Extra (middle i j) := by
  have left : Avoids Extra (copies P i ++ (P ++ P)) := by
    have hl := standardExtra (i+2)
    rw [shift, copies_add P i 2] at hl
    apply clip (l := []) (r := T)
    simpa only [copies, List.nil_append] using hl
  have right : Avoids Extra ((X ++ X) ++ copies X j) := by
    have hr := standardExtra (2+j)
    rw [standard, copies_add X 2 j] at hr
    apply clip (l := T) (r := [])
    simpa only [copies, List.nil_append, List.append_nil] using hr
  have junction : Avoids Extra ((P ++ P) ++ ((T ++ [false]) ++ (X ++ X))) := by
    rw [← List.append_assoc]
    exact extraJunction
  have first := joinExtra (by decide) left junction
  rw [← List.append_assoc] at first
  have full := joinExtra (by decide) first right
  rw [shifted, Nat.add_comm j 1, copies_add X 1 j]
  apply clip (l := P ++ P) (r := X)
  rw [List.append_assoc _ (X ++ X)] at full
  rw [show copies P i ++ (P ++ P) = (P ++ P) ++ copies P i by
        have e := congrArg (copies P) (Nat.add_comm i 2)
        rw [copies_add, copies_add] at e
        simpa only [copies, List.nil_append] using e,
      show (X ++ X) ++ copies X j = (X ++ copies X j) ++ X by
        have e := congrArg (copies X) (Nat.add_comm 1 j)
        rw [copies_add X 1 j, copies_add X j 1] at e
        simp only [copies, List.nil_append] at e
        simpa only [List.append_assoc] using congrArg (fun v => X ++ v) e] at full
  simpa only [copies, List.nil_append, List.append_assoc] using full

/-- Optimality among all words avoiding the specified set of positive steps. -/
def SparseMaximizer (S : Nat → Prop) (q : Nat) (w : List Bool) : Prop :=
  w.length = 27*q+15 ∧ Avoids S w ∧
    ∀ u : List Bool, u.length = 27*q+15 → Avoids S u → u.count true ≤ w.count true

private theorem sparse_family (S : Nat → Prop) (core : ∀ d, 0 < d → d ≤ 19 → S d)
    (cap : ∀ d, 0 < d → S d → d ≤ 26) (q : Nat) (w : List Bool) :
    SparseMaximizer S q w ↔ Family 19 q w ∧ Avoids S w := by
  have base : ∀ v, Avoids S v → Admissible 3 19 v :=
    fun _ h a d hd le => h a d hd (core d hd le)
  constructor
  · rintro ⟨len, ha, best⟩
    have ok : Family 26 q (leftWord q) := .inl rfl
    obtain ⟨ll, cc⟩ := dimensions ok
    have hb := best _ ll (fun a d hd hs => class_legal (Nat.le_refl 26) ok a d hd (cap d hd hs))
    have hu := optimal (Nat.le_refl 19) q w len (base w ha)
    exact ⟨classify (Nat.le_refl 19) (by decide) (start (Nat.le_refl 19))
      (peel (Nat.le_refl 19)) q w (base w ha) len (by omega), ha⟩
  · rintro ⟨h, ha⟩
    obtain ⟨len, cnt⟩ := dimensions h
    refine ⟨len, ha, ?_⟩
    intro u lu au
    rw [cnt]
    exact optimal (Nat.le_refl 19) q u lu (base u au)

/-- For nonconsecutive step sets, 23 and 26 are the only steps between 20
and 26 that can remove a word from the complete cutoff-19 list. -/
theorem sparse_iff (S : Nat → Prop) (core : ∀ d, 0 < d → d ≤ 19 → S d)
    (cap : ∀ d, 0 < d → S d → d ≤ 26) (q : Nat) (w : List Bool) :
    ((S 23 ∨ S 26) → (SparseMaximizer S q w ↔ w ∈ candidates 26 q)) ∧
    ((¬ S 23 ∧ ¬ S 26) → (SparseMaximizer S q w ↔ w ∈ candidates 19 q)) := by
  rw [sparse_family S core cap, mem_candidates, mem_candidates]
  have safe : Family 26 q w → Avoids S w :=
    fun h a d hd hs => class_legal (Nat.le_refl 26) h a d hd (cap d hd hs)
  constructor
  · intro trigger
    constructor
    · rintro ⟨h, ha⟩
      rcases h with h | h | h | h | ⟨i, j, len, _, rfl⟩
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr (.inl h)))
      · exact .inr (.inr (.inr (.inr ⟨i,j,len,.inr (len.trans (blocked ha trigger)),rfl⟩)))
    · intro h
      refine ⟨?_, safe h⟩
      rcases h with h | h | h | h | ⟨i,j,len,_,e⟩
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr (.inl h)))
      · exact .inr (.inr (.inr (.inr ⟨i,j,len,.inl (by decide),e⟩)))
  · rintro ⟨no23, no26⟩
    refine ⟨And.left, fun h => ⟨h, ?_⟩⟩
    rcases h with h | h | h | h | ⟨i,j,len,_,rfl⟩
    · exact safe (.inl h)
    · exact safe (.inr (.inl h))
    · exact safe (.inr (.inr (.inl h)))
    · exact safe (.inr (.inr (.inr (.inl h))))
    · have ok : Family 22 q (middle i j) :=
        .inr (.inr (.inr (.inr ⟨i,j,len,.inl (by decide),rfl⟩)))
      intro a d hd hs
      by_cases small : d ≤ 22
      · exact class_legal (by decide : 22 ≤ 26) ok a d hd small
      have top := cap d hd hs
      have a23 : d ≠ 23 := fun e => no23 (e ▸ hs)
      have a26 : d ≠ 26 := fun e => no26 (e ▸ hs)
      exact extraMiddle i j a d hd (by unfold Extra; omega)

#print axioms sparse_iff

end Cutoff19Layer
