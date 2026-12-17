import Cutoff19LayerSpecBase

/-! Every triple in a stretched word has a step in the stated spectrum. -/
namespace Cutoff19Layer

/-- The possible displacements of the midpoint relative to its block. -/
private abbrev Offset (x y : Nat) : Prop :=
  y+4 = x ∨ y+1 = x ∨ y = x ∨ y = x+1 ∨ y = x+2 ∨ y = x+5

private local instance (x : Nat) : Decidable (Residue x) := by
  unfold Residue
  infer_instance

private local instance (x y : Nat) : Decidable (Offset x y) := by
  unfold Offset
  infer_instance

set_option synthInstance.maxSize 1024 in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem residueRows :
    ∀ x y z : Fin 14, Residue x.val → Residue y.val → Residue z.val →
    (x.val+z.val = 2*y.val → x.val = y.val) ∧
    (x.val+z.val+1 = 2*y.val → Offset x.val y.val) ∧
    (x.val+z.val = 2*y.val+1 → Offset x.val (y.val+1)) := by
  decide +kernel

private theorem residue_bound {x : Nat} (h : Residue x) : x ≤ 13 := by
  unfold Residue at h
  omega

/-- The indices of the occupied blocks are in arithmetic progression.
The midpoint can be on either side of the long gap. -/
private theorem balanced {x y z l m r : Nat} (hx : Residue x) (hy : Residue y)
    (hz : Residue z) (lm : l ≤ m) (mr : m ≤ r) (hr : r ≤ 1)
    (mid : x+l+(z+r) = 2*(y+m)) :
    Offset (x+l) (y+m) ∧ (l = r → x = y) := by
  have h : (x+z = 2*y → x = y) ∧ (x+z+1 = 2*y → Offset x y) ∧
      (x+z = 2*y+1 → Offset x (y+1)) :=
    residueRows ⟨x, Nat.lt_succ_of_le (residue_bound hx)⟩
      ⟨y, Nat.lt_succ_of_le (residue_bound hy)⟩
      ⟨z, Nat.lt_succ_of_le (residue_bound hz)⟩ hx hy hz
  by_cases same : l = r
  · have eq := h.1 (by omega)
    exact ⟨.inr (.inr (.inl (by omega))), fun _ => eq⟩
  have le : l = 0 := by omega
  refine ⟨?_, fun eq => (same eq).elim⟩
  by_cases b : m = 0
  · simpa only [le, b, Nat.add_zero] using h.2.1 (by omega)
  · have bm : m = 1 := by omega
    simpa only [le, bm, Nat.add_zero] using h.2.2 (by omega)

set_option maxHeartbeats 3000000 in
/-- The only exceptional offset is 14. It requires unequal gaps between
the three block indices and cannot occur for the central stretch at q = 2t+1. -/
theorem spec_upper (q i n d : Nat) (_hi : i < q) (pos : 0 < d)
    (h1 : Hit q i n) (h2 : Hit q i (n+d)) (h3 : Hit q i (n+2*d)) :
    Spec q i d := by
  obtain ⟨a,x,ha,hx,hn⟩ := h1
  obtain ⟨b,y,hb,hy,hn'⟩ := h2
  obtain ⟨c,z,hc,hz,hn''⟩ := h3
  have bx := residue_bound hx
  have by' := residue_bound hy
  have bz := residue_bound hz
  have shift (k : Nat) :
      (i < k ∧ (if i < k then 1 else 0) = 1) ∨
      (k ≤ i ∧ (if i < k then 1 else 0) = 0) := by
    split <;> omega
  have sa := shift a
  have sb := shift b
  have sc := shift c
  have ab : a ≤ b := by omega
  have bc : b ≤ c := by omega
  by_cases eq : a+c = 2*b
  · have row := balanced (l := if i < a then 1 else 0)
      (m := if i < b then 1 else 0) (r := if i < c then 1 else 0)
      hx hy hz (by omega) (by omega) (by omega) (by omega)
    have less : a < b := by
      apply Nat.lt_of_not_ge
      intro ba
      have same := row.2 (by omega)
      omega
    left
    refine ⟨b-a, by omega, by omega, ?_⟩
    have off := row.1
    unfold Offset at off
    omega
  · right
    by_cases above : 2*b < a+c
    · have rel : a+c = 2*b+1 := by omega
      have gap : a ≤ i ∧ i < b := by omega
      exact ⟨b-a, by omega, by omega, by omega, by omega⟩
    · have rel : 2*b = a+c+1 := by omega
      have gap : b ≤ i ∧ i < c := by omega
      exact ⟨c-b, by omega, by omega, by omega, by omega⟩

#print axioms spec_upper
end Cutoff19Layer
