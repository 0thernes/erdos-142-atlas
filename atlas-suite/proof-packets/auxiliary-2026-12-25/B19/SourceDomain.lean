import RankRounding
namespace B19RankRounding
open LinearFrontier.P1LinearReverseRank

private theorem sumMap_le {α : Type} (L : List α) (f : α → Nat) (b : Nat)
    (h : ∀ x : α, f x ≤ b) : (L.map f).sum ≤ L.length*b := by
  induction L with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    have ha := h a
    omega

private theorem sumMap_pos {α : Type} (L : List α) (f : α → Nat) (a : α)
    (ha : a ∈ L) (hf : 0 < f a) : 0 < (L.map f).sum := by
  induction L with
  | nil => simp at ha
  | cons b bs ih =>
    simp only [List.mem_cons] at ha
    simp only [List.map_cons, List.sum_cons]
    rcases ha with rfl | hm
    · omega
    · have h := ih hm
      omega

theorem tensor_zero_count_upper {p n1 n2 n3 : Nat} (hp : 0 < p) (T : Tensor3 p n1 n2 n3) :
    zeroSetCard hp T ≤ p ^ (n1 + n2) := by
  unfold zeroSetCard
  rw [Nat.pow_add, ← allVecs_length p n1, ← allVecs_length p n2]
  exact sumMap_le _ _ _ (fun _ => List.length_filter_le _ _)

theorem tensor_zero_count_pos {p n1 n2 n3 : Nat} (hp : 0 < p) (T : Tensor3 p n1 n2 n3) :
    0 < zeroSetCard hp T := by
  let u : Vec p n1 := fun _ => fpZero hp
  let v : Vec p n2 := fun _ => fpZero hp
  have hz : inZeroSetBool hp T u v = true := by
    unfold inZeroSetBool
    apply List.all_eq_true.mpr
    intro k _
    simp only [u, v, fpMul_zero, fpSum_zero, beq_self_eq_true]
  have hmem : v ∈ (allVecs p n2).filter (fun w => inZeroSetBool hp T u w) :=
    List.mem_filter.mpr ⟨mem_allVecs p n2 v, hz⟩
  have hpv : 0 < ((allVecs p n2).filter (fun w => inZeroSetBool hp T u w)).length := by
    apply List.length_pos_iff.mpr
    intro he
    rw [he] at hmem
    simp at hmem
  unfold zeroSetCard
  exact sumMap_pos _ _ u (mem_allVecs p n1 u) hpv

#print axioms tensor_zero_count_upper
#print axioms tensor_zero_count_pos
end B19RankRounding
