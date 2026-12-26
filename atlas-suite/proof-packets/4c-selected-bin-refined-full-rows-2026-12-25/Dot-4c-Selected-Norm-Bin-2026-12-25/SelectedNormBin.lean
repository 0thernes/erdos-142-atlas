import Mathlib.NumberTheory.SumFourSquares
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
set_option autoImplicit false
namespace SelectedNormBin

def norm (xs : List ℕ) : ℕ := (xs.map (fun x => x^2)).sum
def val (B : ℕ) : List ℕ → ℕ
  | [] => 0
  | x::xs => x+B*val B xs

theorem boundedPadding (W R n : ℕ) (hW : 0 < W) (hR : R ≤ n*W^2) :
    ∃ xs : List ℕ, xs.length = n+4 ∧ (∀ d ∈ xs, d ≤ W) ∧ norm xs=R := by
  let q := R / W^2
  let r := R % W^2
  have hW2 : 0 < W^2 := by positivity
  have hq : q ≤ n := by
    dsimp [q]
    apply (Nat.div_le_iff_le_mul hW2).2
    omega
  have hr : r < W^2 := Nat.mod_lt _ hW2
  obtain ⟨a,b,c,d,h⟩ := Nat.sum_four_squares r
  have hbound : ∀ x : ℕ, x^2 ≤ r → x ≤ W := by
    intro x hx
    by_contra! hbad
    have hh : W^2 < x^2 := by
      exact Nat.pow_lt_pow_left hbad (by decide)
    omega
  have ha : a ≤ W := hbound a (by omega)
  have hb : b ≤ W := hbound b (by omega)
  have hc : c ≤ W := hbound c (by omega)
  have hd : d ≤ W := hbound d (by omega)
  refine ⟨List.replicate q W ++ [a,b,c,d] ++ List.replicate (n-q) 0, ?_, ?_, ?_⟩
  · simp; omega
  · intro x hx
    simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with (⟨_,rfl⟩ | rfl | rfl | rfl | rfl) | ⟨_,rfl⟩ <;> omega
  · simp [norm, List.map_append, List.sum_append]
    have hdiv := Nat.mod_add_div R (W^2)
    rw [Nat.mul_comm (W^2)] at hdiv
    dsimp [q,r] at *
    omega

theorem norm_append (xs ys : List ℕ) : norm (xs++ys)=norm xs+norm ys := by
  simp [norm,List.map_append,List.sum_append]

theorem selectedNormBad (b W n Q : ℕ) (hb : 1 ≤ b)
    (hWb : b ≤ W) (hn : 8 ≤ n) (hlo : b^2+1 ≤ Q)
    (hhi : Q-(b^2+1) ≤ (n-8)*W^2) :
    ∃ X Y Z : List ℕ, X.length=n ∧ Y.length=n ∧ Z.length=n ∧
      (∀ d ∈ X, d≤W) ∧ (∀ d ∈ Y, d≤W) ∧ (∀ d ∈ Z, d≤W) ∧
      norm X=Q ∧ norm Y=Q ∧ norm Z=Q ∧
      val (2*b) X + val (2*b) Z = 2*val (2*b) Y ∧
      val (2*b) X ≠ val (2*b) Z := by
  obtain ⟨xs,hxs,hbound,hnorm⟩ :=
    boundedPadding W (Q-(b^2+1)) (n-8) (by omega) hhi
  refine ⟨[b,0,0,1]++xs,[0,1,b,0]++xs,[b,1,0,0]++xs, ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp; omega
  · simp; omega
  · simp; omega
  · intro d hd
    rcases List.mem_append.mp hd with h4 | hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h4
      rcases h4 with h | h | h | h <;> omega
    · exact hbound _ hx
  · intro d hd
    rcases List.mem_append.mp hd with h4 | hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h4
      rcases h4 with h | h | h | h <;> omega
    · exact hbound _ hx
  · intro d hd
    rcases List.mem_append.mp hd with h4 | hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h4
      rcases h4 with h | h | h | h <;> omega
    · exact hbound _ hx
  · rw [norm_append,hnorm]; simp [norm]; omega
  · rw [norm_append,hnorm]; simp [norm]; omega
  · rw [norm_append,hnorm]; simp [norm]; omega
  · simp [val]; ring
  · intro he
    simp only [List.cons_append, List.nil_append, val] at he
    have hb2 : 1 ≤ b*b := by nlinarith
    have hb3 : b ≤ b*b*b := by nlinarith
    nlinarith

theorem selectedNormBadOdd (b W n Q : ℕ) (hb : 1 ≤ b)
    (hWb : b+1 ≤ W) (hn : 7 ≤ n) (hlo : (b+1)^2+1 ≤ Q)
    (hhi : Q-((b+1)^2+1) ≤ (n-7)*W^2) :
    ∃ X Y Z : List ℕ, X.length=n ∧ Y.length=n ∧ Z.length=n ∧
      (∀ d ∈ X, d≤W) ∧ (∀ d ∈ Y, d≤W) ∧ (∀ d ∈ Z, d≤W) ∧
      norm X=Q ∧ norm Y=Q ∧ norm Z=Q ∧
      val (2*b+1) X + val (2*b+1) Z = 2*val (2*b+1) Y ∧
      val (2*b+1) X ≠ val (2*b+1) Z := by
  obtain ⟨xs,hxs,hbound,hnorm⟩ :=
    boundedPadding W (Q-((b+1)^2+1)) (n-7) (by omega) hhi
  refine ⟨[1,b+1,0]++xs,[b+1,0,1]++xs,[0,b+1,1]++xs, ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp; omega
  · simp; omega
  · simp; omega
  · intro d hd
    rcases List.mem_append.mp hd with h4 | hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h4
      rcases h4 with h | h | h <;> omega
    · exact hbound _ hx
  · intro d hd
    rcases List.mem_append.mp hd with h4 | hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h4
      rcases h4 with h | h | h <;> omega
    · exact hbound _ hx
  · intro d hd
    rcases List.mem_append.mp hd with h4 | hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h4
      rcases h4 with h | h | h <;> omega
    · exact hbound _ hx
  · rw [norm_append,hnorm]; simp [norm]; omega
  · rw [norm_append,hnorm]; simp [norm]; omega
  · rw [norm_append,hnorm]; simp [norm]; omega
  · simp [val]; ring
  · intro he
    simp only [List.cons_append, List.nil_append, val] at he
    nlinarith
#print axioms boundedPadding
#print axioms selectedNormBad
#print axioms selectedNormBadOdd
end SelectedNormBin
