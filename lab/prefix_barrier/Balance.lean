import Rows
/-!
# Balancing the five columns
A row and its reversal agree on each reflected pair after summation.
Two opposite endpoint excesses then balance the even positions. Alternating
rows finish the equalization without affecting that identity.
-/
namespace Geometry
variable {q L U H V : Nat}
private def total (rs : List (Row q L U H V)) (i : Nat) :=
  (rs.map fun r => r.h i % 2).sum
private def copies {α : Type} (rs : List α) : Nat → List α
  | 0 => []
  | k+1 => rs ++ copies rs k

private theorem join (a b : List (Row q L U H V)) (i : Nat) :
    total (a ++ b) i = total a i + total b i := by simp [total]

private theorem mult (rs : List (Row q L U H V)) (i n : Nat) :
    total (copies rs n) i = n * total rs i := by
  induction n with
  | zero => simp [copies, total]
  | succ n ih => rw [copies, join, ih, Nat.succ_mul, Nat.add_comm]

private theorem single (r : Row q L U H V) (i : Nat) :
    total [r] i = r.h i % 2 := by simp [total]

private theorem pair (s t : Row q L U H V)
    (rev : ∀ i ≤ 4, t.h i % 2 = s.h (4-i) % 2) (i : Nat) (hi : i ≤ 4) :
    total [s,t] i = s.h i % 2 + s.h (4-i) % 2 := by
  simp [total, rev i hi]

theorem combine (r s u v a b : Row q L U H V)
    (up : 2 * (r.h 2 % 2) < r.h 0 % 2 + r.h 4 % 2)
    (down : u.h 0 % 2 + u.h 4 % 2 < 2 * (u.h 2 % 2))
    (rs : ∀ i ≤ 4, s.h i % 2 = r.h (4-i) % 2)
    (uv : ∀ i ≤ 4, v.h i % 2 = u.h (4-i) % 2)
    (alt : ∀ i ≤ 4, a.h i % 2 = i % 2)
    (anti : ∀ i ≤ 4, b.h i % 2 + i % 2 = 1) :
    ∃ rows : List (Row q L U H V),
      (∀ i ≤ 4, (rows.map fun z => z.h i % 2).sum = (rows.map fun z => z.h 0 % 2).sum) ∧
      (∃ z ∈ rows, ¬ Affine z.h) := by
  let p := [r,s]
  let n := [u,v]
  have symm (x y : Row q L U H V) (h : ∀ i ≤ 4, y.h i % 2 = x.h (4-i) % 2) :
      total [x,y] 4 = total [x,y] 0 ∧ total [x,y] 3 = total [x,y] 1 := by
    rw [pair x y h 4 (by decide),pair x y h 0 (by decide),
        pair x y h 3 (by decide),pair x y h 1 (by decide)]
    simp [Nat.add_comm]
  have pos : total p 2 < total p 0 := by
    unfold p
    rw [pair r s rs 2 (by decide),pair r s rs 0 (by decide)]
    simp only [show 4-2=2 by decide, Nat.sub_zero]
    omega
  have neg : total n 0 < total n 2 := by
    unfold n
    rw [pair u v uv 2 (by decide),pair u v uv 0 (by decide)]
    simp only [show 4-2=2 by decide, Nat.sub_zero]
    omega
  let x := total n 2 - total n 0
  let y := total p 0 - total p 2
  let k := copies p x ++ copies n y
  have middle : total k 2 = total k 0 := by
    have hx : total n 2 = total n 0 + x := by unfold x; omega
    have hy : total p 0 = total p 2 + y := by unfold y; omega
    unfold k
    rw [join,join,mult,mult,mult,mult,hx,hy]
    grind
  have end4 : total k 4 = total k 0 := by
    unfold k p n
    rw [join,join,mult,mult,mult,mult,(symm r s rs).1,(symm u v uv).1]
  have end3 : total k 3 = total k 1 := by
    unfold k p n
    rw [join,join,mult,mult,mult,mult,(symm r s rs).2,(symm u v uv).2]
  refine ⟨k ++ (copies [a] (total k 0) ++ copies [b] (total k 1)), ?_, r, ?_, ?_⟩
  · intro i hi
    change total _ i = total _ 0
    simp only [join,mult,single,alt i hi,alt 0 (by decide)]
    have h := anti i hi
    have h0 := anti 0 (by decide)
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with h'|h'|h'|h'|h' <;>
      subst i <;> simp at h h0 ⊢ <;> simp [h,h0,middle,end3,end4,Nat.add_comm]
  · apply List.mem_append_left
    unfold k
    apply List.mem_append_left
    have he : x = (x-1)+1 := by unfold x; omega
    rw [he, copies]
    simp [p]
  · intro bad
    have f := bad 0 (by decide)
    have g := bad 2 (by decide)
    simp only [Nat.zero_add,show 2+2=4 by decide] at f g
    omega
#print axioms combine
end Geometry
