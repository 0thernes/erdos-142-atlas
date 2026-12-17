import Blocks
namespace Sharp
open Geometry Prefix
variable {q L U H V : Nat} {w v : Nat → Nat}
set_option maxHeartbeats 1000000
private theorem parity (hq : 0 < q) (hu : 2*U ≤ q) (hh : q ≤ 2*H) {d n : Nat}
    (h : Word q L U H V d n) (j : Nat) (hj : j<d) :
    high q (digit q n j) = (2*n/q^(j+1))%2 := by
  have hp := Nat.pow_pos (n:=j) hq
  have t := Nat.mod_add_div n (q^j)
  have u := Nat.mod_lt n hp
  have lo : 2*(n/q^j) ≤ 2*n/q^j := by
    apply (Nat.le_div_iff_mul_le hp).mpr
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left 2 (Nat.div_mul_le_self _ _)
  have hi : 2*n/q^j < 2*(n/q^j)+2 := by
    apply (Nat.div_lt_iff_lt_mul hp).mpr
    rw [Nat.add_mul,Nat.mul_assoc, Nat.mul_comm (n/q^j)]
    omega
  have m := Nat.mod_add_div (n/q^j) q
  have r := Nat.mod_lt (n/q^j) hq
  have hx := h j hj
  unfold digit at hx ⊢
  rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]
  let k := n/q^j/q
  have key (a : Nat) (e : q*a ≤ 2*n/q^j) (f : 2*n/q^j < q*(a+1)) :
      2*n/q^j/q = a := by
    have a1 := (Nat.le_div_iff_mul_le hq).mpr (show a*q ≤ _ by rwa [Nat.mul_comm])
    have a2 := (Nat.div_lt_iff_lt_mul hq).mpr (show _ < (a+1)*q by rwa [Nat.mul_comm])
    omega
  have E : q*(2*k) = 2*(q*(n/q^j/q)) := by unfold k; grind
  unfold high
  split
  · rw [key (2*k) (by omega) (by rw [Nat.mul_add,Nat.mul_one]; omega)]
    omega
  · rw [key (2*k+1) (by rw [Nat.mul_add,Nat.mul_one];omega)
          (by rw [Nat.mul_add,Nat.mul_add,Nat.mul_one]; omega)]
    omega

theorem cut_eq (hq : 0 < q) (hu : 2*U ≤ q) (hh : q ≤ 2*H) (pass : Pass q L U H V)
    (a : Ach q L U H V w) (b : Ach q L U H V v)
    (constant : ∀ i ≤ 4, w i + v i = w 0 + v 0) : w 0 + w 4 = 2*w 2 := by
  obtain ⟨d,k,f,af,s,h,total,le,part⟩ := a.cut b hq
  have eq (i : Nat) (hi : i ≤ 4) : weight q (f i) d = weight q (f 0) d := by
    rw [total i hi,total 0 (by decide),constant i hi]
  have valid (j : Nat) (hj : j < d) : Affine (fun i => digit q (2*f i) j) :=
    doubledLine af (by omega) s h eq pass j hj
  have line (j : Nat) (hj : j ≤ d) : Affine (fun i => 2*f i / q^j) := by
    induction j with
    | zero =>
      intro i hi; simp only [Nat.pow_zero,Nat.div_one]; have := af i hi; omega
    | succ j ih =>
      intro i hi
      have x := ih (by omega) i hi
      have y := valid j hj i hi
      unfold digit at y
      simp only [Nat.pow_succ, ← Nat.div_div_eq_div_mul]
      apply Nat.eq_of_mul_eq_mul_left hq
      rw [Nat.mul_add,Nat.mul_left_comm q 2]
      have rem (l : Nat) := Nat.mod_add_div (2*f l / q^j) q
      have e := rem i
      have z := rem (i+1)
      have t := rem (i+2)
      dsimp only at x y
      omega
  have even (l : Nat) (hl : l ≤ d) :
      weight q (f 0) l + weight q (f 4) l = 2*weight q (f 2) l := by
    induction l with
    | zero => rfl
    | succ l ih =>
      have old := ih (by omega)
      have e := line (l+1) hl 0 (by decide)
      have z := line (l+1) hl 2 (by decide)
      simp only [Nat.reduceAdd] at e z
      rw [weight,weight,weight,parity hq hu hh (h 0 (by decide)) l hl,
        parity hq hu hh (h 4 (by decide)) l hl,parity hq hu hh (h 2 (by decide)) l hl]
      omega
  rw [← part 0 (by decide),← part 4 (by decide),← part 2 (by decide)]
  exact even k le
#print axioms cut_eq
end Sharp
