import Tracking
namespace ScaleGrowth
set_option maxHeartbeats 3000000

private theorem combine (a R S B U X Y : Nat)
    (mid : (a+2)*(U+B) ≤ (a+2)*(S+Y) + 2*B)
    (back : a*(X+Y) ≤ (a+2)*U + 4*X)
    (total : R ≤ B+X) (le : B ≤ R)
    (small : (a+2)*(X+Y) ≤ (a+4)*B)
    (large : (a+2)*(B+X) ≤ (a+4)*R) :
    (a+2)*(a+2)*R ≤ (a+2)*(a+2)*S + (4*(a+2)+8)*R := by
  have h := Nat.mul_le_mul_left a total
  have u : (a+2)*R ≤ (a+2)*S + 2*R + 4*X + 2*Y := by
    simp only [Nat.mul_add, Nat.add_mul] at mid back h ⊢
    omega
  have v : (a+2)*(4*X+2*Y) ≤ (2*(a+2)+8)*R := by
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_left_comm a 4, Nat.mul_left_comm a 2,
      Nat.mul_assoc] at small large ⊢
    omega
  have w := Nat.mul_le_mul_left (a+2) u
  grind only

theorem all_cuts {k p : Nat} (hp : IsPrime p) (lo : 5 ≤ p) (h : p ≤ k-1)
    {f : Nat → Bool} (h0 : f 0 = true) (hf : Shells k f)
    (j x : Nat) (hx : x ≤ 2^j) :
    (p-1)*(p-1)*r k (2^j+x) ≤
      (p-1)*(p-1)*count f (2^j+x) + (4*(p-1)+8)*r k (2^j+x) := by
  have m := prefix_cost hp h hf j x hx
  have b := cut_back hp h h0 hf j x hx
  have a := subadd (k:=k) (by omega) (2^j) x
  have l := mono (k:=k) (by omega) (Nat.le_add_right (2^j) x)
  have s := split_cost hp (by omega : p ≤ k) hx
  have t := split_cost hp (by omega : p ≤ k) (Nat.le_add_right (2^j) x)
  rw [Nat.add_sub_cancel_left] at t
  rw [show p-1 = p-3+2 by omega] at m b s t ⊢
  rw [show p+1 = p-3+4 by omega] at s t
  exact combine (p-3) _ _ _ _ _ _ m b a l s t

/-- One infinite set works at once for every interval length starting
at zero and every prime in the indicated range. -/
theorem uniform_prefix {k : Nat} (hk : 6 ≤ k) :
    ∃ f : Nat → Bool, Free k f ∧
      (∀ j : Nat, j+1 ≤ count f (2^j)) ∧
      (∀ p : Nat, IsPrime p → 5 ≤ p → p ≤ k-1 → ∀ N : Nat,
        (p-1)*(p-1)*r k N ≤
          (p-1)*(p-1)*count f N + (4*(p-1)+8)*r k N) := by
  obtain ⟨f,free,h0,hf⟩ := assemble (k:=k) (by omega)
  refine ⟨f,free,?_,?_⟩
  · intro j
    induction j with
    | zero => simp [count,h0]
    | succ j ih =>
      have p5 : IsPrime 5 := by
        refine ⟨by decide, ?_⟩
        intro u hu
        have bound := Nat.le_of_dvd (by decide : 0 < 5) hu
        have ne : u ≠ 0 := by intro e; subst u; contradiction
        by_cases h : u = 2 ∨ u = 3 ∨ u = 4
        · rcases h with rfl|rfl|rfl <;> contradiction
        omega
      have c := whole_cost (k:=k) p5 (by omega) hf j
      have a := positive (k:=k) (by omega) (n:=2^j) (Nat.pow_pos (by omega))
      omega
  · intro p hp lo h N
    by_cases z : N = 0
    · subst N
      rw [show r k 0 = 0 from full (by omega)]
      simp
    let j := N.log2
    have a : 2^j ≤ N := Nat.log2_self_le z
    have b : N < 2^(j+1) := (Nat.log2_lt z).mp (Nat.lt_succ_self j)
    rw [Nat.pow_succ] at b
    have c := all_cuts (k:=k) hp lo h h0 hf j (N-2^j) (by omega)
    rw [Nat.add_sub_of_le a] at c
    exact c

#print axioms prefix_cost
#print axioms cut_back
#print axioms endpoint
#print axioms all_cuts
#print axioms uniform_prefix
end ScaleGrowth
