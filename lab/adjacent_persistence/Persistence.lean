import Gap
import Selection

set_option autoImplicit false
namespace Adjacent

theorem intervalLaw : Transfer r := transfer

theorem certificate (K L b : Nat) (hK : 4 ≤ K)
    (hs : 2^(K-3) * (r 3 L + b) ≤ r K L + b) :
    ∃ k, 3 ≤ k ∧ k < K ∧ ∀ N ≥ 2*L, r k N + b ≤ r (k+1) N :=
  finite_gap r intervalLaw K L b hK hs

theorem divergence (K : Nat) (hK : 4 ≤ K)
    (hs : ∀ c, ∃ L, 2^(K-3)*r 3 L+c < r K L) :
    ∃ k, 3 ≤ k ∧ k < K ∧ ∀ b, ∃ n, ∀ N ≥ n, r k N+b ≤ r (k+1) N :=
  select_gap r intervalLaw K hK hs

theorem positive (L : Nat) (hL : 1 ≤ L) : 1 ≤ r 3 L := by
  apply upper 3 L [0]
  refine ⟨by simp, by simp [show 0 < L from hL], ?_⟩
  intro a d hd h
  have ha := h 1 (by decide)
  simp at ha
  omega

def Domination (K : Nat) : Prop :=
  ∀ B : Nat, ∃ m : Nat, ∀ L ≥ m, B * r 3 L ≤ r K L

/-- Strengthening with a moving threshold and one fixed progression length.
The witness lengths may be restricted to any given unbounded set. -/
theorem persistent (K : Nat) (hK : 4 ≤ K) (P : Nat → Prop)
    (hp : ∀ X, ∃ L ≥ X, P L) (dom : Domination K) :
    ∃ k, 3 ≤ k ∧ k < K ∧
      (∀ X, ∃ L ≥ X, P L ∧ ∀ N ≥ 2*L,
        r k N + r K L / (2*2^(K-3)) ≤ r (k+1) N) ∧
      (∀ b, ∃ n, ∀ N ≥ n, r k N + b ≤ r (k+1) N) := by
  let w := 2^(K-3)
  have pos : 0 < 2*w := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  let a := fun L => r K L / (2*w)
  obtain ⟨m, hm⟩ := dom (2*w)
  have costs (X : Nat) : ∃ L ≥ X, P L ∧ w * (r 3 L + a L) ≤ r K L + a L := by
    obtain ⟨L, hl, pl⟩ := hp (X+m)
    have first := hm L (by omega)
    have second : 2*w * a L ≤ r K L := by
      rw [Nat.mul_comm]
      exact Nat.div_mul_le_self _ _
    rw [Nat.mul_assoc] at first second
    refine ⟨L, by omega, pl, ?_⟩
    rw [Nat.mul_add]
    omega
  obtain ⟨k,h₃,hlt,h⟩ := recurrent_gap_on r intervalLaw K a P hK costs
  refine ⟨k,h₃,hlt,h,?_⟩
  intro b
  obtain ⟨q,hq⟩ := dom (b*(2*w))
  obtain ⟨L,hl,_,tail⟩ := h (q+1)
  have hi := hq L (by omega)
  have one := positive L (by omega)
  have big : b ≤ a L := by
    apply (Nat.le_div_iff_mul_le pos).mpr
    exact Nat.le_trans (Nat.le_mul_of_pos_right _ one) hi
  refine ⟨2*L, ?_⟩
  intro N hn
  exact Nat.le_trans (Nat.add_le_add_left big _) (tail N hn)

#print axioms certificate
#print axioms divergence
#print axioms persistent

end Adjacent
