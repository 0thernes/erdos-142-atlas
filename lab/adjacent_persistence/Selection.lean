import Std

set_option autoImplicit false

namespace Adjacent

/-- One finite surplus at length L persists at every ambient length at least 2L. -/
def Transfer (r : Nat → Nat → Nat) : Prop :=
  ∀ k L N, 3 ≤ k → 2*L ≤ N →
    r k N + r (k+1) L ≤ r (k+1) N + 2*r k L

/-- Unbounded local surplus at one fixed index. -/
def Surplus (r : Nat → Nat → Nat) (k : Nat) : Prop :=
  ∀ b, ∃ L, 2*r k L + b ≤ r (k+1) L

/-- Failure of every finite witness gives a strict affine bound.
The offset b on the left saves b in the threshold. -/
private theorem chain (r : Nat → Nat → Nat) (K L b : Nat) (hK : 4 ≤ K)
    (small : ∀ k, 3 ≤ k → k < K → r (k+1) L < 2*r k L + b) :
    r K L + b < 2^(K-3) * (r 3 L + b) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hK
  clear hK
  induction d with
  | zero =>
    have h := small 3 (by decide) (by decide)
    change r 4 L < 2*r 3 L + b at h
    change r 4 L + b < 2 * (r 3 L + b)
    omega
  | succ d ih =>
    have old := ih (fun k h₁ h₂ => small k h₁ (by omega))
    have last := small (4+d) (by omega) (by omega)
    rw [Nat.add_succ, show 4+d+1-3 = (4+d-3)+1 by omega, Nat.pow_succ,
      Nat.mul_comm (2^(4+d-3)), Nat.mul_assoc, Nat.succ_eq_add_one (4+d)]
    omega

/-- The index returned by this certificate may depend on both L and b. -/
theorem finite_gap (r : Nat → Nat → Nat) (tr : Transfer r) (K L b : Nat)
    (hK : 4 ≤ K) (hs : 2^(K-3) * (r 3 L + b) ≤ r K L + b) :
    ∃ k, 3 ≤ k ∧ k < K ∧ ∀ N ≥ 2*L, r k N + b ≤ r (k+1) N := by
  apply Classical.byContradiction
  intro no
  apply Nat.not_lt_of_ge hs
  apply chain r K L b hK
  intro k h₃ hlt
  apply Nat.lt_of_not_ge
  intro h
  apply no
  refine ⟨k,h₃,hlt,?_⟩
  intro N hn
  have := tr k L N h₃ hn
  omega

/-- A label selected separately at each witness length can be held fixed
on a cofinal subsequence. The property may depend on both labels and lengths. -/
theorem recurrent_index (K : Nat) (P : Nat → Nat → Prop)
    (h : ∀ X, ∃ L ≥ X, ∃ k, 3 ≤ k ∧ k < K ∧ P k L) :
    ∃ k, 3 ≤ k ∧ k < K ∧ ∀ X, ∃ L ≥ X, P k L := by
  induction K with
  | zero =>
    obtain ⟨_,_,_,_,hlt,_⟩ := h 0
    omega
  | succ K ih =>
    by_cases hK : ∀ X, ∃ L ≥ X, P K L
    · obtain ⟨_,_,_,h₃,hlt,_⟩ := h 0
      exact ⟨K,by omega,by omega,hK⟩
    obtain ⟨Y,hy⟩ := Classical.not_forall.mp hK
    have reduced : ∀ X, ∃ L ≥ X, ∃ k, 3 ≤ k ∧ k < K ∧ P k L := by
      intro X
      obtain ⟨L,hL,k,h₃,hlt,hp⟩ := h (X+Y)
      have ne : k ≠ K := by
        intro eq
        exact hy ⟨L,by omega,eq ▸ hp⟩
      exact ⟨L,by omega,k,h₃,by omega,hp⟩
    obtain ⟨k,h₃,hlt,hp⟩ := ih reduced
    exact ⟨k,h₃,by omega,hp⟩

/-- Preserve the prescribed set of witness lengths and the moving gap
threshold in the conclusion. -/
theorem recurrent_gap_on (r : Nat → Nat → Nat) (tr : Transfer r) (K : Nat)
    (b : Nat → Nat) (P : Nat → Prop) (hK : 4 ≤ K)
    (hs : ∀ X, ∃ L ≥ X, P L ∧ 2^(K-3) * (r 3 L + b L) ≤ r K L + b L) :
    ∃ k, 3 ≤ k ∧ k < K ∧ ∀ X, ∃ L ≥ X, P L ∧
      ∀ N ≥ 2*L, r k N + b L ≤ r (k+1) N := by
  apply recurrent_index K (fun k L => P L ∧ ∀ N ≥ 2*L, r k N + b L ≤ r (k+1) N)
  intro X
  obtain ⟨L,hl,hp,hs'⟩ := hs X
  obtain ⟨k,h₃,hlt,hg⟩ := finite_gap r tr K L (b L) hK hs'
  exact ⟨L,hl,k,h₃,hlt,hp,hg⟩

theorem recurrent_gap (r : Nat → Nat → Nat) (tr : Transfer r) (K : Nat)
    (b : Nat → Nat) (hK : 4 ≤ K)
    (hs : ∀ X, ∃ L ≥ X, 2^(K-3) * (r 3 L + b L) ≤ r K L + b L) :
    ∃ k, 3 ≤ k ∧ k < K ∧ ∀ X, ∃ L ≥ X,
      ∀ N ≥ 2*L, r k N + b L ≤ r (k+1) N := by
  apply recurrent_index K (fun k L => ∀ N ≥ 2*L, r k N + b L ≤ r (k+1) N)
  intro X
  obtain ⟨L,hl,hs'⟩ := hs X
  exact ⟨L,hl,finite_gap r tr K L (b L) hK hs'⟩

/-- If no index has unbounded surplus then one fixed additive constant
works at every length, including lengths chosen after the constant. -/
private theorem bounded (r : Nat → Nat → Nat) (K : Nat) (hK : 3 ≤ K)
    (small : ∀ k, 3 ≤ k → k < K → ¬ Surplus r k) :
    ∃ c, ∀ L, r K L ≤ 2^(K-3) * r 3 L + c := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hK
  clear hK
  induction d with
  | zero => exact ⟨0,by simp⟩
  | succ d ih =>
    obtain ⟨c,hc⟩ := ih (fun k h₁ h₂ => small k h₁ (by omega))
    have hn : ¬ ∀ b, ∃ L, 2*r (3+d) L + b ≤ r (3+d+1) L :=
      small (3+d) (by omega) (by omega)
    obtain ⟨b,hb⟩ := Classical.not_forall.mp hn
    refine ⟨2*c+b, ?_⟩
    intro L
    have h := hc L
    have last : ¬ 2*r (3+d) L + b ≤ r (3+d+1) L := fun h' => hb ⟨L,h'⟩
    rw [Nat.add_succ, show 3+d+1-3 = (3+d-3)+1 by omega, Nat.pow_succ,
      Nat.mul_comm (2^(3+d-3)), Nat.mul_assoc, Nat.succ_eq_add_one (3+d)]
    omega

/-- The finite number of adjacent pairs allows one index to be selected
before the desired gap size is specified. -/
theorem select_surplus (r : Nat → Nat → Nat) (K : Nat) (hK : 4 ≤ K)
    (hsep : ∀ c, ∃ L, 2^(K-3)*r 3 L+c < r K L) :
    ∃ k, 3 ≤ k ∧ k < K ∧ Surplus r k := by
  apply Classical.byContradiction
  intro no
  obtain ⟨c,hc⟩ := bounded r K (by omega)
    (fun k h₃ hlt hs => no ⟨k,h₃,hlt,hs⟩)
  obtain ⟨L,hL⟩ := hsep c
  exact Nat.not_lt_of_ge (hc L) hL

theorem surplus_gap (r : Nat → Nat → Nat) (tr : Transfer r) (k : Nat)
    (hk : 3 ≤ k) (h : Surplus r k) :
    ∀ b, ∃ n, ∀ N ≥ n, r k N+b ≤ r (k+1) N := by
  intro b
  obtain ⟨L,hL⟩ := h b
  refine ⟨2*L, ?_⟩
  intro N hn
  have := tr k L N hk hn
  omega

/-- Endpoint separation yields a single adjacent pair with divergent
additive gap along all lengths. The endpoint estimate is an input. -/
theorem select_gap (r : Nat → Nat → Nat) (tr : Transfer r) (K : Nat)
    (hK : 4 ≤ K) (hsep : ∀ c, ∃ L, 2^(K-3)*r 3 L+c < r K L) :
    ∃ k, 3 ≤ k ∧ k < K ∧ ∀ b, ∃ n, ∀ N ≥ n, r k N+b ≤ r (k+1) N := by
  obtain ⟨k,h₃,hlt,hs⟩ := select_surplus r K hK hsep
  exact ⟨k,h₃,hlt,surplus_gap r tr k h₃ hs⟩

#print axioms finite_gap
#print axioms recurrent_gap_on
#print axioms recurrent_gap
#print axioms select_gap

end Adjacent
