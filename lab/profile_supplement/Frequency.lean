-- SPDX-License-Identifier: Apache-2.0
-- Alexander Stephen Donahue. AI-assisted research, Erdős 142.
import Drift
import Mass
set_option autoImplicit false

namespace ProfileFrequency
open Drift ProfileMass

/-- A finite set of labels cannot cover arbitrarily late times by bounded sets. -/
theorem recurrent (P : Nat → Nat → Prop) (K : Nat)
    (late : ∀ L, ∃ x ≥ L, ∃ j, 3 ≤ j ∧ j < K ∧ P j x) :
    ∃ j, 3 ≤ j ∧ j < K ∧ ∀ L, ∃ x ≥ L, P j x := by
  induction K with
  | zero =>
    obtain ⟨_,_,_,_,h,_⟩ := late 0
    omega
  | succ k ih =>
    by_cases h : 3 ≤ k ∧ ∀ L, ∃ x ≥ L, P k x
    · exact ⟨k,h.1,by omega,h.2⟩
    have hk : 3 ≤ k := by
      obtain ⟨_,_,_,lo,hi,_⟩ := late 0
      omega
    have bd : ∃ M, ¬ ∃ x ≥ M, P k x := by
      apply Classical.byContradiction
      intro fail
      exact h ⟨hk,fun M => Classical.byContradiction (fun no => fail ⟨M,no⟩)⟩
    obtain ⟨M,hM⟩ := bd
    have earlier : ∀ L, ∃ x ≥ L, ∃ j, 3 ≤ j ∧ j < k ∧ P j x := by
      intro L
      obtain ⟨x,hx,j,lo,hi,p⟩ := late (L+M)
      have ne : j ≠ k := by
        intro eq
        subst j
        exact hM ⟨x,by omega,p⟩
      exact ⟨x,by omega,j,lo,by omega,p⟩
    obtain ⟨j,lo,hi,p⟩ := ih earlier
    exact ⟨j,lo,by omega,p⟩

/-- Either one label works on a tail, or a single fixed label realizes the
    improved cumulative count at arbitrarily late ends of double coverage. -/
theorem alternative (F : Scores) (T R : Nat → Nat) (K B : Nat)
    (hk : 3 < K) (hb : 0 < B)
    (positive : ∀ n, 0 < T n)
    (monoF : ∀ i u v, u ≤ v → F i u ≤ F i v)
    (monoT : ∀ u v, u ≤ v → T u ≤ T v)
    (reach : ∀ x ≥ B, x ≤ R x)
    (gap : ∀ x ≥ B, ∀ y, x ≤ y → y ≤ R (x+1) → Gap F T K x y) :
    (∃ j, 3 ≤ j ∧ j < K ∧ ∃ N, ∀ n ≥ N, Hit F T j n) ∨
    (∃ j, 3 ≤ j ∧ j < K ∧ ∀ L, ∃ x ≥ L, B ≤ x ∧ x ≤ R x ∧
      (∀ n, x ≤ n → n ≤ R x → Double F T K n) ∧
      (R x+1-B)+(R x+1-x) ≤ count (Hit F T) j B (R x) * (K-3)) := by
  rcases dichotomy F T R K B hk hb positive monoF monoT reach gap with tail | many
  · exact Or.inl tail
  right
  apply recurrent (fun j x => B ≤ x ∧ x ≤ R x ∧
    (∀ n, x ≤ n → n ≤ R x → Double F T K n) ∧
    (R x+1-B)+(R x+1-x) ≤ count (Hit F T) j B (R x) * (K-3))
  intro L
  obtain ⟨x,hx,le,d⟩ := many (L+B)
  have one (n : Nat) (bn : B ≤ n) (_ : n ≤ R x) :
      ∃ j, 3 ≤ j ∧ j < K ∧ Hit F T j n := by
    apply Classical.byContradiction
    intro none
    have next := reach (n+1) (by omega)
    have sep := gap n bn n (Nat.le_refl _) (by omega)
    have h := bridge monoF monoT (Nat.le_refl 3) hk (by omega) (Nat.le_refl _) sep
      (fun i l u => by omega) (fun i l u hit => none ⟨i,by omega,u,hit⟩)
    exact none ⟨3,Nat.le_refl _,hk,h n (Nat.le_refl _) (Nat.le_refl _)⟩
  obtain ⟨j,lo,hi,c⟩ := finite_mass (Hit F T) K B x (R x) hk (by omega) le one d
  exact ⟨x,by omega,j,lo,hi,by omega,le,d,c⟩

/-- For a terminal band beginning at x with q*x ≤ p*(Y+1), normalize
    the integer count without dividing or losing an endpoint. -/
theorem normalized {p q x Y B C m : Nat}
    (scale : q*x ≤ p*(Y+1))
    (mass : (Y+1-B)+(Y+1-x) ≤ C*m) :
    (2*q-p)*(Y+1) ≤ q*(C*m+B) := by
  have h := Nat.mul_le_mul_left q
    (show (Y+1)+(Y+1) ≤ C*m+B+x by omega)
  rw [Nat.mul_add, Nat.mul_add q (C*m+B) x] at h
  rw [Nat.sub_mul, Nat.mul_assoc, Nat.two_mul]
  omega

private theorem tail_count (P : Nat → Prop) (B N : Nat) (tail : ∀ n ≥ N, P n)
    (len : Nat) : len ≤ total B (fun n => indicator (P n)) len + N := by
  induction len with
  | zero => omega
  | succ len ih =>
    rw [total]
    by_cases h : N ≤ B+len
    · have e : indicator (P (B+len)) = 1 := by simp [indicator, tail _ h]
      omega
    · omega

/-- Integer form of the upper-frequency lower bound for rational
    gamma = p/q. The additive constant E does not depend on the cutoff.
    When K=4, the numerator is capped at the denominator. -/
theorem rational_frequency (F : Scores) (T : Nat → Nat) (K B p q : Nat)
    (hk : 3 < K) (hb : 0 < B) (hp : 0 < p) (hpq : p < q)
    (positive : ∀ n, 0 < T n)
    (monoF : ∀ i u v, u ≤ v → F i u ≤ F i v)
    (monoT : ∀ u v, u ≤ v → T u ≤ T v)
    (gap : ∀ x ≥ B, ∀ y, x ≤ y → y ≤ q*(x+1)/p → Gap F T K x y) :
    ∃ j, 3 ≤ j ∧ j < K ∧ ∃ E : Nat, ∀ L, ∃ Y ≥ L,
      min (2*q-p) (q*(K-3)) * (Y+1) ≤
        q * (count (Hit F T) j B Y * (K-3)) + E := by
  let R := fun x => q*x/p
  have reach (x : Nat) (_ : B ≤ x) : x ≤ R x := by
    apply (Nat.le_div_iff_mul_le hp).mpr
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_right x (by omega)
  rcases alternative F T R K B hk hb positive monoF monoT reach gap with tail | many
  · obtain ⟨j,lo,hi,N,hN⟩ := tail
    refine ⟨j,lo,hi,(q*(K-3))*(B+N),?_⟩
    intro L
    refine ⟨L,Nat.le_refl _,?_⟩
    have enough : L+1 ≤ count (Hit F T) j B L + (B+N) := by
      unfold count
      have h := tail_count (Hit F T j) B N hN (L+1-B)
      omega
    have h := Nat.mul_le_mul_left (q*(K-3)) enough
    rw [Nat.mul_add _ _ (B+N), Nat.mul_assoc q (K-3) (count (Hit F T) j B L),
      Nat.mul_comm (K-3) (count (Hit F T) j B L)] at h
    exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.min_le_right _ _)) h
  · obtain ⟨j,lo,hi,late⟩ := many
    refine ⟨j,lo,hi,q*B,?_⟩
    intro L
    obtain ⟨x,lx,_,le,_,mass⟩ := late L
    refine ⟨R x,Nat.le_trans lx le,?_⟩
    have scale : q*x ≤ p*(R x+1) := by
      unfold R
      rw [Nat.mul_succ]
      have rem := Nat.mod_lt (q*x) hp
      have eq := Nat.mod_add_div (q*x) p
      omega
    have h := normalized scale mass
    rw [Nat.mul_add q _ B] at h
    exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.min_le_left _ _)) h

#print axioms recurrent
#print axioms alternative
#print axioms normalized
#print axioms rational_frequency
end ProfileFrequency
