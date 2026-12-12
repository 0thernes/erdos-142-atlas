import Schedule
import Roth

set_option autoImplicit false
namespace Peak
open Uniform (r)

theorem density : Sparse := sparse r Uniform.attained

theorem extension (S : List Nat) (M a : Nat) (hS : Good S M) :
    ∃ n₀, ∀ N ≥ n₀, ∃ U, Good U N ∧ (∀ x, x < M → (x ∈ U ↔ x ∈ S)) ∧
        a * r N ≤ a * U.length + r N :=
  extend density S M a hS

theorem scheduled (S : List Nat) (M : Nat) (hS : Good S M)
    (D E : Nat → Nat → Prop) (a : Nat → Nat)
    (m : Nat → Nat → Nat) (hm : ∀ i n, m i n ≤ r n)
    (hd : ∀ i, Unbounded (D i)) (he : ∀ i, Unbounded (E i)) :
    ∃ A : Nat → Prop, Avoids A ∧ Unbounded A ∧ (∀ x, x < M → (A x ↔ x ∈ S)) ∧
    ∃ L H : Nat → Nat, M < L 0 ∧ ∀ i, D i (L i) ∧ E i (H i) ∧
      L i < H i ∧ H i < L (i+1) ∧
      a i * card A (L i) ≤ r (L i) ∧
      a i * m i (H i) ≤ a i * card A (H i) + r (H i) ∧
      a i * card A (H i) ≤ a i * m i (H i) + r (H i) :=
  schedule density S M hS D E a m hm hd he

/-- Reciprocal tolerances on an arbitrary cofinal set of prefix lengths. -/
theorem oscillation (S : List Nat) (M : Nat) (hS : Good S M)
    (E : Nat → Prop) (he : Unbounded E) :
    ∃ A : Nat → Prop, Avoids A ∧ Unbounded A ∧ (∀ x, x < M → (A x ↔ x ∈ S)) ∧
      (∀ n, card A n ≤ r n) ∧
      ∀ b k : Nat, ∃ l n : Nat, b < l ∧ l < n ∧ E l ∧ E n ∧
          k * card A l ≤ r l ∧ k * r n ≤ k * card A n + r n := by
  obtain ⟨A, avoid, infinite, eq, L, H, start, hh⟩ :=
    scheduled S M hS (fun _ => E) (fun _ => E) (fun i => i+2)
      (fun _ => r) (fun _ _ => Nat.le_refl _) (fun _ => he) (fun _ => he)
  have inc (i : Nat) : i < L i := by
    induction i with
    | zero => omega
    | succ i ih =>
      have t := (hh i).2.2.1
      have u := (hh i).2.2.2.1
      omega
  have many (b k : Nat) : ∃ l n : Nat, b < l ∧ l < n ∧ E l ∧ E n ∧
          k * card A l ≤ r l ∧ k * r n ≤ k * card A n + r n := by
    let i := b+k
    obtain ⟨e, f, lt, _, lo, hi, _⟩ := hh i
    have := inc i
    have hk : k ≤ i+2 := by omega
    refine ⟨L i, H i, by omega, lt, e, f, Nat.le_trans (Nat.mul_le_mul_right _ hk) lo, ?_⟩
    have v := Nat.mul_le_mul_left (i+2-k) (bounded avoid (H i))
    rw [Nat.sub_mul, Nat.sub_mul] at v
    have := Nat.mul_le_mul_right (r (H i)) hk
    have := Nat.mul_le_mul_right (card A (H i)) hk
    omega
  exact ⟨A, avoid, infinite, eq, bounded avoid, many⟩

#print axioms extension
#print axioms scheduled
#print axioms oscillation
end Peak
