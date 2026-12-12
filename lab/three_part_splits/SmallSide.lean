import Gluing
import Energy

/-!
# A uniform loss bound at an arbitrary cut

The 54-part mesh and its integer certificate below are adapted from
Alexander Stephen Donahue, Uniform growth for progression-free intervals
below the golden ratio, lab/interval_growth/IntervalGrowth.lean,
IntervalGrowth.doubling. Here the same inequalities are proved directly for
Extremal.r with Triple.glue_tight. The final estimate also controls the
excess of the longer side over half the total length.
-/

set_option autoImplicit false
namespace Triple
open Extremal

private theorem pack_at {k a b n : ℕ} (hk : 3 ≤ k) (hba : b ≤ a)
    (h : 2*a + b ≤ n+1) : r k a + r k b ≤ r k n := by
  have ha : a+b ≤ n := by omega
  have ht := glue_tight hk (n-a-b) a b (by omega) (by omega)
  rwa [show n-a-b+a+b = n by omega] at ht

set_option maxHeartbeats 800000 in
theorem doubling_mesh {k : Nat} (hk : 3 ≤ k) (N : Nat) :
    160 * r k N ≤ 137 * r k (2*N) := by
  let m := fun i : Nat => (i*N + 27) / 54
  let f := fun i : Nat => r k (m i)
  have cut (a b : Nat) (e : a + b = 54) : f 54 ≤ f a + f b := by
    have he : a*N + b*N = 54*N := by rw [← Nat.add_mul, e]
    have hm : m 54 ≤ m a + m b := by unfold m; omega
    exact Nat.le_trans (Extremal.mono k _ _ hm) (sub k (m a) (m b))
  have pack (a b c : Nat) (hle : b ≤ a) (e : 2*a + b = c) :
      f a + f b ≤ f c := by
    have hmul := Nat.mul_le_mul_right N hle
    have he : 2*(a*N) + b*N = c*N := by
      rw [← Nat.mul_assoc, ← Nat.add_mul, e]
    have hab : m b ≤ m a := by unfold m; omega
    have hlen : 2 * m a + m b ≤ m c + 1 := by unfold m; omega
    exact pack_at hk hab hlen
  have twice : 4 * f 12 ≤ f 108 := by
    have h₁ := pack 12 12 36 (by decide) (by decide)
    have h₂ := pack 36 36 108 (by decide) (by decide)
    omega
  -- Sum the inequalities before canceling to avoid any solver search for weights.
  have total :=
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 (cut 32 22 (by decide)))
      (Nat.add_le_add (Nat.mul_le_mul_left 8 (cut 36 18 (by decide)))
      (Nat.mul_le_mul_left 8 (cut 45 9 (by decide)))))
      (Nat.add_le_add (Nat.mul_le_mul_left 8 (cut 44 10 (by decide)))
      (Nat.add_le_add (Nat.mul_le_mul_left 8 (cut 43 11 (by decide)))
      (Nat.mul_le_mul_left 8 (cut 34 20 (by decide))))))
      (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 (cut 42 12 (by decide)))
      (Nat.add_le_add (Nat.mul_le_mul_left 20 (cut 30 24 (by decide)))
      (Nat.mul_le_mul_left 24 (cut 41 13 (by decide)))))
      (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 24 (cut 28 26 (by decide)))
      (Nat.mul_le_mul_left 24 (cut 40 14 (by decide))))
      (Nat.add_le_add (Nat.mul_le_mul_left 8 (pack 14 11 39 (by decide) (by decide)))
      (Nat.mul_le_mul_left 8 (pack 14 9 37 (by decide) (by decide)))))))
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 (pack 14 10 38 (by decide) (by decide)))
      (Nat.add_le_add (Nat.mul_le_mul_left 8 (pack 37 34 108 (by decide) (by decide)))
      (Nat.mul_le_mul_left 8 (pack 43 22 108 (by decide) (by decide)))))
      (Nat.add_le_add (Nat.mul_le_mul_left 8 (pack 45 18 108 (by decide) (by decide)))
      (Nat.add_le_add (Nat.mul_le_mul_left 8 (pack 44 20 108 (by decide) (by decide)))
      (Nat.mul_le_mul_left 8 (pack 38 32 108 (by decide) (by decide))))))
      (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 (pack 42 24 108 (by decide) (by decide)))
      (Nat.add_le_add (Nat.mul_le_mul_left 20 (pack 39 30 108 (by decide) (by decide)))
      (Nat.mul_le_mul_left 24 (pack 40 28 108 (by decide) (by decide)))))
      (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 24 (pack 41 26 108 (by decide) (by decide)))
      (Nat.mul_le_mul_left 4 (pack 36 36 108 (by decide) (by decide))))
      (Nat.add_le_add (Nat.mul_le_mul_left 12 (pack 13 13 39 (by decide) (by decide)))
      (Nat.mul_le_mul_left 5 twice))))))
  have result : 160 * f 54 ≤ 137 * f 108 := by
    clear cut pack twice
    omega
  have h₁ : m 54 = N := by unfold m; omega
  have h₂ : m 108 = 2*N := by unfold m; omega
  unfold f at result
  rwa [h₁, h₂] at result

/-- Use the excess z of the longer side over the integer midpoint.
When 2z fits, one tight gluing bounds the cost of the shorter side
and the excess simultaneously. -/
theorem ordered_cut {k x y : ℕ} (hk : 3 ≤ k) (hxy : x ≤ y) :
    25600 * (r k x + r k y) ≤ 46991 * r k (x+y) := by
  let m := (x+y)/2
  let z := y-m
  have hmy : m+z = y := by unfold z m; omega
  have hy := Extremal.sub k m z
  rw [hmy] at hy
  have hmx := Extremal.mono k x m (by unfold m; omega)
  have hm : 160 * r k m ≤ 137 * r k (x+y) :=
    le_trans (doubling_mesh hk m)
      (Nat.mul_le_mul_left 137 (Extremal.mono k _ _ (by unfold m; omega)))
  by_cases h : 2*z ≤ x
  · have hp : r k x + r k (2*z) ≤ r k (x+y) :=
      pack_at hk h (by unfold z m; omega)
    have hz := doubling_mesh hk z
    omega
  · have hp : r k x + r k x ≤ r k (x+y) :=
      pack_at hk le_rfl (by unfold z m at h; omega)
    have hle := Extremal.mono k y (x+y) (by omega)
    omega

theorem small_side_plus {k : ℕ} (hk : 3 ≤ k) (j : ℕ) :
    Energy.L k j ≤ 21391/25600 := by
  obtain ⟨x,y,lo,_,eq⟩ := Energy.attains k j
  have hn : 0 < (r k (x+y) : ℝ) :=
    Nat.cast_pos.mpr (Extremal.positive hk _ (lt_of_lt_of_le (by positivity) lo))
  have nat : 25600 * (r k x + r k y) ≤ 46991 * r k (x+y) := by
    rcases le_total x y with h | h
    · exact ordered_cut hk h
    · rw [Nat.add_comm x y, Nat.add_comm (r k x)]
      exact ordered_cut hk h
  have real : 25600 * ((r k x : ℝ) + r k y) ≤ 46991 * (r k (x+y) : ℝ) := by
    exact_mod_cast nat
  rw [eq, sub_le_iff_le_add, div_le_iff₀ hn]
  linarith only [real]

theorem small_side {k : ℕ} (hk : 3 ≤ k) (j : ℕ) :
    Energy.L k j ≤ 137/160 :=
  le_trans (small_side_plus hk j) (by norm_num)

#print axioms doubling_mesh
#print axioms ordered_cut
#print axioms small_side_plus
#print axioms small_side
end Triple
