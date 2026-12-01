import IntervalMaximum

/-! Structural laws of the exact interval extremum. No formula conjecture is used. -/
namespace Erdos142Patched

/-- Enlarging the interval cannot reduce the extremum. -/
theorem interval_r_mono {k N M : Nat} (hk : 1 ≤ k) (hNM : N ≤ M) :
    r k N ≤ r k M := by
  obtain ⟨S, hS, hcard⟩ := interval_r_attained hk N
  rw [← hcard]
  exact interval_length_le_r k M S ⟨hS.1, fun x hx => Nat.lt_of_lt_of_le (hS.2.1 x hx) hNM, hS.2.2⟩

/-- Requiring avoidance of a longer progression weakens the constraint. -/
theorem interval_r_mono_terms {k l N : Nat} (hk : 1 ≤ k) (hkl : k ≤ l) :
    r k N ≤ r l N := by
  obtain ⟨S, hS, hcard⟩ := interval_r_attained hk N
  rw [← hcard]
  refine interval_length_le_r l N S ⟨hS.1, hS.2.1, ?_⟩
  intro a d hd hall
  exact hS.2.2 a d hd (fun i hi => hall i (Nat.lt_of_lt_of_le hi hkl))

/-- A positive progression of length k cannot fit in an interval shorter than k.
The result includes the empty interval and does not depend on an asymptotic bound. -/
theorem interval_r_short {k N : Nat} (hNk : N < k) : r k N = N := by
  have hk : 1 ≤ k := by omega
  obtain ⟨S, hs, hcard⟩ := interval_r_attained hk N
  have upper : r k N ≤ N := by
    rw [← hcard, ← List.length_range (n := N)]
    exact hs.1.length_le_of_subset fun x hx => List.mem_range.mpr (hs.2.1 x hx)
  have lower : N ≤ r k N := by
    have adm : IntervalAdmissible k N (List.range N) := by
      refine ⟨List.nodup_range, fun _ hx => List.mem_range.mp hx, ?_⟩
      intro a d hd hall
      have last := List.mem_range.mp (hall (k-1) (by omega))
      have mul := Nat.mul_le_mul_left (k-1) (show 1 ≤ d from hd)
      omega
    simpa using interval_length_le_r k N (List.range N) adm
  exact Nat.le_antisymm upper lower

/-- Adding one available integer changes the maximum by at most one. -/
theorem interval_r_step_le (k N : Nat) : r k (N + 1) ≤ r k N + 1 := by
  rw [r]
  split <;> omega

/-- Extending an interval by M positions adds at most M points to the optimum. -/
theorem interval_r_extension_le (k N M : Nat) : r k (N + M) ≤ r k N + M := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [← Nat.add_assoc]
    have step := interval_r_step_le k (N + M)
    omega

#print axioms interval_r_step_le
#print axioms interval_r_extension_le
#print axioms interval_r_mono
#print axioms interval_r_mono_terms
#print axioms interval_r_short
end Erdos142Patched
