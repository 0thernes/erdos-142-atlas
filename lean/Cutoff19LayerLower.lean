import Cutoff19LayerSpecBase

/-! Each step in the predicted spectrum is attained.  All witnesses
straddle the longer gap, including those with step a multiple of 27. -/
namespace Cutoff19Layer

/-- Six possible differences, with residue witnesses for either position
of the middle block relative to the longer gap. -/
private theorem offsets (t d e : Nat) (he : e = 0 ∨ e = 1)
    (hd : d+4 = 27*t ∨ d+1 = 27*t ∨ d = 27*t ∨
      d = 27*t+1 ∨ d = 27*t+2 ∨ d = 27*t+5) :
    ∃ x y z : Nat, Residue x ∧ Residue y ∧ Residue z ∧
      x+d = 27*t+y+e ∧ x+2*d = 54*t+z+1 := by
  rcases he with rfl | rfl <;> rcases hd with h | h | h | h | h | h
  · exact ⟨13, 9, 4, by simp [Residue], by simp [Residue], by simp [Residue], by omega, by omega⟩
  · exact ⟨4, 3, 1, by simp [Residue], by simp [Residue], by simp [Residue], by omega, by omega⟩
  · exact ⟨1, 1, 0, by simp [Residue], by simp [Residue], by simp [Residue], by omega, by omega⟩
  · exact ⟨0, 1, 1, by simp [Residue], by simp [Residue], by simp [Residue], by omega, by omega⟩
  · exact ⟨1, 3, 4, by simp [Residue], by simp [Residue], by simp [Residue], by omega, by omega⟩
  · exact ⟨4, 9, 13, by simp [Residue], by simp [Residue], by simp [Residue], by omega, by omega⟩
  · exact ⟨9, 4, 0, by simp [Residue], by simp [Residue], by simp [Residue], by omega, by omega⟩
  · exact ⟨3, 1, 0, by simp [Residue], by simp [Residue], by simp [Residue], by omega, by omega⟩
  · exact ⟨1, 0, 0, by simp [Residue], by simp [Residue], by simp [Residue], by omega, by omega⟩
  · exact ⟨0, 0, 1, by simp [Residue], by simp [Residue], by simp [Residue], by omega, by omega⟩
  · exact ⟨0, 1, 3, by simp [Residue], by simp [Residue], by simp [Residue], by omega, by omega⟩
  · exact ⟨0, 4, 9, by simp [Residue], by simp [Residue], by simp [Residue], by omega, by omega⟩

/-- For every prescribed step, construct three occupied sites at that spacing. -/
theorem spec_lower (q i d : Nat) (hi : i < q) (h : Spec q i d) :
    ∃ n, Hit q i n ∧ Hit q i (n+d) ∧ Hit q i (n+2*d) := by
  rcases h with ⟨t, ht, fit, hd⟩ | ⟨t, ht, fit, outside, hd⟩
  · -- Take the first span of 2t blocks crossing the gap.
    let a := i+1-2*t
    have ha : a ≤ i := by unfold a; omega
    have hc : i < a+2*t := by unfold a; omega
    have endFit : a+2*t ≤ q := by unfold a; omega
    let e := if i < a+t then 1 else 0
    have he : e = 0 ∨ e = 1 := by unfold e; split <;> simp
    obtain ⟨x,y,z,hx,hy,hz,hb,hl⟩ := offsets t d e he hd
    refine ⟨27*a+x, ⟨a, x, by omega, hx, ?_⟩,
      ⟨a+t, y, by omega, hy, ?_⟩, ⟨a+2*t, z, endFit, hz, ?_⟩⟩
    · rw [ite_eq_right (Nat.not_lt.mpr ha), Nat.add_zero]
    · change 27*a+x+d = 27*(a+t)+y+e
      omega
    · rw [ite_eq_left hc]
      omega
  · -- The offset 14 needs one additional block. Start as late as
    -- necessary to put the midpoint after the gap, or use its reflection.
    by_cases early : i+t+2 ≤ q
    · let a := i+1-t
      have ha : a ≤ i := by unfold a; omega
      have hb : i < a+t := by unfold a; omega
      have hc : i < a+2*t+1 := by omega
      have endFit : a+2*t+1 ≤ q := by unfold a; omega
      refine ⟨27*a, ⟨a, 0, by omega, by simp [Residue], ?_⟩,
        ⟨a+t, 13, by omega, by simp [Residue], ?_⟩,
        ⟨a+2*t+1, 0, endFit, by simp [Residue], ?_⟩⟩
      · rw [ite_eq_right (Nat.not_lt.mpr ha)]; omega
      · rw [ite_eq_left hb]; omega
      · rw [ite_eq_left hc]; omega
    · let a := i-2*t
      have ha : a ≤ i := by unfold a; omega
      have hb : a+t+1 ≤ i := by unfold a; omega
      have hc : i < a+2*t+1 := by unfold a; omega
      have endFit : a+2*t+1 ≤ q := by unfold a; omega
      refine ⟨27*a+13, ⟨a, 13, by omega, by simp [Residue], ?_⟩,
        ⟨a+t+1, 0, by omega, by simp [Residue], ?_⟩,
        ⟨a+2*t+1, 13, endFit, by simp [Residue], ?_⟩⟩
      · rw [ite_eq_right (Nat.not_lt.mpr ha)]
      · rw [ite_eq_right (Nat.not_lt.mpr hb)]; omega
      · rw [ite_eq_left hc]; omega

end Cutoff19Layer
