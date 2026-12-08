import CertificateGap
import IntervalLaws

/-! # First interval containing a full progression: `r_k(k) = k - 1`

Rescued from the Antigravity scratch folder `erdos142-formal-r2` (`BlockTransferWithBoundary.lean`,
1 December 2026). That file repeated the four theorems of `BlockTransfer.lean` verbatim and added
the single theorem below, which is the only part not already on main. The repeated theorems and
the scratch `IntervalBlocks.lean` (a copy of `CertificateGap.r_subadditive` and `BlockTransfer`)
are deliberately not re-added, and `BlockTransfer.lean` is unchanged. The original scratch proof did not compile on Lean 4.35.0 (a `rename_i` and a `▸` error), so the proof here is a minimal repair of the same argument (same statement, same strategy). Zero `sorry`, zero `native_decide`, standard axioms only (see the audit line at the end).
-/
namespace Erdos142Patched

set_option autoImplicit false

/-- The first interval containing a full progression has extremum `k - 1`. -/
theorem interval_r_first_progression {k : Nat} (hk : 1 ≤ k) :
    r k k = k - 1 := by
  have short := interval_r_short (k := k) (N := k - 1) (by omega)
  have mono := interval_r_mono hk (N := k - 1) (M := k) (by omega)
  obtain ⟨S, hS, hs⟩ := interval_r_attained hk k
  have upper : S.length ≤ k - 1 := by
    refine Nat.le_of_not_lt (fun hn => ?_)
    have allIn : ∀ i, i < k → i ∈ S := by
      intro i hi
      refine Decidable.byContradiction (fun hmiss => ?_)
      have sub : S ⊆ (List.range k).erase i := by
        intro x hx
        apply List.nodup_range.mem_erase_iff.mpr
        refine ⟨?_, List.mem_range.mpr (hS.2.1 x hx)⟩
        intro heq
        apply hmiss
        rw [← heq]
        exact hx
      have len := hS.1.length_le_of_subset sub
      rw [List.length_erase] at len
      simp [List.mem_range.mpr hi] at len
      omega
    apply hS.2.2 0 1 (by decide)
    intro i hi
    simpa using allIn i hi
  omega

#print axioms interval_r_first_progression

end Erdos142Patched
