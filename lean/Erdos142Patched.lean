import Erdos142Core

/-
Erdős #142 — the patched open problem (P10).

STATUS: Erdős #142 remains OPEN. This file is an intentional incomplete marker, not a
proof and not a certified theorem. The `sorry` below is deliberate.

The definitions (`APFreeList`, `r`, `RelOne`, `Formula`) and every proved lemma live in
`Erdos142Core.lean`. This module holds only the open conjecture, as an explicit
`sorry`-marked Lean will. Nothing else in the package imports it, so the proved modules
stay free of `sorryAx`. The general statement has one `sorry`; the three-term case is a
specialization of it and inherits `sorryAx` without a second admission.
-/

namespace Erdos142Patched

/-! ### The patched open problem -/

/-- **Erdős #142, patched statement.** For every fixed `k ≥ 3` there is an
    explicit formula `g` in the grammar with `r k N / g.eval N → 1`.
    This version asks for an expression in the particular grammar above.
    The existence of such an expression is the open assumption. -/
theorem erdos_142_patched (k : Nat) (hk : 3 ≤ k) :
    ∃ g : Formula, RelOne (fun N => r k N) (fun N => g.eval N) := by
  sorry

/-- The patched statement for the k = 3 case alone (SciNet's acceptance rule). -/
theorem erdos_142_patched_three :
    ∃ g : Formula, RelOne (fun N => r 3 N) (fun N => g.eval N) :=
  erdos_142_patched 3 (by decide)

end Erdos142Patched

