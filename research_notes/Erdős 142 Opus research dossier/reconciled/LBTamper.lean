/-
AI-assisted working document, not peer-reviewed.
Prepared for the user by claude-sonnet-5-5 (repo campaign, Lean backlog builder), 2026-12-01 PT.
LBTamper.lean : NEGATIVE tests. Every `example` below is false on purpose and must be REJECTED by the kernel.
The expected outcome of elaborating this file is exactly four errors.
-/
import LBSketches
open LB

example : rd 3 9 = 4 := by decide +kernel                                   -- T1 off-by-one value
example : rd 3 9 ≤ rd 3 3 * rd 3 3 := by decide +kernel                     -- T2 submultiplicativity (false at 9)
example : cycFree 19 19 ({7, 9, 12, 13, 16, 18} : Finset ℕ) := by decide     -- T3 step 19 is the first progression
example : fb 3 (Finset.Icc 1 1) 2 = 1 := by decide +kernel                  -- T4 AAR1 witness has size 2
