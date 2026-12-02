import GrokMaxCardBitmaskExt46

/-!
# Master theorem: `r 3 N = A003002(N)` for every `0 ≤ N ≤ 46`

No new `decide`.  Assembles `MaxCardBitmask.r3_table_0_to_44` with
`GrokMaxCardBitmaskExt.r3_45` and `GrokMaxCardBitmaskExt46.r3_46`.
Hooked into default CI together with those two targets (each measured
under 5 GiB).  `r3_47` is proved in `GrokMaxCardBitmaskExt47.lean` but
that slice peaked at 8.86 GiB and is not a default CI target.
-/

namespace GrokMaxCardBitmaskExtTable

open Erdos142Patched MaxCardBitmask GrokMaxCardBitmaskExt GrokMaxCardBitmaskExt46

def a003002_0_to_46 : List Nat := caps46

theorem a003002_0_to_46_length : a003002_0_to_46.length = 47 := caps46_length

theorem a003002_0_to_46_prefix (N : Nat) (hN : N < 45) :
    a003002_0_to_46.getD N 0 = a003002.getD N 0 := by
  have hcases :
      N = 0 ∨ N = 1 ∨ N = 2 ∨ N = 3 ∨ N = 4 ∨ N = 5 ∨ N = 6 ∨ N = 7 ∨
      N = 8 ∨ N = 9 ∨ N = 10 ∨ N = 11 ∨ N = 12 ∨ N = 13 ∨ N = 14 ∨ N = 15 ∨
      N = 16 ∨ N = 17 ∨ N = 18 ∨ N = 19 ∨ N = 20 ∨ N = 21 ∨ N = 22 ∨ N = 23 ∨
      N = 24 ∨ N = 25 ∨ N = 26 ∨ N = 27 ∨ N = 28 ∨ N = 29 ∨ N = 30 ∨ N = 31 ∨
      N = 32 ∨ N = 33 ∨ N = 34 ∨ N = 35 ∨ N = 36 ∨ N = 37 ∨ N = 38 ∨ N = 39 ∨
      N = 40 ∨ N = 41 ∨ N = 42 ∨ N = 43 ∨ N = 44 := by omega
  simp only [a003002_0_to_46] at *
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    <;> rfl

/-- **Master Theorem**: `Erdos142Patched.r 3 N = A003002(N)` for every `0 ≤ N ≤ 46`. -/
theorem r3_table_0_to_46 (N : Nat) (hN : N ≤ 46) :
    r 3 N = a003002_0_to_46.getD N 0 := by
  by_cases h44 : N ≤ 44
  · have heq := r3_table_0_to_44 N h44
    have hpref := a003002_0_to_46_prefix N (by omega)
    rw [hpref]
    exact heq
  · have hcases : N = 45 ∨ N = 46 := by omega
    rcases hcases with rfl | rfl
    · have : a003002_0_to_46.getD 45 0 = 16 := rfl
      rw [this]; exact r3_45
    · have : a003002_0_to_46.getD 46 0 = 16 := rfl
      rw [this]; exact r3_46

end GrokMaxCardBitmaskExtTable
