/- Arithmetic at a unique maximum of size r.
Here m and z are the numbers of inclusion-maximal sets of sizes
r-1 and r-2. The multiset of deletions down to r-2 has w entries
in excess of its number of distinct members. The paper supplies
the counting identity and identifies the preceding count with r+m. -/
import Init

namespace IntervalSingleton

/-- The doubled identity for the total coefficient a at level r-2. -/
def Count (r m a w z : Nat) : Prop :=
  2*a + 2*w = 2*z + r*(r-1) + 2*(r-1)*m

/-- A negative top minor is equivalent to enough maximal sets at
level r-2, including the penalty for repeated shadow entries. -/
theorem failure {r m a w z : Nat} (hr : 2 ≤ r) (count : Count r m a w z) :
    (r+m)^2 < a ↔ r*(r+1) + 2*(r+1)*m + 2*m*m + 2*w < 2*z := by
  have identity :
      2*((r+m)^2) =
        r*(r-1) + 2*(r-1)*m + (r*(r+1) + 2*(r+1)*m + 2*m*m) := by
    cases r with
    | zero => omega
    | succ t =>
      simp only [Nat.add_sub_cancel]
      grind
  unfold Count at count
  omega

theorem lower74 {w z : Nat} (count : Count 22 256 79166 w z) :
    73559 ≤ z := by
  unfold Count at count
  omega

theorem lower104 {w z : Nat} (count : Count 28 240 76618 w z) :
    69760 ≤ z := by
  unfold Count at count
  omega

#print axioms failure
#print axioms lower74
#print axioms lower104

end IntervalSingleton
