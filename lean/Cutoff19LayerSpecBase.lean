import Cutoff19LayerBase

/-! Arithmetic description of the possible steps across one stretched gap. -/
namespace Cutoff19Layer

def Residue (x : Nat) : Prop :=
  x = 0 ∨ x = 1 ∨ x = 3 ∨ x = 4 ∨ x = 9 ∨ x = 10 ∨ x = 12 ∨ x = 13

def Hit (q i n : Nat) : Prop :=
  ∃ a x : Nat, a ≤ q ∧ Residue x ∧ n = 27*a+x+(if i < a then 1 else 0)

/-- The six offsets are shared by all gaps. The seventh misses one central gap. -/
def Spec (q i d : Nat) : Prop :=
  (∃ t : Nat, 0 < t ∧ 2*t ≤ q ∧
    (d+4 = 27*t ∨ d+1 = 27*t ∨ d = 27*t ∨ d = 27*t+1 ∨ d = 27*t+2 ∨ d = 27*t+5)) ∨
  (∃ t : Nat, 0 < t ∧ 2*t+1 ≤ q ∧ (q ≠ 2*t+1 ∨ i ≠ t) ∧ d = 27*t+14)

end Cutoff19Layer
