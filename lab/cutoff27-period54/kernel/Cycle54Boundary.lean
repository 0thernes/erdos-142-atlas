import Cycle54Parity
import Cycle54Exact

/-! Exact jump at the antipodal step, with both adjacent boundaries. -/
namespace Cycle54

/-- Admitting one more forbidden step at D=27 removes four occupied sites
from the optimum. D=54 removes every nonempty support. -/
theorem boundaries :
    attained 26 22 ∧
    (∀ D, 27 ≤ D → D ≤ 53 → attained D 18) ∧
    (∀ D, 54 ≤ D → attained D 0) :=
  ⟨exact26, fun _ lo hi => exact54 lo hi, fun _ h => zero54 h⟩

#print axioms boundaries
end Cycle54
