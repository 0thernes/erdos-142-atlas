import Balance
import Digits

namespace Geometry
variable {q L U H V : Nat}

theorem dense_rows (hLU : L ≤ U) (hU : 2*U ≤ q) (hH : q ≤ 2*H)
    (hHV : H ≤ V) (hV : V ≤ q) (hd : 3*q + 60 < 5*((U-L)+(V-H))) :
    ∃ rows : List (Row q L U H V),
      (∀ i ≤ 4, (rows.map fun r => r.h i % 2).sum = (rows.map fun r => r.h 0 % 2).sum) ∧
      (∃ r ∈ rows, ¬ Affine r.h) := by
  have D : Bands q L U H V := ⟨hLU,hU,hH,hHV,hV,hd⟩
  obtain ⟨⟨r,up⟩,⟨u,down⟩⟩ := signs D
  obtain ⟨s,rs⟩ := reverseRow D r (stepPos D r (by omega))
  obtain ⟨v,uv⟩ := reverseRow D u (stepPos D u (by omega))
  obtain ⟨⟨a,alt⟩,⟨b,anti⟩⟩ := alternating D
  exact combine r s u v a b up down rs uv alt anti

#print axioms dense_rows
end Geometry
