import Transfer
import Geometry

namespace Prefix

/-- The number of allowed digits in two half-separated intervals is at
most 3q/5 + 20 under the all-depth prefix test. Oddness is unnecessary. -/
theorem two_band_bound {q L U H V : Nat}
    (hLU : L ≤ U) (hU : 2*U ≤ q) (hH : q ≤ 2*H)
    (hHV : H ≤ V) (hV : V ≤ q) (pass : Pass q L U H V) :
    5*((U-L)+(V-H)) ≤ 3*q + 100 := by
  apply Classical.byContradiction
  intro h
  obtain ⟨rows, balance, bad⟩ := Geometry.dense_rows
    (q:=q) (L:=L) (U:=U-4) (H:=H) (V:=V-4)
    (by omega) (by omega) hH (by omega) (by omega) (by omega)
  exact transfer (by omega) hU hH hV (by omega) rows balance bad pass

#print axioms two_band_bound
end Prefix
