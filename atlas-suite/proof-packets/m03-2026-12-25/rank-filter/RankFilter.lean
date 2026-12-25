import Init
import Std
namespace M03.RankFilter
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
def cubic (a b c : Int) : Int :=
  a*a*a - 2*a*a*c + a*b*b + 3*a*b*c + a*c*c - b*b*b - b*c*c + c*c*c

theorem anisotropic_fin : ∀ a b c : Fin 5,
    cubic a.val b.val c.val % 5 = 0 → a.val = 0 ∧ b.val = 0 ∧ c.val = 0 := by decide

theorem third_diff (a b c u v w : Int) :
    cubic (a+3*u) (b+3*v) (c+3*w) -
    3*cubic (a+2*u) (b+2*v) (c+2*w) +
    3*cubic (a+u) (b+v) (c+w) - cubic a b c = 6*cubic u v w := by
  unfold cubic
  grind

def qline (q0 q1 q2 t : Int) := q0 + q1*t + q2*t*t

theorem quadratic_third_diff (q0 q1 q2 : Int) :
    qline q0 q1 q2 3 - 3*qline q0 q1 q2 2 + 3*qline q0 q1 q2 1 - qline q0 q1 q2 0 = 0 := by
  unfold qline
  omega

theorem graph_direction_zero (a b c u v w q0 q1 q2 : Int)
    (hu : 0 ≤ u ∧ u < 5) (hv : 0 ≤ v ∧ v < 5) (hw : 0 ≤ w ∧ w < 5)
    (h0 : (qline q0 q1 q2 0 - cubic a b c) % 5 = 0)
    (h1 : (qline q0 q1 q2 1 - cubic (a+u) (b+v) (c+w)) % 5 = 0)
    (h2 : (qline q0 q1 q2 2 - cubic (a+2*u) (b+2*v) (c+2*w)) % 5 = 0)
    (h3 : (qline q0 q1 q2 3 - cubic (a+3*u) (b+3*v) (c+3*w)) % 5 = 0) :
    u=0 ∧ v=0 ∧ w=0 := by
  have hc := third_diff a b c u v w
  have hq := quadratic_third_diff q0 q1 q2
  have hz : cubic u v w % 5 = 0 := by omega
  let uf : Fin 5 := ⟨u.toNat, by omega⟩
  let vf : Fin 5 := ⟨v.toNat, by omega⟩
  let wf : Fin 5 := ⟨w.toNat, by omega⟩
  have he1 : (uf.val : Int) = u := by dsimp [uf]; omega
  have he2 : (vf.val : Int) = v := by dsimp [vf]; omega
  have he3 : (wf.val : Int) = w := by dsimp [wf]; omega
  have ha := anisotropic_fin uf vf wf (by simpa only [he1,he2,he3] using hz)
  omega

-- Abstract count envelope: 5^{-3} for base direction zero and
-- 5^{-2} for two independent linear coordinates.
theorem count_ratio_bound (total accepted : Nat)
    (h : 3125 * accepted ≤ total) :
    2 * 625 * accepted < total ∨ total = 0 := by
  omega

-- With at most 1/25 relative numerator and denominator errors,
-- 13/12 < 11/10 is the exact spread comparison.
theorem spread_budget (n d : Nat) (hd : 0 < d) (h : 12*n ≤ 13*d) :
    10*n < 11*d := by omega

-- m = 2r+6, R = 6r+24: rank of every relevant joint nonzero phase
-- is at least 2r+6, as long as the rank loss and triangle bounds hold.
theorem rank_budget (r s : Nat) (hs : s ≤ r) :
    2*r+6 ≤ 2*(2*r+6)-2*s ∧
    2*r+6 ≤ (6*r+24)-6-2*(2*r+6) := by omega

#print axioms anisotropic_fin
#print axioms third_diff
#print axioms quadratic_third_diff
#print axioms graph_direction_zero
#print axioms count_ratio_bound
#print axioms spread_budget
#print axioms rank_budget
end M03.RankFilter
