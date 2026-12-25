import Lean
namespace Gaussian
def gauss (p : Int × Int) : Int × Int := (p.1-p.2,p.1+p.2)
def conjG (p : Int × Int) : Int × Int := (p.1+p.2,-p.1+p.2)
theorem factor (p : Int × Int) :
    conjG (gauss p) = (2*p.1,2*p.2) := by
  unfold gauss conjG
  apply Prod.ext <;> simp <;> omega
theorem factor_other (p : Int × Int) :
    gauss (conjG p) = (2*p.1,2*p.2) := by
  unfold gauss conjG
  apply Prod.ext <;> simp <;> omega
theorem mixed_relation (x y z tau : Int × Int)
    (h1 : x.1+z.1=2*y.1) (h2 : x.2+z.2=2*y.2) :
    (x.1+z.1+(conjG (tau.1-(gauss y).1,tau.2-(gauss y).2)).1,
     x.2+z.2+(conjG (tau.1-(gauss y).1,tau.2-(gauss y).2)).2) =
    conjG tau := by
  unfold gauss conjG
  apply Prod.ext <;> simp <;> omega
theorem eisenstein_det_obstruction : ¬ ∃ k : Int, 3*k=4 := by omega
theorem stripe_trap (B a x z w : Int) (hx0 : 0<x) (hx1 : x<a)
    (hz0 : 0<z) (hz1 : z<a) (hw0 : 0<w) (hw1 : w<B-2*a) :
    0<x+z+w ∧ x+z+w<B := by omega
theorem stripe_budget (a : Int) : 2*a + (1-2*a) = 1 := by omega
#print axioms factor
#print axioms factor_other
#print axioms mixed_relation
#print axioms eisenstein_det_obstruction
#print axioms stripe_trap
#print axioms stripe_budget
end Gaussian
