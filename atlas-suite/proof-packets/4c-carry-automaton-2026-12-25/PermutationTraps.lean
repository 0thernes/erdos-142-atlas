import Init
import Std
namespace FourC.Permutation
set_option autoImplicit false
def e3 (b x y z : Int) : Int := x+b*y+b*b*z
def e4 (b w x y z : Int) : Int := w+b*x+b*b*y+b*b*b*z
def sc3 (s : Int → Int) (x y z : Int) : Int := s x+s y+s z
def sc4 (s : Int → Int) (w x y z : Int) : Int := s w+s x+s y+s z

-- Odd base: any translated triple {a,a+1,a+k+1}, B=2k+1.
theorem odd_trap (a k : Int) (hk : 1≤k) :
    let b := 2*k+1
    let x := e3 b (a+1) (a+k+1) a
    let y := e3 b (a+k+1) a (a+1)
    let z := e3 b a (a+k+1) (a+1)
    x+z=2*y ∧ x<y ∧ y<z := by
  dsimp [e3]
  have h1 : 0 < k*(2*k+1) := Int.mul_pos (by omega) (by omega)
  have h2 : 0 < k*(2*k+1)*(0+1) := by simpa using h1
  have h3 : 0 < (2*k)*(k+1) := Int.mul_pos (by omega) (by omega)
  grind

theorem odd_score (s : Int → Int) (a k : Int) :
    sc3 s (a+1) (a+k+1) a = sc3 s (a+k+1) a (a+1) ∧
      sc3 s (a+k+1) a (a+1) = sc3 s a (a+k+1) (a+1) := by
  unfold sc3
  omega

-- Even base: two families and translated/complemented copies.
theorem even_trap4 (a k : Int) (hk : 2≤k) :
    let b := 2*k
    let x := e4 b a (a+1) (a+k) a
    let y := e4 b (a+k) a a (a+1)
    let z := e4 b a a (a+k) (a+1)
    x+z=2*y ∧ x<y ∧ y<z := by
  dsimp only
  have he : e4 (2*k) a (a+1) (a+k) a + e4 (2*k) a a (a+k) (a+1) =
      2*e4 (2*k) (a+k) a a (a+1) := by unfold e4; grind
  have hd : e4 (2*k) (a+k) a a (a+1) - e4 (2*k) a (a+1) (a+k) a =
      (2*k-1)*(2*k+1)*k := by unfold e4; grind
  have hp : 0 < (2*k-1)*(2*k+1)*k :=
    Int.mul_pos (Int.mul_pos (by omega) (by omega)) (by omega)
  exact ⟨he, by omega, by omega⟩

theorem even_score4 (s : Int → Int) (a k : Int) :
    sc4 s a (a+1) (a+k) a = sc4 s (a+k) a a (a+1) ∧
    sc4 s (a+k) a a (a+1) = sc4 s a a (a+k) (a+1) := by
  unfold sc4
  omega

theorem even_trap3 (a k : Int) (hk : 2≤k) :
    let b := 2*k
    let x := e3 b (a+k+1) (a+1) a
    let y := e3 b (a+1) (a+k+1) a
    let z := e3 b (a+k+1) a (a+1)
    x+z=2*y ∧ x<y ∧ y<z := by
  dsimp [e3]
  have h1 : 0 < k*(2*k-1) := Int.mul_pos (by omega) (by omega)
  grind

theorem even_score3 (s : Int → Int) (a k : Int) :
    sc3 s (a+k+1) (a+1) a = sc3 s (a+1) (a+k+1) a ∧
    sc3 s (a+1) (a+k+1) a = sc3 s (a+k+1) a (a+1) := by
  unfold sc3
  omega

theorem complement_preserves_ap3 (b x y z u v w r t l : Int)
    (h : e3 b x y z + e3 b r t l = 2*e3 b u v w) :
    e3 b (b-1-x) (b-1-y) (b-1-z) +
    e3 b (b-1-r) (b-1-t) (b-1-l) =
    2*e3 b (b-1-u) (b-1-v) (b-1-w) := by
  unfold e3 at *
  grind

-- Disjoint triples with at most two selected, plus a short remainder.
theorem odd_density_count (n q r c : Nat) (hr : r<3)
    (hn : n=3*q+r) (hc : c≤2*q+r) : 3*c ≤ 2*n+2 := by omega

-- Disjoint pairs of two-digit columns with cap two per pair.
theorem even_density_count (k q r c : Nat) (hr : r<2)
    (hk : k=2*q+r) (hc : c≤2*q+2*r) : c≤k+1 := by omega

-- Independent exact nonlocal trap in B=7, avoiding the half-offset motifs.
theorem third_cut_ap (u : Int) (_hu : 1≤u) :
    let b := 3*u+1
    let v := 2*u+1
    e3 b v u 0 + e3 b u 0 v = 2*e3 b 0 v u := by
  dsimp [e3]
  grind
theorem third_cut_scores (s : Int→Int) (u : Int) :
    sc3 s (2*u+1) u 0 = sc3 s 0 (2*u+1) u ∧
    sc3 s 0 (2*u+1) u = sc3 s u 0 (2*u+1) := by unfold sc3; omega

-- No strict local potential can certify both opposite carry transitions.
theorem odd_live_potential_impossible (sa sb pneg ppos : Int)
    (h1 : 1 ≤ 2*sb-2*sa+pneg-ppos)
    (h2 : 1 ≤ 2*sa-2*sb+ppos-pneg) : False := by omega

-- Even base: repeated endpoints can enter ±1; adjacent digits return.
theorem even_live_potential_impossible (sa sb sc sd pneg pzero ppos : Int)
    (h1 : 1 ≤ 2*sb-2*sa+pzero-ppos)
    (h2 : 1 ≤ 2*sa-2*sb+pzero-pneg)
    (h3 : 1 ≤ sc-sd+ppos-pzero)
    (h4 : 1 ≤ sd-sc+pneg-pzero) : False := by omega

-- Odd base pair distance (B+1)/2 toggles carry signs; exact.
theorem odd_toggle (k a : Int) :
    (a+k+1)+(a+k+1)-2*a-1=2*k+1 ∧
    a+a-2*(a+k+1)+1= -(2*k+1) := by omega
theorem even_enter (k a : Int) :
    (a+k)+(a+k)-2*a=2*k ∧ a+a-2*(a+k)= -(2*k) := by omega
theorem adjacent_return (a : Int) :
    a+(a+1)-2*(a+1)+1=0 ∧ a+(a+1)-2*a-1=0 := by omega
#print axioms odd_live_potential_impossible
#print axioms even_live_potential_impossible
#print axioms odd_toggle
#print axioms even_enter
#print axioms adjacent_return
#print axioms odd_trap
#print axioms odd_score
#print axioms even_trap4
#print axioms even_score4
#print axioms even_trap3
#print axioms even_score3
#print axioms complement_preserves_ap3
#print axioms odd_density_count
#print axioms even_density_count
#print axioms third_cut_ap
#print axioms third_cut_scores
end FourC.Permutation
