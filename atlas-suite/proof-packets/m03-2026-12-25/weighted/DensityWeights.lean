import WeightedGVN
namespace M03.Weighted
open Wave8Crowns Wave8Crowns.AdditiveCore Wave8Crowns.BertrandPrimes
open Wave8Crowns.RationalFourier Wave8Crowns.RationalDFT Wave8Crowns.BohrSets
open Wave8Crowns.FourierHelpers Wave8Crowns.BSGAndRuzsaModel
open Wave8Crowns.GowersU3InverseZ Wave8Crowns.Gowers1998R4Z

def sq (a : QRat) := a*a

private theorem square_product (a b : QRat) : sq (a*b) ≈q sq a*sq b := by
  unfold sq QRat.eqv
  change ((a.num*b.num)*(a.num*b.num))*((((a.den*a.den)*(b.den*b.den)):Nat):Int) =
    ((a.num*a.num)*(b.num*b.num))*((((a.den*b.den)*(a.den*b.den)):Nat):Int)
  simp only [Int.natCast_mul]; grind

private theorem qmul_nonneg {a b : QRat} (ha : QRat.zero ≤ a) (hb : QRat.zero ≤ b) :
    QRat.zero ≤ a*b := by
  change (0 : Int) * (a.den : Int) ≤ a.num * 1 at ha
  change (0 : Int) * (b.den : Int) ≤ b.num * 1 at hb
  change (0 : Int) * ((a.den * b.den : Nat) : Int) ≤ (a.num * b.num) * 1
  have h1 : 0 ≤ a.num * b.num := Int.mul_nonneg (by omega) (by omega)
  omega
private theorem sq_le_one (a : QRat) (h : qAbs a ≤ QRat.one) : sq a ≤ QRat.one := by
  have h1 := qAbs_sq_eqv a
  have h2 := QRat.mul_le_mul_of_nonneg_left (qAbs_nonneg a) h
  have h3 := QRat.mul_le_mul_of_nonneg_right h (by decide : QRat.zero ≤ QRat.one)
  exact QRat.le_of_eqv_left (QRat.eqv_symm h1) (QRat.le_trans h2 (QRat.le_of_eqv_right h3 (by decide)))

/-- A cyclic shift followed by a nonzero prime-field dilation preserves the entire square mass. -/
theorem shift_scale_mass {P : Nat} (hP : IsPrimeNat P) {t : Nat} (ht : 1 ≤ t) (htP : t<P)
    (g : Nat→QRat) (x : Nat) :
    rSum (List.range P) (fun h => sq (g ((x+t*h)%P))) ≈q W0 P g := by
  have hp : 0<P := by have := hP.1; omega
  have h := rSum_scale_range hP ht htP (fun h => sq (g ((x+h)%P)))
  have hs : rSum (List.range P) (fun h => sq (g ((x+t*h)%P))) ≈q
      rSum (List.range P) (fun h => sq (g ((x+(t*h)%P)%P))) := by
    apply rSum_eqv_congr; intro h _
    rw [Nat.add_mod_mod]; exact QRat.eqv_refl _
  have hx := rSum_shift_range hp x (fun y => sq (g y))
  have hc : rSum (List.range P) (fun h => sq (g ((x+h)%P))) ≈q W0 P g := by
    apply QRat.eqv_trans (rSum_eqv_congr _ (fun h _ => ?_)) hx
    rw [Nat.add_comm]; exact QRat.eqv_refl _
  exact QRat.eqv_trans hs (QRat.eqv_trans h hc)

theorem W1_exact {P t : Nat} (hP : IsPrimeNat P) (ht : 1≤t) (htP : t<P) (g : Nat→QRat) :
    W1 P t g ≈q W0 P g*W0 P g := by
  unfold W1
  have h0 : rSum (List.range P) (fun h => rSum (List.range P) (fun x => diffFunc P (t*h) g x*diffFunc P (t*h) g x)) ≈q
      rSum (List.range P) (fun h => rSum (List.range P) (fun x => sq (g x)*sq (g ((x+t*h)%P)))) := by
    apply rSum_eqv_congr; intro h _
    apply rSum_eqv_congr; intro x _
    exact square_product _ _
  have h1 := rSum_swap (List.range P) (List.range P) (fun h x => sq (g x)*sq (g ((x+t*h)%P)))
  have h2 : rSum (List.range P) (fun x => rSum (List.range P) (fun h => sq (g x)*sq (g ((x+t*h)%P)))) ≈q
    rSum (List.range P) (fun x => sq (g x)*W0 P g) := by
    apply rSum_eqv_congr; intro x _
    exact QRat.eqv_trans (rSum_mul_left _ _ _) (QRat.eqv_mul_congr (QRat.eqv_refl _) (shift_scale_mass hP ht htP g x))
  have h3 : rSum (List.range P) (fun x => sq (g x)*W0 P g) ≈q W0 P g*W0 P g := by
    have h := rSum_mul_left (List.range P) (W0 P g) (fun x => sq (g x))
    exact QRat.eqv_trans (rSum_eqv_congr _ (fun x _ => QRat.mul_comm_eqv _ _)) h
  exact QRat.eqv_trans h0 (QRat.eqv_trans h1 (QRat.eqv_trans h2 h3))

theorem W2_le_cube {P t u : Nat} (hP : IsPrimeNat P) (ht : 1≤t) (htP : t<P)
    (hu : 1≤u) (huP : u<P) (g : Nat→QRat)
    (hg : ∀ x, x<P → qAbs (g x) ≤ QRat.one) :
    W2 P t u g ≤ (W0 P g*W0 P g)*W0 P g := by
  have hp : 0<P := by have := hP.1; omega
  let V : Nat→Nat→Nat→QRat := fun h k x => sq (g x)*sq (g ((x+t*h)%P))*sq (g ((x+u*k)%P))
  have hpoint (h k x : Nat) (_hx : x<P) :
    diffFunc P (u*k) (diffFunc P (t*h) g) x*diffFunc P (u*k) (diffFunc P (t*h) g) x ≤ V h k x := by
    let a := g x
    let b := g ((x+t*h)%P)
    let c := g ((x+u*k)%P)
    let d := g ((((x+u*k)%P)+t*h)%P)
    have h1 : sq ((a*b)*(c*d)) ≈q V h k x * sq d := by
      have h2 := QRat.eqv_trans (square_product (a*b) (c*d)) (QRat.eqv_mul_congr (square_product a b) (square_product c d))
      exact QRat.eqv_trans h2 (QRat.eqv_symm (QRat.mul_assoc_eqv _ _ _))
    have hV : QRat.zero ≤ V h k x :=
      qmul_nonneg (qmul_nonneg (QRat.sq_nonneg _) (QRat.sq_nonneg _)) (QRat.sq_nonneg _)
    have hd := sq_le_one d (hg _ (Nat.mod_lt _ hp))
    exact QRat.le_of_eqv_left h1 (QRat.le_of_eqv_right
      (QRat.mul_le_mul_of_nonneg_left hV hd) (QRat.mul_one_eqv _))
  have h0 : W2 P t u g ≤ rSum (List.range P) (fun h => rSum (List.range P) (fun k => rSum (List.range P) (fun x => V h k x))) := by
    exact rSum_le_rSum _ (fun h _ => rSum_le_rSum _ (fun k _ => rSum_le_rSum _ (fun x hx => hpoint h k x (List.mem_range.mp hx))))
  have hs1 := rSum_eqv_congr (List.range P) (fun h _ => rSum_swap (List.range P) (List.range P) (fun k x => V h k x))
  have hs2 := rSum_swap (List.range P) (List.range P) (fun h x => rSum (List.range P) (fun k => V h k x))
  have h3 : rSum (List.range P) (fun x => rSum (List.range P) (fun h => rSum (List.range P) (fun k => V h k x))) ≈q
    rSum (List.range P) (fun x => rSum (List.range P) (fun h => (sq (g x)*sq (g ((x+t*h)%P)))*W0 P g)) := by
    apply rSum_eqv_congr; intro x _
    apply rSum_eqv_congr; intro h _
    exact QRat.eqv_trans (rSum_mul_left _ _ _) (QRat.eqv_mul_congr (QRat.eqv_refl _) (shift_scale_mass hP hu huP g x))
  have h4 : rSum (List.range P) (fun x => rSum (List.range P) (fun h => (sq (g x)*sq (g ((x+t*h)%P)))*W0 P g)) ≈q
    rSum (List.range P) (fun x => (sq (g x)*W0 P g)*W0 P g) := by
    apply rSum_eqv_congr; intro x _
    have h : rSum (List.range P) (fun h => (sq (g x)*sq (g ((x+t*h)%P)))*W0 P g) ≈q
      rSum (List.range P) (fun h => sq (g x)*(W0 P g*sq (g ((x+t*h)%P)))) := by
      apply rSum_eqv_congr; intro h _
      exact QRat.eqv_trans (QRat.mul_assoc_eqv _ _ _) (QRat.eqv_mul_congr (QRat.eqv_refl _) (QRat.mul_comm_eqv _ _))
    have h' := rSum_mul_left (List.range P) (sq (g x)) (fun h => W0 P g*sq (g ((x+t*h)%P)))
    have h'' := rSum_mul_left (List.range P) (W0 P g) (fun h => sq (g ((x+t*h)%P)))
    exact QRat.eqv_trans h (QRat.eqv_trans h' (QRat.eqv_trans (QRat.eqv_mul_congr (QRat.eqv_refl _) h'') (QRat.eqv_trans
      (QRat.eqv_mul_congr (QRat.eqv_refl _) (QRat.eqv_mul_congr (QRat.eqv_refl _) (shift_scale_mass hP ht htP g x)))
      (QRat.eqv_symm (QRat.mul_assoc_eqv _ _ _)))))
  have h5 : rSum (List.range P) (fun x => (sq (g x)*W0 P g)*W0 P g) ≈q (W0 P g*W0 P g)*W0 P g := by
    have h : rSum (List.range P) (fun x => (sq (g x)*W0 P g)*W0 P g) ≈q
      rSum (List.range P) (fun x => (W0 P g*W0 P g)*sq (g x)) := by
      apply rSum_eqv_congr; intro x _
      exact QRat.eqv_trans (QRat.mul_assoc_eqv _ _ _) (QRat.mul_comm_eqv _ _)
    have h' := rSum_mul_left (List.range P) (W0 P g*W0 P g) (fun x => sq (g x))
    exact QRat.eqv_trans h h'
  exact QRat.le_of_eqv_right h0 (QRat.eqv_trans hs1 (QRat.eqv_trans hs2 (QRat.eqv_trans h3 (QRat.eqv_trans h4 h5))))

theorem u2_nonneg (P : Nat) (hp : 0<P) (g : Nat→QRat) : QRat.zero ≤ U2Raw P g := by
  unfold U2Raw
  have h1 := rSum_swap (List.range P) (List.range P) (fun x a => rSum (List.range P) (fun b =>
    g x*g ((x+a)%P)*g ((x+b)%P)*g ((x+a+b)%P)))
  have h2 : rSum (List.range P) (fun a => rSum (List.range P) (fun x => rSum (List.range P) (fun b =>
    g x*g ((x+a)%P)*g ((x+b)%P)*g ((x+a+b)%P)))) ≈q
    rSum (List.range P) (fun a => rSum (List.range P) (fun x => rSum (List.range P) (fun y =>
      diffFunc P a g x*diffFunc P a g y))) := by
    apply rSum_eqv_congr; intro a _
    apply rSum_eqv_congr; intro x _
    have h := rSum_shift_range hp x (fun y => diffFunc P a g x*diffFunc P a g y)
    apply QRat.eqv_trans ?_ h
    apply rSum_eqv_congr; intro b _
    unfold diffFunc
    have he : ((b+x)%P+a)%P=(x+a+b)%P := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
    rw [he, Nat.add_comm b x]
    exact QRat.mul_assoc_eqv _ _ _
  have h3 := rSum_eqv_congr (List.range P) (fun a _ => QRat.eqv_symm (rSum_sq_expand (List.range P) (diffFunc P a g)))
  have h4 := rSum_nonneg (List.range P) (fun a _ => QRat.sq_nonneg (rSum (List.range P) (diffFunc P a g)))
  exact QRat.le_of_eqv_right h4 (QRat.eqv_symm (QRat.eqv_trans h1 (QRat.eqv_trans h2 h3)))

theorem u3_nonneg (P : Nat) (hp : 0<P) (g : Nat→QRat) : QRat.zero ≤ U3Raw P g := by
  exact rSum_nonneg _ (fun h _ => u2_nonneg P hp _)

private theorem subMod_pos_lt {P a b : Nat} (hp : 0<P) (ha : a<P) (hb : b<P) (hne : a≠b) :
    1≤subMod P a b ∧ subMod P a b<P := by
  refine ⟨?_,subMod_lt hp _ _⟩
  by_cases h : subMod P a b=0
  · have h1 := addMod_subMod_cancel hp ha b
    rw [h,addMod_zero_left hb] at h1
    exact False.elim (hne h1.symm)
  · omega

/-- Full weighted bound with a single square-mass cap M shared by the
three non-target factors. Exponent 11 replaces the cardinality-only
loss: four powers from first, four from second, three from third. -/
theorem weighted_gvn_density_cap {P s0 s1 s2 s3 : Nat} (hP : IsPrimeNat P)
    (hs0 : s0<P) (hs1 : s1<P) (hs2 : s2<P) (hs3 : s3<P)
    (h01 : s0≠s1) (h02 : s0≠s2) (h03 : s0≠s3)
    (h12 : s1≠s2) (h13 : s1≠s3) (h23 : s2≠s3)
    (g0 g1 g2 g3 : Nat→QRat) (M : QRat)
    (hg0 : ∀ x, x<P → qAbs (g0 x)≤QRat.one)
    (hg1 : ∀ x, x<P → qAbs (g1 x)≤QRat.one)
    (hg2 : ∀ x, x<P → qAbs (g2 x)≤QRat.one)
    (hg3 : ∀ x, x<P → qAbs (g3 x)≤QRat.one)
    (h0 : W0 P g0≤M) (h1 : W0 P g1≤M) (h2 : W0 P g2≤M) :
    let F := slopeForm P s0 s1 s2 s3 g0 g1 g2 g3
    let F2 := F*F
    let F4 := F2*F2
    let M2 := M*M
    let M4 := M2*M2
    let M8 := M4*M4
    F4*F4 ≤ (M8*(M2*M))*(QRat.ofNat P*U3Raw P g3) := by
  dsimp only
  have hp : 0<P := by have := hP.1; omega
  let A := W0 P g0
  let B := W1 P (subMod P s1 s0) g1
  let C := W2 P (subMod P s2 s0) (subMod P s2 s1) g2
  let K := (A*A)*B
  have hB := W1_exact hP (subMod_pos_lt hp hs1 hs0 h01.symm).1 (subMod_pos_lt hp hs1 hs0 h01.symm).2 g1
  have hC := W2_le_cube hP (subMod_pos_lt hp hs2 hs0 h02.symm).1 (subMod_pos_lt hp hs2 hs0 h02.symm).2
      (subMod_pos_lt hp hs2 hs1 h12.symm).1 (subMod_pos_lt hp hs2 hs1 h12.symm).2 g2 hg2
  have hM := QRat.le_trans (w0_nonneg P g0) h0
  have hW1 := qrat_sq_le_sq (w0_nonneg P g1) h1
  have hb : B ≤ M*M := QRat.le_of_eqv_left hB hW1
  have hW2 := qrat_sq_le_sq (w0_nonneg P g2) h2
  have hc : C ≤ (M*M)*M := QRat.le_trans hC
    (QRat.le_trans (QRat.mul_le_mul_of_nonneg_right hW2 (w0_nonneg P g2))
      (QRat.mul_le_mul_of_nonneg_left (QRat.sq_nonneg M) h2))
  have hk : K ≤ (M*M)*(M*M) := by
    exact QRat.le_trans (QRat.mul_le_mul_of_nonneg_right (qrat_sq_le_sq (w0_nonneg P g0) h0) (w1_nonneg _ _ _))
      (QRat.mul_le_mul_of_nonneg_left (QRat.sq_nonneg M) hb)
  have hk2 := qrat_sq_le_sq (qmul_nonneg (QRat.sq_nonneg A) (w1_nonneg _ _ _)) hk
  have hc0 : QRat.zero≤C := rSum_nonneg _ (fun h _ => rSum_nonneg _ (fun k _ => rSum_nonneg _ (fun x _ => QRat.sq_nonneg _)))
  have hKC := QRat.le_trans (QRat.mul_le_mul_of_nonneg_right hk2 hc0)
    (QRat.mul_le_mul_of_nonneg_left (QRat.sq_nonneg ((M*M)*(M*M))) hc)
  have h := weighted_gvn hP hs0 hs1 hs2 hs3 h01 h02 h03 h12 h13 h23 g0 g1 g2 g3 hg0 hg1 hg2 hg3
  exact QRat.le_trans h (QRat.mul_le_mul_of_nonneg_right hKC (qmul_nonneg (qrat_ofNat_nonneg P) (u3_nonneg P hp g3)))

#print axioms u2_nonneg
#print axioms u3_nonneg
#print axioms weighted_gvn_density_cap
#print axioms shift_scale_mass
#print axioms W1_exact
#print axioms W2_le_cube
end M03.Weighted
