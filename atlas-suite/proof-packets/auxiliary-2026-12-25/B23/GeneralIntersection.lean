import Intersection
namespace DotB23
open Wave8Apex
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem sa2_scale_raise {N k : Nat} (G : FinAbGroup N) {d : Int}
    {x : Fin N → Int} {y : Fin N → Fin N → Int} (h : SA2Feasible G k d x y)
    (m D : Int) (hm : 0 < m) (hD : m*d ≤ D) :
    SA2Feasible G k D (fun v => m*x v) (fun v z => m*y v z) := by
  have hmn : 0 ≤ m := by omega
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have hp := Int.mul_pos hm h.y0_pos; omega
  · intro v; exact Int.mul_nonneg hmn (h.y1_nonneg v)
  · intro v; have hp := Int.mul_le_mul_of_nonneg_left (h.y1_le v) hmn; omega
  · intro v; rw [h.y2_diag]
  · intro v z; rw [h.y2_symm v z]
  · intro v z; exact Int.mul_nonneg hmn (h.y2_nonneg v z)
  · intro v z; exact Int.mul_le_mul_of_nonneg_left (h.y2_le_left v z) hmn
  · intro v z; have hp := Int.mul_le_mul_of_nonneg_left (h.y2_box v z) hmn; grind
  · intro v a s hs
    have hp := Int.mul_le_mul_of_nonneg_left (h.pos_lift v a s hs) hmn
    rw [sumInt_mul_left]; grind
  · intro v a s hs
    have hp := Int.mul_le_mul_of_nonneg_left (h.neg_lift v a s hs) hmn
    have hsum : sumInt (List.finRange k) (fun j => m*x (G.add a (G.nsmul j.val s))-m*y v (G.add a (G.nsmul j.val s))) =
        sumInt (List.finRange k) (fun j => m*(x (G.add a (G.nsmul j.val s))-y v (G.add a (G.nsmul j.val s)))) := by
      apply sumInt_congr; intro _ _; grind
    rw [hsum,sumInt_mul_left]
    have hmono := Int.mul_le_mul_of_nonneg_left (show m*d-m*x v ≤ D-m*x v by omega) (show 0 ≤ ((k-1:Nat):Int) by omega)
    grind

-- Source natural subtraction casts become integer polynomials only under k≥3.
private theorem k_casts (k : Nat) (hk : 3 ≤ k) :
    ((k*k-k+1:Nat):Int) = ((k:Int)-1)^2+((k:Int)-1)+1 ∧
    ((k-1:Nat):Int) = (k:Int)-1 ∧ ((k-2:Nat):Int) = (k:Int)-2 := by
  have h : k ≤ k*k := Nat.le_mul_self k
  have hc : ((k*k:Nat):Int) = (k:Int)*(k:Int) := Int.natCast_mul k k
  have hD : ((k*k-k+1:Nat):Int) = (k:Int)*(k:Int)-(k:Int)+1 := by omega
  exact ⟨by rw [hD]; grind, by omega, by omega⟩

-- Below and at the crossing, the exact SA2 maximizer is already PSD.
theorem intersection_low_primal {N k : Nat} (G : FinAbGroup N) (hk : 3 ≤ k)
    (hN : k < N) (hReg : IsKRegular G k) (hLow : N ≤ k*k-k+1) :
    ∃ (d : Int) (x : Fin N → Int) (y : Fin N → Fin N → Int),
      SA2Feasible G k d x y ∧ IsLasserre1PSD d x y ∧
      ((k*k-k+1:Nat):Int)*sumFinInt N x = ((k-1:Nat):Int)^2*(N:Int)*d := by
  let a := (k:Int)-1
  let b := a-1
  let D := a^2+a+1
  let p := a^2
  let q := b*a
  obtain ⟨hD,ha,hb⟩ := k_casts k hk
  have ha' : 0 < a := by dsimp [a]; omega
  have hD' : 0 < D := by dsimp [D]; have := int_sq_nonneg a; omega
  have hpq : q ≤ p := by dsimp [q,p,b]; grind
  have hh : (N:Int) ≤ D := by dsimp only [D,a]; omega
  have hs : (N:Int)*p^2 ≤ D*((N:Int)*q+p-q) := by
    have hdiff : D*((N:Int)*q+p-q)-(N:Int)*p^2 = a*(D-(N:Int)) := by dsimp only [D,p,q,b]; grind
    have hp := Int.mul_nonneg (show 0 ≤ a by omega) (show 0 ≤ D-(N:Int) by omega)
    omega
  have hw := sa2_ap_k_tight_witness G k hk hReg
  dsimp only at hw
  rw [hD,ha,hb] at hw
  have hq : (k:Int)-2 = b := by dsimp [b,a]; omega
  rw [hq] at hw
  change SA2Feasible G k D (fun _ => p) (fun x z => if x=z then p else q) ∧ D*sumFinInt N (fun _ => p) = p*(N:Int)*D at hw
  refine ⟨D,fun _ => p,fun x z => if x=z then p else q,hw.1,?_ ,?_⟩
  · exact equicorr_psd (by omega) D p q hD' hpq hs
  · rw [hD,ha]; exact hw.2

-- Above the crossing, scale the exact SA2 moments and raise y0. The gap becomes
-- exactly a Schur complement equality, not only a one-sided upper bound.
theorem intersection_high_primal {N k : Nat} (G : FinAbGroup N) (hk : 3 ≤ k)
    (hN : k < N) (hReg : IsKRegular G k) (hHigh : k*k-k+1 ≤ N) :
    ∃ (d : Int) (x : Fin N → Int) (y : Fin N → Fin N → Int),
      SA2Feasible G k d x y ∧ IsLasserre1PSD d x y ∧
      ((k-1:Nat):Int)*sumFinInt N x = (((k-2:Nat):Int)*(N:Int)+1)*d := by
  let a := (k:Int)-1
  let b := a-1
  let D := a^2+a+1
  let m := b*(N:Int)+1
  let d := a^3*(N:Int)
  let p := m*a^2
  let q := m*(b*a)
  obtain ⟨hD,ha,hb⟩ := k_casts k hk
  have ha' : 0 < a := by dsimp [a]; omega
  have hb' : 0 < b := by dsimp [b,a]; omega
  have hNp : 0 < (N:Int) := by omega
  have hm : 0 < m := by dsimp only [m]; have := Int.mul_pos hb' hNp; omega
  have hgap : p-q = m*a := by dsimp only [p,q,b]; grind
  have hpq : q ≤ p := by have hp := Int.mul_nonneg (show 0 ≤ m by omega) (show 0 ≤ a by omega); omega
  have hd : 0 < d := by
    have hsq := Int.mul_pos ha' ha'
    have hc : 0 < a^3 := by
      have hh : a^3 = a*a*a := by grind
      rw [hh]; exact Int.mul_pos hsq ha'
    exact Int.mul_pos hc hNp
  have hdelta : d-m*D = (N:Int)-D := by dsimp only [d,m,D,b]; grind
  have hh : D ≤ (N:Int) := by dsimp only [D,a]; omega
  have hraise : m*D ≤ d := by omega
  have hs : (N:Int)*p^2 ≤ d*((N:Int)*q+p-q) := by
    have he : (N:Int)*p^2 = d*((N:Int)*q+p-q) := by dsimp only [d,p,q,m,b]; grind
    omega
  have hw := sa2_ap_k_tight_witness G k hk hReg
  dsimp only at hw
  rw [hD,ha,hb] at hw
  have hq : (k:Int)-2 = b := by dsimp [b,a]; omega
  rw [hq] at hw
  change SA2Feasible G k D (fun _ => a^2) (fun x z => if x=z then a^2 else b*a) ∧ D*sumFinInt N (fun _ => a^2) = a^2*(N:Int)*D at hw
  have hf := sa2_scale_raise G hw.1 m d hm hraise
  have hfun : (fun (x z : Fin N) => m*(if x=z then a^2 else b*a)) = (fun x z => if x=z then p else q) := by
    funext x z; by_cases h : x=z <;> simp [p,q,h]
  rw [hfun] at hf
  refine ⟨d,fun _ => p, fun x z => if x=z then p else q,hf,?_ ,?_⟩
  · exact equicorr_psd (by omega) d p q hd hpq hs
  · rw [ha,hb]; unfold sumFinInt; rw [sumInt_const,List.length_finRange]; dsimp only [p,d,m,a,b]; grind

-- The paired bounds and matching feasible optimizers are exposed in one theorem per regime.
theorem intersection_low_exact {N k : Nat} (G : FinAbGroup N) (hk : 3 ≤ k)
    (hN : k < N) (hReg : IsKRegular G k) (hLow : N ≤ k*k-k+1) :
    (∀ (d : Int) (x : Fin N → Int) (y : Fin N → Fin N → Int),
      SA2Feasible G k d x y → IsLasserre1PSD d x y →
      ((k*k-k+1:Nat):Int)*sumFinInt N x ≤ ((k-1:Nat):Int)^2*(N:Int)*d) ∧
    (∃ (d : Int) (x : Fin N → Int) (y : Fin N → Fin N → Int),
      SA2Feasible G k d x y ∧ IsLasserre1PSD d x y ∧
      ((k*k-k+1:Nat):Int)*sumFinInt N x = ((k-1:Nat):Int)^2*(N:Int)*d) :=
  ⟨fun d x y h _ => sa2_ap_k_upper_bound G k hk hN hReg d x y h,
    intersection_low_primal G hk hN hReg hLow⟩

theorem intersection_high_exact {N k : Nat} (G : FinAbGroup N) (hk : 3 ≤ k)
    (hN : k < N) (hReg : IsKRegular G k) (hHigh : k*k-k+1 ≤ N) :
    (∀ (d : Int) (x : Fin N → Int) (y : Fin N → Fin N → Int),
      SA2Feasible G k d x y → IsLasserre1PSD d x y →
      ((k-1:Nat):Int)*sumFinInt N x ≤ (((k-2:Nat):Int)*(N:Int)+1)*d) ∧
    (∃ (d : Int) (x : Fin N → Int) (y : Fin N → Fin N → Int),
      SA2Feasible G k d x y ∧ IsLasserre1PSD d x y ∧
      ((k-1:Nat):Int)*sumFinInt N x = (((k-2:Nat):Int)*(N:Int)+1)*d) :=
  ⟨fun d x y h hp => lasserre1_ap_k_upper_bound G k hk (by omega) hReg d x y h hp,
    intersection_high_primal G hk hN hReg hHigh⟩

-- Exact unnormalized signed crossing identity over integer parameters.
theorem crossing_identity (k N : Int) :
    (k-1)^3*N - (k*k-k+1)*((k-2)*N+1) = N-(k*k-k+1) := by grind

#print axioms intersection_low_exact
#print axioms intersection_high_exact
#print axioms crossing_identity
#print axioms sa2_scale_raise
#print axioms intersection_low_primal
#print axioms intersection_high_primal
end DotB23
