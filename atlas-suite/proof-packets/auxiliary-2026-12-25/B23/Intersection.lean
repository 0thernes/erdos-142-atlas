import Wave8Apex.AllKSA2LasserreAnd5APExtremals

namespace DotB23
open Wave8Apex
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem sumDiag {N : Nat} (x : Fin N) (v : Int) (l : List (Fin N))
    (h : l.Nodup) : sumInt l (fun z => if x = z then v else 0) = (if x ∈ l then v else 0) := by
  induction l with
  | nil => simp [sumInt]
  | cons a t ih =>
    have hnt := List.nodup_cons.mp h
    by_cases hxa : x = a
    · subst a; simp [sumInt, ih hnt.2, hnt.1]
    · simp [sumInt, ih hnt.2, hxa]

private theorem equicorr_quad {N : Nat} (p q : Int) (c : Fin N → Int) :
    sumFinInt N (fun x => sumFinInt N (fun z => c x * c z * (if x = z then p else q))) =
      q * (sumFinInt N c)^2 + (p-q) * sumFinInt N (fun x => c x ^ 2) := by
  unfold sumFinInt
  have inner (x : Fin N) : sumInt (List.finRange N) (fun z => c x * c z * (if x = z then p else q)) =
      q * c x * sumInt (List.finRange N) c + (p-q) * c x ^ 2 := by
    have h1 : sumInt (List.finRange N) (fun z => c x * c z * (if x = z then p else q)) =
        sumInt (List.finRange N) (fun z => (q*c x)*c z + if x = z then (p-q)*c x^2 else 0) := by
      apply sumInt_congr
      intro z _
      by_cases h : x = z
      · subst z; simp; grind
      · simp [h]; grind
    rw [h1, sumInt_add, sumInt_mul_left, sumDiag x _ _ (List.nodup_finRange N)]
    simp
  rw [sumInt_congr _ (fun x _ => inner x), sumInt_add, sumInt_mul_left]
  have hx : sumInt (List.finRange N) (fun x => q * c x * sumInt (List.finRange N) c) =
      q * (sumInt (List.finRange N) c)^2 := by
    rw [sumInt_mul_right, sumInt_mul_left]; grind
  rw [hx]

theorem equicorr_psd {N : Nat} (hN : 0 < N) (d p q : Int) (hd : 0 < d)
    (hpq : q ≤ p) (hdet : (N:Int) * p^2 ≤ d*((N:Int)*q + p-q)) :
    IsLasserre1PSD (N:=N) d (fun _ => p) (fun x z => if x=z then p else q) := by
  intro c0 c
  have hlin : sumFinInt N (fun x => c x * p) = sumFinInt N c * p := by
    unfold sumFinInt; rw [sumInt_mul_right]
  rw [hlin, equicorr_quad]
  let s := sumFinInt N c
  let t := sumFinInt N (fun x => c x ^ 2)
  have hcs : s^2 ≤ (N:Int)*t := by
    have h := cauchy_schwarz_const_int (List.finRange N) c
    rw [List.length_finRange] at h
    exact h
  have h1 : 0 ≤ d*(p-q) * ((N:Int)*t - s^2) := by
    exact Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
  have h2 : 0 ≤ (d*((N:Int)*q+p-q) - (N:Int)*p^2) * s^2 :=
    Int.mul_nonneg (by omega) (int_sq_nonneg _)
  have h3 : 0 ≤ (N:Int)*(d*c0+p*s)^2 := Int.mul_nonneg (by omega) (int_sq_nonneg _)
  change 0 ≤ c0^2*d+2*c0*(s*p)+(q*s^2+(p-q)*t)
  have heq : (N:Int)*d*(c0^2*d+2*c0*(s*p)+(q*s^2+(p-q)*t)) =
      (N:Int)*(d*c0+p*s)^2 + d*(p-q)*((N:Int)*t-s^2) +
      (d*((N:Int)*q+p-q)-(N:Int)*p^2)*s^2 := by grind
  have hpos : 0 < (N:Int)*d := Int.mul_pos (by omega) hd
  by_cases h : 0 ≤ c0^2*d+2*c0*(s*p)+(q*s^2+(p-q)*t)
  · exact h
  · exfalso
    have hneg : (N:Int)*d*(c0^2*d+2*c0*(s*p)+(q*s^2+(p-q)*t)) < 0 :=
      Int.mul_neg_of_pos_of_neg hpos (by omega)
    omega

-- Every finite constraint is literally the pinned model, including all negative lifts.
def G13 : FinAbGroup 13 := cyclicGroup 13 (by decide)
def G17 : FinAbGroup 17 := cyclicGroup 17 (by decide)

theorem reg13 : IsKRegular G13 4 := by
  intro j hj hlt
  have h : j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases h with h|h|h
  · subst j; exact ⟨fun x => x, by decide, by decide⟩
  · subst j; exact ⟨fun x => ⟨(7*x.val)%13, by omega⟩, by decide, by decide⟩
  · subst j; exact ⟨fun x => ⟨(9*x.val)%13, by omega⟩, by decide, by decide⟩

theorem reg17 : IsKRegular G17 4 := by
  intro j hj hlt
  have h : j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases h with h|h|h
  · subst j; exact ⟨fun x => x, by decide, by decide⟩
  · subst j; exact ⟨fun x => ⟨(9*x.val)%17, by omega⟩, by decide, by decide⟩
  · subst j; exact ⟨fun x => ⟨(6*x.val)%17, by omega⟩, by decide, by decide⟩

def y13 (x z : Fin 13) : Int := if x=z then 9 else 6
def y17 (x z : Fin 17) : Int := if x=z then 105 else 70

theorem feasible13 : SA2Feasible G13 4 13 (fun _ => 9) y13 := by
  exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩

theorem feasible17 : SA2Feasible G17 4 153 (fun _ => 105) y17 := by
  exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩

theorem psd13 : IsLasserre1PSD 13 (fun _ => 9) y13 :=
  equicorr_psd (by decide) 13 9 6 (by decide) (by decide) (by decide)

theorem psd17 : IsLasserre1PSD 153 (fun _ => 105) y17 :=
  equicorr_psd (by decide) 153 105 70 (by decide) (by decide) (by decide)

theorem upper13 (d : Int) (x : Fin 13 → Int) (y : Fin 13 → Fin 13 → Int)
    (h : SA2Feasible G13 4 d x y) : sumFinInt 13 x ≤ 9*d := by
  have hu := sa2_ap_k_upper_bound G13 4 (by decide) (by decide) reg13 d x y h
  change 13*sumFinInt 13 x ≤ 117*d at hu
  omega

theorem upper17 (d : Int) (x : Fin 17 → Int) (y : Fin 17 → Fin 17 → Int)
    (h : SA2Feasible G17 4 d x y) (hp : IsLasserre1PSD d x y) : 3*sumFinInt 17 x ≤ 35*d := by
  exact lasserre1_ap_k_upper_bound G17 4 (by decide) (by decide) reg17 d x y h hp

theorem exact13_objective : sumFinInt 13 (fun _ => 9) = 9 * 13 := by decide
theorem exact17_objective : 3*sumFinInt 17 (fun _ => 105) = 35 * 153 := by decide

theorem strict17_gap : (35 : Int)*13 < 9*17*3 := by decide

-- Explicitly record the source-model SA2-only optimum and rejected matrix.
def saY17 (x z : Fin 17) : Int := if x=z then 9 else 6

theorem sa2upper17 (d : Int) (x : Fin 17 → Int) (y : Fin 17 → Fin 17 → Int)
    (h : SA2Feasible G17 4 d x y) : 13*sumFinInt 17 x ≤ 153*d := by
  exact sa2_ap_k_upper_bound G17 4 (by decide) (by decide) reg17 d x y h

theorem sa2witness17 : SA2Feasible G17 4 13 (fun _ => 9) saY17 :=
  (sa2_ap_k_tight_witness G17 4 (by decide) reg17).1

theorem sa2objective17 : sumFinInt 17 (fun _ => 9) = 153 := by decide

theorem rejected17 : ¬ IsLasserre1PSD 13 (fun _ : Fin 17 => 9) saY17 :=
  lasserre1_refutes_sa2_all_k 4 17 (by decide) (by decide)

#print axioms sa2upper17
#print axioms sa2witness17
#print axioms sa2objective17
#print axioms rejected17
#print axioms equicorr_psd
#print axioms reg13
#print axioms reg17
#print axioms feasible13
#print axioms feasible17
#print axioms psd13
#print axioms psd17
#print axioms upper13
#print axioms upper17
#print axioms exact13_objective
#print axioms exact17_objective
#print axioms strict17_gap
end DotB23
