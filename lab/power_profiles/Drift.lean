-- SPDX-License-Identifier: Apache-2.0
-- Alexander Stephen Donahue. AI-assisted research, Erdős 142.
import Transition
set_option autoImplicit false

namespace Drift
open AdjacentWindows

abbrev Scores := Nat → Nat → Nat

def Hit (F : Scores) (T : Nat → Nat) (j s : Nat) : Prop :=
  F (j+1) s + T s ≤ F j s

def Single (F : Scores) (T : Nat → Nat) (K j s : Nat) : Prop :=
  3 ≤ j ∧ j < K ∧ Hit F T j s ∧
    ∀ i, 3 ≤ i → i < K → Hit F T i s → i = j

def Double (F : Scores) (T : Nat → Nat) (K s : Nat) : Prop :=
  ∃ i j, 3 ≤ i ∧ i < j ∧ j < K ∧ Hit F T i s ∧ Hit F T j s

def Gap (F : Scores) (T : Nat → Nat) (K x y : Nat) : Prop :=
  F K y + (K-3)*T y ≤ F 3 x

private theorem chain {F : Scores} {T : Nat → Nat} {x y : Nat} (d : T x ≤ T y)
    (a b : Nat) (ab : a ≤ b) (miss : ∀ i, a ≤ i → i < b → ¬ Hit F T i x) :
    F a x ≤ F b x + (b-a)*T y := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst a
    simp
  | succ b ih =>
    by_cases eq : a = b+1
    · subst a
      simp
    have step := ih (by omega) (fun i l u => miss i l (by omega))
    have h : F b x < F (b+1) x + T x := Nat.lt_of_not_le (miss b (by omega) (by omega))
    rw [show b+1-a = (b-a)+1 by omega, Nat.succ_mul]
    omega

/-- Staggering the arguments of the scores need not preserve order in j. -/
theorem bridge {F : Scores} {T : Nat → Nat} {K j x y : Nat}
    (monoF : ∀ i u v, u ≤ v → F i u ≤ F i v)
    (monoT : ∀ u v, u ≤ v → T u ≤ T v)
    (lo : 3 ≤ j) (hi : j < K) (_pos : 0 < x) (xy : x ≤ y)
    (sep : Gap F T K x y)
    (left : ∀ i, 3 ≤ i → i < j → ¬ Hit F T i x)
    (right : ∀ i, j < i → i < K → ¬ Hit F T i y) :
    ∀ n, x ≤ n → n ≤ y → Hit F T j n := by
  intro n xn ny
  have l := chain (monoT x y xy) 3 j lo left
  have u := chain (T := T) (x := y) (y := y) (Nat.le_refl _) (j+1) K hi right
  have lo' := monoF j x n xn
  have hi' := monoF (j+1) n y ny
  have th := monoT n y ny
  unfold Gap at sep
  rw [show K-3 = K-(j+1)+(j-3)+1 by omega, Nat.succ_mul, Nat.add_mul] at sep
  unfold Hit
  omega

/-- Unique labels cannot decrease. Equal endpoints force persistence. -/
theorem ordered {F : Scores} {T : Nat → Nat} {K i j x y : Nat}
    (monoF : ∀ i u v, u ≤ v → F i u ≤ F i v)
    (monoT : ∀ u v, u ≤ v → T u ≤ T v)
    (pos : 0 < x) (xy : x ≤ y) (sep : Gap F T K x y)
    (sx : Single F T K i x) (sy : Single F T K j y) :
    i ≤ j ∧ (i = j → ∀ n, x ≤ n → n ≤ y → Hit F T j n) := by
  by_cases h : i < j
  · exact ⟨by omega, fun e => by omega⟩
  obtain ⟨il,iu,_,ix⟩ := sx
  obtain ⟨jl,ju,_,jy⟩ := sy
  have all := bridge monoF monoT jl ju pos xy sep
    (fun t l u tiny => by have := ix t l (by omega) tiny; omega)
    (fun t l u tiny => by have := jy t (by omega) u tiny; omega)
  have eq := ix j jl ju (all x (Nat.le_refl _) xy)
  exact ⟨by omega, fun _ => all⟩

private theorem single_of_not_double {F : Scores} {T : Nat → Nat} {K x : Nat}
    (monoF : ∀ i u v, u ≤ v → F i u ≤ F i v)
    (monoT : ∀ u v, u ≤ v → T u ≤ T v)
    (hk : 3 < K) (pos : 0 < x) (sep : Gap F T K x x)
    (nd : ¬ Double F T K x) : ∃ i, Single F T K i x := by
  have ex : ∃ i, 3 ≤ i ∧ i < K ∧ Hit F T i x := by
    apply Classical.byContradiction
    intro h
    have all := bridge monoF monoT (Nat.le_refl 3) hk pos (Nat.le_refl x) sep
      (fun i l u => by omega) (fun i l u tiny => h ⟨i,by omega,u,tiny⟩)
    exact h ⟨3,Nat.le_refl _,hk,all x (Nat.le_refl _) (Nat.le_refl _)⟩
  obtain ⟨i,l,u,ti⟩ := ex
  refine ⟨i,l,u,ti,?_⟩
  intro j jl ju tj
  by_cases h : i < j
  · exact False.elim (nd ⟨i,j,l,h,ju,ti,tj⟩)
  by_cases h' : j < i
  · exact False.elim (nd ⟨j,i,jl,h',u,tj,ti⟩)
  omega

private theorem lastWitness (P : Nat → Prop) (B : Nat) (ex : ∃ n, P n ∧ n ≤ B) :
    ∃ n, P n ∧ n ≤ B ∧ ∀ i, P i → i ≤ B → i ≤ n := by
  obtain ⟨x,hx,bx,mx⟩ := best (fun n => n = 0 ∨ P n) (Or.inl rfl) B
  have upper := fun i (hi : P i) (iB : i ≤ B) => mx i (Or.inr hi) iB
  refine ⟨x,?_,bx,upper⟩
  rcases hx with hx | hx
  · obtain ⟨i,hi,ib⟩ := ex
    have h := upper i hi ib
    have e : i = x := by omega
    exact e ▸ hi
  · exact hx

/-- Either one fixed label is hit eventually,
or every point in arbitrarily late closed bands has two distinct labels.
The extra +1 in the reach condition accounts for consecutive singletons. -/
theorem dichotomy (F : Scores) (T R : Nat → Nat) (K B : Nat)
    (hk : 3 < K) (hb : 0 < B)
    (_positive : ∀ n, 0 < T n)
    (monoF : ∀ i u v, u ≤ v → F i u ≤ F i v)
    (monoT : ∀ u v, u ≤ v → T u ≤ T v)
    (reach : ∀ x ≥ B, x ≤ R x)
    (gap : ∀ x ≥ B, ∀ y, x ≤ y → y ≤ R (x+1) → Gap F T K x y) :
    (∃ j, 3 ≤ j ∧ j < K ∧ ∃ N, ∀ n ≥ N, Hit F T j n) ∨
    (∀ L, ∃ x ≥ L, x ≤ R x ∧ ∀ n, x ≤ n → n ≤ R x → Double F T K n) := by
  apply Classical.or_iff_not_imp_right.mpr
  intro no
  have tail : ∃ M ≥ B, ∀ x ≥ M, ∃ y, x ≤ y ∧ y ≤ R x ∧ ∃ j, Single F T K j y := by
    apply Classical.byContradiction
    intro fail
    apply no
    intro L
    apply Classical.byContradiction
    intro bad
    apply fail
    refine ⟨B+L,by omega,?_⟩
    intro x hx
    apply Classical.byContradiction
    intro none
    apply bad
    refine ⟨x,by omega,reach x (by omega),?_⟩
    intro n l u
    apply Classical.byContradiction
    intro nd
    have rn := reach (n+1) (by omega)
    have sep := gap n (by omega) n (Nat.le_refl _) (by omega)
    exact none ⟨n,l,u,single_of_not_double monoF monoT hk (by omega) sep nd⟩
  obtain ⟨M,bm,find⟩ := tail
  let Seen := fun i => ∃ t ≥ M, Single F T K i t
  have seed : ∃ i, Seen i ∧ i ≤ K := by
    obtain ⟨t,mt,_,i,si⟩ := find M (Nat.le_refl _)
    exact ⟨i,⟨t,mt,si⟩,Nat.le_of_lt si.2.1⟩
  obtain ⟨i,⟨start,ms,first⟩,_,greatest⟩ := lastWitness Seen K seed
  refine ⟨i,first.1,first.2.1,start,?_⟩
  intro n sn
  obtain ⟨x,⟨mx,sx⟩,xn,maximal⟩ := lastWitness (fun x => M ≤ x ∧ Single F T K i x)
    n ⟨start,⟨ms,first⟩,sn⟩
  obtain ⟨y,xy,yr,j,sy⟩ := find (x+1) (by omega)
  have ji := greatest j ⟨y,by omega,sy⟩ (Nat.le_of_lt sy.2.1)
  have sep := gap x (by omega) y (by omega) yr
  obtain ⟨ij,fill⟩ := ordered monoF monoT (by omega) (by omega) sep sx sy
  have eq : i = j := by omega
  subst j
  apply fill rfl n xn
  by_cases h : y ≤ n
  · have := maximal y ⟨by omega,sy⟩ h
    omega
  omega

#print axioms bridge
#print axioms ordered
#print axioms dichotomy
end Drift
