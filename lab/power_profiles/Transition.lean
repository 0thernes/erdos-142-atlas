-- SPDX-License-Identifier: Apache-2.0
-- Alexander Stephen Donahue. AI-assisted research, Erdős 142.
import Windows

/-!
An ordered transition principle for adjacent progression-free extrema.
The theorem uses the actual interval optimum from Windows.lean.  Its input
is a cross-scale inequality, with all asymptotic estimates left external.
-/
set_option autoImplicit false
namespace AdjacentTransition
open AdjacentWindows

/-- The adjacent ratio at length n is at most 1 / D n. -/
def Tiny (D : Nat → Nat) (j n : Nat) : Prop :=
  D n * r j n ≤ r (j+1) n

def Single (D : Nat → Nat) (K j n : Nat) : Prop :=
  3 ≤ j ∧ j < K ∧ Tiny D j n ∧
    ∀ i, 3 ≤ i → i < K → Tiny D i n → i = j

def Double (D : Nat → Nat) (K n : Nat) : Prop :=
  ∃ i j, 3 ≤ i ∧ i < j ∧ j < K ∧ Tiny D i n ∧ Tiny D j n

/-- The same denominator at the right endpoint pays for all K−3 edges. -/
def Separated (D : Nat → Nat) (K x y : Nat) : Prop :=
  4 * (D y)^(K-3) * r 3 x * y < r K y * x

private theorem chain {D : Nat → Nat} {x y : Nat} (d : D x ≤ D y)
    (a b : Nat) (ab : a ≤ b) (miss : ∀ i, a ≤ i → i < b → ¬ Tiny D i x) :
    r b x ≤ (D y)^(b-a) * r a x := by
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
    have h : r (b+1) x ≤ D x * r b x :=
      Nat.le_of_lt (Nat.lt_of_not_le (miss b (by omega) (by omega)))
    calc
      _ ≤ D y * ((D y)^(b-a) * r a x) := Nat.le_trans h (Nat.mul_le_mul d step)
      _ = _ := by rw [show b+1-a = (b-a)+1 by omega, Nat.pow_succ]; ac_rfl

/-- If all lower labels miss at x and all higher labels miss at y,
the intermediate label works throughout the whole interval. -/
theorem bridge {D : Nat → Nat} {K j x y : Nat}
    (monoD : ∀ u v, u ≤ v → D u ≤ D v)
    (lo : 3 ≤ j) (hi : j < K) (pos : 0 < x) (xy : x ≤ y)
    (sep : Separated D K x y)
    (left : ∀ i, 3 ≤ i → i < j → ¬ Tiny D i x)
    (right : ∀ i, j < i → i < K → ¬ Tiny D i y) :
    ∀ n, x ≤ n → n ≤ y → Tiny D j n := by
  intro n xn ny
  apply Classical.byContradiction
  intro miss
  have l := chain (monoD x y xy) 3 j lo left
  have u := chain (D := D) (x := y) (y := y) (Nat.le_refl _) (j+1) K hi right
  have bad : r (j+1) n ≤ D y * r j n := Nat.le_trans
    (Nat.le_of_lt (Nat.lt_of_not_le miss)) (Nat.mul_le_mul_right _ (monoD n y ny))
  have mid := AdjacentWindows.bad_cell pos xn ny bad
  apply (Nat.not_le_of_lt sep)
  calc
    r K y * x ≤ ((D y)^(K-(j+1)) * r (j+1) y) * x := Nat.mul_le_mul_right x u
    _ = (D y)^(K-(j+1)) * (r (j+1) y * x) := by rw [Nat.mul_assoc]
    _ ≤ (D y)^(K-(j+1)) * (4*D y * r j x * y) := Nat.mul_le_mul_left _ mid
    _ ≤ (D y)^(K-(j+1)) * (4*D y * ((D y)^(j-3) * r 3 x) * y) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ l))
    _ = 4 * (D y)^(K-3) * r 3 x * y := by
      rw [show K-3 = K-(j+1)+(j-3)+1 by omega, Nat.pow_succ, Nat.pow_add]
      ac_rfl

/-- Unique labels cannot decrease. Equal endpoints force persistence. -/
theorem ordered {D : Nat → Nat} {K i j x y : Nat}
    (monoD : ∀ u v, u ≤ v → D u ≤ D v)
    (pos : 0 < x) (xy : x ≤ y) (sep : Separated D K x y)
    (sx : Single D K i x) (sy : Single D K j y) :
    i ≤ j ∧ (i = j → ∀ n, x ≤ n → n ≤ y → Tiny D j n) := by
  by_cases h : i < j
  · exact ⟨by omega, fun e => by omega⟩
  obtain ⟨il,iu,_,ix⟩ := sx
  obtain ⟨jl,ju,_,jy⟩ := sy
  have all := bridge monoD jl ju pos xy sep
    (fun t l u tiny => by have := ix t l (by omega) tiny; omega)
    (fun t l u tiny => by have := jy t (by omega) u tiny; omega)
  have eq := ix j jl ju (all x (Nat.le_refl _) xy)
  exact ⟨by omega, fun _ => all⟩

private theorem single_of_not_double {D : Nat → Nat} {K x : Nat}
    (monoD : ∀ u v, u ≤ v → D u ≤ D v)
    (hk : 3 < K) (pos : 0 < x) (sep : Separated D K x x)
    (nd : ¬ Double D K x) : ∃ i, Single D K i x := by
  have ex : ∃ i, 3 ≤ i ∧ i < K ∧ Tiny D i x := by
    apply Classical.byContradiction
    intro h
    have all := bridge monoD (Nat.le_refl 3) hk pos (Nat.le_refl x) sep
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

/-- Either a fixed adjacent ratio is eventually at most 1 / D n,
or every point in arbitrarily late closed bands has two distinct labels.
The extra +1 in the reach condition accounts for consecutive singletons. -/
theorem dichotomy (D R : Nat → Nat) (K B : Nat)
    (hk : 3 < K) (hb : 0 < B)
    (_positive : ∀ n, 0 < D n)
    (monoD : ∀ u v, u ≤ v → D u ≤ D v)
    (reach : ∀ x ≥ B, x ≤ R x)
    (gap : ∀ x ≥ B, ∀ y, x ≤ y → y ≤ R (x+1) → Separated D K x y) :
    (∃ j, 3 ≤ j ∧ j < K ∧ ∃ N, ∀ n ≥ N, Tiny D j n) ∨
    (∀ L, ∃ x ≥ L, x ≤ R x ∧ ∀ n, x ≤ n → n ≤ R x → Double D K n) := by
  apply Classical.or_iff_not_imp_right.mpr
  intro no
  have tail : ∃ M ≥ B, ∀ x ≥ M, ∃ y, x ≤ y ∧ y ≤ R x ∧ ∃ j, Single D K j y := by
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
    exact none ⟨n,l,u,single_of_not_double monoD hk (by omega) sep nd⟩
  obtain ⟨M,bm,find⟩ := tail
  let Seen := fun i => ∃ t ≥ M, Single D K i t
  have seed : ∃ i, Seen i ∧ i ≤ K := by
    obtain ⟨t,mt,_,i,si⟩ := find M (Nat.le_refl _)
    exact ⟨i,⟨t,mt,si⟩,Nat.le_of_lt si.2.1⟩
  obtain ⟨i,⟨start,ms,first⟩,_,greatest⟩ := lastWitness Seen K seed
  refine ⟨i,first.1,first.2.1,start,?_⟩
  intro n sn
  obtain ⟨x,⟨mx,sx⟩,xn,maximal⟩ := lastWitness (fun x => M ≤ x ∧ Single D K i x)
    n ⟨start,⟨ms,first⟩,sn⟩
  obtain ⟨y,xy,yr,j,sy⟩ := find (x+1) (by omega)
  have ji := greatest j ⟨y,by omega,sy⟩ (Nat.le_of_lt sy.2.1)
  have sep := gap x (by omega) y (by omega) yr
  obtain ⟨ij,fill⟩ := ordered monoD (by omega) (by omega) sep sx sy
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
end AdjacentTransition
