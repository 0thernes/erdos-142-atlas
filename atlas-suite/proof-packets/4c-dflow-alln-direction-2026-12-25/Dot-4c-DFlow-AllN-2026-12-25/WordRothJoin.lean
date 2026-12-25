import DFlowAllN
import Mathlib.Combinatorics.Additive.AP.Three.Defs
namespace DFlowAllN

def support : Word→Finset Nat
  | [] => ∅
  | x::xs => if x then insert 0 ((support xs).image Nat.succ) else (support xs).image Nat.succ

theorem memSupport (w : Word) (i : Nat) : i∈support w ↔ w[i]?=some true := by
  induction w generalizing i with
  | nil => simp [support]
  | cons x xs ih =>
    cases i with
    | zero => cases x <;> simp [support]
    | succ i => cases x <;> simp [support,ih]

theorem supportCard (w : Word) : (support w).card=w.count true := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    have hn : 0∉(support xs).image Nat.succ := by simp
    have hc := Finset.card_image_of_injective (support xs) Nat.succ_injective
    cases x
    · simp [support,hc,ih]
    · simp [support,Finset.card_insert_of_notMem hn,hc,ih]

theorem supportBound {w : Word} {i : Nat} (hi : i∈support w) : i<w.length := by
  obtain ⟨hlt,_⟩ := List.getElem?_eq_some_iff.mp ((memSupport w i).mp hi)
  exact hlt

theorem good3_support (w : Word) : Good 3 w.length w ↔ ThreeAPFree (support w : Set Nat) := by
  constructor
  · intro h a ha b hb c hc he
    change a∈support w at ha
    change b∈support w at hb
    change c∈support w at hc
    have hA := supportBound ha
    have hC := supportBound hc
    by_contra hn
    by_cases hac : a<c
    · have hd : 0 < b-a := by omega
      apply h a (b-a) (by omega) (by omega)
      intro j hj
      have hj' : j=0 ∨ j=1 ∨ j=2 := by omega
      rcases hj' with rfl|rfl|rfl
      · simpa using (memSupport w a).mp ha
      · rw [show a+1*(b-a)=b by omega]; exact (memSupport w b).mp hb
      · simpa [show a+2*(b-a)=c by omega] using (memSupport w c).mp hc
    · have hd : 0 < b-c := by omega
      apply h c (b-c) (by omega) (by omega)
      intro j hj
      have hj' : j=0 ∨ j=1 ∨ j=2 := by omega
      rcases hj' with rfl|rfl|rfl
      · simpa using (memSupport w c).mp hc
      · rw [show c+1*(b-c)=b by omega]; exact (memSupport w b).mp hb
      · simpa [show c+2*(b-c)=a by omega] using (memSupport w a).mp ha
  · intro h i d hd _ hall
    have hx : i∈support w := (memSupport w _).mpr (by simpa using hall 0 (by omega))
    have hy : i+d∈support w := (memSupport w _).mpr (by simpa using hall 1 (by omega))
    have hz : i+2*d∈support w := (memSupport w _).mpr (hall 2 (by omega))
    have hh := h (a:=i) hx (b:=i+d) hy (c:=i+2*d) hz (by omega)
    omega

def wordOfSet (n : Nat) (s : Finset Nat) : Word :=
  List.ofFn fun i : Fin n => decide (i.val∈s)

theorem supportOfSet (n : Nat) (s : Finset Nat) (hs : s⊆Finset.range n) :
    support (wordOfSet n s)=s := by
  ext i
  rw [memSupport,wordOfSet,List.getElem?_ofFn]
  by_cases hi : i<n
  · simp [hi]
  · have hni : i∉s := fun h => hi (Finset.mem_range.mp (hs h))
    simp [hi,hni]

theorem wordOptimum_eq_rothNumberNat (n : Nat) :
    optimum 3 n n=rothNumberNat n := by
  apply le_antisymm
  · obtain ⟨w,hw,hlen,hcount⟩ := optimumWitness 3 n n (by decide)
    have hgood : Good 3 w.length w := by rwa [hlen]
    apply ThreeAPFree.le_rothNumberNat (support w) ((good3_support w).mp hgood)
    · intro x hx
      rw [←hlen]
      exact supportBound hx
    · exact (supportCard w).trans hcount
  · obtain ⟨s,hs,hcard,hgood⟩ := rothNumberNat_spec n
    let w:=wordOfSet n s
    have hn : w.length=n := List.length_ofFn
    have hsup : support w=s := supportOfSet n s hs
    have hfree : Good 3 w.length w := (good3_support w).mpr (by rwa [hsup])
    have hopt := optimumGe (by rwa [hn] at hfree : Good 3 n w) hn
    rw [←hcard,←hsup,supportCard]
    exact hopt

#print axioms memSupport
#print axioms supportCard
#print axioms good3_support
#print axioms supportOfSet
#print axioms wordOptimum_eq_rothNumberNat


open Filter in
theorem canonicalRothEquivalence :
    limsup (fun D => ENNReal.ofReal (normBeta 3 D (by decide))) atTop =
      limsup (fun N : Nat => ENNReal.ofReal (lg ((N:Real)/(rothNumberNat N:Real))/Real.sqrt (lg N))) atTop ∧
    liminf (fun D => ENNReal.ofReal (normBeta 3 D (by decide))) atTop =
      liminf (fun N : Nat => ENNReal.ofReal (lg ((N:Real)/(rothNumberNat N:Real))/Real.sqrt (lg N))) atTop := by
  simpa [normR,wordOptimum_eq_rothNumberNat] using exactLimsupLiminf 3 (by decide)

open Filter in
theorem canonicalRothGapTendsto :
    Tendsto (fun N => normBeta 3 (cutoff 3 N) (by decide) -
      lg ((N:Real)/(rothNumberNat N:Real))/Real.sqrt (lg N)) atTop (nhds 0) := by
  simpa [normR,wordOptimum_eq_rothNumberNat] using normDiffTendsto 3 (by decide)

#print axioms canonicalRothEquivalence
#print axioms canonicalRothGapTendsto
end DFlowAllN
