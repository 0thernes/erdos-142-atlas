import NeonSpectralSos.Lasserre2CyclicCore
import Lasserre3Theory

/-!
Transfer the positive mask model into the list model.  The list definition
also quantifies over repeated residues and unreduced natural numbers.
-/

namespace Angle16.Transfer
open Lasserre3CyclicSOS NeonSpectralSos
set_option autoImplicit false

def mask (p : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => (1 <<< (x % p)) ||| mask p xs

theorem bit (p i : Nat) (xs : List Nat) :
    (mask p xs).testBit i = true ↔ memMod p i xs := by
  induction xs with
  | nil => simp [mask,memMod]
  | cons y ys ih =>
    rw [mask, Nat.testBit_or, Bool.or_eq_true, Nat.one_shiftLeft, Nat.testBit_two_pow,
        decide_eq_true_eq, ih]
    simp [memMod]

theorem included {p : Nat} (hp : 0 < p) (xs : List Nat) : isSubP p (mask p xs) := by
  intro i hi
  obtain ⟨x,_,rfl⟩ := (bit p i xs).mp hi
  exact Nat.mod_lt _ hp

theorem same {p : Nat} (hp : 0 < p) {xs ys : List Nat} (he : sameRes p xs ys) :
    mask p xs = mask p ys := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  by_cases h : i < p
  · rw [bit,bit,he i h]
  · exact ⟨fun hx => False.elim (h (included hp xs i hx)),
           fun hy => False.elim (h (included hp ys i hy))⟩

theorem concat (p : Nat) (xs ys : List Nat) :
    mask p (xs ++ ys) = mask p xs ||| mask p ys := by
  induction xs with
  | nil => simp [mask]
  | cons a xs ih => simp [mask,ih,Nat.or_assoc]

theorem size (p : Nat) (xs : List Nat) : popcountP p (mask p xs) ≤ xs.length := by
  let support := (List.range p).filter (fun i => (mask p xs).testBit i)
  have nd : support.Nodup := List.nodup_range.sublist (List.filter_sublist)
  have sub : support ⊆ xs.map (fun x => x % p) := by
    intro i hi
    exact List.mem_map.mpr ((bit p i xs).mp (List.mem_filter.mp hi).2)
  simpa only [List.length_map, support, popcountP] using nd.length_le_of_subset sub

/-- Explicitly exclude the two-torsion degeneracy in a small cyclic group. -/
def nondegenerate (p : Nat) : Bool :=
  (List.range p).all fun a => (List.range p).all fun d =>
    let b := (a+d) % p
    let c := (a+2*d) % p
    decide (0 < d → a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ (a+c) % p = (2*b) % p)

theorem ap {p : Nat} (hp : 0 < p) (hn : nondegenerate p = true)
    (xs : List Nat) (h : HasCyclic3AP p xs) : has3APMod p (mask p xs) := by
  obtain ⟨a,d,ha,hd,hdp,h1,h2,h3⟩ := h
  simp only [nondegenerate,List.all_eq_true,List.mem_range,decide_eq_true_eq] at hn
  obtain ⟨hab,hac,hbc,he⟩ := hn a ha d hdp hd
  exact ⟨a,(a+d)%p,(a+2*d)%p,ha,Nat.mod_lt _ hp,Nat.mod_lt _ hp,hab,hac,hbc,he,
    (bit _ _ _).mpr h1,(bit _ _ _).mpr h2,(bit _ _ _).mpr h3⟩

theorem mapped {α : Type} (xs : List α) (f : α → Int) :
    listSumInt (xs.map f) = sumList xs f := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [List.map_cons, listSumInt, ih, sumList_cons]

theorem enumeration (n : Nat) (f : Nat → Int) :
    sumNat n f = sumList (List.range n) f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumNat_succ, ih, List.range_succ, sumList_append, sumList_cons, sumList_nil,
        Int.add_zero]

def liftMom (p : Nat) (μ : Nat → Int) (xs : List Nat) : Int := μ (mask p xs)

theorem objective (p : Nat) (μ : Nat → Int) :
    sumObj p (liftMom p μ) = sumList (List.range p) (fun i => μ (1 <<< i)) := by
  rw [sumObj, enumeration]
  apply sumList_congr
  intro i hi
  simp only [liftMom,mask,Nat.mod_eq_of_lt (List.mem_range.mp hi),Nat.or_zero]

theorem transfer {p : Nat} {D : Int} {μ : Nat → Int}
    (hp : 3 ≤ p) (hn : nondegenerate p = true) (hμ : CyclicLasserrePos p 2 D μ) :
    FeasibleL2Cyclic p D.toNat (liftMom p μ) where
  hp := hp
  D_pos := by have := hμ.D_pos; omega
  norm := by
    have := hμ.D_pos
    simp only [liftMom,mask,hμ.norm]
    omega
  set_inv := fun _ _ h => congrArg μ (same (by omega) h)
  ap_zero := fun xs h => hμ.ap3_zero _ (ap (by omega) hn xs h)
  psd := by
    intro f hf
    have hs := hμ.sos (f.map (fun t => (t.1, mask p t.2))) (by
      intro t ht
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht
      exact ⟨included (by omega) a.2,Nat.le_trans (size p a.2) (hf a ha)⟩)
    simpa only [quadForm,mapped,liftMom,concat,sumList_map] using hs

end Angle16.Transfer
