import Cutoff27Period54
import Cycle54Formula

/-!
Pull a hypothetical large support back along an invertible affine map.
The three representatives give three separate, small refutations.
-/
namespace Cycle54
open LeanLRAT Cutoff27Period35 Cutoff27Period54

set_option maxRecDepth 200000
set_option maxHeartbeats 16000000

private theorem anchor_bits :
    ∀ t ∈ orbitTails, ∀ u ∈ units18, ∀ v : Fin 18, ∀ x ∈ base t,
      3*x < 54 ∧ (affineMask18 t u v.val).testBit ((u*x+v.val)%18) = true := by
  decide +kernel

private theorem support_bit (f : Nat → Bool) {x : Nat} (hx : x < 18) :
    (supportMask18 f).testBit x = f x := by
  change (BitVec.ofBoolListLE ((List.range 18).map f)).getLsbD x = f x
  rw [BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simpa using hx)]
  simp

private def pull (s : List Nat) (u b x : Nat) : Bool := decide ((u*x+b)%54 ∈ s)

private theorem anchors_present (s : List Nat) (r : Fin 3) (t u v : Nat)
    (ht : t ∈ orbitTails) (hu : u ∈ units18) (hv : v < 18)
    (mask : supportMask18 (cosetIndicator54 s r.val) = affineMask18 t u v) :
    ∀ x ∈ base t, 3*x < 54 ∧ pull s u (3*v+r.val) (3*x) = true := by
  intro x hx
  obtain ⟨small, bit⟩ := anchor_bits t ht u hu ⟨v,hv⟩ x hx
  change (affineMask18 t u v).testBit ((u*x+v)%18) = true at bit
  rw [← mask, support_bit _ (Nat.mod_lt _ (by decide))] at bit
  have eq : (u*(3*x)+(3*v+r.val))%54 = r.val + 3*((u*x+v)%18) := by
    rw [Nat.mul_left_comm u 3 x]
    omega
  exact ⟨small, by simpa only [pull, eq, cosetIndicator54] using bit⟩

private theorem units_cover :
    ∀ u ∈ units18, ∀ z : Fin 54, ∃ x : Fin 54, (u*x.val)%54 = z.val := by
  decide +kernel

private theorem pull_large {s : List Nat} (h : CyclicAt 54 27 s)
    (u b : Nat) (hu : u ∈ units18) : s.length ≤ countTrue (pull s u b) 54 := by
  let xs := (List.range 54).filter (pull s u b)
  have sub : s ⊆ xs.map (fun x => (u*x+b)%54) := by
    intro y hy
    have small := h.2.1 y hy
    obtain ⟨x,hx⟩ := units_cover u hu ⟨(y+54-b%54)%54, Nat.mod_lt _ (by decide)⟩
    change (u*x.val)%54 = (y+54-b%54)%54 at hx
    have eq : (u*x.val+b)%54 = y := by omega
    refine List.mem_map.mpr ⟨x.val, List.mem_filter.mpr ⟨List.mem_range.mpr x.isLt, ?_⟩, eq⟩
    simpa only [pull, eq] using decide_eq_true hy
  change s.length ≤ xs.length
  simpa only [List.length_map] using h.1.length_le_of_subset sub

private theorem steps_nonzero :
    ∀ u ∈ units18, ∀ d : Fin 27, 0 < (u*(d.val+1))%54 := by decide +kernel

private theorem pull_free {s : List Nat} (h : CyclicAt 54 27 s)
    (u b : Nat) (hu : u ∈ units18) :
    ∀ a < 54, ∀ d, 1 ≤ d → d ≤ 27 →
      ¬ ∀ i : Fin 4, pull s u b ((a+i.val*d)%54) = true := by
  intro a _ d hd le occupied
  have pos : 0 < (u*d)%54 := by
    simpa only [show d-1+1 = d by omega] using steps_nonzero u hu ⟨d-1,by omega⟩
  have allSteps := (period54_cutoff_equiv (D := 53) (by decide) (by decide) s).mpr h
  apply allSteps.2.2 ⟨(u*a+b)%54, Nat.mod_lt _ (by decide)⟩ ((u*d)%54) pos (by omega)
  intro i
  have mem : (u*((a+i.val*d)%54)+b)%54 ∈ s := of_decide_eq_true (occupied i)
  change ((u*a+b)%54 + i.val*((u*d)%54))%54 ∈ s
  rw [Nat.mod_add_mod, ← Nat.add_mod_mod (u*a+b), Nat.mul_mod_mod, Nat.add_mod_mod]
  rw [← Nat.mod_add_mod _ 54 b, Nat.mul_mod_mod, Nat.mod_add_mod, Nat.mul_add,
    Nat.mul_left_comm u i.val d, Nat.add_right_comm] at mem
  exact mem

theorem rooted_model {s : List Nat} (h : CyclicAt 54 27 s) (many : 19 ≤ s.length) :
    ∃ t ∈ orbitTails, ∃ β, evalCNF β (rootCNF t) = true := by
  obtain ⟨r,t,ht,u,hu,v,hv,mask⟩ := period54_counterexample_class h many
  exact ⟨t, ht, model_of_rooted _ (anchors_present s r t u v ht hu hv mask)
    (pull_free h _ _ hu) (Nat.le_trans many (pull_large h _ _ hu))⟩

#print axioms rooted_model
end Cycle54
