import Angle16Primal

/-!
Cyclic certificate interface. The proof of soundness uses the kernel.
The two large inputs are checked separately by the executable driver.
-/
set_option autoImplicit false
open Lasserre3CyclicSOS
namespace Angle16

structure Lower where
  scale : Int
  basis : List Nat
  gram : List (List Int)
  tree : IntTree

def badMod (p S : Nat) : Bool :=
  (List.range p).any fun a => S.testBit a &&
    (List.range p).any fun b => S.testBit b &&
      (List.range p).any fun c => S.testBit c &&
        decide (a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ (a + c) % p = (2 * b) % p)

theorem forbidden {p S : Nat} (h : has3APMod p S) : badMod p S = true := by
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc,he,h1,h2,h3⟩ := h
  simp only [badMod, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨a,ha,h1,b,hb,h2,c,hc,h3,hab,hac,hbc,he⟩

def checkLower (p : Nat) (d n : Int) (c : Lower) : Bool :=
  let b := c.basis
  let ix := List.range b.length
  let μ := lookupIntTree c.tree
  decide (0 < d) && decide (0 < c.scale) && (μ 0 == d) &&
  (sumList (List.range p) (fun i => μ (1 <<< i)) == n) &&
  checkTree (badMod p) d c.tree &&
  ix.any (fun i => b.getD i 0 == 0) &&
  (List.range p).all (fun a => ix.any (fun i => b.getD i 0 == (1 <<< a))) &&
  (List.range p).all (fun a => (List.range p).all (fun j =>
    if a == j then true else ix.any (fun i => b.getD i 0 == ((1 <<< a) ||| (1 <<< j))))) &&
  decide b.Nodup &&
  ix.all (fun i => decide ((c.gram.getD i []).length ≤ b.length)) &&
  checkDiagDomPSD c.scale b (List.replicate b.length 1) c.gram μ

theorem checkLower_sound (p : Nat) (d n : Int) (c : Lower)
    (h : checkLower p d n c = true) :
    ∃ μ, CyclicLasserrePos p 2 d μ ∧ sumList (List.range p) (fun i => μ (1 <<< i)) = n := by
  simp only [checkLower, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hd, hs⟩, h0⟩, hn⟩, ht⟩, hc0⟩, hc1⟩, hc2⟩, hu⟩, hl⟩, hps⟩ := h
  refine ⟨lookupIntTree c.tree, ⟨hd, h0, ?_, ?_, ?_⟩, hn⟩
  · exact fun S hap => tree_zero c.tree S ht (forbidden hap)
  · exact fun S _ _ => tree_bounds (Int.le_of_lt hd) c.tree S ht
  · exact primal_sos p _ _ c.scale c.gram hc0 hc1 (by simpa only [beq_iff_eq] using hc2) hu hs hl hps

def Gap (p : Nat) (num den d n : Int) : Prop :=
  (∀ D μ, CyclicLasserrePos p 3 D μ →
    den * sumList (List.range p) (fun i => μ (1 <<< i)) ≤ num * D) ∧
  (∃ μ, CyclicLasserrePos p 2 d μ ∧ sumList (List.range p) (fun i => μ (1 <<< i)) = n) ∧
  0 < den ∧ 0 < d ∧ num * d < n * den

def accepts (p : Nat) (num den d n : Int) (a : DualCert) (b : Lower) : Bool :=
  (a.p == p) && decide (0 < den) && decide (0 < d) && decide (num * d < n * den) &&
    checkLower p d n b && checkDualCert a num den

theorem accepts_sound (p : Nat) (num den d n : Int) (a : DualCert) (b : Lower)
    (h : accepts p num den d n a b = true) : Gap p num den d n := by
  simp only [accepts, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hp,hu⟩,hd⟩,hlt⟩,hl⟩,ha⟩ := h
  subst p
  exact ⟨checkDualCert_sound a num den ha, checkLower_sound _ d n b hl, hu, hd, hlt⟩

theorem replay23 (a : DualCert) (b : Lower)
    (h : accepts 23 6025724 1000000 10000000 69208495 a b = true) :
    Gap 23 6025724 1000000 10000000 69208495 := accepts_sound _ _ _ _ _ a b h

theorem replay29 (a : DualCert) (b : Lower)
    (h : accepts 29 8010331 1000000 10000000 84286180 a b = true) :
    Gap 29 8010331 1000000 10000000 84286180 := accepts_sound _ _ _ _ _ a b h

end Angle16

#print axioms Angle16.replay23
#print axioms Angle16.replay29
