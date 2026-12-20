-- SPDX-License-Identifier: Apache-2.0
-- Alexander Stephen Donahue, 2026.
import Bridge
namespace MRST.Middle

/-- Pass the stencil once per prime. -/
def batchInput (p t : Nat) (ws : Nat → List (List Nat)) :
    List Part → List (Nat × List Nat)
  | [] => []
  | pt :: ps =>
    let pack := bits (fun j => t <<< j)
    let region := fun iv : Nat × Nat => pack ((List.range (iv.2+1-iv.1)).map (iv.1 + ·))
    (bits region (ps.map (partInterval p)), (partOpts p ws pt).map pack) :: batchInput p t ws ps

theorem batch_correct (p : Nat) (ps : List Part) :
    batchInput p (stencil p) (words p) ps = input p ps := by
  induction ps with
  | nil => rfl
  | cons pt ps ih => rw [batchInput,input,ih]; rfl

/-- Calculate remaining obligations once for each node. -/
def residual (g u : Nat) := g ^^^ (g &&& u)

theorem residual_correct (g a b m : Nat) :
    (residual g (a ||| b) &&& m = residual g (a ||| b)) ↔
    (((a ||| m ||| b) &&& g) = g) := by
  rw [Nat.eq_iff_testBit_eq,Nat.eq_iff_testBit_eq]
  apply forall_congr'
  intro i
  simp only [residual,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_or]
  cases g.testBit i <;> cases a.testBit i <;> cases b.testBit i <;> cases m.testBit i <;> decide

def fastReject (g : Nat) : List (Nat × List Nat) → Nat → Bool
  | [], _ => false
  | (other,opts)::ps, a =>
    let todo := residual g (a ||| other)
    opts.all (fun m => ((todo &&& m) != todo) || fastReject g ps (a ||| m))

theorem fast_correct (g : Nat) (ps : List (Nat × List Nat)) (a : Nat) :
    fastReject g ps a = reject g ps a := by
  induction ps generalizing a with
  | nil => rfl
  | cons pt ps ih =>
    obtain ⟨b,opts⟩ := pt
    rw [fastReject,reject]
    apply congrArg (fun f => opts.all f)
    funext m
    simp only [ih]
    apply Bool.eq_iff_iff.mpr
    simp [bne_iff_ne,residual_correct]

def fastRow (p t g : Nat) (ws : Nat → List (List Nat)) (x : Nat) : Bool :=
  (List.range p).all (fun y => y < x ||
    let ps := plan p x y
    validPattern p x y ps && fastReject g (batchInput p t ws ps) 0)

def fastAll (p : Nat) : Bool :=
  let t := stencil p
  let g := goalMask p
  (List.range p).all (fun x => fastRow p t g (words p) x)

theorem fastAll_correct (p : Nat) : fastAll p = allTests p := by
  simp only [fastAll,allTests,fastRow,test,fast_correct,batch_correct]

#print axioms fastAll_correct
end MRST.Middle
