import C07IncomingPrefixInduction
import C07PrefixPureUniversal
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 30000
namespace C07ActualPrefixBinding
open C07DirectedActualArea C07IncomingPrefixInduction
open C07IncomingSemantic C07EndpointCore
noncomputable section

def clsCode (cl : HeightClass) : Nat :=
  match cl with | .low => 0 | .high => 1 | .mixed => 2

theorem raw_eq (cl : HeightClass) (i : Fin 16384) :
    (C07PrefixPureCode.raw (clsCode cl) i.val:ℤ)=raw cl i := by
  cases cl <;> simp [clsCode,C07PrefixPureCode.raw,raw]

theorem prefix_zero (cl : HeightClass) : C07PrefixPureData.get (clsCode cl) 0=0 := by
  cases cl <;> rfl

theorem prefix_binds (cl : HeightClass) (i : Fin 16384) :
    (C07PrefixPureData.get (clsCode cl) i.val:ℤ)=intPref cl i := by
  apply recurrence_intPref cl (fun n=>(C07PrefixPureData.get (clsCode cl) n:ℤ))
  · rw [prefix_zero]; rfl
  · intro n hn
    have hc : clsCode cl<3 := by cases cl <;> decide
    have H := C07PrefixPureUniversal.global_step (clsCode cl) n hc hn
    have HI : (C07PrefixPureData.get (clsCode cl) (n+1):ℤ)=
        (C07PrefixPureData.get (clsCode cl) n:ℤ)+(C07PrefixPureCode.raw (clsCode cl) n:ℤ) := by exact_mod_cast H
    rw [raw_eq cl ⟨n,hn⟩] at HI
    exact HI

#print axioms prefix_binds
end
end C07ActualPrefixBinding
