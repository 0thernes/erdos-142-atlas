import C07ActualPrefixBinding
import C07PackedLookupBinding
import C07PackedCodeAggregate
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000
namespace C07ActualPackedIncoming
open TowerCarry TowerActualGeometry TowerVolumeStep C07DirectedActualArea
open C07ActualPrefixBinding C07IncomingSemantic C07EndpointCore C07EndpointSemantic
open C07LiteralRowDeterminacy C07LiteralEncodedBridge C07EncodedScalarLift
noncomputable section

theorem pair_binds (cl : HeightClass) (e : EP) (he : e.valid=true) :
    ((C07PackedPrefixData.getPair (clsCode cl) e.ix).1:ℤ)=intPref cl (ix e he) ∧
    ((C07PackedPrefixData.getPair (clsCode cl) e.ix).2:ℤ)=raw cl (ix e he) := by
  have hc : clsCode cl<3 := by cases cl <;> decide
  have hi : e.ix<16384 := (of_decide_eq_true he).1
  rw [C07PackedLookupBinding.packed_lookup _ _ hc hi]
  exact ⟨prefix_binds cl (ix e he),raw_eq cl (ix e he)⟩

theorem cast_sub_max (a b : Nat) : ((a-b:Nat):ℤ)=max 0 ((a:ℤ)-(b:ℤ)) := by omega

theorem gap_binds (cl : HeightClass) (a b : EP) (ha : a.valid=true) (hb : b.valid=true) :
    (C07PackedPrefixCode.gap (clsCode cl) a b:ℤ)=gap cl a b ha hb := by
  let p := C07PackedPrefixData.getPair (clsCode cl) a.ix
  let q := C07PackedPrefixData.getPair (clsCode cl) b.ix
  have hp := pair_binds cl a ha
  have hq := pair_binds cl b hb
  change (p.1:ℤ)=intPref cl (ix a ha) ∧ (p.2:ℤ)=raw cl (ix a ha) at hp
  change (q.1:ℤ)=intPref cl (ix b hb) ∧ (q.2:ℤ)=raw cl (ix b hb) at hq
  have hd : 0<a.d := (of_decide_eq_true ha).2.1
  have ht : 1≤p.2*a.n+a.d := by omega
  change (((q.1+q.2*b.n/b.d)-(p.1+(p.2*a.n+a.d-1)/a.d):Nat):ℤ)=_
  rw [cast_sub_max]
  have Hce : ((p.2*a.n+a.d-1:Nat):ℤ)=(p.2:ℤ)*a.n+a.d-1 := by
    rw [Int.ofNat_sub ht]
    push_cast
    rfl
  simp only [Int.natCast_add,Int.natCast_ediv,Int.natCast_mul,Hce,hp.1,hp.2,hq.1,hq.2]
  rfl

theorem source_class (k : Fin 16384) (cl : Bool) :
    (endpoint (rowDummy k cl)).cls=clsCode (rowClass (rowDummy k cl)) := by
  rw [(full_endpoint_sem k cl).2.2.2.2.1]
  unfold rowClass
  split <;> simp only [clsCode]
  split <;> rfl

/-- Full machine-checked actual source incoming comparison, no remaining
semantic or arithmetic premise beyond the canonical finite index. -/
theorem actual_incoming_all (k : Fin 16384) (cl : Bool) :
    let s := rowDummy k cl
    ((code s).inc:ℝ)/dirScale ≤ (C07ActualRow.rowIncoming s).toReal := by
  let s := rowDummy k cl
  let e := endpoint s
  have H := full_endpoint_sem k cl
  have ha : e.a.valid=true := H.1
  have hb : e.b.valid=true := H.2.1
  have hc : e.c.valid=true := H.2.2.1
  have hd : e.d.valid=true := H.2.2.2.1
  have HH : C07PackedPrefixCode.check e (code s)=true :=
    C07PackedCodeAggregate.all_rows (gOf s) (bOf s) (iOf s)
  have he : e.cls=clsCode (rowClass s) := source_class k cl
  have HN : (code s).inc ≤ 2*C07PackedPrefixCode.gap e.cls e.a e.b+
      C07PackedPrefixCode.gap e.cls e.c e.d := of_decide_eq_true HH
  rw [he] at HN
  have HI : ((code s).inc:ℤ) ≤ 2*(C07PackedPrefixCode.gap (clsCode (rowClass s)) e.a e.b:ℤ)+
      (C07PackedPrefixCode.gap (clsCode (rowClass s)) e.c e.d:ℤ) := by exact_mod_cast HN
  rw [gap_binds (rowClass s) e.a e.b ha hb,gap_binds (rowClass s) e.c e.d hc hd] at HI
  exact encoded_incoming_of_prefix k cl ha hb hc hd HI

theorem actual_incoming_every_state (s : State) :
    ((code s).inc:ℝ)/dirScale ≤ (C07ActualRow.rowIncoming s).toReal := by
  let t := rowDummy (C07ActualRow.bin s) (TowerConcreteSelector.nonOrd s)
  have hI : rowIndex t=rowIndex s := by
    rw [rowIndex_eq,rowIndex_eq]
    dsimp only [t]
    rw [dummy_bin,dummy_nonOrd]
  have hg : gOf t=gOf s := Fin.ext (by unfold gOf; dsimp only; rw [hI])
  have hb : bOf t=bOf s := Fin.ext (by unfold bOf; dsimp only; rw [hI])
  have hi : iOf t=iOf s := Fin.ext (by unfold iOf; dsimp only; rw [hI])
  have hcode : code t=code s := by unfold code; rw [hg,hb,hi]
  have hIn : C07ActualRow.rowIncoming s=C07ActualRow.rowIncoming t := (row_dummy_values s).2.2.2
  have H := actual_incoming_all (C07ActualRow.bin s) (TowerConcreteSelector.nonOrd s)
  change ((code t).inc:ℝ)/dirScale ≤ (C07ActualRow.rowIncoming t).toReal at H
  rw [hcode,← hIn] at H
  exact H

#print axioms actual_incoming_every_state
#print axioms pair_binds
#print axioms gap_binds
#print axioms actual_incoming_all
end
end C07ActualPackedIncoming
