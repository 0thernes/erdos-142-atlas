-- SPDX-License-Identifier: Apache-2.0
-- Alexander Stephen Donahue, 2026
import WordTrie
namespace MRST.Middle
set_option maxRecDepth 8000
set_option maxHeartbeats 6000000

def bits {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | a::as => f a ||| bits f as

variable (k : Nat)
def cut (p : Nat) := p*(p-1)+3
def edges : List (Nat × Nat) :=
  (List.range k).flatMap fun d =>
    (List.range (cut k - (k-1)*(d+1))).map fun i => (i+1,d+1)

def idx (e : Nat × Nat) := 512*e.2 + e.1

def goalMask := bits (fun e => 2 ^ idx e) (edges k)

def stencil : Nat :=
  bits (fun d => bits (fun j => 2 ^ (512*(d+1) - j*(d+1))) (List.range k)) (List.range k)
def mark (x : Nat) := stencil k <<< x
def hit (xs : List Nat) := bits (mark k) xs
def area (iv : Nat × Nat) := hit k ((List.range (iv.2 + 1 - iv.1)).map (iv.1 + ·))
def later (parts : List Part) := bits (area k) (parts.map (partInterval k))

def input : List Part → List (Nat × List Nat)
  | [] => []
  | p :: ps => (later k ps, (partOpts k (words k) p).map (hit k)) :: input ps

def reject (goal : Nat) : List (Nat × List Nat) → Nat → Bool
  | [], _ => false
  | (other, opts)::ps, active =>
    opts.all (fun mask => (((active ||| mask ||| other) &&& goal) != goal) ||
      reject goal ps (active ||| mask))

variable {k : Nat}
private theorem bits_iff {α : Type} {f : α → Nat} {xs : List α} {n : Nat} :
    (bits f xs).testBit n = true ↔ ∃ x ∈ xs, (f x).testBit n = true := by
  induction xs with
  | nil => simp [bits]
  | cons x xs ih => simp [bits, Nat.testBit_or, ih]

private theorem legal {e : Nat × Nat} (he : e ∈ edges k) :
    edgeInRange k (cut k) e.1 e.2 = true ∧ e.2 ≤ k := by
  obtain ⟨j, hk, h⟩ := List.mem_flatMap.mp he
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
  simp only [List.mem_range] at hi hk
  simp only [edgeInRange, decide_eq_true_eq]
  omega

variable (hkmax : k ≤ 512)
include hkmax in
private theorem marked {e : Nat × Nat} (he : e ∈ edges k) {x : Nat}
    (hx : x ∈ edgePoints k e.1 e.2) : (mark k x).testBit (idx e) = true := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
  have hj' := List.mem_range.mp hj
  have hd := (legal he).2
  have hpos : 1 ≤ e.2 := (of_decide_eq_true (legal he).1).1
  have hjd := Nat.mul_le_mul_right e.2 (show j ≤ 512 by omega)
  rw [mark,Nat.testBit_shiftLeft,Bool.and_eq_true]
  have hlt : idx e ≥ e.1 + j * e.2 := by unfold idx; omega
  refine ⟨decide_eq_true hlt, ?_⟩
  apply bits_iff.mpr
  refine ⟨e.2 - 1, List.mem_range.mpr (by omega), bits_iff.mpr ⟨j,hj,?_⟩⟩
  simp only [show e.2 - 1 + 1 = e.2 by omega, Nat.testBit_two_pow,idx,decide_eq_true_eq]
  omega

private theorem available {ps : List Part} {x : Nat}
    (h : inIntervals (ps.map (partInterval k)) x = true) {n : Nat}
    (hm : (mark k x).testBit n = true) : (later k ps).testBit n = true := by
  obtain ⟨iv, hi, hx⟩ := List.any_eq_true.mp h
  have h' := of_decide_eq_true hx
  apply bits_iff.mpr
  refine ⟨iv,hi,bits_iff.mpr ⟨x,?_,hm⟩⟩
  exact List.mem_map.mpr ⟨x - iv.1, List.mem_range.mpr (by omega), by omega⟩

private def mandatory (chosen : List Nat) (ps : List Part) :=
  (edges k).filter (fun e => edgeMissed k chosen (ps.map (partInterval k)) e.1 e.2)

include hkmax in
private theorem covered {chosen opt : List Nat} {ps : List Part} {acc : Nat}
    (hacc : ∀ x ∈ chosen, ∀ n, (mark k x).testBit n = true → acc.testBit n = true)
    (ho : (mandatory (k:=k) chosen ps).all (fun e => edgeHitBy k e.1 e.2 opt) = true) :
    ((acc ||| hit k opt ||| later k ps) &&& goalMask k) = goalMask k := by
  apply Nat.eq_of_testBit_eq
  intro n
  rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_or]
  cases hg : (goalMask k).testBit n with
  | false => simp
  | true =>
    obtain ⟨e, he, hn⟩ := bits_iff.mp hg
    have hn' := of_decide_eq_true (show decide (idx e = n) = true from
      (Nat.testBit_two_pow.symm ▸ hn))
    subst n
    by_cases hm : edgeMissed k chosen (ps.map (partInterval k)) e.1 e.2 = true
    · have h := List.all_eq_true.mp ho e (List.mem_filter.mpr ⟨he,hm⟩)
      obtain ⟨x,hx,hc⟩ := List.any_eq_true.mp h
      have hbit : (hit k opt).testBit (idx e) = true :=
        bits_iff.mpr ⟨x,List.contains_iff_mem.mp hc,marked hkmax he hx⟩
      simp [hbit]
    · apply Classical.byContradiction
      intro h
      apply hm
      apply List.all_eq_true.mpr
      intro x hx
      have hbit := marked hkmax he hx
      cases hc : chosen.contains x
      · cases hi : inIntervals (ps.map (partInterval k)) x
        · rfl
        · simp [available hi hbit] at h
      · simp [hacc x (List.contains_iff_mem.mp hc) _ hbit] at h

private theorem assemble {ps : List Part} {chosen : List Nat} {opts : List (List Nat)}
    (h : ∀ opt ∈ opts, ∃ c, checkCert k (cut k) (words k) ps (opt ++ chosen) c = true) :
    ∃ cs, checkKids k (cut k) (words k) ps chosen opts cs = true := by
  induction opts with
  | nil => exact ⟨[],rfl⟩
  | cons opt opts ih =>
    obtain ⟨c,hc⟩ := h opt (List.mem_cons_self ..)
    obtain ⟨cs,hcs⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    refine ⟨c::cs,?_⟩
    rw [checkKids,hc,hcs]
    rfl

include hkmax in
theorem realize {parts : List Part} {acc : Nat} {chosen : List Nat}
    (hacc : ∀ x ∈ chosen, ∀ n, (mark k x).testBit n = true → acc.testBit n = true)
    (h : reject (goalMask k) (input k parts) acc = true) :
    ∃ c, checkCert k (cut k) (words k) parts chosen c = true := by
  induction parts generalizing chosen acc with
  | nil => simp [input,reject] at h
  | cons p ps ih =>
    rw [input,reject] at h
    let m := mandatory (k:=k) chosen ps
    let opts := (partOpts k (words k) p).filter (fun opt => m.all (fun e => edgeHitBy k e.1 e.2 opt))
    have hm : m.all (fun e => edgeInRange k (cut k) e.1 e.2 &&
        edgeMissed k chosen (ps.map (partInterval k)) e.1 e.2) = true := by
      apply List.all_eq_true.mpr
      intro e he
      have t := List.mem_filter.mp he
      exact (Bool.and_eq_true _ _).mpr ⟨(legal t.1).1,t.2⟩
    have ok : ∀ opt ∈ opts, ∃ c, checkCert k (cut k) (words k) ps (opt ++ chosen) c = true := by
      intro opt hopt
      have ho := List.mem_filter.mp hopt
      have z := List.all_eq_true.mp h (hit k opt) (List.mem_map.mpr ⟨opt,ho.1,rfl⟩)
      rw [covered hkmax hacc ho.2] at z
      have zz : reject (goalMask k) (input k ps) (acc ||| hit k opt) = true := by simpa using z
      apply ih _ zz
      intro x hx n hb
      rw [Nat.testBit_or]
      rcases List.mem_append.mp hx with hx|hx
      · have t : (hit k opt).testBit n = true := bits_iff.mpr ⟨x,hx,hb⟩
        simp [t]
      · simp [hacc x hx n hb]
    obtain ⟨cs,hcs⟩ := assemble ok
    refine ⟨.step m cs,?_⟩
    rw [checkCert]
    exact (Bool.and_eq_true _ _).mpr ⟨hm,hcs⟩

include hkmax in
theorem proofOfReject {parts : List Part} (h : reject (goalMask k) (input k parts) 0 = true) :
    ∃ c, checkCert k (cut k) (words k) parts [] c = true :=
  realize hkmax (by simp) h

#print axioms proofOfReject
end MRST.Middle
