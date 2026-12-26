import C07IncomingSemantic
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 30000
namespace C07IncomingPrefixInduction
open TowerCarry TowerVolumeStep C07DirectedActualArea
open scoped BigOperators
noncomputable section

def pref (cl : HeightClass) (n : Nat) : ℤ :=
  ∑ i : Fin 16384, if i.val<n then raw cl i else 0

theorem pref_zero (cl : HeightClass) : pref cl 0=0 := by
  simp [pref]

theorem pref_succ (cl : HeightClass) (n : Nat) (hn : n<16384) :
    pref cl (n+1)=pref cl n+raw cl ⟨n,hn⟩ := by
  unfold pref

  calc
    (∑ i : Fin 16384, if i.val<n+1 then raw cl i else 0) =
      ∑ i : Fin 16384, ((if i.val<n then raw cl i else 0)+(if i.val=n then raw cl i else 0)) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases h₁ : i.val<n
      · rw [ite_eq_left (by omega),ite_eq_left h₁,ite_eq_right (by omega),add_zero]
      · by_cases h₂ : i.val=n
        · rw [ite_eq_left (by omega),ite_eq_right h₁,ite_eq_left h₂,zero_add]
        · rw [ite_eq_right (by omega),ite_eq_right h₁,ite_eq_right h₂,add_zero]
    _ = _ := by
      rw [Finset.sum_add_distrib]
      apply congrArg (fun z : ℤ => (∑ i : Fin 16384, if i.val<n then raw cl i else 0)+z)
      rw [Finset.sum_eq_single (⟨n,hn⟩ : Fin 16384)]
      · simp
      · intro i _ hi
        rw [ite_eq_right (fun he=>hi (Fin.ext he))]
      · simp

/-- Any checked source prefix array recurrence identifies the actual Int
finite sum, including its zero origin and every legal cell index. -/
theorem recurrence_identifies (cl : HeightClass) (p : Nat → ℤ)
    (h0 : p 0=0)
    (hs : ∀ n (hn : n<16384), p (n+1)=p n+raw cl ⟨n,hn⟩) :
    ∀ n, n≤16384 → p n=pref cl n := by
  intro n
  induction n with
  | zero => intro _; rw [h0,pref_zero]
  | succ n ih =>
    intro h
    have hn : n<16384 := by omega
    rw [hs n hn,pref_succ cl n hn,ih (by omega)]

theorem recurrence_intPref (cl : HeightClass) (p : Nat → ℤ)
    (h0 : p 0=0)
    (hs : ∀ n (hn : n<16384), p (n+1)=p n+raw cl ⟨n,hn⟩)
    (j : Fin 16384) : p j.val=intPref cl j := by
  exact recurrence_identifies cl p h0 hs j.val j.isLt.le

#print axioms pref_succ
#print axioms recurrence_intPref
end
end C07IncomingPrefixInduction
