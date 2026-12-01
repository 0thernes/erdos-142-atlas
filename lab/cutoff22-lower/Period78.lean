import Cutoff22Induction

/-! A period-78 lower bound for the four-term cutoff-22 density. -/
namespace Period78
open Erdos142Patched

def residues : List Nat :=
  [0,1,4,6,7,9,12,14,16,17,20,26,27,29,30,33,35,38,39,41,42,48,
   51,52,54,56,59,61,62,64,67,68]

set_option maxRecDepth 100000 in
theorem modular : ∀ a : Fin 78, ∀ d : Fin 22,
    ¬ ∀ i : Fin 4, (a.val+i.val*(d.val+1)) % 78 ∈ residues := by decide +kernel

theorem admissible (n : Nat) :
    CutoffDensity.Admissible 4 22 (CutoffWindow.periodicWord residues 78 n) := by
  intro a d pos small allIn
  apply modular ⟨a%78, Nat.mod_lt _ (by decide)⟩ ⟨d-1, by omega⟩
  intro i
  have hit := (CutoffWindow.periodic_at.mp (allIn i)).2
  have step : d-1+1 = d := by omega
  simpa only [step, Nat.mod_add_mod] using hit

theorem contains_step23 : ∀ i : Fin 4, (16+i.val*23)%78 ∈ residues := by decide +kernel

theorem full_period : ∀ t : Fin 77, ∃ i : Fin 78,
    residues.contains i.val != residues.contains ((i.val+t.val+1)%78) := by decide +kernel

theorem lower {a b : Nat} (density : CutoffDensity.IsDensity 4 22 a b) :
    16*b ≤ 39*a := by
  have bounded : ∀ x ∈ residues, x < 78 := by decide +kernel
  have h := CutoffWindow.density_lower_of_period (by decide : 0 < 78)
    (by decide : residues.Nodup) bounded admissible density
  change b*32 ≤ a*78 at h
  omega

theorem bracket {a b : Nat} (density : CutoffDensity.IsDensity 4 22 a b)
    {label : Cutoff22Induction.History → Nat → Prop}
    (cert : Cutoff22Induction.Closed label 23 55 318) :
    16*b ≤ 39*a ∧ 55*a ≤ 23*b :=
  ⟨lower density, (Cutoff22Induction.density_of_closed density cert).2⟩

theorem endpoints :
    (16/39 : Rat) - 11/27 = 1/351 ∧ (23/55 : Rat) - 16/39 = 17/2145 := by decide +kernel

/-- This particular rotation has nonnegative centered surplus at each of
its 78 prefix lengths. Whole periods contribute exactly 32 ones. -/
theorem prefix_lower (n : Nat) :
    16*n ≤ 39*(CutoffWindow.periodicWord residues 78 n).count true := by
  have little : ∀ t : Fin 78, 16*t.val ≤
      39*(CutoffWindow.periodicWord residues 78 t.val).count true := by decide +kernel
  have blocks := CutoffWindow.count_periods (by decide : residues.Nodup)
    (by decide : ∀ x ∈ residues, x < 78) (n/78)
  change (CutoffWindow.periodicWord residues 78 (n/78*78)).count true = n/78*32 at blocks
  have rem := little ⟨n%78, Nat.mod_lt n (by decide)⟩
  change 16*(n%78) ≤ 39*(CutoffWindow.periodicWord residues 78 (n%78)).count true at rem
  let q := n/78
  let r := n%78
  have join : CutoffWindow.periodicWord residues 78 (q*78+r) =
      CutoffWindow.periodicWord residues 78 (q*78) ++ CutoffWindow.periodicWord residues 78 r := by
    simp [CutoffWindow.periodicWord,List.range_add,List.map_map,Function.comp_def,Nat.add_mod]
  have target : 16*(q*78+r) ≤ 39*(CutoffWindow.periodicWord residues 78 (q*78+r)).count true := by
    rw [join,List.count_append]
    change 16*(n/78*78+n%78) ≤ 39*((CutoffWindow.periodicWord residues 78 (n/78*78)).count true+
      (CutoffWindow.periodicWord residues 78 (n%78)).count true)
    rw [blocks]
    omega
  rwa [show q*78+r=n by dsimp [q,r]; omega] at target

/-- The numerical upper bound input is discharged by the external certificate
replays. The lower construction and the limit existence are internal. -/
theorem exact_of_upper (upper : ∀ w, CutoffDensity.Admissible 4 22 w →
    39*w.count true ≤ 16*w.length+236) : CutoffDensity.IsDensity 4 22 16 39 := by
  apply CutoffDensity.of_finite_bounds (lowerError := 0) (by decide) upper
  intro n
  exact ⟨_, by simp [CutoffWindow.periodicWord], admissible n, by simpa using prefix_lower n⟩

theorem exact_of_closed {label : Cutoff22Induction.History → Nat → Prop}
    (cert : Cutoff22Induction.Closed label 16 39 236) : CutoffDensity.IsDensity 4 22 16 39 :=
  exact_of_upper (Cutoff22Induction.all_words cert)

/-- Any admissible period-78 support has at most 32 occupied residues.
The witness attains this fixed-period capacity. -/
theorem period78_capacity {S : List Nat} (distinct : S.Nodup) (range : ∀ x ∈ S, x < 78)
    (legal : ∀ n, CutoffDensity.Admissible 4 22 (CutoffWindow.periodicWord S 78 n))
    (density : CutoffDensity.IsDensity 4 22 16 39) : S.length ≤ residues.length := by
  have h := CutoffWindow.density_lower_of_period (by decide : 0 < 78) distinct range legal density
  change S.length ≤ 32
  omega

/-- Since 16 and 39 are coprime, every maximizing periodic word has a
period divisible by 39. The displayed word has least period 78. -/
theorem maximizing_period_multiple {p w : Nat} (attains : 39*w = 16*p) : 39 ∣ p := by
  refine ⟨22*w - 9*p, ?_⟩
  omega

/-- A 20-site extremizer on 34 sites forces the intercept at slope 16/39.
This direction is unconditional. -/
theorem intercept_necessary {c : Nat} (bound : CertificateGap.Cutoff22LineHolds 16 39 c) :
    236 ≤ c := by
  have := CertificateGap.cutoff22_intercept_necessary bound
  omega

theorem intercept_sharp {label : Cutoff22Induction.History → Nat → Prop}
    (cert : Cutoff22Induction.Closed label 16 39 236) (c : Nat) :
    CertificateGap.Cutoff22LineHolds 16 39 c ↔ 236 ≤ c := by
  constructor
  · exact intercept_necessary
  · intro h n w len free
    have upper := Cutoff22Induction.all_words cert w free
    omega

theorem integer_band (n : Nat) : (16*n+236)/39 ≤ (16*n+38)/39+6 := by omega

#print axioms modular
#print axioms admissible
#print axioms contains_step23
#print axioms full_period
#print axioms lower
#print axioms bracket
#print axioms endpoints
#print axioms prefix_lower
#print axioms exact_of_upper
#print axioms exact_of_closed
#print axioms period78_capacity
#print axioms maximizing_period_multiple
#print axioms intercept_necessary
#print axioms intercept_sharp
#print axioms integer_band
end Period78
