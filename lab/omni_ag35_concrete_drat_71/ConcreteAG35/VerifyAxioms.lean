import ConcreteAG35

/-!
# Zero-Mathlib Axiom Audit for `ConcreteAG35` (`AG(2, 5)` and `AG(3, 5)` on Concrete `Fin 5`)

Every theorem below must depend strictly on standard Lean axioms (`propext`, `Quot.sound`,
and at most `Classical.choice`) — zero `sorryAx`, zero `Lean.ofReduceBool` (`native_decide`),
zero custom axioms!
-/

#print axioms ConcreteAG35.blocker2_moments
#print axioms ConcreteAG35.blocker2_evenData
#print axioms ConcreteAG35.blocker2_oddData
#print axioms ConcreteAG35.ag25_blocker_ge_9
#print axioms ConcreteAG35.planeSize_ge_9
#print axioms ConcreteAG35.sum_pencil_planeSize
#print axioms ConcreteAG35.singleton_pencil_bound
#print axioms ConcreteAG35.sum_planeWeight_eq_zero
#print axioms ConcreteAG35.ag35_B53_forced_large_plane
#print axioms ConcreteAG35.ag35_B53_canonical_split
#print axioms ConcreteAG35.ag35_B54_forced_large_plane
