import FiveTerm

/-! Order-eight increments and the derived subgroup in the same finite model
used for the 48-point theorem in FiveTerm. All decisions use kernel reduction. -/
namespace HeisenbergFive

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def unitSite : Site := site 0 0 0

def oddStep (g : Site) : Bool := x g % 2 == 1 && y g % 2 == 1

def orderEight (g : Site) : Prop :=
  iter 1 unitSite g 8 = unitSite ∧
  (∀ j : Fin 8, j.val ≠ 0 → iter 1 unitSite g j.val ≠ unitSite)

instance (g : Site) : Decidable (orderEight g) := by unfold orderEight; infer_instance

theorem fourth_power : ∀ g : Site, iter 1 unitSite g 4 = site 0 0 (2 * x g * y g) := by
  decide

theorem eighth_power : ∀ g : Site, iter 1 unitSite g 8 = unitSite := by decide

theorem order_eight_iff : ∀ g : Site, orderEight g ↔ oddStep g = true := by decide

def increments : List Site := (List.finRange 64).filter oddStep

theorem mem_increments (g : Site) : g ∈ increments ↔ orderEight g := by
  simpa [increments, List.mem_finRange] using (order_eight_iff g).symm

theorem increment_count : increments.length = 16 := by decide

/-- Inverses are for the product with central term x*v. -/
def inverse (a : Site) : Site :=
  site (4 - x a) (4 - y a) (4 + x a * y a - z a)

theorem inverse_both_sides : ∀ a : Site,
    mul 1 a (inverse a) = unitSite ∧ mul 1 (inverse a) a = unitSite := by decide

def commutator (a b : Site) : Site := mul 1 (mul 1 (mul 1 a b) (inverse a)) (inverse b)

/-- The +16 keeps the subtraction in Nat exact before reducing modulo four. -/
theorem commutator_formula : ∀ a b : Site,
    commutator a b = site 0 0 (16 + x a * y b - y a * x b) := by decide

theorem commutator_range (p : Site) :
    (∃ a b : Site, commutator a b = p) ↔ x p = 0 ∧ y p = 0 := by
  constructor
  · rintro ⟨a, b, rfl⟩
    rw [commutator_formula]
    simp [x, y, site, Fin.ofNat]
    omega
  · intro h
    have encode : p = site 0 0 (z p) := by simpa [h.1, h.2] using (decode_encode p).symm
    have hz : ∀ t : Fin 4,
        commutator (site 1 0 0) (site 0 t.val 0) = site 0 0 t.val := by decide
    refine ⟨site 1 0 0, site 0 (z p) 0, ?_⟩
    have ht := hz (Fin.ofNat 4 (z p))
    have hv : (Fin.ofNat 4 (z p)).val = z p := by simp [z, Fin.ofNat]
    rw [hv] at ht
    exact ht.trans encode.symm

def centralSites : List Site := (List.finRange 64).filter (fun p => x p == 0 && y p == 0)

theorem central_count : centralSites.length = 4 := by decide

theorem central_products : ∀ u v : Fin 4,
    mul 1 (site 0 0 u.val) (site 0 0 v.val) = site 0 0 (u.val + v.val) := by decide

theorem central_inverses : ∀ u : Fin 4,
    inverse (site 0 0 u.val) = site 0 0 (4 - u.val) := by decide

theorem five_distinct_iff : ∀ a g : Site,
    (word 1 a g).Nodup ↔ oddStep g = true := by decide

def orderedParameters : List (Site × Site) :=
  (List.finRange 64).flatMap (fun a => increments.map (fun g => (a, g)))

theorem mem_orderedParameters (a g : Site) :
    (a,g) ∈ orderedParameters ↔ (word 1 a g).Nodup := by
  simp [orderedParameters, increments, List.mem_finRange, five_distinct_iff]

theorem ordered_count : orderedParameters.length = 1024 := by decide

/-- Extract the right increment from the initial two sites of a word. -/
private theorem recover : ∀ a g : Site, mul 1 (inverse a) (mul 1 a g) = g := by decide

theorem word_injective (a g b h : Site) (eq : word 1 a g = word 1 b h) : a = b ∧ g = h := by
  have head : a = b := by
    have := congrArg (fun l : List Site => l[0]?) eq
    simpa [word] using this
  subst b
  have second : mul 1 a g = mul 1 a h := by
    have := congrArg (fun l : List Site => l[1]?) eq
    simpa [word, iter] using this
  exact ⟨rfl, (recover a g).symm.trans ((congrArg (mul 1 (inverse a)) second).trans (recover a h))⟩

#print axioms fourth_power
#print axioms order_eight_iff
#print axioms increment_count
#print axioms commutator_formula
#print axioms commutator_range
#print axioms central_count
#print axioms central_products
#print axioms central_inverses
#print axioms five_distinct_iff
#print axioms mem_orderedParameters
#print axioms ordered_count
#print axioms word_injective

end HeisenbergFive
