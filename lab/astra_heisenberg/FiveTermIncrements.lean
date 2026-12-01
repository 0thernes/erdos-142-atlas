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

theorem orderedParameters_nodup : orderedParameters.Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro a _
    apply List.pairwise_map.mpr
    have hn : increments.Nodup := by decide
    exact hn.imp (fun hg he => hg (congrArg Prod.snd he))
  · apply (List.nodup_finRange 64).imp
    intro a b hab p hp q hq he
    obtain ⟨g, _, rfl⟩ := List.mem_map.mp hp
    obtain ⟨h, _, rfl⟩ := List.mem_map.mp hq
    exact hab (congrArg Prod.fst he)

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

def orderedWords : List (List Site) :=
  orderedParameters.map (fun (a,g) => word 1 a g)

theorem orderedWords_exact : orderedWords.Nodup ∧ orderedWords.length = 1024 := by
  constructor
  · apply List.pairwise_map.mpr
    apply orderedParameters_nodup.imp
    rintro ⟨a, g⟩ ⟨b, h⟩ hab he
    obtain ⟨rfl, rfl⟩ := word_injective a g b h he
    exact hab rfl
  · simpa [orderedWords] using ordered_count

/-- Bit i records membership of site i, independently of the ordering of the word. -/
def supportMask (w : List Site) : Nat :=
  w.foldr (fun p m => m ||| (1 <<< p.val)) 0

theorem testBit_supportMask (w : List Site) (i : Nat) :
    (supportMask w).testBit i = true ↔ ∃ p ∈ w, p.val = i := by
  induction w with
  | nil => simp [supportMask]
  | cons p ps ih =>
    change ((supportMask ps) ||| (1 <<< p.val)).testBit i = true ↔ _
    rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.or_eq_true, ih,
      decide_eq_true_eq]
    constructor
    · rintro (⟨q, hq, rfl⟩ | rfl)
      · exact ⟨q, List.mem_cons_of_mem _ hq, rfl⟩
      · exact ⟨p, List.mem_cons_self, rfl⟩
    · rintro ⟨q, hq, he⟩
      rcases List.mem_cons.mp hq with h | h
      · exact Or.inr (h ▸ he)
      · exact Or.inl ⟨q, h, he⟩

theorem supportMask_eq_iff (u v : List Site) :
    supportMask u = supportMask v ↔ ∀ p : Site, p ∈ u ↔ p ∈ v := by
  constructor
  · intro eq p
    have h := congrArg (fun m : Nat => m.testBit p.val) eq
    have hb := Bool.eq_iff_iff.mp h
    simpa only [testBit_supportMask, Fin.val_inj, exists_eq_right] using hb
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Bool.eq_iff_iff, testBit_supportMask, testBit_supportMask]
    constructor
    · rintro ⟨p, hp, hi⟩
      exact ⟨p, (h p).mp hp, hi⟩
    · rintro ⟨p, hp, hi⟩
      exact ⟨p, (h p).mpr hp, hi⟩

private def orderedMasks : List Nat :=
  orderedParameters.map (fun (a,g) => supportMask (word 1 a g))

/- Disjoint residue classes keep the kernel reductions small. The following
   membership and filter-count lemmas preserve the original, unpartitioned census. -/
private def residue (m : Nat) : Fin 17 := Fin.ofNat 17 m
private def bucket (r : Fin 17) : List Nat := orderedMasks.filter (fun m => residue m == r)

private theorem mem_bucket (m : Nat) (r : Fin 17) :
    m ∈ bucket r ↔ m ∈ orderedMasks ∧ residue m = r := by simp [bucket]

def supports : List Nat := (List.finRange 17).flatMap (fun r => (bucket r).eraseDups)

private theorem mem_inventory (m : Nat) : m ∈ supports ↔ m ∈ orderedMasks := by
  rw [supports, List.mem_flatMap]
  constructor
  · rintro ⟨r, _, hr⟩
    exact ((mem_bucket m r).mp (List.mem_eraseDups.mp hr)).1
  · intro h
    exact ⟨residue m, List.mem_finRange _, List.mem_eraseDups.mpr ((mem_bucket ..).mpr ⟨h, rfl⟩)⟩

theorem mem_supports (m : Nat) : m ∈ supports ↔
    ∃ a g : Site, (word 1 a g).Nodup ∧ supportMask (word 1 a g) = m := by
  rw [mem_inventory, orderedMasks, List.mem_map]
  constructor
  · rintro ⟨⟨a, g⟩, hg, hm⟩
    exact ⟨a, g, (mem_orderedParameters a g).mp hg, hm⟩
  · rintro ⟨a, g, hg, hm⟩
    exact ⟨(a,g), (mem_orderedParameters a g).mpr hg, hm⟩

theorem support_count : supports.length = 512 := by decide

theorem supports_nodup : supports.Nodup := by
  have hn : ∀ r : Fin 17, (bucket r).eraseDups.Nodup := by decide
  apply List.pairwise_flatMap.mpr
  refine ⟨fun r _ => hn r, ?_⟩
  apply (List.nodup_finRange 17).imp
  intro a b hab p hp q hq he
  subst q
  have ha := ((mem_bucket p a).mp (List.mem_eraseDups.mp hp)).2
  have hb := ((mem_bucket p b).mp (List.mem_eraseDups.mp hq)).2
  exact hab (ha.symm.trans hb)

/-- Each support is represented by exactly two of the 1,024 ordered words. -/
def multiplicity (m : Nat) : Nat := orderedMasks.count m

theorem support_multiplicity (m : Nat) (hm : m ∈ supports) : multiplicity m = 2 := by
  have counted : ∀ r : Fin 17, (bucket r).eraseDups.all (fun k => (bucket r).count k == 2) = true := by
    decide
  have hb : m ∈ (bucket (residue m)).eraseDups :=
    List.mem_eraseDups.mpr ((mem_bucket ..).mpr ⟨(mem_inventory m).mp hm, rfl⟩)
  have ht := List.all_eq_true.mp (counted (residue m)) m hb
  have hc : (bucket (residue m)).count m = multiplicity m :=
    List.count_filter (p := fun k => residue k == residue m) (by simp)
  simpa only [hc, beq_iff_eq] using ht

#print axioms supportMask_eq_iff
#print axioms testBit_supportMask
#print axioms mem_supports
#print axioms support_count
#print axioms supports_nodup
#print axioms support_multiplicity
#print axioms fourth_power
#print axioms eighth_power
#print axioms order_eight_iff
#print axioms mem_increments
#print axioms increment_count
#print axioms inverse_both_sides
#print axioms commutator_formula
#print axioms commutator_range
#print axioms central_count
#print axioms central_products
#print axioms central_inverses
#print axioms five_distinct_iff
#print axioms mem_orderedParameters
#print axioms ordered_count
#print axioms orderedParameters_nodup
#print axioms orderedWords_exact
#print axioms word_injective

end HeisenbergFive
