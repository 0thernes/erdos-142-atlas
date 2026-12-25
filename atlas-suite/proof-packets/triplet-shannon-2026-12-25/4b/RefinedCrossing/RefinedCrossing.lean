import BinaryReturnCrossing
import Sarkozy4bRecord
set_option autoImplicit false
set_option warningAsError true
namespace RefinedCrossing
open ReturnCode

/-- A scaled Bernoulli bound which keeps all exponents and weights natural. -/
theorem scaled_bernoulli (D delta n : Nat) :
    D^(n+1) + n*delta*D^n ≤ D*(D+delta)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hpow : D^n ≤ (D+delta)^n := Nat.pow_le_pow_left (by omega) n
    have h1 := Nat.mul_le_mul_right D ih
    have h2 := Nat.mul_le_mul_left (delta*D) hpow
    calc
      D^(n+1+1)+(n+1)*delta*D^(n+1) =
          (D^(n+1)+n*delta*D^n)*D + (delta*D)*D^n := by
            simp only [Nat.pow_succ, Nat.add_mul, Nat.one_mul]
            ac_rfl
      _ ≤ (D*(D+delta)^n)*D+(delta*D)*(D+delta)^n := Nat.add_le_add h1 h2
      _ = D*(D+delta)^(n+1) := by
            rw [Nat.pow_succ]
            simp only [Nat.mul_add]
            ac_rfl

/-- One doubling block from a rational mass surplus. -/
theorem doubling_block (D delta q : Nat) (hD : 0<D) (hq : D≤q*delta) :
    2*D^q ≤ (D+delta)^q := by
  have h1 := scaled_bernoulli D delta q
  have h2 := Nat.mul_le_mul_right (D^q) hq
  have h3 : D*(2*D^q) ≤ D*(D+delta)^q := by
    rw [Nat.pow_succ] at h1
    calc
      D*(2*D^q) = D^q*D+D*D^q := by rw [Nat.two_mul, Nat.mul_add]; ac_rfl
      _ ≤ D^q*D+q*delta*D^q := Nat.add_le_add_left h2 _
      _ ≤ D*(D+delta)^q := h1
  exact Nat.le_of_mul_le_mul_left h3 hD

/-- An explicit concatenation-depth bound, assuming one mass doubling at q. -/
theorem bounded_bucket_crossing (a : List Term) (D L q e : Nat)
    (hD : 0<D) (hL : ∀ x ∈ a, x.1≤L)
    (hd : 2*D^q≤(mass a)^q) (hb : q*e*L+1 < 2^e) :
    ∃ k : Nat, k ≤ q*e*L ∧ D^(q*e) < bin (words a (q*e)) k := by
  have hp := Nat.pow_le_pow_left hd e
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hp
  have hs : (q*e*L+1)*D^(q*e) < 2^e * D^(q*e) :=
    Nat.mul_lt_mul_of_pos_right hb (Nat.pow_pos hD)
  have hm : (q*e*L+1)*D^(q*e)<(mass a)^(q*e) := Nat.lt_of_lt_of_le hs hp
  by_cases hex : ∃ k : Nat, k≤q*e*L ∧ D^(q*e)<bin (words a (q*e)) k
  · exact hex
  · exfalso
    have hbs : (bins (words a (q*e)) (q*e*L)).sum = (mass a)^(q*e) := by
      rw [bins_sum _ _ (words_bounded a L (q*e) hL),mass_words]
    have hbound : ∀ v ∈ bins (words a (q*e)) (q*e*L), v ≤ D^(q*e) := by
      intro v hv
      simp only [bins,List.mem_map] at hv
      obtain ⟨k,hk,rfl⟩ := hv
      have hk2 : k≤q*e*L := by have := List.mem_range.mp hk; omega
      exact Nat.le_of_not_gt (fun hgt => hex ⟨k,hk2,hgt⟩)
    have hs2 := list_sum_bound _ _ hbound
    simp [bins] at hs2 hbs
    omega

def refinedMass : List Term := [(2, 136094970505597397902834625856198933894), (3, 83068368501784390231488835754644072280), (4, 75377054421021148110143249135916780512), (5, 32498543727324412602507935538240926264), (6, 9438964472139629275667089650554602892), (7, 2718609154109208078660378837926243076), (8, 772721738751183541276689159888074518), (9, 222825066645542929748065378643364010), (10, 64268569243853464051853871572852070), (11, 18531904271703611287770313048883546), (12, 5343671149550649451148465538979368), (13, 1540854021665209554402269412683934), (14, 444307149939122113153650643623302), (15, 128116502343458144666107916499272), (16, 36942549059981597470273009646040), (17, 10652430236570419173593524988460), (18, 3071642755924576707300080022316), (19, 885713747212837482818924819536), (20, 255398295577033658180169120838), (21, 73646183088570234325315816416), (22, 21237625314859949032633568088), (23, 6125522905796567621800270984), (24, 1767638233231960244209543474), (25, 510969481971744947393747584), (26, 148205440959051670671410626), (27, 43101044189675056327148444), (28, 12653842166712160943997940), (29, 3799535355302930074652006)]
def refinedBudget : List Nat := [181916543475319, 85766882180237, 107201660954794, 89133964727858, 42139799677157, 2362531840693, 26495054335779, 68136987300210, 154923172321046]
def oldBudget : List Nat := [181916543475638, 85766882180594, 107201660955142, 89133964728213, 42139799677531, 2362531841082, 26495054336247, 68136987300722, 154923172321260]
def D : Nat := 340282366920938463463374607431768211456
def T : Nat := 340282366920941762340495554145225271690
def delta : Nat := 3298877120946713457060234
def q : Nat := 103150967570228
def e : Nat := 58

theorem refined_mass_total : mass refinedMass = T := by decide
theorem refined_budget_exact : refinedBudget.sum = 758076596813093 := by decide
theorem old_budget_still_positive : oldBudget.sum = 758076596816429 := by decide
theorem budget_not_equal : oldBudget ≠ refinedBudget := by decide
theorem mass_input_not_equal : refinedMass ≠ binaryD28Mass := by decide
theorem refined_mass_bounded : ∀ x ∈ refinedMass, x.1 ≤ 29 := by
  intro x hx
  simp [refinedMass] at hx
  rcases hx with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst x <;> decide
theorem refined_block : 2*D^q ≤ (mass refinedMass)^q := by
  rw [refined_mass_total]
  have h : T = D+delta := by decide
  rw [h]
  exact doubling_block D delta q (by decide) (by decide)
theorem refined_explicit_crossing :
    ∃ k : Nat, k ≤ q*e*29 ∧ D^(q*e) < bin (words refinedMass (q*e)) k :=
  bounded_bucket_crossing refinedMass D 29 q e (by decide) refined_mass_bounded refined_block (by decide)

#print axioms scaled_bernoulli
#print axioms doubling_block
#print axioms bounded_bucket_crossing
#print axioms refined_mass_total
#print axioms refined_budget_exact
#print axioms old_budget_still_positive
#print axioms budget_not_equal
#print axioms mass_input_not_equal
#print axioms refined_mass_bounded
#print axioms refined_block
#print axioms refined_explicit_crossing
end RefinedCrossing

namespace RefinedCrossing
theorem refined_depth_value : q*e = 5982756119073224 := by decide
theorem refined_length_bound_value : q*e*29 = 173499927453123496 := by decide
theorem refined_budget_surplus : refinedBudget.sum - 758076596813000 = 93 := by decide
theorem old_budget_refined_surplus : oldBudget.sum - 758076596813000 = 3429 := by decide
#print axioms refined_depth_value
#print axioms refined_length_bound_value
#print axioms refined_budget_surplus
#print axioms old_budget_refined_surplus
end RefinedCrossing
