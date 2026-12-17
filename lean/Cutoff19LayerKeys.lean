import Cutoff19Tree
import Cutoff19LayerBase

/-! The upper four terminal histories in the strict-prefix certificate. -/
namespace Cutoff19Layer
open StrictPrefixReduction StrictPrefixCertEngine CutoffDensity Cutoff19Tree

private def high : BST → Bool
  | .E => true
  | .N k v l r =>
    (v < 96 || k == 13851 || (v == 96 && (k == 27702 || k == 27675 || k == 23085))) &&
      high l && high r

private theorem high_sound (t : BST) (ht : high t = true) (x : Nat)
    (hx : 96 ≤ lookup t x) :
    x = 13851 ∨ (lookup t x = 96 ∧ (x = 27702 ∨ x = 27675 ∨ x = 23085)) := by
  induction t with
  | E => simp [lookup] at hx
  | N k v l r ihl ihr =>
    simp only [high, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at ht
    unfold lookup at hx ⊢
    split at hx
    · rename_i hr
      rw [ite_eq_left hr]
      exact ihl ht.1.2 hx
    · rename_i hr
      rw [ite_eq_right hr]
      split at hx
      · rename_i hs
        rw [ite_eq_left hs]
        exact ihr ht.2 hx
      · rename_i hs
        rw [ite_eq_right hs]
        have := ht.1.1
        omega

set_option maxRecDepth 200000 in
set_option maxHeartbeats 80000000 in
private theorem validated : high potential = true := by decide

def Ends (w t : List Bool) : Prop := ∃ u, w = u ++ t

private theorem recover {w t : List Bool} {n k : Nat}
    (hw : maskOf 19 w = k) (ht : maskOf 19 t = k)
    (lt : t.length = n) (hn : 1 ≤ n ∧ n ≤ 38)
    (bit : k / 2 ^ (n-1) % 2 = 1) : Ends w t := by
  have len : n ≤ w.length := by
    have b := maskOf_bit 19 w (n-1) (by omega)
    rw [hw, bit] at b
    apply Nat.le_of_not_gt
    intro h
    rw [dite_eq_right (by omega)] at b
    omega
  have suffix : w.drop (w.length - n) = t := by
    apply List.ext_getElem
    · rw [List.length_drop, lt]; omega
    intro i hw' hi
    have a := maskOf_bit 19 w (n-1-i) (by omega)
    have b := maskOf_bit 19 t (n-1-i) (by omega)
    rw [hw, ← ht, b, dite_eq_left (by omega), dite_eq_left (by omega)] at a
    rw [List.getElem_drop]
    have e : t.length - 1 - (n-1-i) = i := by omega
    have f : w.length - 1 - (n-1-i) = w.length - n + i := by omega
    simp only [e, f] at a
    have inj : ∀ x y : Bool, x.toNat = y.toNat → x = y := by decide
    exact inj _ _ a.symm
  exact ⟨w.take (w.length - n), by rw [← suffix, List.take_append_drop]⟩

/-- Ending in T is forced above 96. Exactly three more tails are available at 96. -/
theorem terminal_cases (n : Nat) (w : List Bool) (len : w.length ≤ n)
    (ha : Admissible 3 19 w) (hs : 96 ≤ score 8 27 w) :
    Ends w T ∨ (score 8 27 w = 96 ∧ (Ends w (T ++ [false]) ∨ Ends w C ∨ Ends w E)) := by
  induction n generalizing w with
  | zero =>
    have : w = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst w
    simp [score] at hs
  | succ n ih =>
    rcases split_prefix_case 8 27 w with hp | ⟨u, v, rfl, ne, hu⟩
    · have ne : w ≠ [] := by intro h; subst w; simp [score] at hs
      have bound := (strict_prefix_lookup_of_bst (D := 19) (p := 8) (q := 27) (M := 104)
        (by decide) (by decide) (by decide) allowed potential allowed_of_gen
        (by decide) closed w ne ha hp).1
      rcases high_sound potential validated (maskOf 19 w) (by omega) with h | ⟨h,k⟩
      · exact .inl (recover (n:=14) h (by decide) t_len (by decide) (by decide))
      right
      refine ⟨by omega, ?_⟩
      rcases k with a | a | a
      · exact .inl (recover (n:=15) a (by decide) (by decide) (by decide) (by decide))
      · exact .inr (.inl (recover (n:=15) a (by decide) c_len (by decide) (by decide)))
      · exact .inr (.inr (recover (n:=15) a (by decide) e_len (by decide) (by decide)))
    · have nu : 0 < u.length := List.length_pos_iff.mpr ne
      rw [List.length_append] at len
      rw [score_append] at hs ⊢
      have lift : ∀ t, Ends v t → Ends (u ++ v) t := by
        rintro t ⟨b, rfl⟩
        exact ⟨u ++ b, by rw [List.append_assoc]⟩
      rcases ih v (by omega) (admissible_suffix ha) (by omega) with h | ⟨eq,h⟩
      · exact .inl (lift T h)
      exact .inr ⟨by omega, h.imp (lift _) (Or.imp (lift _) (lift _))⟩

end Cutoff19Layer
