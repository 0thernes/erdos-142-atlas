import Cutoff19LayerKeys
import Cutoff19LayerLegal
import Cutoff19Rigidity

/-! The second score, its gap from the top score, and the last-tile reduction. -/
namespace Cutoff19Layer
open StrictPrefixReduction StrictPrefixCertEngine CutoffDensity

/-- All sites in the m places before t would complete short triples. -/
private def Blocks (t : List Bool) (m : Nat) : Prop :=
  ∀ i : Fin m, ∃ d : Fin 20, 0 < d.val ∧ m ≤ i.val + d.val ∧
    t[i.val + d.val - m]? = some true ∧ t[i.val + 2*d.val - m]? = some true

private theorem blocksT : Blocks T 13 := by unfold Blocks; decide +kernel
private theorem blocksC : Blocks C 14 := by unfold Blocks; decide +kernel
private theorem blocksE : Blocks E 12 := by unfold Blocks; decide +kernel

private theorem forced {t v : List Bool} {m : Nat} (hb : Blocks t m)
    (len : v.length ≤ m) (ha : Admissible 3 19 (v ++ t)) : v = Z v.length := by
  apply List.ext_getElem
  · simp [Z]
  intro i hi hj
  unfold Z at *
  rw [List.getElem_replicate]
  cases he : v[i] with
  | false => rfl
  | true =>
    obtain ⟨d,hd,low,h1,h2⟩ := hb ⟨i + m - v.length, by omega⟩
    change m ≤ i + m - v.length + d.val at low
    change t[i + m - v.length + d.val - m]? = some true at h1
    change t[i + m - v.length + 2*d.val - m]? = some true at h2
    exfalso
    apply ha i d.val hd (by omega)
    intro j
    match j with
    | ⟨0, _⟩ =>
      simp only [Nat.zero_mul, Nat.add_zero]
      rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi, he]
    | ⟨1, _⟩ =>
      simp only [Nat.one_mul]
      rw [List.getElem?_append_right (by omega)]
      rwa [show i + m - v.length + d.val - m = i + d.val - v.length by omega] at h1
    | ⟨2, _⟩ =>
      change (v ++ t)[i + 2*d.val]? = some true
      rw [List.getElem?_append_right (by omega)]
      rwa [show i + m - v.length + 2*d.val - m = i + 2*d.val - v.length by omega] at h2

private theorem extend_tail {t w : List Bool} {m : Nat}
    (hb : Blocks t m) (ha : Admissible 3 19 w) (ht : Ends w t)
    (len : m + t.length ≤ w.length) : Ends w (Z m ++ t) := by
  obtain ⟨a,rfl⟩ := ht
  rw [List.length_append] at len
  let k := a.length - m
  have split := List.take_append_drop k a
  have tail : (a.drop k).length = m := by rw [List.length_drop]; unfold k; omega
  rw [← split, List.append_assoc] at ha
  have gap := forced hb (by omega : (a.drop k).length ≤ m) (admissible_suffix ha)
  rw [tail] at gap
  exact ⟨a.take k, by rw [← gap, ← List.append_assoc, split]⟩

/-- A universal gap: there is no score strictly between 96 and 104. -/
theorem high_gap (n : Nat) (w : List Bool) (len : w.length ≤ n)
    (ha : Admissible 3 19 w) (hs : 96 < score 8 27 w) : score 8 27 w = 104 := by
  induction n generalizing w with
  | zero =>
    have : w = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst w
    simp [score] at hs
  | succ n ih =>
    have ht : Ends w T := by
      rcases terminal_cases _ w (Nat.le_refl _) ha (by omega) with h | ⟨eq,_⟩
      · exact h
      · omega
    by_cases big : 13 + T.length ≤ w.length
    · obtain ⟨v,hv⟩ := extend_tail blocksT ha ht big
      change w = v ++ X at hv
      subst w
      rw [score_append, show score 8 27 X = 0 by decide, Int.add_zero] at hs ⊢
      rw [List.length_append, x_len] at len
      exact ih v (by omega) (admissible_prefix ha) hs
    · obtain ⟨v,rfl⟩ := ht
      rw [List.length_append] at big
      have hv := forced blocksT (by omega : v.length ≤ 13) ha
      have ct : v.count true = 0 := by
        calc
          _ = (Z v.length).count true := congrArg (List.count true) hv
          _ = 0 := by
            generalize v.length = m
            induction m with
            | zero => rfl
            | succ m ih => unfold Z at *; rw [List.replicate_succ]; simp [ih]
      rw [score_append, show score 8 27 T = 104 by decide] at hs ⊢
      unfold score at hs ⊢
      omega

theorem start {D : Nat} (lo : 19 ≤ D) (w : List Bool) (ha : Admissible 3 D w)
    (len : w.length = 15) (cnt : w.count true = 8) : Family D 0 w := by
  have hs : 96 ≤ score 8 27 w := by unfold score; omega
  have h := terminal_cases _ w (Nat.le_refl _) (admissible_smaller_cutoff ha lo) hs
  rcases h with ⟨u,rfl⟩ | ⟨_,⟨u,rfl⟩ | ⟨u,rfl⟩ | ⟨u,rfl⟩⟩
  · rw [List.length_append, t_len] at len
    rw [List.count_append, t_weight] at cnt
    have hu : u = [false] := by
      cases u with
      | nil => simp at len
      | cons a u =>
        rw [List.length_cons] at len
        rw [List.eq_nil_of_length_eq_zero (by omega : u.length = 0)] at cnt ⊢
        cases a <;> simp_all
    subst u
    exact .inl (by rfl)
  · simp only [List.length_append, t_len, List.length_cons, List.length_nil] at len
    rw [List.eq_nil_of_length_eq_zero (by omega : u.length = 0)]
    exact .inr (.inl (by rfl))
  · rw [List.length_append, c_len] at len
    rw [List.eq_nil_of_length_eq_zero (by omega : u.length = 0)]
    exact .inr (.inr (.inr (.inl ⟨rfl,rfl⟩)))
  · rw [List.length_append, e_len] at len
    rw [List.eq_nil_of_length_eq_zero (by omega : u.length = 0)]
    exact .inr (.inr (.inl (by rfl)))

theorem peel {D : Nat} (lo : 19 ≤ D) (q : Nat) (w : List Bool)
    (ha : Admissible 3 D w) (len : w.length = 27*(q+1)+15) (cnt : w.count true = 8*(q+2)) :
    w = rightWord (q+1) ∨ ∃ v : List Bool, Admissible 3 D v ∧ v.length = 27*q+15 ∧
      v.count true = 8*(q+1) ∧ (w = v ++ X ∨ w = v ++ Y) := by
  have h19 := admissible_smaller_cutoff ha lo
  have hs : 96 ≤ score 8 27 w := by unfold score; omega
  rcases terminal_cases _ w (Nat.le_refl _) h19 hs with h | ⟨_,h | h | h⟩
  · obtain ⟨u,hu⟩ := extend_tail blocksT h19 h (by rw [t_len]; omega)
    change w = u ++ X at hu
    subst w
    rw [List.length_append,x_len] at len
    rw [List.count_append,x_weight] at cnt
    exact .inr ⟨u,admissible_prefix ha,by omega,by omega,.inl rfl⟩
  · obtain ⟨u,hu⟩ := h
    rw [← List.append_assoc] at hu
    subst w
    let v := u ++ T
    change (v ++ [false]).length = _ at len
    change (v ++ [false]).count true = _ at cnt
    rw [List.length_append, show [false].length = 1 by decide] at len
    rw [List.count_append, show [false].count true = 0 by decide] at cnt
    have legal : Admissible 3 19 (standard (q+1) ++ [false]) :=
      class_legal (by decide : 19 ≤ 26) (q := q+1) (.inr (.inl rfl))
    have eq := Cutoff19Rigidity.unique_at_19 (q+1) v (standard (q+1))
      (admissible_prefix h19) (admissible_prefix legal) (by omega)
      (by simp [standard,Z]; omega) (by omega) (by simp [standard,Z]; omega)
    exact .inl (congrArg (fun z => z ++ [false]) eq)
  · obtain ⟨u,hu⟩ := extend_tail blocksC h19 h (by rw [c_len]; omega)
    subst w
    have ub := Cutoff19Tree.upper u (admissible_prefix h19)
    rw [List.length_append, show (Z 14 ++ C).length = 29 by decide] at len
    rw [List.count_append, show (Z 14 ++ C).count true = 8 by decide] at cnt
    omega
  · obtain ⟨u,hu⟩ := extend_tail blocksE h19 h (by rw [e_len]; omega)
    change w = u ++ Y at hu
    subst w
    rw [List.length_append,y_len] at len
    rw [List.count_append,y_weight] at cnt
    exact .inr ⟨u,admissible_prefix ha,by omega,by omega,.inr rfl⟩

end Cutoff19Layer
