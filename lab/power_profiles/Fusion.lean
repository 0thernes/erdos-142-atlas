-- SPDX-License-Identifier: Apache-2.0
-- Alexander Stephen Donahue. AI-assisted research, Erdős 142.
import Std
set_option autoImplicit false

namespace PowerFusion

abbrev Region := Nat → Prop

def Wide (S : Region) : Prop :=
  ∀ H ≥ 2, ∀ B : Nat, ∃ y ≥ B, ∀ n : Nat, n ≤ y → y ≤ n^H → S n

def Below (S T : Region) : Prop :=
  ∀ n, S n → T n

def Tail (S T : Region) : Prop :=
  ∃ B : Nat, ∀ n ≥ B, S n → T n

theorem wide_all : Wide (fun _ => True) :=
  fun _ _ b => ⟨b, Nat.le_refl _, fun _ _ _ => trivial⟩

theorem wide_above {S : Region} (w : Wide S) (B H : Nat) (hH : 2 ≤ H) :
    ∃ y ≥ B, ∀ n : Nat, n ≤ y → y ≤ n^H → B ≤ n ∧ S n := by
  obtain ⟨y,hy,win⟩ := w H hH (B^H+B+1)
  refine ⟨y,by omega,?_⟩
  intro n l u
  refine ⟨?_,win n l u⟩
  apply Nat.le_of_not_gt
  intro h
  have := Nat.pow_le_pow_left (Nat.le_of_lt h) H
  omega

theorem unbounded {S : Region} (w : Wide S) (b : Nat) : ∃ n ≥ b, S n := by
  obtain ⟨y,hy,h⟩ := w 2 (by decide) (b+1)
  refine ⟨y,by omega,h y (Nat.le_refl _) ?_⟩
  have hp : 1 ≤ y := by omega
  simpa using Nat.pow_le_pow_right hp (show 1 ≤ 2 by decide)

theorem tail_trans {S T U : Region} (st : Tail S T) (tu : Tail T U) :
    Tail S U := by
  obtain ⟨b,hb⟩ := st
  obtain ⟨c,hc⟩ := tu
  exact ⟨b+c, fun n hn h => hc n (by omega) (hb n (by omega) h)⟩

private theorem bound (f : Nat → Nat) (m : Nat) :
    ∃ b, ∀ i < m, f i < b := by
  induction m with
  | zero => exact ⟨0,fun _ hi => by omega⟩
  | succ m ih =>
    obtain ⟨b,hb⟩ := ih
    refine ⟨b+f m+1,?_⟩
    intro i hi
    by_cases he : i = m
    · subst i; omega
    · have := hb i (by omega)
      omega

/-- Take one window per stage. An early finite prefix cannot affect a tail. -/
theorem diagonal (T : Nat → Region) (w : ∀ i, Wide (T i))
    (nested : ∀ i j, i ≤ j → Below (T j) (T i)) :
    ∃ S, Wide S ∧ Below S (T 0) ∧ ∀ i, Tail S (T i) := by
  let Y := fun i => Classical.choose (w i (i+2) (by omega) (i+1))
  have hy (i : Nat) : i+1 ≤ Y i ∧ ∀ n, n ≤ Y i → Y i ≤ n^(i+2) → T i n :=
    Classical.choose_spec (w i (i+2) (by omega) (i+1))
  let S : Region := fun n => ∃ i, n ≤ Y i ∧ Y i ≤ n^(i+2)
  refine ⟨S,?_,?_,?_⟩
  · intro H hH B
    let i := H+B
    have h := (hy i).1
    refine ⟨Y i,by unfold i at *; omega,?_⟩
    intro n hn he
    have np : n > 0 := by
      by_cases hz : n = 0
      · rw [hz, Nat.zero_pow (by omega : 0 < H)] at he
        omega
      · omega
    exact ⟨i,hn,Nat.le_trans he (Nat.pow_le_pow_right np (by unfold i; omega))⟩
  · intro n hn
    obtain ⟨i,l,u⟩ := hn
    exact nested 0 i (Nat.zero_le _) n ((hy i).2 n l u)
  · intro i
    obtain ⟨b,hb⟩ := bound Y i
    refine ⟨b,?_⟩
    intro n hn hs
    obtain ⟨j,l,u⟩ := hs
    have ij : i ≤ j := by
      apply Nat.le_of_not_gt
      intro lt
      have := hb j lt
      omega
    exact nested i j ij n ((hy j).2 n l u)

/-- Every task can be imposed on a smaller wide region and is inherited
under passing to a wide region contained in it apart from finitely many points. -/
def Refinable (F : Region → Prop) : Prop :=
  (∀ S, Wide S → ∃ T, Wide T ∧ Below T S ∧ F T) ∧
  ∀ S T, Wide T → Tail T S → F S → F T

theorem fusion (F : Nat → Region → Prop) (h : ∀ i, Refinable (F i)) :
    Refinable (fun S => ∀ i, F i S) := by
  constructor
  · intro S ws
    let step : Nat → {T : Region // Wide T} → {T : Region // Wide T} :=
      fun i U => ⟨Classical.choose ((h i).1 U.val U.property),
        (Classical.choose_spec ((h i).1 U.val U.property)).1⟩
    let chain : Nat → {T : Region // Wide T} :=
      Nat.rec (motive := fun _ => {T : Region // Wide T}) ⟨S,ws⟩ step
    let T := fun i => (chain i).val
    have link (i : Nat) : Below (T (i+1)) (T i) ∧ F i (T (i+1)) :=
      (Classical.choose_spec ((h i).1 (chain i).val (chain i).property)).2
    have nest : ∀ i j, i ≤ j → Below (T j) (T i) := by
      intro i j hij
      induction j with
      | zero =>
        have : i = 0 := by omega
        subst i
        exact fun _ hx => hx
      | succ j ih =>
        by_cases e : i = j+1
        · subst i; exact fun _ hx => hx
        · exact fun n hx => ih (by omega) n ((link j).1 n hx)
    obtain ⟨U,wu,sub,tail⟩ := diagonal T (fun i => (chain i).property) nest
    exact ⟨U,wu,sub,fun i => (h i).2 _ U wu (tail (i+1)) (link i).2⟩
  · intro S T wt sub fs i
    exact (h i).2 S T wt sub (fs i)

#print axioms diagonal
#print axioms fusion
end PowerFusion
