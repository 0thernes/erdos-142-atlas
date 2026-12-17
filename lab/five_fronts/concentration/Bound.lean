import Packing
import Outer
import Inner

/-! A cardinality inequality for the actual interval extremum.
Each pair of words receives a colour (weight, radius, translated shift).
Within a colour, rank in the progression-free set is an injective code. -/
namespace Five
open Interval Packing

noncomputable def slice (q m : Int) (d t : Nat) (w r z : Int) : Word :=
  fun x => @decide (Family q m d t w r z x) (Classical.propDecidable _)

theorem memSlice {q m w r z : Int} {d t x : Nat} :
    slice q m d t w r z x = true ↔ Family q m d t w r z x := by
  classical
  unfold slice
  exact decide_eq_true_iff

theorem free_slice {q m : Int} (hq : 1 < q) (ho : q % 2 = 1) (hm : 1 < m)
    (d t N : Nat) (w a z : Int) : Free 5 N (slice q m d t w a z) := by
  intro x y hy hp
  have get (i : Nat) (hi : i < 5) := memSlice.mp (hp i hi).2
  have line : Line ((x+y*0 : Nat) : Int) (x+y*1 : Nat) (x+y*2 : Nat)
      (x+y*3 : Nat) (x+y*4 : Nat) := by unfold Line; omega
  have he := noFive hq ho hm (get 0 (by decide)) (get 1 (by decide))
    (get 2 (by decide)) (get 3 (by decide)) (get 4 (by decide)) line
  omega

private theorem count_colours {I J W R Z N : Nat} (hp : 0 < I)
    (w : Nat → Nat) (a : Nat → Nat) (z : Nat → Nat → Nat)
    (x : Nat → Nat) (u : Nat → Nat → Nat → Word)
    (hw : ∀ i, i < I → w i < W) (ha : ∀ j, j < J → a j < R)
    (hz : ∀ i j, i < I → j < J → z i j < Z)
    (hx : ∀ i, i < I → x i < N)
    (hu : ∀ i j, i < I → j < J → u (w i) (a j) (z i j) (x i) = true)
    (hf : ∀ l b c, Free 5 N (u l b c))
    (hi : ∀ i k, i < I → k < I → x i = x k → i = k)
    (hj : ∀ i j l, i < I → j < J → l < J → z i j = z i l → j = l) :
    I*J ≤ W*(R*(Z*r 5 N)) := by
  let v i j := u (w i) (a j) (z i j)
  let f i j := pair W (w i) (pair R (a j) (pair Z (z i j) (count (v i j) (x i))))
  apply rectangle hp (f:=f)
  · intro i j h k
    exact pair_lt (hw i h) (pair_lt (ha j k) (pair_lt (hz i j h k)
      (ranked (hf _ _ _) (hx _ h) (hu i j h k))))
  intro i j l b h k s t e
  obtain ⟨e₁,e'⟩ := pair_inj (hw i h) (hw l s) e
  obtain ⟨e₂,e''⟩ := pair_inj (ha j k) (ha b t) e'
  obtain ⟨e₃,e₄⟩ := pair_inj (hz i j h k) (hz l b s t) e''
  have first := hu i j h k
  unfold v at e₄
  rw [e₁,e₂,e₃] at first e₄
  have eq := hi i l h s (rank_inj first (hu l b s t) e₄)
  subst l
  exact ⟨rfl,hj i j b h k t e₃⟩

/-- Exact finite inequality. Both alphabets, the averaging step and the
extremal quantity are internal. Parameters d and t are the word lengths. -/
theorem five_bound (s d m t N : Nat) (hs : 0 < s) (ho : s%2 = 1) (hm : 1 < m)
    (hN : (15*s)^d ≤ N) :
    (9*s)^d * ((m+3)/4)^t ≤
      (d+1) * ((t*m*m+1) * ((d*(15*s)*(15*s)+m^t+1) * r 5 N)) := by
  obtain ⟨x,hx,xi⟩ := outer s d hs
  obtain ⟨g,hg,gi⟩ := inner m t hm
  let q : Int := 15*s
  have hq : 1 < q := by unfold q; omega
  have hodd : q%2 = 1 := by unfold q; omega
  let w i := (weight (labels q (x i)) d).toNat
  let a j := (energy t (g j)).toNat
  let E i := energy d (digits q (x i))
  let Y j := digitSum m t (g j)
  let z i j := (E i - Y j + (m:Int)^t).toNat
  let u (l b c : Nat) := slice q m d t l b ((c:Int)-(m:Int)^t)
  have good (i : Nat) (h : i < (9*s)^d) : w i ≤ d ∧ Good q d (w i) (x i) := by
    obtain ⟨v,hv,hf⟩ := (hx i h).2
    have eq : w i = v := by
      unfold w q
      rw [hf.2.2, Int.toNat_natCast]
    rw [eq]
    exact ⟨hv,hf⟩
  have val (i j : Nat) (k : j < ((m+3)/4)^t) :
      (z i j : Int) = E i - Y j + (m:Int)^t := by
    have hy : Y j < (m:Int)^t := (hg _ k).2.2
    have he : 0 ≤ E i := energyNonneg _ _
    unfold z
    omega
  apply count_colours (Nat.pow_pos (by omega)) w a z x u
  · intro i h
    exact Nat.lt_succ_of_le (good i h).1
  · intro j k
    have h := energyBound (m:=m) (t:=t) (f:=g j) (fun i hi => by
      have := (hg j k).1 i hi
      omega)
    rw [← Int.natCast_mul, ← Int.natCast_mul] at h
    unfold a
    omega
  · intro i j _ k
    have upper : E i ≤ (d:Int)*(15*s : Nat)*(15*s : Nat) := by
      apply energyBound
      intro l _
      unfold digits
      have h₁ := Int.emod_nonneg (2*(x i:Int) / q^l) (show q ≠ 0 by omega)
      have h₂ := Int.emod_lt_of_pos (2*(x i:Int) / q^l) (show 0 < q by omega)
      unfold q at *
      omega
    have hy : 0 ≤ Y j := (hg j k).2.1
    have := val i j k
    rw [← Int.natCast_mul, ← Int.natCast_mul] at upper
    rw [← Int.natCast_pow] at this
    omega
  · exact fun i h => Nat.lt_of_lt_of_le (hx i h).1 hN
  · intro i j h k
    apply memSlice.mpr
    refine ⟨(good i h).2, g j, (hg j k).1, ?_, ?_⟩
    · unfold a
      exact (Int.toNat_of_nonneg (energyNonneg _ _)).symm
    · change E i = Y j + ((z i j : Int) - (m:Int)^t)
      rw [val i j k]
      omega
  · intro l b c
    exact free_slice hq hodd (by omega) d t N l b _
  · exact xi
  · intro i j l _ k h e
    apply gi j l k h
    have := val i j k
    have := val i l h
    change Y j = Y l
    omega

#print axioms free_slice
#print axioms five_bound
end Five
