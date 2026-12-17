import Fibre
import DigitsWide

/-!
Fix an outer weight and inner energy using the second-moment estimate.
The remaining translated shift and rank then recover a pair of words.
-/
namespace DigitsWide
open Five Interval Packing

theorem count_pair {s d m t N : ℕ} (hs : 0 < s) (ho : s%2 = 1) (hm : 1 < m)
    (hN : (15*s)^d ≤ N) {X Y : Type} [Fintype X] [Fintype Y]
    (w a : ℤ) (x : X → ℤ) (y : Y → ℤ) (xi : Function.Injective x) (yi : Function.Injective y)
    (hx : ∀ i, Good (15*(s:ℤ)) d w (x i)) (hy : ∀ j, Inner m t a (y j)) :
    Fintype.card X * Fintype.card Y ≤ (d*(15*s)*(15*s)+m^t+1) * r 5 N := by
  let q := 15*(s:ℤ)
  let E i := energy d (digits q (x i))
  let z i j := (E i - y j + (m:ℤ)^t).toNat
  let Z := d*(15*s)*(15*s)+m^t+1
  let u (k : ℕ) := slice q m d t w a ((k:ℤ)-(m:ℤ)^t)
  have hq : 1 < q := by unfold q; omega
  have hodd : q % 2 = 1 := by unfold q; omega
  have xf (i : X) : ((x i).toNat:ℤ) = x i := Int.toNat_of_nonneg (hx i).1.1
  have xn (i : X) : (x i).toNat < N := by
    have hu := (hx i).1.2
    have hl := (hx i).1.1
    have cast : (((15*s)^d : ℕ) : ℤ) = (15*(s:ℤ))^d := by simp
    rw [← cast] at hu
    omega
  have val (i : X) (j : Y) : (z i j : ℤ) = E i - y j + (m:ℤ)^t := by
    have h := (hy j).1.2
    have he : 0 ≤ E i := energyNonneg _ _
    unfold z
    omega
  have boundZ (i : X) (j : Y) : z i j < Z := by
    have upper : E i ≤ (d:ℤ)*(15*s : ℕ)*(15*s : ℕ) := by
      apply energyBound
      intro l _
      unfold digits
      have h₁ := Int.emod_nonneg (2*x i / q^l) (show q ≠ 0 by omega)
      have h₂ := Int.emod_lt_of_pos (2*x i / q^l) (show 0 < q by omega)
      unfold q at *
      omega
    have hl := (hy j).1.1
    have eq := val i j
    rw [← Int.natCast_mul, ← Int.natCast_mul] at upper
    rw [← Int.natCast_pow] at eq
    unfold Z
    omega
  have mem (i : X) (j : Y) : u (z i j) (x i).toNat = true := by
    obtain ⟨f,hf,he,hd⟩ := (hy j).2
    apply memSlice.mpr
    rw [xf i]
    refine ⟨hx i, f, hf, he, ?_⟩
    change E i = digitSum m t f + ((z i j : ℤ)-(m:ℤ)^t)
    rw [val i j, hd]
    omega
  have ranking (i : X) (j : Y) : count (u (z i j)) (x i).toNat < r 5 N :=
    ranked (free_slice hq hodd (by omega) d t N w a _) (xn i) (mem i j)
  let code (p : X × Y) : Fin Z × Fin (r 5 N) :=
    (⟨z p.1 p.2, boundZ _ _⟩, ⟨count (u (z p.1 p.2)) (x p.1).toNat, ranking _ _⟩)
  have inj : Function.Injective code := by
    rintro ⟨i,j⟩ ⟨k,l⟩ e
    have ez : z i j = z k l := congrArg (fun p => p.1.val) e
    have er : count (u (z i j)) (x i).toNat = count (u (z k l)) (x k).toNat :=
      congrArg (fun p => p.2.val) e
    have first := mem i j
    rw [ez] at first er
    have ec := rank_inj first (mem k l) er
    have eik : i = k := xi (by have := xf i; have := xf k; omega)
    subst k
    have ejl : j = l := yi (by have := val i j; have := val i l; omega)
    rw [ejl]
  simpa only [Fintype.card_prod, Fintype.card_fin] using Fintype.card_le_of_injective code inj

/-- A common width parameter is enough since the two lengths are comparable. -/
theorem concentrated_bound (s d m t N H : ℕ) (hs : 0 < s) (ho : s%2 = 1) (hm : 1 < m)
    (hN : (15*s)^d ≤ N) (hh : 0 < H) (hd : d ≤ H*H) (ht : t ≤ H*H) :
    (9*s)^d * ((m+3)/4)^t ≤
    100 * (H*H) * ((m*m) * ((d*(15*s)*(15*s)+m^t+1) * r 5 N)) := by
  obtain ⟨X,FX,x,w,xi,hx,hcard⟩ := Spread.fibre (outer_pop s d hs) (by omega) (by decide) hh hd
  obtain ⟨Y,FY,y,a,yi,hy,kcard⟩ := Spread.fibre (inner_pop m t hm) (by omega)
    (Nat.mul_pos (by omega) (by omega)) hh ht
  have pairBound := count_pair hs ho hm hN w a x y xi yi hx hy
  calc
    _ ≤ (10 * H * 1 * Fintype.card X) * (10 * H * (m*m) * Fintype.card Y) :=
      Nat.mul_le_mul hcard kcard
    _ = 100 * (H*H) * ((m*m) * (Fintype.card X * Fintype.card Y)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ pairBound)

#print axioms count_pair
#print axioms concentrated_bound
end DigitsWide
