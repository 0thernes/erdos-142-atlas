import ShortSphere
import TailNat
import Mathlib.Tactic.Linarith

/-! A real lower limit and a simultaneous obstruction for every competitor. -/
namespace ShortBlocks
open ScaleGrowth Filter
set_option maxHeartbeats 2400000

noncomputable def fraction (k : ℕ) (f : ℕ → Bool) (N : ℕ) : ℝ :=
  (count f N : ℝ) / r k N

theorem shared {k n : ℕ} (hk : 5 ≤ k) (hn : 3 ≤ n) (hu : n ≤ 6)
    (hc : 2*(n+2) ≤ (k-1)*(n-2)) : CommonUpper k n :=
  bottleneck hk hn hu hc (ShortSphere.dyadic (by omega))

theorem upper_liminf {k n : ℕ} (hk : 5 ≤ k) (hn : 3 ≤ n) (hu : n ≤ 6)
    (hc : 2*(n+2) ≤ (k-1)*(n-2)) {f : ℕ → Bool} (hf : Free k f)
    (hg : SameGaps n f) :
    liminf (fraction k f) atTop ≤ 2/(n:ℝ) := by
  by_contra! fail
  obtain ⟨c,hc1,hc2⟩ := exists_between fail
  have lo : (atTop : Filter ℕ).IsBoundedUnder (· ≥ ·) (fraction k f) :=
    ⟨0, eventually_map.mpr (Eventually.of_forall fun i => by
      change 0 ≤ fraction k f i
      unfold fraction
      positivity)⟩
  obtain ⟨J,hJ⟩ := eventually_atTop.1 (eventually_lt_of_lt_liminf hc2 lo)
  have pn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have e : 0 < c*n-2 := sub_pos.mpr ((div_lt_iff₀ pn).mp hc1)
  obtain ⟨t,ht⟩ := exists_nat_gt (1/(c*n-2))
  have hp : (0:ℝ) < t := lt_trans (by positivity) ht
  obtain ⟨j,_,hN,h⟩ := shared hk hn hu hc t (J+1)
  let N := 2*n*2^j
  have big : J+1 ≤ N := hN
  have pos : (0:ℝ) < r k N := by
    exact_mod_cast (positive (k:=k) (by omega) (show 1 ≤ N by omega))
  have v := (lt_div_iff₀ pos).mp (show c < (count f N:ℝ)/r k N from hJ N (by omega))
  have w : (t:ℝ)*(n*count f N) ≤ (2*(t:ℝ)+1)*r k N := by
    exact_mod_cast h f hf hg
  have strict := mul_lt_mul_of_pos_right ((div_lt_iff₀ e).mp ht) pos
  have last := mul_lt_mul_of_pos_left v (mul_pos hp pn)
  linarith only [strict,last,w]

theorem sharp_liminf {k n : ℕ} (hk : 5 ≤ k) (hn : 3 ≤ n) (hu : n ≤ 6)
    (hc : 2*(n+2) ≤ (k-1)*(n-2)) :
    liminf (fraction k (pick k n)) atTop = 2/(n:ℝ) := by
  have hf := free hk hn hc
  apply le_antisymm (upper_liminf hk hn hu hc hf (same_pick hn))
  have hi : ∀ᶠ i in atTop, fraction k (pick k n) i ≤ 1 := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with i hi
    have pos : (0:ℝ) < r k i := by exact_mod_cast (positive (k:=k) (by omega) hi)
    unfold fraction
    exact (div_le_one pos).mpr (by exact_mod_cast cap (by omega) i hf)
  refine le_liminf_of_le (isCoboundedUnder_ge_of_eventually_le atTop hi) ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with i h
  have pos : (0:ℝ) < r k i := by exact_mod_cast (positive (k:=k) (by omega) h)
  have pn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  unfold fraction
  rw [div_le_div_iff₀ pn pos, mul_comm _ (n:ℝ)]
  exact_mod_cast every hk hn i

end ShortBlocks
#print axioms ShortBlocks.shared
#print axioms ShortBlocks.upper_liminf
#print axioms ShortBlocks.sharp_liminf
