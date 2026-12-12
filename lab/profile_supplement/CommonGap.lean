-- SPDX-License-Identifier: Apache-2.0
-- Alexander Stephen Donahue. AI-assisted verification supplement.
import Future
import Representation
set_option autoImplicit false

namespace FutureGap
open PowerFusion Adjacent

def Permanent (k : Nat) : Prop :=
  ∀ b : Nat, ∃ M : Nat, ∀ N ≥ M, r k N + b ≤ r (k+1) N

def NearFull (E : Region) (f : Scale) (k : Nat) : Prop :=
  ∃ D > 0, Tail E (fun n => 2^(f.L n/D) * deficit k n ≤ 2*r (k+1) n)

theorem coupled {k : Nat} (hk : 3 ≤ k) {E : Region} {f : Scale}
    (w : Wide E) (small : Decay E f k) : NearFull E f k ∧ Permanent k := by
  obtain ⟨D,hD,B,good⟩ := small
  have atL (n : Nat) (hn : B ≤ n) (he : E n) : 2^(f.L n/D)*r k n ≤ r (k+1) n := by
    rw [ProfileBridge.same k n hk, ProfileBridge.same (k+1) n (by omega)]
    exact good n hn he
  refine ⟨⟨D,hD,B,fun n hn he => certificate hk (atL n hn he)⟩,?_⟩
  intro b
  obtain ⟨C,grow⟩ := f.grow ((b+2)*D)
  obtain ⟨L,l,hL⟩ := unbounded w (B+C+1)
  have pos : 0 < r k L := by
    rw [ProfileBridge.same k L hk]
    exact AdjacentWindows.positive (by omega) (by omega)
  have power : b+2 ≤ 2^(f.L L/D) := by
    have ex : b+2 ≤ f.L L/D := (Nat.le_div_iff_mul_le hD).mpr (grow L (by omega))
    exact Nat.le_trans ex (Nat.le_of_lt (Nat.lt_two_pow_self))
  have profit := surplus hk pos power (atL L (by omega) hL)
  refine ⟨L,?_⟩
  intro N hn
  have h := lower k L N hn
  have := length_mono k N (by omega)
  omega

/-- One fixed label per input band. The ratio and the floor estimate
hold together on the same selected set. Divergence holds on all lengths. -/
theorem simultaneous (L : Nat → Scale) (lo hi : Nat → Nat)
    (range : ∀ i, 3 ≤ lo i ∧ lo i < hi i)
    (left : ∀ i, Lower (fun _ => True) (L i) (lo i))
    (right : ∀ i, Vanish (fun _ => True) (L i) (hi i))
    (S : Region) (ws : Wide S) :
    ∃ E, Wide E ∧ Below E S ∧ ∀ i, ∃ k, lo i ≤ k ∧ k < hi i ∧
      Decay E (L i) k ∧ NearFull E (L i) k ∧ Permanent k := by
  obtain ⟨E,we,sub,hit⟩ := common_windows L lo hi range left right S ws
  refine ⟨E,we,sub,?_⟩
  intro i
  obtain ⟨k,lk,ku,d⟩ := hit i
  exact ⟨k,lk,ku,d,coupled (Nat.le_trans (range i).1 lk) we d⟩

#print axioms coupled
#print axioms simultaneous
end FutureGap
