import ErdosSelfridgeKAP
import MakerBreaker4AP_BF16_Data
import MakerBreaker4AP_BF16_A
import MakerBreaker4AP_BF16_B

set_option autoImplicit false

open ErdosSelfridgeKAP

namespace MakerBreaker4AP

private theorem k4_N16_bf_all : ∀ i : Nat, i < 7948 →
    checkBreakerNodeFast 4 16 ((allLines 4 16).map listMask)
      ((allLines 4 16).map fun L => (L, listMask L)) trie_k4_N16_bf i = true := by
  intro i hi
  by_cases h : i < 3968
  · exact k4_N16_bf_partA i (Nat.zero_le i) h
  · exact k4_N16_bf_partB i (by omega) hi

theorem breakerWins_4_16_bf : BreakerWins 4 16 false 0 0 := by
  have hget : trie_k4_N16_bf.get? 7947 = some ⟨false,0,0,1,6,7946,false,[]⟩ := rfl
  exact verifyBreakerFast_sound (k := 4) (N := 16) (n := 7948) (by decide) trie_k4_N16_bf k4_N16_bf_all 7947 (by decide) ⟨false,0,0,1,6,7946,false,[]⟩ hget (disjointOn_zero 16)

end MakerBreaker4AP
