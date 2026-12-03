import ErdosSelfridgeKAP
import MakerBreaker4AP_BF16_Data

set_option autoImplicit false
set_option maxHeartbeats 2000000

open ErdosSelfridgeKAP

namespace MakerBreaker4AP

private theorem k4_N16_bf_chk_0 : verifyBreakerFastRange 4 16 masks_k4_N16_bf pairs_k4_N16_bf trie_k4_N16_bf 0 128 = true := by decide
private theorem k4_N16_bf_chk_128 : verifyBreakerFastRange 4 16 masks_k4_N16_bf pairs_k4_N16_bf trie_k4_N16_bf 128 128 = true := by decide
private theorem k4_N16_bf_chk_256 : verifyBreakerFastRange 4 16 masks_k4_N16_bf pairs_k4_N16_bf trie_k4_N16_bf 256 128 = true := by decide
private theorem k4_N16_bf_chk_384 : verifyBreakerFastRange 4 16 masks_k4_N16_bf pairs_k4_N16_bf trie_k4_N16_bf 384 128 = true := by decide
private theorem k4_N16_bf_chk_512 : verifyBreakerFastRange 4 16 masks_k4_N16_bf pairs_k4_N16_bf trie_k4_N16_bf 512 128 = true := by decide
private theorem k4_N16_bf_chk_640 : verifyBreakerFastRange 4 16 masks_k4_N16_bf pairs_k4_N16_bf trie_k4_N16_bf 640 128 = true := by decide
private theorem k4_N16_bf_chk_768 : verifyBreakerFastRange 4 16 masks_k4_N16_bf pairs_k4_N16_bf trie_k4_N16_bf 768 128 = true := by decide
private theorem k4_N16_bf_chk_896 : verifyBreakerFastRange 4 16 masks_k4_N16_bf pairs_k4_N16_bf trie_k4_N16_bf 896 128 = true := by decide
private theorem k4_N16_bf_chk_1024 : verifyBreakerFastRange 4 16 masks_k4_N16_bf pairs_k4_N16_bf trie_k4_N16_bf 1024 128 = true := by decide
private theorem k4_N16_bf_chk_1152 : verifyBreakerFastRange 4 16 masks_k4_N16_bf pairs_k4_N16_bf trie_k4_N16_bf 1152 128 = true := by decide
private theorem k4_N16_bf_chk_1280 : verifyBreakerFastRange 4 16 masks_k4_N16_bf pairs_k4_N16_bf trie_k4_N16_bf 1280 128 = true := by decide
private theorem k4_N16_bf_chk_1408 : verifyBreakerFastRange 4 16 masks_k4_N16_bf pairs_k4_N16_bf trie_k4_N16_bf 1408 128 = true := by decide
private theorem k4_N16_bf_chk_1536 : verifyBreakerFastRange 4 16 masks_k4_N16_bf pairs_k4_N16_bf trie_k4_N16_bf 1536 128 = true := by decide
private theorem k4_N16_bf_chk_1664 : verifyBreakerFastRange 4 16 masks_k4_N16_bf pairs_k4_N16_bf trie_k4_N16_bf 1664 128 = true := by decide
private theorem k4_N16_bf_chk_1792 : verifyBreakerFastRange 4 16 masks_k4_N16_bf pairs_k4_N16_bf trie_k4_N16_bf 1792 128 = true := by decide
private theorem k4_N16_bf_chk_1920 : verifyBreakerFastRange 4 16 masks_k4_N16_bf pairs_k4_N16_bf trie_k4_N16_bf 1920 128 = true := by decide
private theorem k4_N16_bf_chk_2048 : verifyBreakerFastRange 4 16 masks_k4_N16_bf pairs_k4_N16_bf trie_k4_N16_bf 2048 128 = true := by decide
private theorem k4_N16_bf_chk_2176 : verifyBreakerFastRange 4 16 masks_k4_N16_bf pairs_k4_N16_bf trie_k4_N16_bf 2176 128 = true := by decide
private theorem k4_N16_bf_chk_2304 : verifyBreakerFastRange 4 16 masks_k4_N16_bf pairs_k4_N16_bf trie_k4_N16_bf 2304 128 = true := by decide
private theorem k4_N16_bf_chk_2432 : verifyBreakerFastRange 4 16 masks_k4_N16_bf pairs_k4_N16_bf trie_k4_N16_bf 2432 128 = true := by decide
private theorem k4_N16_bf_chk_2560 : verifyBreakerFastRange 4 16 masks_k4_N16_bf pairs_k4_N16_bf trie_k4_N16_bf 2560 128 = true := by decide
private theorem k4_N16_bf_chk_2688 : verifyBreakerFastRange 4 16 masks_k4_N16_bf pairs_k4_N16_bf trie_k4_N16_bf 2688 128 = true := by decide
private theorem k4_N16_bf_chk_2816 : verifyBreakerFastRange 4 16 masks_k4_N16_bf pairs_k4_N16_bf trie_k4_N16_bf 2816 128 = true := by decide
private theorem k4_N16_bf_chk_2944 : verifyBreakerFastRange 4 16 masks_k4_N16_bf pairs_k4_N16_bf trie_k4_N16_bf 2944 128 = true := by decide
private theorem k4_N16_bf_chk_3072 : verifyBreakerFastRange 4 16 masks_k4_N16_bf pairs_k4_N16_bf trie_k4_N16_bf 3072 128 = true := by decide
private theorem k4_N16_bf_chk_3200 : verifyBreakerFastRange 4 16 masks_k4_N16_bf pairs_k4_N16_bf trie_k4_N16_bf 3200 128 = true := by decide
private theorem k4_N16_bf_chk_3328 : verifyBreakerFastRange 4 16 masks_k4_N16_bf pairs_k4_N16_bf trie_k4_N16_bf 3328 128 = true := by decide
private theorem k4_N16_bf_chk_3456 : verifyBreakerFastRange 4 16 masks_k4_N16_bf pairs_k4_N16_bf trie_k4_N16_bf 3456 128 = true := by decide
private theorem k4_N16_bf_chk_3584 : verifyBreakerFastRange 4 16 masks_k4_N16_bf pairs_k4_N16_bf trie_k4_N16_bf 3584 128 = true := by decide
private theorem k4_N16_bf_chk_3712 : verifyBreakerFastRange 4 16 masks_k4_N16_bf pairs_k4_N16_bf trie_k4_N16_bf 3712 128 = true := by decide
private theorem k4_N16_bf_chk_3840 : verifyBreakerFastRange 4 16 masks_k4_N16_bf pairs_k4_N16_bf trie_k4_N16_bf 3840 128 = true := by decide

theorem k4_N16_bf_partA : ∀ i : Nat, 0 ≤ i → i < 3968 → checkBreakerNodeFast 4 16 ((allLines 4 16).map listMask) ((allLines 4 16).map fun L => (L, listMask L)) trie_k4_N16_bf i = true := by
  intro i hlo hhi
  by_cases h_0_31 : i < 1920
  ·
    by_cases h_0_15 : i < 896
    ·
      by_cases h_0_7 : i < 384
      ·
        by_cases h_0_3 : i < 128
        ·
          exact verifyBreakerFastRange_spec k4_N16_bf_chk_0 i (by omega) (by omega)
        ·
          by_cases h_1_3 : i < 256
          ·
            exact verifyBreakerFastRange_spec k4_N16_bf_chk_128 i (by omega) (by omega)
          ·
            exact verifyBreakerFastRange_spec k4_N16_bf_chk_256 i (by omega) (by omega)
      ·
        by_cases h_3_7 : i < 640
        ·
          by_cases h_3_5 : i < 512
          ·
            exact verifyBreakerFastRange_spec k4_N16_bf_chk_384 i (by omega) (by omega)
          ·
            exact verifyBreakerFastRange_spec k4_N16_bf_chk_512 i (by omega) (by omega)
        ·
          by_cases h_5_7 : i < 768
          ·
            exact verifyBreakerFastRange_spec k4_N16_bf_chk_640 i (by omega) (by omega)
          ·
            exact verifyBreakerFastRange_spec k4_N16_bf_chk_768 i (by omega) (by omega)
    ·
      by_cases h_7_15 : i < 1408
      ·
        by_cases h_7_11 : i < 1152
        ·
          by_cases h_7_9 : i < 1024
          ·
            exact verifyBreakerFastRange_spec k4_N16_bf_chk_896 i (by omega) (by omega)
          ·
            exact verifyBreakerFastRange_spec k4_N16_bf_chk_1024 i (by omega) (by omega)
        ·
          by_cases h_9_11 : i < 1280
          ·
            exact verifyBreakerFastRange_spec k4_N16_bf_chk_1152 i (by omega) (by omega)
          ·
            exact verifyBreakerFastRange_spec k4_N16_bf_chk_1280 i (by omega) (by omega)
      ·
        by_cases h_11_15 : i < 1664
        ·
          by_cases h_11_13 : i < 1536
          ·
            exact verifyBreakerFastRange_spec k4_N16_bf_chk_1408 i (by omega) (by omega)
          ·
            exact verifyBreakerFastRange_spec k4_N16_bf_chk_1536 i (by omega) (by omega)
        ·
          by_cases h_13_15 : i < 1792
          ·
            exact verifyBreakerFastRange_spec k4_N16_bf_chk_1664 i (by omega) (by omega)
          ·
            exact verifyBreakerFastRange_spec k4_N16_bf_chk_1792 i (by omega) (by omega)
  ·
    by_cases h_15_31 : i < 2944
    ·
      by_cases h_15_23 : i < 2432
      ·
        by_cases h_15_19 : i < 2176
        ·
          by_cases h_15_17 : i < 2048
          ·
            exact verifyBreakerFastRange_spec k4_N16_bf_chk_1920 i (by omega) (by omega)
          ·
            exact verifyBreakerFastRange_spec k4_N16_bf_chk_2048 i (by omega) (by omega)
        ·
          by_cases h_17_19 : i < 2304
          ·
            exact verifyBreakerFastRange_spec k4_N16_bf_chk_2176 i (by omega) (by omega)
          ·
            exact verifyBreakerFastRange_spec k4_N16_bf_chk_2304 i (by omega) (by omega)
      ·
        by_cases h_19_23 : i < 2688
        ·
          by_cases h_19_21 : i < 2560
          ·
            exact verifyBreakerFastRange_spec k4_N16_bf_chk_2432 i (by omega) (by omega)
          ·
            exact verifyBreakerFastRange_spec k4_N16_bf_chk_2560 i (by omega) (by omega)
        ·
          by_cases h_21_23 : i < 2816
          ·
            exact verifyBreakerFastRange_spec k4_N16_bf_chk_2688 i (by omega) (by omega)
          ·
            exact verifyBreakerFastRange_spec k4_N16_bf_chk_2816 i (by omega) (by omega)
    ·
      by_cases h_23_31 : i < 3456
      ·
        by_cases h_23_27 : i < 3200
        ·
          by_cases h_23_25 : i < 3072
          ·
            exact verifyBreakerFastRange_spec k4_N16_bf_chk_2944 i (by omega) (by omega)
          ·
            exact verifyBreakerFastRange_spec k4_N16_bf_chk_3072 i (by omega) (by omega)
        ·
          by_cases h_25_27 : i < 3328
          ·
            exact verifyBreakerFastRange_spec k4_N16_bf_chk_3200 i (by omega) (by omega)
          ·
            exact verifyBreakerFastRange_spec k4_N16_bf_chk_3328 i (by omega) (by omega)
      ·
        by_cases h_27_31 : i < 3712
        ·
          by_cases h_27_29 : i < 3584
          ·
            exact verifyBreakerFastRange_spec k4_N16_bf_chk_3456 i (by omega) (by omega)
          ·
            exact verifyBreakerFastRange_spec k4_N16_bf_chk_3584 i (by omega) (by omega)
        ·
          by_cases h_29_31 : i < 3840
          ·
            exact verifyBreakerFastRange_spec k4_N16_bf_chk_3712 i (by omega) (by omega)
          ·
            exact verifyBreakerFastRange_spec k4_N16_bf_chk_3840 i (by omega) (by omega)

end MakerBreaker4AP
