import C07PackedDecodeChecks
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace C07PackedLookupBinding
open C07PrefixPureIndex C07PrefixPureUniversal

theorem decode_at (a p : Array Nat) (r : List Nat) (hp : p.size=512) (hr : r.length=512)
    (H : C07PackedPrefixData.decode a=List.zipWith Prod.mk p.toList r)
    (i : Nat) (hi : i<512) :
    C07PackedPrefixData.pairAt a i=(av p i,lv r i) := by
  have hiP : i<p.size := by omega
  have hiR : i<r.length := by omega
  have HH:=congrArg (fun L : List (Nat×Nat)=>L[i]?) H
  have PP : p.toList[i]?=some p[i] := by rw [Array.getElem?_toList,getElem?_pos p i hiP]
  rw [C07PackedPrefixData.decode,List.getElem?_map,List.getElem?_range hi,Option.map_some,List.getElem?_zipWith,PP,getElem?_pos r i hiR] at HH
  unfold av lv
  rw [getElem?_pos p i hiP,getElem?_pos r i hiR]
  exact Option.some.inj HH

theorem low_decode (b : Nat) (hb : b<32) : C07PackedPrefixData.decode (C07PackedPrefixData.blocks 0 b)=List.zipWith Prod.mk (C07PrefixPureData.blocks 0 b).toList (rawList 0 b) := by
  by_cases H0 : b=0
  · rw [H0]; exact C07PackedDecodeChecks.low0_decode
  by_cases H1 : b=1
  · rw [H1]; exact C07PackedDecodeChecks.low1_decode
  by_cases H2 : b=2
  · rw [H2]; exact C07PackedDecodeChecks.low2_decode
  by_cases H3 : b=3
  · rw [H3]; exact C07PackedDecodeChecks.low3_decode
  by_cases H4 : b=4
  · rw [H4]; exact C07PackedDecodeChecks.low4_decode
  by_cases H5 : b=5
  · rw [H5]; exact C07PackedDecodeChecks.low5_decode
  by_cases H6 : b=6
  · rw [H6]; exact C07PackedDecodeChecks.low6_decode
  by_cases H7 : b=7
  · rw [H7]; exact C07PackedDecodeChecks.low7_decode
  by_cases H8 : b=8
  · rw [H8]; exact C07PackedDecodeChecks.low8_decode
  by_cases H9 : b=9
  · rw [H9]; exact C07PackedDecodeChecks.low9_decode
  by_cases H10 : b=10
  · rw [H10]; exact C07PackedDecodeChecks.low10_decode
  by_cases H11 : b=11
  · rw [H11]; exact C07PackedDecodeChecks.low11_decode
  by_cases H12 : b=12
  · rw [H12]; exact C07PackedDecodeChecks.low12_decode
  by_cases H13 : b=13
  · rw [H13]; exact C07PackedDecodeChecks.low13_decode
  by_cases H14 : b=14
  · rw [H14]; exact C07PackedDecodeChecks.low14_decode
  by_cases H15 : b=15
  · rw [H15]; exact C07PackedDecodeChecks.low15_decode
  by_cases H16 : b=16
  · rw [H16]; exact C07PackedDecodeChecks.low16_decode
  by_cases H17 : b=17
  · rw [H17]; exact C07PackedDecodeChecks.low17_decode
  by_cases H18 : b=18
  · rw [H18]; exact C07PackedDecodeChecks.low18_decode
  by_cases H19 : b=19
  · rw [H19]; exact C07PackedDecodeChecks.low19_decode
  by_cases H20 : b=20
  · rw [H20]; exact C07PackedDecodeChecks.low20_decode
  by_cases H21 : b=21
  · rw [H21]; exact C07PackedDecodeChecks.low21_decode
  by_cases H22 : b=22
  · rw [H22]; exact C07PackedDecodeChecks.low22_decode
  by_cases H23 : b=23
  · rw [H23]; exact C07PackedDecodeChecks.low23_decode
  by_cases H24 : b=24
  · rw [H24]; exact C07PackedDecodeChecks.low24_decode
  by_cases H25 : b=25
  · rw [H25]; exact C07PackedDecodeChecks.low25_decode
  by_cases H26 : b=26
  · rw [H26]; exact C07PackedDecodeChecks.low26_decode
  by_cases H27 : b=27
  · rw [H27]; exact C07PackedDecodeChecks.low27_decode
  by_cases H28 : b=28
  · rw [H28]; exact C07PackedDecodeChecks.low28_decode
  by_cases H29 : b=29
  · rw [H29]; exact C07PackedDecodeChecks.low29_decode
  by_cases H30 : b=30
  · rw [H30]; exact C07PackedDecodeChecks.low30_decode
  have H31 : b=31 := by omega
  rw [H31]; exact C07PackedDecodeChecks.low31_decode
theorem high_decode (b : Nat) (hb : b<32) : C07PackedPrefixData.decode (C07PackedPrefixData.blocks 1 b)=List.zipWith Prod.mk (C07PrefixPureData.blocks 1 b).toList (rawList 1 b) := by
  by_cases H0 : b=0
  · rw [H0]; exact C07PackedDecodeChecks.high0_decode
  by_cases H1 : b=1
  · rw [H1]; exact C07PackedDecodeChecks.high1_decode
  by_cases H2 : b=2
  · rw [H2]; exact C07PackedDecodeChecks.high2_decode
  by_cases H3 : b=3
  · rw [H3]; exact C07PackedDecodeChecks.high3_decode
  by_cases H4 : b=4
  · rw [H4]; exact C07PackedDecodeChecks.high4_decode
  by_cases H5 : b=5
  · rw [H5]; exact C07PackedDecodeChecks.high5_decode
  by_cases H6 : b=6
  · rw [H6]; exact C07PackedDecodeChecks.high6_decode
  by_cases H7 : b=7
  · rw [H7]; exact C07PackedDecodeChecks.high7_decode
  by_cases H8 : b=8
  · rw [H8]; exact C07PackedDecodeChecks.high8_decode
  by_cases H9 : b=9
  · rw [H9]; exact C07PackedDecodeChecks.high9_decode
  by_cases H10 : b=10
  · rw [H10]; exact C07PackedDecodeChecks.high10_decode
  by_cases H11 : b=11
  · rw [H11]; exact C07PackedDecodeChecks.high11_decode
  by_cases H12 : b=12
  · rw [H12]; exact C07PackedDecodeChecks.high12_decode
  by_cases H13 : b=13
  · rw [H13]; exact C07PackedDecodeChecks.high13_decode
  by_cases H14 : b=14
  · rw [H14]; exact C07PackedDecodeChecks.high14_decode
  by_cases H15 : b=15
  · rw [H15]; exact C07PackedDecodeChecks.high15_decode
  by_cases H16 : b=16
  · rw [H16]; exact C07PackedDecodeChecks.high16_decode
  by_cases H17 : b=17
  · rw [H17]; exact C07PackedDecodeChecks.high17_decode
  by_cases H18 : b=18
  · rw [H18]; exact C07PackedDecodeChecks.high18_decode
  by_cases H19 : b=19
  · rw [H19]; exact C07PackedDecodeChecks.high19_decode
  by_cases H20 : b=20
  · rw [H20]; exact C07PackedDecodeChecks.high20_decode
  by_cases H21 : b=21
  · rw [H21]; exact C07PackedDecodeChecks.high21_decode
  by_cases H22 : b=22
  · rw [H22]; exact C07PackedDecodeChecks.high22_decode
  by_cases H23 : b=23
  · rw [H23]; exact C07PackedDecodeChecks.high23_decode
  by_cases H24 : b=24
  · rw [H24]; exact C07PackedDecodeChecks.high24_decode
  by_cases H25 : b=25
  · rw [H25]; exact C07PackedDecodeChecks.high25_decode
  by_cases H26 : b=26
  · rw [H26]; exact C07PackedDecodeChecks.high26_decode
  by_cases H27 : b=27
  · rw [H27]; exact C07PackedDecodeChecks.high27_decode
  by_cases H28 : b=28
  · rw [H28]; exact C07PackedDecodeChecks.high28_decode
  by_cases H29 : b=29
  · rw [H29]; exact C07PackedDecodeChecks.high29_decode
  by_cases H30 : b=30
  · rw [H30]; exact C07PackedDecodeChecks.high30_decode
  have H31 : b=31 := by omega
  rw [H31]; exact C07PackedDecodeChecks.high31_decode
theorem mixed_decode (b : Nat) (hb : b<32) : C07PackedPrefixData.decode (C07PackedPrefixData.blocks 2 b)=List.zipWith Prod.mk (C07PrefixPureData.blocks 2 b).toList (rawList 2 b) := by
  by_cases H0 : b=0
  · rw [H0]; exact C07PackedDecodeChecks.mixed0_decode
  by_cases H1 : b=1
  · rw [H1]; exact C07PackedDecodeChecks.mixed1_decode
  by_cases H2 : b=2
  · rw [H2]; exact C07PackedDecodeChecks.mixed2_decode
  by_cases H3 : b=3
  · rw [H3]; exact C07PackedDecodeChecks.mixed3_decode
  by_cases H4 : b=4
  · rw [H4]; exact C07PackedDecodeChecks.mixed4_decode
  by_cases H5 : b=5
  · rw [H5]; exact C07PackedDecodeChecks.mixed5_decode
  by_cases H6 : b=6
  · rw [H6]; exact C07PackedDecodeChecks.mixed6_decode
  by_cases H7 : b=7
  · rw [H7]; exact C07PackedDecodeChecks.mixed7_decode
  by_cases H8 : b=8
  · rw [H8]; exact C07PackedDecodeChecks.mixed8_decode
  by_cases H9 : b=9
  · rw [H9]; exact C07PackedDecodeChecks.mixed9_decode
  by_cases H10 : b=10
  · rw [H10]; exact C07PackedDecodeChecks.mixed10_decode
  by_cases H11 : b=11
  · rw [H11]; exact C07PackedDecodeChecks.mixed11_decode
  by_cases H12 : b=12
  · rw [H12]; exact C07PackedDecodeChecks.mixed12_decode
  by_cases H13 : b=13
  · rw [H13]; exact C07PackedDecodeChecks.mixed13_decode
  by_cases H14 : b=14
  · rw [H14]; exact C07PackedDecodeChecks.mixed14_decode
  by_cases H15 : b=15
  · rw [H15]; exact C07PackedDecodeChecks.mixed15_decode
  by_cases H16 : b=16
  · rw [H16]; exact C07PackedDecodeChecks.mixed16_decode
  by_cases H17 : b=17
  · rw [H17]; exact C07PackedDecodeChecks.mixed17_decode
  by_cases H18 : b=18
  · rw [H18]; exact C07PackedDecodeChecks.mixed18_decode
  by_cases H19 : b=19
  · rw [H19]; exact C07PackedDecodeChecks.mixed19_decode
  by_cases H20 : b=20
  · rw [H20]; exact C07PackedDecodeChecks.mixed20_decode
  by_cases H21 : b=21
  · rw [H21]; exact C07PackedDecodeChecks.mixed21_decode
  by_cases H22 : b=22
  · rw [H22]; exact C07PackedDecodeChecks.mixed22_decode
  by_cases H23 : b=23
  · rw [H23]; exact C07PackedDecodeChecks.mixed23_decode
  by_cases H24 : b=24
  · rw [H24]; exact C07PackedDecodeChecks.mixed24_decode
  by_cases H25 : b=25
  · rw [H25]; exact C07PackedDecodeChecks.mixed25_decode
  by_cases H26 : b=26
  · rw [H26]; exact C07PackedDecodeChecks.mixed26_decode
  by_cases H27 : b=27
  · rw [H27]; exact C07PackedDecodeChecks.mixed27_decode
  by_cases H28 : b=28
  · rw [H28]; exact C07PackedDecodeChecks.mixed28_decode
  by_cases H29 : b=29
  · rw [H29]; exact C07PackedDecodeChecks.mixed29_decode
  by_cases H30 : b=30
  · rw [H30]; exact C07PackedDecodeChecks.mixed30_decode
  have H31 : b=31 := by omega
  rw [H31]; exact C07PackedDecodeChecks.mixed31_decode

theorem all_decode (cl b : Nat) (hc : cl<3) (hb : b<32) :
    C07PackedPrefixData.decode (C07PackedPrefixData.blocks cl b)=
      List.zipWith Prod.mk (C07PrefixPureData.blocks cl b).toList (rawList cl b) := by
  by_cases h0 : cl=0
  · rw [h0]; exact low_decode b hb
  by_cases h1 : cl=1
  · rw [h1]; exact high_decode b hb
  have h2 : cl=2 := by omega
  rw [h2]; exact mixed_decode b hb

theorem packed_lookup (cl n : Nat) (hc : cl<3) (hn : n<16384) :
    C07PackedPrefixData.getPair cl n=(C07PrefixPureData.get cl n,C07PrefixPureCode.raw cl n) := by
  let b := n/512
  let i := n%512
  have hb : b<32 := by unfold b; omega
  have hi : i<512 := by unfold i; omega
  have he : n=512*b+i := by unfold b i; omega
  have H := decode_at (C07PackedPrefixData.blocks cl b) (C07PrefixPureData.blocks cl b) (rawList cl b)
    (blocks_size cl b hc hb) (rawList_len cl b hb) (all_decode cl b hc hb) i hi
  rw [rawList_index cl b i hb hi,← he] at H
  exact H
#print axioms packed_lookup
end C07PackedLookupBinding
