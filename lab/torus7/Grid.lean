-- SPDX-License-Identifier: Apache-2.0
/-!
# Pure-kernel refutation of a 20-point triangle configuration in (ℤ/7ℤ)²

This module proves `R7.grid_unsat` using an explicit branch-and-bound
certificate checked purely inside the Lean 4 kernel (split into 49
parallel leaf subtrees). It uses zero SAT-solver trust assumptions and zero
compiled-reflection bypasses: `#print axioms R7.grid_unsat` depends strictly on
standard Lean 4 foundations (`[propext, Classical.choice, Quot.sound]` or subset).
-/

namespace R7

namespace GridCert

def b2n (b : Bool) : Nat := if b then 1 else 0

def pow4 (v : Nat) : Nat :=
  (if v ≤ 24 then (if v ≤ 12 then (if v ≤ 6 then (if v ≤ 3 then (if v ≤ 1 then (if v ≤ 0 then 1 else 4) else (if v ≤ 2 then 16 else 64)) else (if v ≤ 5 then (if v ≤ 4 then 256 else 1024) else 4096)) else (if v ≤ 9 then (if v ≤ 8 then (if v ≤ 7 then 16384 else 65536) else 262144) else (if v ≤ 11 then (if v ≤ 10 then 1048576 else 4194304) else 16777216))) else (if v ≤ 18 then (if v ≤ 15 then (if v ≤ 14 then (if v ≤ 13 then 67108864 else 268435456) else 1073741824) else (if v ≤ 17 then (if v ≤ 16 then 4294967296 else 17179869184) else 68719476736)) else (if v ≤ 21 then (if v ≤ 20 then (if v ≤ 19 then 274877906944 else 1099511627776) else 4398046511104) else (if v ≤ 23 then (if v ≤ 22 then 17592186044416 else 70368744177664) else 281474976710656)))) else (if v ≤ 36 then (if v ≤ 30 then (if v ≤ 27 then (if v ≤ 26 then (if v ≤ 25 then 1125899906842624 else 4503599627370496) else 18014398509481984) else (if v ≤ 29 then (if v ≤ 28 then 72057594037927936 else 288230376151711744) else 1152921504606846976)) else (if v ≤ 33 then (if v ≤ 32 then (if v ≤ 31 then 4611686018427387904 else 18446744073709551616) else 73786976294838206464) else (if v ≤ 35 then (if v ≤ 34 then 295147905179352825856 else 1180591620717411303424) else 4722366482869645213696))) else (if v ≤ 42 then (if v ≤ 39 then (if v ≤ 38 then (if v ≤ 37 then 18889465931478580854784 else 75557863725914323419136) else 302231454903657293676544) else (if v ≤ 41 then (if v ≤ 40 then 1208925819614629174706176 else 4835703278458516698824704) else 19342813113834066795298816)) else (if v ≤ 45 then (if v ≤ 44 then (if v ≤ 43 then 77371252455336267181195264 else 309485009821345068724781056) else 1237940039285380274899124224) else (if v ≤ 47 then (if v ≤ 46 then 4951760157141521099596496896 else 19807040628566084398385987584) else 79228162514264337593543950336)))))

def pow8 (L : Nat) : Nat :=
  (if L ≤ 27 then (if L ≤ 13 then (if L ≤ 6 then (if L ≤ 3 then (if L ≤ 1 then (if L ≤ 0 then 1 else 8) else (if L ≤ 2 then 64 else 512)) else (if L ≤ 5 then (if L ≤ 4 then 4096 else 32768) else 262144)) else (if L ≤ 10 then (if L ≤ 8 then (if L ≤ 7 then 2097152 else 16777216) else (if L ≤ 9 then 134217728 else 1073741824)) else (if L ≤ 12 then (if L ≤ 11 then 8589934592 else 68719476736) else 549755813888))) else (if L ≤ 20 then (if L ≤ 17 then (if L ≤ 15 then (if L ≤ 14 then 4398046511104 else 35184372088832) else (if L ≤ 16 then 281474976710656 else 2251799813685248)) else (if L ≤ 19 then (if L ≤ 18 then 18014398509481984 else 144115188075855872) else 1152921504606846976)) else (if L ≤ 24 then (if L ≤ 22 then (if L ≤ 21 then 9223372036854775808 else 73786976294838206464) else (if L ≤ 23 then 590295810358705651712 else 4722366482869645213696)) else (if L ≤ 26 then (if L ≤ 25 then 37778931862957161709568 else 302231454903657293676544) else 2417851639229258349412352)))) else (if L ≤ 41 then (if L ≤ 34 then (if L ≤ 31 then (if L ≤ 29 then (if L ≤ 28 then 19342813113834066795298816 else 154742504910672534362390528) else (if L ≤ 30 then 1237940039285380274899124224 else 9903520314283042199192993792)) else (if L ≤ 33 then (if L ≤ 32 then 79228162514264337593543950336 else 633825300114114700748351602688) else 5070602400912917605986812821504)) else (if L ≤ 38 then (if L ≤ 36 then (if L ≤ 35 then 40564819207303340847894502572032 else 324518553658426726783156020576256) else (if L ≤ 37 then 2596148429267413814265248164610048 else 20769187434139310514121985316880384)) else (if L ≤ 40 then (if L ≤ 39 then 166153499473114484112975882535043072 else 1329227995784915872903807060280344576) else 10633823966279326983230456482242756608))) else (if L ≤ 48 then (if L ≤ 45 then (if L ≤ 43 then (if L ≤ 42 then 85070591730234615865843651857942052864 else 680564733841876926926749214863536422912) else (if L ≤ 44 then 5444517870735015415413993718908291383296 else 43556142965880123323311949751266331066368)) else (if L ≤ 47 then (if L ≤ 46 then 348449143727040986586495598010130648530944 else 2787593149816327892691964784081045188247552) else 22300745198530623141535718272648361505980416)) else (if L ≤ 52 then (if L ≤ 50 then (if L ≤ 49 then 178405961588244985132285746181186892047843328 else 1427247692705959881058285969449495136382746624) else (if L ≤ 51 then 11417981541647679048466287755595961091061972992 else 91343852333181432387730302044767688728495783936)) else (if L ≤ 54 then (if L ≤ 53 then 730750818665451459101842416358141509827966271488 else 5846006549323611672814739330865132078623730171904) else 46768052394588893382517914646921056628989841375232)))))

def lineInc (v : Nat) : Nat :=
  (if v ≤ 24 then (if v ≤ 12 then (if v ≤ 6 then (if v ≤ 3 then (if v ≤ 1 then (if v ≤ 0 then 178406046658877280205451737702897146191151105 else 1427248373271018241643613901623177169529208833) else (if v ≤ 2 then 11417986986168145933148911212985417356233670657 else 91343895889345167465191289703883338849869365249)) else (if v ≤ 5 then (if v ≤ 4 then 730751167114761339721530317631066710798954921985 else 5846009336918090717772242541048533686391639375873) else 46768074695344725742177940328388269491133115006977)) else (if v ≤ 9 then (if v ≤ 8 then (if v ≤ 7 then 46768055182182209352355183974274532573659837497352 else 200706708116003683286904573988744252016820232) else 1427247788410376211397566711572418982028771336) else (if v ≤ 11 then (if v ≤ 10 then 11417982222212458525765125130076547892790689800 else 91343857777699627641321136550385369314618245128) else 730750862221597021130549749599192492487005437960))) else (if v ≤ 18 then (if v ≤ 15 then (if v ≤ 14 then (if v ≤ 13 then 5846006897772776169044397996784316572257235238920 else 5846006592879754968284018751295658363465035153472) else 46768052743038039705707350145875039893892573954112) else (if v ≤ 17 then (if v ≤ 16 then 181193554758830500616277378047306113908473920 else 1449548438070644004910876220487986881327267904) else 11417981628047498784389339883566360016512352320)) else (if v ≤ 21 then (if v ≤ 20 then (if v ≤ 19 then 91343853024379990275114719059307512493290553408 else 730750824109969371035502343911957295982884945984) else 730750819347345420940744617048721393084847358464) else (if v ≤ 23 then (if v ≤ 22 then 5846006554778763367525937593585880682648838341120 else 46768052438145036389042085340124542657227267244544) else 178754410732297178497831374069412791454794240)))) else (if v ≤ 36 then (if v ≤ 30 then (if v ≤ 27 then (if v ≤ 26 then (if v ≤ 25 then 1430035285858377427982650983331934692830085632 else 11440282286866978859061343376428463714933408256) else 91343852418418177617593077131090174685361472000) else (if v ≤ 29 then (if v ≤ 28 then 91366153078382559793126405364774293779867766784 else 730750818750542825090113573037856815204836315136) else 5846006550004342560156108719812627507810983219200)) else (if v ≤ 33 then (if v ≤ 32 then (if v ≤ 31 then 46768052400034740481248869758491796694849057460224 else 178449528365034832773178312101713765776494592) else 1427596141849727496770017934310906162772447232) else (if v ≤ 35 then (if v ≤ 34 then 11420769134797819974140800670596787272239026176 else 11418330001425230055886948461845698296038850560) else 91346639926331289281680179132262782404871094272))) else (if v ≤ 42 then (if v ≤ 39 then (if v ≤ 38 then (if v ≤ 37 then 730773119410650314253441433048878891600160260096 else 5846006549408684860772633794510693597767176060928) else 46768052395269478886181051013281658320107467735040) else (if v ≤ 41 then (if v ≤ 40 then 178411406272274290223216630994715833058492416 else 1427291250178153756985868557730712836760436736) else 1427253137244599882736305440829498785437843456)) else (if v ≤ 45 then (if v ≤ 44 then (if v ≤ 43 then 11418025097956799061890443517412622644692647936 else 91344200783654392495104205335410519127598825472) else 730753606269235099396033778193057139193081495552) else (if v ≤ 47 then (if v ≤ 46 then 5846028850068810244002854816981954309581210648576 else 46768052394673964298767940865975296941615577563136) else 178406642155574985342038180103687897935511552)))))

def adjList (v : Nat) : List Nat :=
  (if v ≤ 24 then (if v ≤ 12 then (if v ≤ 6 then (if v ≤ 3 then (if v ≤ 1 then (if v ≤ 0 then [] else [6]) else (if v ≤ 2 then [5, 19] else [4, 6, 18])) else (if v ≤ 5 then (if v ≤ 4 then [3, 5, 17] else [2, 4, 16]) else [1, 3, 15])) else (if v ≤ 9 then (if v ≤ 8 then (if v ≤ 7 then [42, 44] else [13, 43, 48]) else [12, 42, 47]) else (if v ≤ 11 then (if v ≤ 10 then [11, 46, 48] else [10, 45, 47]) else [9, 44, 46]))) else (if v ≤ 18 then (if v ≤ 15 then (if v ≤ 14 then (if v ≤ 13 then [8, 43, 45] else [35, 37]) else [6, 36, 41]) else (if v ≤ 17 then (if v ≤ 16 then [5, 35, 40] else [4, 39, 41]) else [3, 38, 40])) else (if v ≤ 21 then (if v ≤ 20 then (if v ≤ 19 then [2, 37, 39] else [36, 38]) else [28, 30, 42]) else (if v ≤ 23 then (if v ≤ 22 then [29, 34, 48] else [28, 33, 47]) else [32, 34, 46])))) else (if v ≤ 36 then (if v ≤ 30 then (if v ≤ 27 then (if v ≤ 26 then (if v ≤ 25 then [31, 33, 45] else [30, 32, 44]) else [29, 31, 43]) else (if v ≤ 29 then (if v ≤ 28 then [21, 23, 35] else [22, 27, 41]) else [21, 26, 40])) else (if v ≤ 33 then (if v ≤ 32 then (if v ≤ 31 then [25, 27, 39] else [24, 26, 38]) else [23, 25, 37]) else (if v ≤ 35 then (if v ≤ 34 then [22, 24, 36] else [14, 16, 28]) else [15, 20, 34]))) else (if v ≤ 42 then (if v ≤ 39 then (if v ≤ 38 then (if v ≤ 37 then [14, 19, 33] else [18, 20, 32]) else [17, 19, 31]) else (if v ≤ 41 then (if v ≤ 40 then [16, 18, 30] else [15, 17, 29]) else [7, 9, 21])) else (if v ≤ 45 then (if v ≤ 44 then (if v ≤ 43 then [8, 13, 27] else [7, 12, 26]) else [11, 13, 25]) else (if v ≤ 47 then (if v ≤ 46 then [10, 12, 24] else [9, 11, 23]) else [8, 10, 22])))))

def vLines (v : Nat) : List Nat :=
  (if v ≤ 24 then (if v ≤ 12 then (if v ≤ 6 then (if v ≤ 3 then (if v ≤ 1 then (if v ≤ 0 then [0, 7, 14, 21, 28, 35, 42, 49] else [0, 8, 15, 22, 29, 36, 43, 50]) else (if v ≤ 2 then [0, 9, 16, 23, 30, 37, 44, 51] else [0, 10, 17, 24, 31, 38, 45, 52])) else (if v ≤ 5 then (if v ≤ 4 then [0, 11, 18, 25, 32, 39, 46, 53] else [0, 12, 19, 26, 33, 40, 47, 54]) else [0, 13, 20, 27, 34, 41, 48, 55])) else (if v ≤ 9 then (if v ≤ 8 then (if v ≤ 7 then [1, 7, 15, 23, 31, 39, 47, 55] else [1, 8, 16, 24, 32, 40, 48, 49]) else [1, 9, 17, 25, 33, 41, 42, 50]) else (if v ≤ 11 then (if v ≤ 10 then [1, 10, 18, 26, 34, 35, 43, 51] else [1, 11, 19, 27, 28, 36, 44, 52]) else [1, 12, 20, 21, 29, 37, 45, 53]))) else (if v ≤ 18 then (if v ≤ 15 then (if v ≤ 14 then (if v ≤ 13 then [1, 13, 14, 22, 30, 38, 46, 54] else [2, 7, 16, 25, 34, 36, 45, 54]) else [2, 8, 17, 26, 28, 37, 46, 55]) else (if v ≤ 17 then (if v ≤ 16 then [2, 9, 18, 27, 29, 38, 47, 49] else [2, 10, 19, 21, 30, 39, 48, 50]) else [2, 11, 20, 22, 31, 40, 42, 51])) else (if v ≤ 21 then (if v ≤ 20 then (if v ≤ 19 then [2, 12, 14, 23, 32, 41, 43, 52] else [2, 13, 15, 24, 33, 35, 44, 53]) else [3, 7, 17, 27, 30, 40, 43, 53]) else (if v ≤ 23 then (if v ≤ 22 then [3, 8, 18, 21, 31, 41, 44, 54] else [3, 9, 19, 22, 32, 35, 45, 55]) else [3, 10, 20, 23, 33, 36, 46, 49])))) else (if v ≤ 36 then (if v ≤ 30 then (if v ≤ 27 then (if v ≤ 26 then (if v ≤ 25 then [3, 11, 14, 24, 34, 37, 47, 50] else [3, 12, 15, 25, 28, 38, 48, 51]) else [3, 13, 16, 26, 29, 39, 42, 52]) else (if v ≤ 29 then (if v ≤ 28 then [4, 7, 18, 22, 33, 37, 48, 52] else [4, 8, 19, 23, 34, 38, 42, 53]) else [4, 9, 20, 24, 28, 39, 43, 54])) else (if v ≤ 33 then (if v ≤ 32 then (if v ≤ 31 then [4, 10, 14, 25, 29, 40, 44, 55] else [4, 11, 15, 26, 30, 41, 45, 49]) else [4, 12, 16, 27, 31, 35, 46, 50]) else (if v ≤ 35 then (if v ≤ 34 then [4, 13, 17, 21, 32, 36, 47, 51] else [5, 7, 19, 24, 29, 41, 46, 51]) else [5, 8, 20, 25, 30, 35, 47, 52]))) else (if v ≤ 42 then (if v ≤ 39 then (if v ≤ 38 then (if v ≤ 37 then [5, 9, 14, 26, 31, 36, 48, 53] else [5, 10, 15, 27, 32, 37, 42, 54]) else [5, 11, 16, 21, 33, 38, 43, 55]) else (if v ≤ 41 then (if v ≤ 40 then [5, 12, 17, 22, 34, 39, 44, 49] else [5, 13, 18, 23, 28, 40, 45, 50]) else [6, 7, 20, 26, 32, 38, 44, 50])) else (if v ≤ 45 then (if v ≤ 44 then (if v ≤ 43 then [6, 8, 14, 27, 33, 39, 45, 51] else [6, 9, 15, 21, 34, 40, 46, 52]) else [6, 10, 16, 22, 28, 41, 47, 53]) else (if v ≤ 47 then (if v ≤ 46 then [6, 11, 17, 23, 29, 35, 48, 54] else [6, 12, 18, 24, 30, 36, 42, 55]) else [6, 13, 19, 25, 31, 37, 43, 49])))))

def linePts (L : Nat) : List Nat :=
  (if L ≤ 27 then (if L ≤ 13 then (if L ≤ 6 then (if L ≤ 3 then (if L ≤ 1 then (if L ≤ 0 then [0, 1, 2, 3, 4, 5, 6] else [7, 8, 9, 10, 11, 12, 13]) else (if L ≤ 2 then [14, 15, 16, 17, 18, 19, 20] else [21, 22, 23, 24, 25, 26, 27])) else (if L ≤ 5 then (if L ≤ 4 then [28, 29, 30, 31, 32, 33, 34] else [35, 36, 37, 38, 39, 40, 41]) else [42, 43, 44, 45, 46, 47, 48])) else (if L ≤ 10 then (if L ≤ 8 then (if L ≤ 7 then [0, 7, 14, 21, 28, 35, 42] else [1, 8, 15, 22, 29, 36, 43]) else (if L ≤ 9 then [2, 9, 16, 23, 30, 37, 44] else [3, 10, 17, 24, 31, 38, 45])) else (if L ≤ 12 then (if L ≤ 11 then [4, 11, 18, 25, 32, 39, 46] else [5, 12, 19, 26, 33, 40, 47]) else [6, 13, 20, 27, 34, 41, 48]))) else (if L ≤ 20 then (if L ≤ 17 then (if L ≤ 15 then (if L ≤ 14 then [0, 13, 19, 25, 31, 37, 43] else [1, 7, 20, 26, 32, 38, 44]) else (if L ≤ 16 then [2, 8, 14, 27, 33, 39, 45] else [3, 9, 15, 21, 34, 40, 46])) else (if L ≤ 19 then (if L ≤ 18 then [4, 10, 16, 22, 28, 41, 47] else [5, 11, 17, 23, 29, 35, 48]) else [6, 12, 18, 24, 30, 36, 42])) else (if L ≤ 24 then (if L ≤ 22 then (if L ≤ 21 then [0, 12, 17, 22, 34, 39, 44] else [1, 13, 18, 23, 28, 40, 45]) else (if L ≤ 23 then [2, 7, 19, 24, 29, 41, 46] else [3, 8, 20, 25, 30, 35, 47])) else (if L ≤ 26 then (if L ≤ 25 then [4, 9, 14, 26, 31, 36, 48] else [5, 10, 15, 27, 32, 37, 42]) else [6, 11, 16, 21, 33, 38, 43])))) else (if L ≤ 41 then (if L ≤ 34 then (if L ≤ 31 then (if L ≤ 29 then (if L ≤ 28 then [0, 11, 15, 26, 30, 41, 45] else [1, 12, 16, 27, 31, 35, 46]) else (if L ≤ 30 then [2, 13, 17, 21, 32, 36, 47] else [3, 7, 18, 22, 33, 37, 48])) else (if L ≤ 33 then (if L ≤ 32 then [4, 8, 19, 23, 34, 38, 42] else [5, 9, 20, 24, 28, 39, 43]) else [6, 10, 14, 25, 29, 40, 44])) else (if L ≤ 38 then (if L ≤ 36 then (if L ≤ 35 then [0, 10, 20, 23, 33, 36, 46] else [1, 11, 14, 24, 34, 37, 47]) else (if L ≤ 37 then [2, 12, 15, 25, 28, 38, 48] else [3, 13, 16, 26, 29, 39, 42])) else (if L ≤ 40 then (if L ≤ 39 then [4, 7, 17, 27, 30, 40, 43] else [5, 8, 18, 21, 31, 41, 44]) else [6, 9, 19, 22, 32, 35, 45]))) else (if L ≤ 48 then (if L ≤ 45 then (if L ≤ 43 then (if L ≤ 42 then [0, 9, 18, 27, 29, 38, 47] else [1, 10, 19, 21, 30, 39, 48]) else (if L ≤ 44 then [2, 11, 20, 22, 31, 40, 42] else [3, 12, 14, 23, 32, 41, 43])) else (if L ≤ 47 then (if L ≤ 46 then [4, 13, 15, 24, 33, 35, 44] else [5, 7, 16, 25, 34, 36, 45]) else [6, 8, 17, 26, 28, 37, 46])) else (if L ≤ 52 then (if L ≤ 50 then (if L ≤ 49 then [0, 8, 16, 24, 32, 40, 48] else [1, 9, 17, 25, 33, 41, 42]) else (if L ≤ 51 then [2, 10, 18, 26, 34, 35, 43] else [3, 11, 19, 27, 28, 36, 44])) else (if L ≤ 54 then (if L ≤ 53 then [4, 12, 20, 21, 29, 37, 45] else [5, 13, 14, 22, 30, 38, 46]) else [6, 7, 15, 23, 31, 39, 47])))))

def corePts (c : Nat) : List Nat :=
  if c = 0 then [2, 3, 9, 11, 13, 14, 16, 21, 23, 25, 27, 36, 38, 39, 41, 46, 48]
  else [2, 3, 12, 14, 15, 16, 17, 21, 26, 29, 31, 33, 34, 43, 45, 47, 48]

def allPairs : List (Nat × Nat) :=
  [(1, 6), (2, 5), (3, 4), (7, 42), (8, 48), (9, 47), (10, 46), (11, 45), (12, 44), (13, 43), (14, 35), (15, 41), (16, 40), (17, 39), (18, 38), (19, 37), (20, 36), (21, 28), (22, 34), (23, 33), (24, 32), (25, 31), (26, 30), (27, 29), (3, 6), (4, 5), (7, 44), (8, 43), (9, 42), (10, 48), (11, 47), (12, 46), (13, 45), (14, 37), (15, 36), (16, 35), (17, 41), (18, 40), (19, 39), (20, 38), (21, 30), (22, 29), (23, 28), (24, 34), (25, 33), (26, 32), (27, 31), (2, 19), (3, 18), (4, 17), (5, 16), (6, 15), (8, 13), (9, 12), (10, 11), (21, 42), (22, 48), (23, 47), (24, 46), (25, 45), (26, 44), (27, 43), (28, 35), (29, 41), (30, 40), (31, 39), (32, 38), (33, 37), (34, 36)]

structure State where
  st : Nat
  tc : Nat
  fc : Nat

def getT (st v : Nat) : Bool := (st / pow4 v) % 2 == 1
def getF (st v : Nat) : Bool := (st / pow4 v) % 4 ≥ 2

def setT (s : State) (v : Nat) : State :=
  let p := pow4 v
  if (s.st / p) % 2 = 1 then s
  else ⟨s.st + p, s.tc + lineInc v, s.fc⟩

def setF (s : State) (v : Nat) : State :=
  let p := pow4 v
  if (s.st / p) % 4 ≥ 2 then s
  else ⟨s.st + 2 * p, s.tc, s.fc + lineInc v⟩

def setFList (s : State) : List Nat → State
  | [] => s
  | v :: vs => setFList (setF s v) vs

def setFNonTrue (s : State) : List Nat → State
  | [] => s
  | v :: vs =>
    let s1 := if (s.st / pow4 v) % 2 = 0 then setF s v else s
    setFNonTrue s1 vs

def setTNonFalse (s : State) : List Nat → State
  | [] => s
  | v :: vs =>
    let s1 := if (s.st / pow4 v) % 4 < 2 then setT s v else s
    setTNonFalse s1 vs

def popList (m : Nat → Bool) : List Nat → Nat
  | [] => 0
  | v :: vs => b2n (m v) + popList m vs

def popCore (st : Nat) : List Nat → Nat
  | [] => 0
  | v :: vs => (st / pow4 v) % 2 + popCore st vs

def popT (st : Nat) : List Nat → Nat
  | [] => 0
  | v :: vs => b2n (getT st v) + popT st vs

def popF (st : Nat) : List Nat → Nat
  | [] => 0
  | v :: vs => b2n (getF st v) + popF st vs

def popLine (m : Nat → Bool) (L : Nat) : Nat := popList m (linePts L)

def popCls (m : Nat → Bool) (cls : Nat) : Nat :=
  popLine m (cls * 7) + popLine m (cls * 7 + 1) + popLine m (cls * 7 + 2) +
  popLine m (cls * 7 + 3) + popLine m (cls * 7 + 4) + popLine m (cls * 7 + 5) +
  popLine m (cls * 7 + 6)

def availL (fc L : Nat) : Nat := 7 - (fc / pow8 L) % 8
def min4 (x : Nat) : Nat := if x ≤ 4 then x else 4

def clsCap (fc cls : Nat) : Nat :=
  min4 (availL fc (cls * 7)) + min4 (availL fc (cls * 7 + 1)) + min4 (availL fc (cls * 7 + 2)) +
  min4 (availL fc (cls * 7 + 3)) + min4 (availL fc (cls * 7 + 4)) + min4 (availL fc (cls * 7 + 5)) +
  min4 (availL fc (cls * 7 + 6))

def applyCls (s : State) (cls : Nat) : State :=
  let f (s : State) (L : Nat) : State := if availL s.fc L ≤ 4 then setTNonFalse s (linePts L) else s
  f (f (f (f (f (f (f s (cls * 7)) (cls * 7 + 1)) (cls * 7 + 2)) (cls * 7 + 3)) (cls * 7 + 4)) (cls * 7 + 5)) (cls * 7 + 6)

def sumPow8 : List Nat → Nat
  | [] => 0
  | L :: Ls => 8 ^ L + sumPow8 Ls

def isStrictInc : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && isStrictInc (b :: rest)

def pairEdge (v u : Nat) : Bool :=
  allPairs.any (fun p => (p.1 == v && p.2 == u) || (p.1 == u && p.2 == v))

-- Finite table consistency facts (proved once by kernel decide)
theorem pow4_eq : ∀ v < 49, pow4 v = 4 ^ v := by decide
theorem pow8_eq : ∀ L < 56, pow8 L = 8 ^ L := by decide
theorem lineInc_eq : ∀ v < 49, lineInc v = sumPow8 (vLines v) := by decide
theorem linePts_lt : ∀ L < 56, ∀ v ∈ linePts L, v < 49 := by decide
theorem linePts_len : ∀ L < 56, (linePts L).length = 7 := by decide
theorem linePts_inc : ∀ L < 56, isStrictInc (linePts L) = true := by decide
theorem vLines_lt : ∀ v < 49, ∀ L ∈ vLines v, L < 56 := by decide
theorem vLines_inc : ∀ v < 49, isStrictInc (vLines v) = true := by decide
theorem mem_vLines_iff : ∀ v < 49, ∀ L < 56, L ∈ vLines v ↔ v ∈ linePts L := by decide
theorem corePts_lt : ∀ c < 2, ∀ v ∈ corePts c, v < 49 := by decide
theorem adjList_lt : ∀ v < 49, ∀ u ∈ adjList v, u < 49 := by decide
theorem adjList_pairEdge : ∀ v < 49, ∀ u ∈ adjList v, pairEdge v u = true := by decide

theorem pairEdge_mem {v u : Nat} (h : pairEdge v u = true) :
    (v, u) ∈ allPairs ∨ (u, v) ∈ allPairs := by
  unfold pairEdge at h
  obtain ⟨⟨a, b⟩, hmem, hcond⟩ := List.any_eq_true.mp h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hcond
  rcases hcond with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl hmem
  · exact Or.inr hmem

-- Strict-increasing list implies no duplicates
theorem isStrictInc_lt_all : ∀ a xs, isStrictInc (a :: xs) = true → ∀ y ∈ xs, a < y
  | _, [], _, _, hmem => nomatch hmem
  | a, b :: rest, hinc, y, hmem => by
    simp only [isStrictInc, Bool.and_eq_true, decide_eq_true_eq] at hinc
    cases hmem with
    | head => exact hinc.1
    | tail _ htl => exact Nat.lt_trans hinc.1 (isStrictInc_lt_all b rest hinc.2 y htl)

theorem isStrictInc_tail : ∀ a xs, isStrictInc (a :: xs) = true → isStrictInc xs = true
  | _, [], _ => rfl
  | _, _ :: _, h => (Bool.and_eq_true _ _ |>.mp h).2

-- Base-B carry-free digit addition lemma
theorem base_digit_add {x d k B : Nat} (hB : B > 1)
    (hcarry : (x / B ^ k) % B + d < B) (j : Nat) :
    ((x + d * B ^ k) / B ^ j) % B = (x / B ^ j) % B + if j = k then d else 0 := by
  have hBp : 0 < B := by omega
  have hBk : 0 < B ^ k := Nat.pow_pos hBp
  have hBj : 0 < B ^ j := Nat.pow_pos hBp
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte]
    have hdiv : (x + d * B ^ j) / B ^ j = x / B ^ j + d := Nat.add_mul_div_right x d hBj
    rw [hdiv]
    have hd : d % B = d := Nat.mod_eq_of_lt (by omega)
    have h1 : (x / B ^ j + d) % B = ((x / B ^ j) % B + d) % B := by
      rw [Nat.add_mod, hd]
    rw [h1, Nat.mod_eq_of_lt hcarry]
  · simp only [hjk, ↓reduceIte, Nat.add_zero]
    by_cases hlt : j < k
    · have hk1 : k = (j + 1) + (k - (j + 1)) := by omega
      have hpow : B ^ k = B ^ j * (B * B ^ (k - (j + 1))) := by
        conv => lhs; rw [hk1, Nat.pow_add, Nat.pow_succ]
        rw [Nat.mul_assoc]
      have hdvd : d * B ^ k = (d * (B * B ^ (k - (j + 1)))) * B ^ j := by
        rw [hpow]; ac_rfl
      rw [hdvd, Nat.add_mul_div_right _ _ hBj]
      have hmul : d * (B * B ^ (k - (j + 1))) = (d * B ^ (k - (j + 1))) * B := by ac_rfl
      rw [hmul, Nat.add_mul_mod_self_right]
    · have hgt : k < j := by omega
      have hj1 : j = (k + 1) + (j - (k + 1)) := by omega
      have hdiv_step : (x + d * B ^ k) / B ^ (k + 1) = x / B ^ (k + 1) := by
        rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
          Nat.add_mul_div_right x d hBk]
        have hq := Nat.div_add_mod (x / B ^ k) B
        have hltB : (x / B ^ k) % B + d < B := hcarry
        have hq2 : x / B ^ k + d = B * ((x / B ^ k) / B) + ((x / B ^ k) % B + d) := by omega
        rw [hq2, Nat.mul_add_div hBp, Nat.div_eq_of_lt hltB, Nat.add_zero]
      have hdiv_j : (x + d * B ^ k) / B ^ j = x / B ^ j := by
        rw [hj1, Nat.pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hdiv_step]
      rw [hdiv_j]

theorem sumPow8_digit (x : Nat) :
    ∀ Ls : List Nat, isStrictInc Ls = true →
      (∀ L ∈ Ls, (x / 8 ^ L) % 8 < 7) →
      ∀ j, ((x + sumPow8 Ls) / 8 ^ j) % 8 = (x / 8 ^ j) % 8 + if j ∈ Ls then 1 else 0
  | [], _, _, j => by simp [sumPow8]
  | L :: rest, hinc, hlt, j => by
    have hrest_inc := isStrictInc_tail L rest hinc
    have hnotmem : L ∉ rest := fun hm => Nat.lt_irrefl L (isStrictInc_lt_all L rest hinc L hm)
    have hrest_lt : ∀ L' ∈ rest, (x / 8 ^ L') % 8 < 7 := fun L' hL' => hlt L' (List.Mem.tail _ hL')
    have ih := sumPow8_digit x rest hrest_inc hrest_lt
    have hL_lt : ((x + sumPow8 rest) / 8 ^ L) % 8 < 7 := by
      rw [ih L]
      simp only [hnotmem, ↓reduceIte, Nat.add_zero]
      exact hlt L (List.Mem.head _)
    have hsum : x + sumPow8 (L :: rest) = (x + sumPow8 rest) + 1 * 8 ^ L := by
      simp only [sumPow8, Nat.one_mul]; omega
    rw [hsum, base_digit_add (by decide : 8 > 1) (by omega : ((x + sumPow8 rest) / 8 ^ L) % 8 + 1 < 8) j, ih j]
    by_cases hEq : j = L
    · subst hEq
      simp [hnotmem]
    · simp only [hEq, ↓reduceIte, List.mem_cons, false_or, Nat.add_zero]

-- State validity and agreement
structure Valid (m : Nat → Bool) : Prop where
  adj_ok : ∀ v, v < 49 → ∀ u ∈ adjList v, m v = true → m u = false
  core_ok : ∀ c, c < 2 → popList m (corePts c) < 17
  line_ok : ∀ L, L < 56 → popLine m L ≤ 4
  cls_ok : ∀ cls, cls < 8 → popCls m cls ≥ 20

structure Agree (m : Nat → Bool) (s : State) : Prop where
  t_ok : ∀ v, v < 49 → getT s.st v = true → m v = true
  f_ok : ∀ v, v < 49 → getF s.st v = true → m v = false
  tc_ok : ∀ L, L < 56 → (s.tc / pow8 L) % 8 = popT s.st (linePts L)
  fc_ok : ∀ L, L < 56 → (s.fc / pow8 L) % 8 = popF s.st (linePts L)

theorem popT_le_len (st : Nat) : ∀ vs, popT st vs ≤ vs.length
  | [] => Nat.le_refl 0
  | v :: vs => by
    have ih := popT_le_len st vs
    simp only [popT, b2n, List.length_cons]
    cases getT st v <;> simp <;> omega

theorem popF_le_len (st : Nat) : ∀ vs, popF st vs ≤ vs.length
  | [] => Nat.le_refl 0
  | v :: vs => by
    have ih := popF_le_len st vs
    simp only [popF, b2n, List.length_cons]
    cases getF st v <;> simp <;> omega

theorem popT_lt_len_of_false (st : Nat) : ∀ vs, ∀ v ∈ vs, getT st v = false → popT st vs < vs.length
  | [], _, hmem, _ => nomatch hmem
  | u :: vs, v, hmem, hf => by
    simp only [popT, b2n, List.length_cons]
    cases hmem with
    | head =>
      rw [hf]
      have hrest := popT_le_len st vs
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      omega
    | tail _ htl =>
      have ih := popT_lt_len_of_false st vs v htl hf
      cases getT st u <;> simp <;> omega

theorem popF_lt_len_of_false (st : Nat) : ∀ vs, ∀ v ∈ vs, getF st v = false → popF st vs < vs.length
  | [], _, hmem, _ => nomatch hmem
  | u :: vs, v, hmem, hf => by
    simp only [popF, b2n, List.length_cons]
    cases hmem with
    | head =>
      rw [hf]
      have hrest := popF_le_len st vs
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      omega
    | tail _ htl =>
      have ih := popF_lt_len_of_false st vs v htl hf
      cases getF st u <;> simp <;> omega

theorem popT_update (st st' : Nat) (v : Nat)
    (heq : ∀ u < 49, getT st' u = (if u = v then true else getT st u))
    (hvf : getT st v = false) :
    ∀ vs, (∀ u ∈ vs, u < 49) → isStrictInc vs = true →
      popT st' vs = popT st vs + if v ∈ vs then 1 else 0
  | [], _, _ => rfl
  | u :: vs, hlt, hinc => by
    have hu : u < 49 := hlt u (List.Mem.head _)
    have hrest_lt : ∀ w ∈ vs, w < 49 := fun w hw => hlt w (List.Mem.tail _ hw)
    have hrest_inc := isStrictInc_tail u vs hinc
    have ih := popT_update st st' v heq hvf vs hrest_lt hrest_inc
    simp only [popT, heq u hu, ih]
    by_cases huv : u = v
    · subst huv
      have hnotmem : u ∉ vs := fun hm => Nat.lt_irrefl u (isStrictInc_lt_all u vs hinc u hm)
      simp only [↓reduceIte, List.mem_cons, true_or, hnotmem, hvf, b2n, Bool.false_eq_true, Nat.add_zero, Nat.zero_add]
      omega
    · have hvne : v ≠ u := fun h => huv h.symm
      simp only [huv, ↓reduceIte, List.mem_cons, hvne, false_or]
      omega

theorem popF_update (st st' : Nat) (v : Nat)
    (heq : ∀ u < 49, getF st' u = (if u = v then true else getF st u))
    (hvf : getF st v = false) :
    ∀ vs, (∀ u ∈ vs, u < 49) → isStrictInc vs = true →
      popF st' vs = popF st vs + if v ∈ vs then 1 else 0
  | [], _, _ => rfl
  | u :: vs, hlt, hinc => by
    have hu : u < 49 := hlt u (List.Mem.head _)
    have hrest_lt : ∀ w ∈ vs, w < 49 := fun w hw => hlt w (List.Mem.tail _ hw)
    have hrest_inc := isStrictInc_tail u vs hinc
    have ih := popF_update st st' v heq hvf vs hrest_lt hrest_inc
    simp only [popF, heq u hu, ih]
    by_cases huv : u = v
    · subst huv
      have hnotmem : u ∉ vs := fun hm => Nat.lt_irrefl u (isStrictInc_lt_all u vs hinc u hm)
      simp only [↓reduceIte, List.mem_cons, true_or, hnotmem, hvf, b2n, Bool.false_eq_true, Nat.add_zero, Nat.zero_add]
      omega
    · have hvne : v ≠ u := fun h => huv h.symm
      simp only [huv, ↓reduceIte, List.mem_cons, hvne, false_or]
      omega

theorem popT_congr (st st' : Nat) (h : ∀ u < 49, getT st' u = getT st u) :
    ∀ vs, (∀ u ∈ vs, u < 49) → popT st' vs = popT st vs
  | [], _ => rfl
  | u :: vs, hlt => by
    simp only [popT, h u (hlt u (List.Mem.head _)),
      popT_congr st st' h vs (fun w hw => hlt w (List.Mem.tail _ hw))]

theorem popF_congr (st st' : Nat) (h : ∀ u < 49, getF st' u = getF st u) :
    ∀ vs, (∀ u ∈ vs, u < 49) → popF st' vs = popF st vs
  | [], _ => rfl
  | u :: vs, hlt => by
    simp only [popF, h u (hlt u (List.Mem.head _)),
      popF_congr st st' h vs (fun w hw => hlt w (List.Mem.tail _ hw))]

theorem agree_setT {m : Nat → Bool} {s : State} (ha : Agree m s)
    {v : Nat} (hv : v < 49) (hmv : m v = true) : Agree m (setT s v) := by
  unfold setT
  by_cases h1 : (s.st / pow4 v) % 2 = 1
  · simp only [h1, ↓reduceIte]; exact ha
  · simp only [h1, ↓reduceIte]
    have hq4 : (s.st / 4 ^ v) % 4 = 0 ∨ (s.st / 4 ^ v) % 4 = 2 := by
      rw [← pow4_eq v hv]; omega
    have hcarry : (s.st / 4 ^ v) % 4 + 1 < 4 := by omega
    have hdig : ∀ u < 49, ((s.st + pow4 v) / pow4 u) % 4 = (s.st / pow4 u) % 4 + if u = v then 1 else 0 := by
      intro u hu
      rw [pow4_eq v hv, pow4_eq u hu]
      simpa only [Nat.one_mul] using base_digit_add (by decide : 4 > 1) hcarry u
    have hgetT : ∀ u < 49, getT (s.st + pow4 v) u = if u = v then true else getT s.st u := by
      intro u hu
      have hd := hdig u hu
      have hmod2 : ∀ x, x % 2 = (x % 4) % 2 := fun x => by omega
      unfold getT
      by_cases huv : u = v
      · subst huv
        simp only [↓reduceIte] at hd ⊢
        rw [hmod2, hd]
        have : (s.st / pow4 u) % 4 = 0 ∨ (s.st / pow4 u) % 4 = 2 := by rw [pow4_eq u hu]; exact hq4
        rcases this with h0 | h2
        · simp [h0]
        · simp [h2]
      · simp only [huv, ↓reduceIte, Nat.add_zero] at hd ⊢
        rw [hmod2, hd, ← hmod2]
    have hgetF : ∀ u < 49, getF (s.st + pow4 v) u = getF s.st u := by
      intro u hu
      have hd := hdig u hu
      unfold getF
      by_cases huv : u = v
      · subst huv
        simp only [↓reduceIte] at hd
        rw [hd]
        have : (s.st / pow4 u) % 4 = 0 ∨ (s.st / pow4 u) % 4 = 2 := by rw [pow4_eq u hu]; exact hq4
        rcases this with h0 | h2
        · simp [h0]
        · simp [h2]
      · simp only [huv, ↓reduceIte, Nat.add_zero] at hd
        rw [hd]
    have hvf : getT s.st v = false := by
      unfold getT; simp [h1]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro u hu htu
      rw [hgetT u hu] at htu
      by_cases huv : u = v
      · exact huv ▸ hmv
      · simp only [huv, ↓reduceIte] at htu; exact ha.t_ok u hu htu
    · intro u hu hfu
      rw [hgetF u hu] at hfu; exact ha.f_ok u hu hfu
    · intro L hL
      rw [lineInc_eq v hv, pow8_eq L hL]
      have hlt7 : ∀ L' ∈ vLines v, (s.tc / 8 ^ L') % 8 < 7 := by
        intro L' hL'
        have hL'lt := vLines_lt v hv L' hL'
        rw [← pow8_eq L' hL'lt, ha.tc_ok L' hL'lt]
        have hmem : v ∈ linePts L' := (mem_vLines_iff v hv L' hL'lt).mp hL'
        have hltlen := popT_lt_len_of_false s.st (linePts L') v hmem hvf
        rw [linePts_len L' hL'lt] at hltlen; exact hltlen
      rw [sumPow8_digit s.tc (vLines v) (vLines_inc v hv) hlt7 L, ← pow8_eq L hL, ha.tc_ok L hL]
      rw [popT_update s.st (s.st + pow4 v) v hgetT hvf (linePts L) (linePts_lt L hL) (linePts_inc L hL)]
      by_cases hmem : L ∈ vLines v
      · have hmem' : v ∈ linePts L := (mem_vLines_iff v hv L hL).mp hmem
        simp [hmem, hmem']
      · have hmem' : v ∉ linePts L := fun h => hmem ((mem_vLines_iff v hv L hL).mpr h)
        simp [hmem, hmem']
    · intro L hL
      rw [ha.fc_ok L hL, popF_congr s.st (s.st + pow4 v) hgetF (linePts L) (linePts_lt L hL)]

theorem agree_setF {m : Nat → Bool} {s : State} (ha : Agree m s)
    {v : Nat} (hv : v < 49) (hmv : m v = false) : Agree m (setF s v) := by
  unfold setF
  by_cases h2 : (s.st / pow4 v) % 4 ≥ 2
  · simp only [h2, ↓reduceIte]; exact ha
  · simp only [h2, ↓reduceIte]
    have hq4 : (s.st / 4 ^ v) % 4 < 2 := by rw [← pow4_eq v hv]; omega
    have hcarry : (s.st / 4 ^ v) % 4 + 2 < 4 := by omega
    have hdig : ∀ u < 49, ((s.st + 2 * pow4 v) / pow4 u) % 4 = (s.st / pow4 u) % 4 + if u = v then 2 else 0 := by
      intro u hu
      rw [pow4_eq v hv, pow4_eq u hu]
      exact base_digit_add (by decide : 4 > 1) hcarry u
    have hgetT : ∀ u < 49, getT (s.st + 2 * pow4 v) u = getT s.st u := by
      intro u hu
      have hd := hdig u hu
      have hmod2 : ∀ x, x % 2 = (x % 4) % 2 := fun x => by omega
      unfold getT
      by_cases huv : u = v
      · subst huv
        simp only [↓reduceIte] at hd
        rw [hmod2, hd]
        have : (s.st / pow4 u) % 4 < 2 := by rw [pow4_eq u hu]; exact hq4
        have : (s.st / pow4 u) % 4 = 0 ∨ (s.st / pow4 u) % 4 = 1 := by omega
        rcases this with h0 | h1
        · simp [h0, hmod2]
        · simp [h1, hmod2]
      · simp only [huv, ↓reduceIte, Nat.add_zero] at hd
        rw [hmod2, hd, ← hmod2]
    have hgetF : ∀ u < 49, getF (s.st + 2 * pow4 v) u = if u = v then true else getF s.st u := by
      intro u hu
      have hd := hdig u hu
      unfold getF
      by_cases huv : u = v
      · subst huv
        simp only [↓reduceIte] at hd ⊢
        rw [hd]
        have : (s.st / pow4 u) % 4 < 2 := by rw [pow4_eq u hu]; exact hq4
        simp only [decide_eq_true_eq]
        omega
      · simp only [huv, ↓reduceIte, Nat.add_zero] at hd ⊢
        rw [hd]
    have hvf : getF s.st v = false := by
      unfold getF; simp; omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro u hu htu
      rw [hgetT u hu] at htu; exact ha.t_ok u hu htu
    · intro u hu hfu
      rw [hgetF u hu] at hfu
      by_cases huv : u = v
      · exact huv ▸ hmv
      · simp only [huv, ↓reduceIte] at hfu; exact ha.f_ok u hu hfu
    · intro L hL
      rw [ha.tc_ok L hL, popT_congr s.st (s.st + 2 * pow4 v) hgetT (linePts L) (linePts_lt L hL)]
    · intro L hL
      rw [lineInc_eq v hv, pow8_eq L hL]
      have hlt7 : ∀ L' ∈ vLines v, (s.fc / 8 ^ L') % 8 < 7 := by
        intro L' hL'
        have hL'lt := vLines_lt v hv L' hL'
        rw [← pow8_eq L' hL'lt, ha.fc_ok L' hL'lt]
        have hmem : v ∈ linePts L' := (mem_vLines_iff v hv L' hL'lt).mp hL'
        have hltlen := popF_lt_len_of_false s.st (linePts L') v hmem hvf
        rw [linePts_len L' hL'lt] at hltlen; exact hltlen
      rw [sumPow8_digit s.fc (vLines v) (vLines_inc v hv) hlt7 L, ← pow8_eq L hL, ha.fc_ok L hL]
      rw [popF_update s.st (s.st + 2 * pow4 v) v hgetF hvf (linePts L) (linePts_lt L hL) (linePts_inc L hL)]
      by_cases hmem : L ∈ vLines v
      · have hmem' : v ∈ linePts L := (mem_vLines_iff v hv L hL).mp hmem
        simp [hmem, hmem']
      · have hmem' : v ∉ linePts L := fun h => hmem ((mem_vLines_iff v hv L hL).mpr h)
        simp [hmem, hmem']

-- List-level propagation soundness
theorem agree_setFList {m : Nat → Bool} :
    ∀ vs s, Agree m s → (∀ v ∈ vs, v < 49 ∧ m v = false) → Agree m (setFList s vs)
  | [], _, ha, _ => ha
  | v :: vs, s, ha, hvs =>
    agree_setFList vs (setF s v)
      (agree_setF ha (hvs v (List.Mem.head _)).1 (hvs v (List.Mem.head _)).2)
      (fun u hu => hvs u (List.Mem.tail _ hu))

theorem agree_setFNonTrue {m : Nat → Bool} :
    ∀ vs s, Agree m s → (∀ v ∈ vs, v < 49) → (∀ v ∈ vs, getT s.st v = false → m v = false) →
      Agree m (setFNonTrue s vs)
  | [], _, ha, _, _ => ha
  | v :: vs, s, ha, hlt, hmf => by
    unfold setFNonTrue
    by_cases h0 : (s.st / pow4 v) % 2 = 0
    · simp only [h0, ↓reduceIte]
      have hv := hlt v (List.Mem.head _)
      have hvf : getT s.st v = false := by unfold getT; simp; omega
      have hmv : m v = false := hmf v (List.Mem.head _) hvf
      have ha1 := agree_setF ha hv hmv
      have hgt : ∀ u < 49, getT (setF s v).st u = getT s.st u := by
        intro u hu
        unfold setF
        by_cases h2 : (s.st / pow4 v) % 4 ≥ 2
        · simp [h2]
        · simp only [h2, ↓reduceIte]
          have hcarry : (s.st / 4 ^ v) % 4 + 2 < 4 := by rw [← pow4_eq v hv]; omega
          have hd := base_digit_add (by decide : 4 > 1) hcarry u
          rw [← pow4_eq v hv, ← pow4_eq u hu] at hd
          have hmod2 : ∀ x, x % 2 = (x % 4) % 2 := fun x => by omega
          unfold getT
          by_cases huv : u = v
          · subst huv
            simp only [↓reduceIte] at hd
            rw [hmod2, hd]
            have : (s.st / pow4 u) % 4 < 2 := by omega
            have : (s.st / pow4 u) % 4 = 0 ∨ (s.st / pow4 u) % 4 = 1 := by omega
            rcases this with hc | hc <;> simp [hc, hmod2]
          · simp only [huv, ↓reduceIte, Nat.add_zero] at hd
            rw [hmod2, hd, ← hmod2]
      exact agree_setFNonTrue vs (setF s v) ha1
        (fun u hu => hlt u (List.Mem.tail _ hu))
        (fun u hu htu => hmf u (List.Mem.tail _ hu) (by rwa [← hgt u (hlt u (List.Mem.tail _ hu))]))
    · simp only [h0, ↓reduceIte]
      exact agree_setFNonTrue vs s ha
        (fun u hu => hlt u (List.Mem.tail _ hu))
        (fun u hu htu => hmf u (List.Mem.tail _ hu) htu)

theorem agree_setTNonFalse {m : Nat → Bool} :
    ∀ vs s, Agree m s → (∀ v ∈ vs, v < 49) → (∀ v ∈ vs, getF s.st v = false → m v = true) →
      Agree m (setTNonFalse s vs)
  | [], _, ha, _, _ => ha
  | v :: vs, s, ha, hlt, hmt => by
    unfold setTNonFalse
    by_cases h2 : (s.st / pow4 v) % 4 < 2
    · simp only [h2, ↓reduceIte]
      have hv := hlt v (List.Mem.head _)
      have hvf : getF s.st v = false := by unfold getF; simp; omega
      have hmv : m v = true := hmt v (List.Mem.head _) hvf
      have ha1 := agree_setT ha hv hmv
      have hgf : ∀ u < 49, getF (setT s v).st u = getF s.st u := by
        intro u hu
        unfold setT
        by_cases h1 : (s.st / pow4 v) % 2 = 1
        · simp [h1]
        · simp only [h1, ↓reduceIte]
          have hq4 : (s.st / 4 ^ v) % 4 = 0 ∨ (s.st / 4 ^ v) % 4 = 2 := by rw [← pow4_eq v hv]; omega
          have hcarry : (s.st / 4 ^ v) % 4 + 1 < 4 := by omega
          have hd := base_digit_add (by decide : 4 > 1) hcarry u
          rw [← pow4_eq v hv, ← pow4_eq u hu, Nat.one_mul] at hd
          unfold getF
          by_cases huv : u = v
          · subst huv
            simp only [↓reduceIte] at hd
            rw [hd]
            have : (s.st / pow4 u) % 4 = 0 ∨ (s.st / pow4 u) % 4 = 2 := by rw [pow4_eq u hu]; exact hq4
            rcases this with hc | hc <;> simp [hc]
          · simp only [huv, ↓reduceIte, Nat.add_zero] at hd
            rw [hd]
      exact agree_setTNonFalse vs (setT s v) ha1
        (fun u hu => hlt u (List.Mem.tail _ hu))
        (fun u hu hfu => hmt u (List.Mem.tail _ hu) (by rwa [← hgf u (hlt u (List.Mem.tail _ hu))]))
    · simp only [h2, ↓reduceIte]
      exact agree_setTNonFalse vs s ha
        (fun u hu => hlt u (List.Mem.tail _ hu))
        (fun u hu hfu => hmt u (List.Mem.tail _ hu) hfu)

-- Population comparison lemmas
theorem popCore_eq_popT (st : Nat) : ∀ vs, popCore st vs = popT st vs
  | [] => rfl
  | v :: vs => by
    simp only [popCore, popT, b2n, getT, popCore_eq_popT st vs]
    have hlt : (st / pow4 v) % 2 < 2 := Nat.mod_lt _ (by decide)
    have : (st / pow4 v) % 2 = 0 ∨ (st / pow4 v) % 2 = 1 := by omega
    rcases this with h0 | h1
    · simp [h0]
    · simp [h1]

theorem popT_le_popList {m : Nat → Bool} {s : State} (ha : Agree m s) :
    ∀ vs, (∀ v ∈ vs, v < 49) → popT s.st vs ≤ popList m vs
  | [], _ => Nat.le_refl 0
  | v :: vs, hlt => by
    have hv := hlt v (List.Mem.head _)
    have ih := popT_le_popList ha vs (fun u hu => hlt u (List.Mem.tail _ hu))
    simp only [popT, popList, b2n]
    cases ht : getT s.st v
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      exact Nat.le_trans ih (Nat.le_add_left _ _)
    · rw [ha.t_ok v hv ht]
      simp only [↓reduceIte]
      exact Nat.add_le_add_left ih 1

theorem popList_add_popF_le_len {m : Nat → Bool} {s : State} (ha : Agree m s) :
    ∀ vs, (∀ v ∈ vs, v < 49) → popList m vs + popF s.st vs ≤ vs.length
  | [], _ => Nat.le_refl 0
  | v :: vs, hlt => by
    have hv := hlt v (List.Mem.head _)
    have ih := popList_add_popF_le_len ha vs (fun u hu => hlt u (List.Mem.tail _ hu))
    simp only [popList, popF, b2n, List.length_cons]
    cases hf : getF s.st v
    · cases m v <;> simp <;> omega
    · rw [ha.f_ok v hv hf]; simp; omega

theorem popList_eq_popT_imp_false {m : Nat → Bool} {s : State} (ha : Agree m s) :
    ∀ vs, (∀ v ∈ vs, v < 49) → popList m vs = popT s.st vs →
      ∀ v ∈ vs, getT s.st v = false → m v = false
  | [], _, _, _, hmem, _ => nomatch hmem
  | u :: vs, hlt, heq, v, hmem, htv => by
    have hu := hlt u (List.Mem.head _)
    have hrest := popT_le_popList ha vs (fun w hw => hlt w (List.Mem.tail _ hw))
    have hhead : b2n (getT s.st u) ≤ b2n (m u) := by
      simp only [b2n]
      cases htu : getT s.st u
      · cases m u <;> decide
      · rw [ha.t_ok u hu htu]; decide
    simp only [popList, popT] at heq
    have hh : b2n (m u) = b2n (getT s.st u) := by omega
    have hr : popList m vs = popT s.st vs := by omega
    cases hmem with
    | head =>
      rw [htv] at hh; simp only [b2n, Bool.false_eq_true, ↓reduceIte] at hh
      cases hmu : m u
      · rfl
      · rw [hmu] at hh; simp at hh
    | tail _ htl =>
      exact popList_eq_popT_imp_false ha vs (fun w hw => hlt w (List.Mem.tail _ hw)) hr v htl htv

theorem popList_add_popF_eq_len_imp_true {m : Nat → Bool} {s : State} (ha : Agree m s) :
    ∀ vs, (∀ v ∈ vs, v < 49) → popList m vs + popF s.st vs = vs.length →
      ∀ v ∈ vs, getF s.st v = false → m v = true
  | [], _, _, _, hmem, _ => nomatch hmem
  | u :: vs, hlt, heq, v, hmem, hfv => by
    have hu := hlt u (List.Mem.head _)
    have hrest := popList_add_popF_le_len ha vs (fun w hw => hlt w (List.Mem.tail _ hw))
    have hhead : b2n (m u) + b2n (getF s.st u) ≤ 1 := by
      simp only [b2n]
      cases hfu : getF s.st u
      · cases m u <;> decide
      · rw [ha.f_ok u hu hfu]; decide
    simp only [popList, popF, List.length_cons] at heq
    have hh : b2n (m u) + b2n (getF s.st u) = 1 := by omega
    have hr : popList m vs + popF s.st vs = vs.length := by omega
    cases hmem with
    | head =>
      rw [hfv] at hh; simp only [b2n, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hh
      cases hmu : m u
      · rw [hmu] at hh; simp at hh
      · rfl
    | tail _ htl =>
      exact popList_add_popF_eq_len_imp_true ha vs (fun w hw => hlt w (List.Mem.tail _ hw)) hr v htl hfv

theorem popLine_le_availL {m : Nat → Bool} {s : State} (ha : Agree m s) {L : Nat} (hL : L < 56) :
    popLine m L ≤ availL s.fc L := by
  unfold popLine availL
  rw [ha.fc_ok L hL]
  have hle := popList_add_popF_le_len ha (linePts L) (linePts_lt L hL)
  rw [linePts_len L hL] at hle
  omega

theorem popLine_le_min4 {m : Nat → Bool} {s : State} (hV : Valid m) (ha : Agree m s) {L : Nat} (hL : L < 56) :
    popLine m L ≤ min4 (availL s.fc L) := by
  have h1 := hV.line_ok L hL
  have h2 := popLine_le_availL ha hL
  unfold min4; split <;> omega

theorem popCls_le_clsCap {m : Nat → Bool} {s : State} (hV : Valid m) (ha : Agree m s) {cls : Nat} (hcls : cls < 8) :
    popCls m cls ≤ clsCap s.fc cls := by
  unfold popCls clsCap
  have h0 := popLine_le_min4 hV ha (show cls * 7 < 56 by omega)
  have h1 := popLine_le_min4 hV ha (show cls * 7 + 1 < 56 by omega)
  have h2 := popLine_le_min4 hV ha (show cls * 7 + 2 < 56 by omega)
  have h3 := popLine_le_min4 hV ha (show cls * 7 + 3 < 56 by omega)
  have h4 := popLine_le_min4 hV ha (show cls * 7 + 4 < 56 by omega)
  have h5 := popLine_le_min4 hV ha (show cls * 7 + 5 < 56 by omega)
  have h6 := popLine_le_min4 hV ha (show cls * 7 + 6 < 56 by omega)
  omega

-- Single-step propagation soundness theorems (used both in check_sound and top tree)
theorem agree_adj {m : Nat → Bool} {s : State} (hV : Valid m) (ha : Agree m s)
    {v : Nat} (hv : v < 49) (ht : ((s.st / pow4 v) % 2 == 1) = true) :
    Agree m (setFList s (adjList v)) := by
  have hmv : m v = true := ha.t_ok v hv ht
  exact agree_setFList (adjList v) s ha
    (fun u hu => ⟨adjList_lt v hv u hu, hV.adj_ok v hv u hu hmv⟩)

theorem agree_line {m : Nat → Bool} {s : State} (hV : Valid m) (ha : Agree m s)
    {L : Nat} (hL : L < 56) (hge : (s.tc / pow8 L) % 8 ≥ 4) :
    Agree m (setFNonTrue s (linePts L)) := by
  rw [ha.tc_ok L hL] at hge
  have hle1 := popT_le_popList ha (linePts L) (linePts_lt L hL)
  have hle2 := hV.line_ok L hL
  have heq : popList m (linePts L) = popT s.st (linePts L) := by unfold popLine at *; omega
  exact agree_setFNonTrue (linePts L) s ha (linePts_lt L hL)
    (popList_eq_popT_imp_false ha (linePts L) (linePts_lt L hL) heq)

theorem agree_core {m : Nat → Bool} {s : State} (hV : Valid m) (ha : Agree m s)
    {c : Nat} (hc : c < 2) (hge : popCore s.st (corePts c) ≥ 16) :
    Agree m (setFNonTrue s (corePts c)) := by
  rw [popCore_eq_popT] at hge
  have hle1 := popT_le_popList ha (corePts c) (corePts_lt c hc)
  have hlt := hV.core_ok c hc
  have heq : popList m (corePts c) = popT s.st (corePts c) := by omega
  exact agree_setFNonTrue (corePts c) s ha (corePts_lt c hc)
    (popList_eq_popT_imp_false ha (corePts c) (corePts_lt c hc) heq)

theorem agree_cls_line {m : Nat → Bool} {s : State} (ha : Agree m s)
    {L : Nat} (hL : L < 56) (heq : popLine m L = min4 (availL s.fc L)) :
    Agree m (if availL s.fc L ≤ 4 then setTNonFalse s (linePts L) else s) := by
  by_cases hav : availL s.fc L ≤ 4
  · simp only [hav, ↓reduceIte]
    unfold min4 at heq; simp only [hav, ↓reduceIte] at heq
    unfold popLine availL at heq
    rw [ha.fc_ok L hL] at heq
    have hpf := popF_le_len s.st (linePts L)
    rw [linePts_len L hL] at hpf
    have hsum : popList m (linePts L) + popF s.st (linePts L) = (linePts L).length := by
      rw [linePts_len L hL]; omega
    exact agree_setTNonFalse (linePts L) s ha (linePts_lt L hL)
      (popList_add_popF_eq_len_imp_true ha (linePts L) (linePts_lt L hL) hsum)
  · simp only [hav, ↓reduceIte]; exact ha

theorem setTNonFalse_fc_eq : ∀ vs s, (setTNonFalse s vs).fc = s.fc
  | [], _ => rfl
  | v :: vs, s => by
    unfold setTNonFalse
    rw [setTNonFalse_fc_eq vs]
    split
    · unfold setT; dsimp only; split <;> rfl
    · rfl

theorem agree_cls {m : Nat → Bool} {s : State} (hV : Valid m) (ha : Agree m s)
    {cls : Nat} (hcls : cls < 8) (hcap : (clsCap s.fc cls == 20) = true) :
    Agree m (applyCls s cls) := by
  have hcap' : clsCap s.fc cls = 20 := beq_iff_eq.mp hcap
  have hpop := hV.cls_ok cls hcls
  have h0 := popLine_le_min4 hV ha (show cls * 7 < 56 by omega)
  have h1 := popLine_le_min4 hV ha (show cls * 7 + 1 < 56 by omega)
  have h2 := popLine_le_min4 hV ha (show cls * 7 + 2 < 56 by omega)
  have h3 := popLine_le_min4 hV ha (show cls * 7 + 3 < 56 by omega)
  have h4 := popLine_le_min4 hV ha (show cls * 7 + 4 < 56 by omega)
  have h5 := popLine_le_min4 hV ha (show cls * 7 + 5 < 56 by omega)
  have h6 := popLine_le_min4 hV ha (show cls * 7 + 6 < 56 by omega)
  unfold popCls at hpop
  unfold clsCap at hcap'
  have he0 : popLine m (cls * 7) = min4 (availL s.fc (cls * 7)) := by omega
  have he1 : popLine m (cls * 7 + 1) = min4 (availL s.fc (cls * 7 + 1)) := by omega
  have he2 : popLine m (cls * 7 + 2) = min4 (availL s.fc (cls * 7 + 2)) := by omega
  have he3 : popLine m (cls * 7 + 3) = min4 (availL s.fc (cls * 7 + 3)) := by omega
  have he4 : popLine m (cls * 7 + 4) = min4 (availL s.fc (cls * 7 + 4)) := by omega
  have he5 : popLine m (cls * 7 + 5) = min4 (availL s.fc (cls * 7 + 5)) := by omega
  have he6 : popLine m (cls * 7 + 6) = min4 (availL s.fc (cls * 7 + 6)) := by omega
  have step_fc (s' : State) (L : Nat) :
      (if availL s'.fc L ≤ 4 then setTNonFalse s' (linePts L) else s').fc = s'.fc := by
    split
    · exact setTNonFalse_fc_eq _ _
    · rfl
  unfold applyCls
  dsimp only []
  let f : State → Nat → State := fun s' L => if availL s'.fc L ≤ 4 then setTNonFalse s' (linePts L) else s'
  change Agree m (f (f (f (f (f (f (f s (cls * 7)) (cls * 7 + 1)) (cls * 7 + 2)) (cls * 7 + 3)) (cls * 7 + 4)) (cls * 7 + 5)) (cls * 7 + 6))
  have hfc0 : (f s (cls * 7)).fc = s.fc := step_fc s _
  have ha0 : Agree m (f s (cls * 7)) := agree_cls_line ha (by omega) he0
  have hfc1 : (f (f s (cls * 7)) (cls * 7 + 1)).fc = s.fc := by rw [step_fc, hfc0]
  have ha1 : Agree m (f (f s (cls * 7)) (cls * 7 + 1)) := agree_cls_line ha0 (by omega) (by rwa [hfc0])
  have hfc2 : (f (f (f s (cls * 7)) (cls * 7 + 1)) (cls * 7 + 2)).fc = s.fc := by rw [step_fc, hfc1]
  have ha2 : Agree m (f (f (f s (cls * 7)) (cls * 7 + 1)) (cls * 7 + 2)) := agree_cls_line ha1 (by omega) (by rwa [hfc1])
  have hfc3 : (f (f (f (f s (cls * 7)) (cls * 7 + 1)) (cls * 7 + 2)) (cls * 7 + 3)).fc = s.fc := by rw [step_fc, hfc2]
  have ha3 : Agree m (f (f (f (f s (cls * 7)) (cls * 7 + 1)) (cls * 7 + 2)) (cls * 7 + 3)) := agree_cls_line ha2 (by omega) (by rwa [hfc2])
  have hfc4 : (f (f (f (f (f s (cls * 7)) (cls * 7 + 1)) (cls * 7 + 2)) (cls * 7 + 3)) (cls * 7 + 4)).fc = s.fc := by rw [step_fc, hfc3]
  have ha4 : Agree m (f (f (f (f (f s (cls * 7)) (cls * 7 + 1)) (cls * 7 + 2)) (cls * 7 + 3)) (cls * 7 + 4)) := agree_cls_line ha3 (by omega) (by rwa [hfc3])
  have hfc5 : (f (f (f (f (f (f s (cls * 7)) (cls * 7 + 1)) (cls * 7 + 2)) (cls * 7 + 3)) (cls * 7 + 4)) (cls * 7 + 5)).fc = s.fc := by rw [step_fc, hfc4]
  have ha5 : Agree m (f (f (f (f (f (f s (cls * 7)) (cls * 7 + 1)) (cls * 7 + 2)) (cls * 7 + 3)) (cls * 7 + 4)) (cls * 7 + 5)) := agree_cls_line ha4 (by omega) (by rwa [hfc4])
  exact agree_cls_line ha5 (by omega) (by rwa [hfc5])

-- Stream checker
structure Cursor where
  cur : Nat
  k : Nat
  ws : List Nat

def nextOp (c : Cursor) : Option (Nat × Nat × Cursor) :=
  if c.k > 0 then
    some (c.cur % 16, (c.cur / 16) % 64, ⟨c.cur / 1024, c.k - 1, c.ws⟩)
  else
    match c.ws with
    | [] => none
    | w :: ws => some (w % 16, (w / 16) % 64, ⟨w / 1024, 5, ws⟩)

def check : Nat → Cursor → State → Option Cursor
  | 0, _, _ => none
  | fuel + 1, c, s =>
    match nextOp c with
    | none => none
    | some (op, arg, c1) =>
      if op == 1 then
        if arg < 49 && (s.st / pow4 arg) % 2 == 1 then
          check fuel c1 (setFList s (adjList arg))
        else none
      else if op == 4 then
        if arg < 8 && clsCap s.fc arg == 20 then
          check fuel c1 (applyCls s arg)
        else none
      else if op == 0 then
        if arg < 49 then
          match check fuel c1 (setT s arg) with
          | none => none
          | some c2 => check fuel c2 (setF s arg)
        else none
      else if op == 5 then
        if arg < 49 && (s.st / pow4 arg) % 4 == 3 then some c1 else none
      else if op == 2 then
        if arg < 56 && (s.tc / pow8 arg) % 8 ≥ 4 then
          check fuel c1 (setFNonTrue s (linePts arg))
        else none
      else if op == 9 then
        if arg < 8 && clsCap s.fc arg < 20 then some c1 else none
      else if op == 7 then
        if arg < 56 && (s.tc / pow8 arg) % 8 ≥ 5 then some c1 else none
      else if op == 3 then
        if arg < 2 && popCore s.st (corePts arg) ≥ 16 then
          check fuel c1 (setFNonTrue s (corePts arg))
        else none
      else if op == 8 then
        if arg < 2 && popCore s.st (corePts arg) ≥ 17 then some c1 else none
      else none

theorem check_sound (fuel : Nat) :
    ∀ c s c', check fuel c s = some c' →
      ∀ m, Valid m → Agree m s → False := by
  induction fuel with
  | zero => intro c s c' h; simp [check] at h
  | succ fuel ih =>
    intro c s c' hcheck m hV ha
    unfold check at hcheck
    cases hnext : nextOp c with
    | none => rw [hnext] at hcheck; cases hcheck
    | some p =>
      rcases p with ⟨op, arg, c1⟩
      rw [hnext] at hcheck
      simp only [] at hcheck
      split at hcheck
      · split at hcheck
        · rename_i _ hcond
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          exact ih c1 _ c' hcheck m hV (agree_adj hV ha hcond.1 hcond.2)
        · cases hcheck
      · split at hcheck
        · split at hcheck
          · rename_i _ _ hcond
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
            exact ih c1 _ c' hcheck m hV (agree_cls hV ha hcond.1 hcond.2)
          · cases hcheck
        · split at hcheck
          · split at hcheck
            · rename_i _ _ _ harg
              cases hleft : check fuel c1 (setT s arg) with
              | none => rw [hleft] at hcheck; cases hcheck
              | some c2 =>
                rw [hleft] at hcheck
                cases hmv : m arg
                · exact ih c2 _ c' hcheck m hV (agree_setF ha harg hmv)
                · exact ih c1 _ c2 hleft m hV (agree_setT ha harg hmv)
            · cases hcheck
          · split at hcheck
            · split at hcheck
              · rename_i _ _ _ _ hcond
                simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
                have hgt : getT s.st arg = true := by unfold getT; simp only [beq_iff_eq]; omega
                have hgf : getF s.st arg = true := by unfold getF; simp only [decide_eq_true_eq]; omega
                have ht := ha.t_ok arg hcond.1 hgt
                have hf := ha.f_ok arg hcond.1 hgf
                rw [ht] at hf; cases hf
              · cases hcheck
            · split at hcheck
              · split at hcheck
                · rename_i _ _ _ _ _ hcond
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
                  exact ih c1 _ c' hcheck m hV (agree_line hV ha hcond.1 hcond.2)
                · cases hcheck
              · split at hcheck
                · split at hcheck
                  · rename_i _ _ _ _ _ _ hcond
                    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
                    have hle := popCls_le_clsCap hV ha hcond.1
                    have hge := hV.cls_ok arg hcond.1
                    omega
                  · cases hcheck
                · split at hcheck
                  · split at hcheck
                    · rename_i _ _ _ _ _ _ _ hcond
                      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
                      have hge := hcond.2
                      rw [ha.tc_ok arg hcond.1] at hge
                      have hle1 := popT_le_popList ha (linePts arg) (linePts_lt arg hcond.1)
                      have hle2 := hV.line_ok arg hcond.1
                      unfold popLine at *; omega
                    · cases hcheck
                  · split at hcheck
                    · split at hcheck
                      · rename_i _ _ _ _ _ _ _ _ hcond
                        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
                        exact ih c1 _ c' hcheck m hV (agree_core hV ha hcond.1 hcond.2)
                      · cases hcheck
                    · split at hcheck
                      · split at hcheck
                        · rename_i _ _ _ _ _ _ _ _ _ hcond
                          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
                          have hge := hcond.2
                          rw [popCore_eq_popT] at hge
                          have hle1 := popT_le_popList ha (corePts arg) (corePts_lt arg hcond.1)
                          have hlt := hV.core_ok arg hcond.1
                          omega
                        · cases hcheck
                      · cases hcheck

theorem refute_of_check {fuel : Nat} {c : Cursor} {s : State}
    (hc : (check fuel c s).isSome = true) {m : Nat → Bool} (hV : Valid m) (ha : Agree m s) : False := by
  cases h : check fuel c s with
  | none => rw [h] at hc; cases hc
  | some c' => exact check_sound fuel c s c' h m hV ha

-- BitVec bridge lemmas
theorem bv7_toNat (x0 x1 x2 x3 x4 x5 x6 : Bool) :
    (((BitVec.ofBool x0 |>.zeroExtend 6) +
     ((BitVec.ofBool x1 |>.zeroExtend 6) +
     ((BitVec.ofBool x2 |>.zeroExtend 6) +
     ((BitVec.ofBool x3 |>.zeroExtend 6) +
     ((BitVec.ofBool x4 |>.zeroExtend 6) +
     ((BitVec.ofBool x5 |>.zeroExtend 6) +
      (BitVec.ofBool x6 |>.zeroExtend 6))))))) : BitVec 6).toNat =
    b2n x0 + b2n x1 + b2n x2 + b2n x3 + b2n x4 + b2n x5 + b2n x6 := by
  cases x0 <;> cases x1 <;> cases x2 <;> cases x3 <;> cases x4 <;> cases x5 <;> cases x6 <;> decide

theorem bv7_le {x0 x1 x2 x3 x4 x5 x6 : Bool}
    (h : (((BitVec.ofBool x0 |>.zeroExtend 6) +
          ((BitVec.ofBool x1 |>.zeroExtend 6) +
          ((BitVec.ofBool x2 |>.zeroExtend 6) +
          ((BitVec.ofBool x3 |>.zeroExtend 6) +
          ((BitVec.ofBool x4 |>.zeroExtend 6) +
          ((BitVec.ofBool x5 |>.zeroExtend 6) +
           (BitVec.ofBool x6 |>.zeroExtend 6))))))) : BitVec 6) ≤ 4) :
    b2n x0 + (b2n x1 + (b2n x2 + (b2n x3 + (b2n x4 + (b2n x5 + b2n x6))))) ≤ 4 := by
  have h1 : (((BitVec.ofBool x0 |>.zeroExtend 6) +
          ((BitVec.ofBool x1 |>.zeroExtend 6) +
          ((BitVec.ofBool x2 |>.zeroExtend 6) +
          ((BitVec.ofBool x3 |>.zeroExtend 6) +
          ((BitVec.ofBool x4 |>.zeroExtend 6) +
          ((BitVec.ofBool x5 |>.zeroExtend 6) +
           (BitVec.ofBool x6 |>.zeroExtend 6))))))) : BitVec 6).toNat ≤ (4 : BitVec 6).toNat := h
  rw [bv7_toNat] at h1
  have h4 : (4 : BitVec 6).toNat = 4 := rfl
  omega

theorem bv7sum_ge {c0 c1 c2 c3 c4 c5 c6 : BitVec 6}
    (h0 : c0.toNat ≤ 7) (h1 : c1.toNat ≤ 7) (h2 : c2.toNat ≤ 7) (h3 : c3.toNat ≤ 7)
    (h4 : c4.toNat ≤ 7) (h5 : c5.toNat ≤ 7) (h6 : c6.toNat ≤ 7)
    (htot : (20 : BitVec 6) ≤ c0 + (c1 + (c2 + (c3 + (c4 + (c5 + c6)))))) :
    20 ≤ c0.toNat + c1.toNat + c2.toNat + c3.toNat + c4.toNat + c5.toNat + c6.toNat := by
  have hle : (20 : BitVec 6).toNat ≤ (c0 + (c1 + (c2 + (c3 + (c4 + (c5 + c6)))))).toNat := htot
  simp only [BitVec.toNat_add] at hle
  have h20 : (20 : BitVec 6).toNat = 20 := rfl
  omega

theorem b2n_le_one (b : Bool) : b2n b ≤ 1 := by
  cases b <;> decide

def sumB : List Bool → Nat
  | [] => 0
  | b :: bs => b2n b + sumB bs

def allAnd : List Bool → Bool
  | [] => true
  | b :: bs => b && allAnd bs

theorem sumB_le_len : ∀ bs : List Bool, sumB bs ≤ bs.length
  | [] => Nat.le_refl 0
  | b :: bs => by
    have h1 := b2n_le_one b
    have h2 := sumB_le_len bs
    simp only [sumB, List.length_cons]
    omega

theorem sumB_lt_of_not_allAnd : ∀ bs : List Bool, (!allAnd bs) = true → sumB bs < bs.length
  | [], h => by simp [allAnd] at h
  | b :: bs, h => by
    simp only [allAnd] at h
    cases b
    · have h2 := sumB_le_len bs
      simp only [sumB, b2n, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, List.length_cons]
      omega
    · simp only [Bool.true_and] at h
      have ih := sumB_lt_of_not_allAnd bs h
      simp only [sumB, b2n, ↓reduceIte, List.length_cons]
      omega

theorem core17_lt {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 : Bool}
    (h : (!(x0 && (x1 && (x2 && (x3 && (x4 && (x5 && (x6 && (x7 && (x8 && (x9 && (x10 && (x11 && (x12 && (x13 && (x14 && (x15 && x16))))))))))))))))) = true) :
    b2n x0 + (b2n x1 + (b2n x2 + (b2n x3 + (b2n x4 + (b2n x5 + (b2n x6 + (b2n x7 +
    (b2n x8 + (b2n x9 + (b2n x10 + (b2n x11 + (b2n x12 + (b2n x13 + (b2n x14 +
    (b2n x15 + b2n x16))))))))))))))) < 17 := by
  have h' : (!allAnd [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16]) = true := by
    simpa only [allAnd, Bool.and_true] using h
  simpa only [sumB, Nat.add_zero, List.length_cons, List.length_nil] using
    sumB_lt_of_not_allAnd [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16] h'

theorem linePts_0 : linePts 0 = [0, 1, 2, 3, 4, 5, 6] := rfl
theorem linePts_1 : linePts 1 = [7, 8, 9, 10, 11, 12, 13] := rfl
theorem linePts_2 : linePts 2 = [14, 15, 16, 17, 18, 19, 20] := rfl
theorem linePts_3 : linePts 3 = [21, 22, 23, 24, 25, 26, 27] := rfl
theorem linePts_4 : linePts 4 = [28, 29, 30, 31, 32, 33, 34] := rfl
theorem linePts_5 : linePts 5 = [35, 36, 37, 38, 39, 40, 41] := rfl
theorem linePts_6 : linePts 6 = [42, 43, 44, 45, 46, 47, 48] := rfl
theorem linePts_7 : linePts 7 = [0, 7, 14, 21, 28, 35, 42] := rfl
theorem linePts_8 : linePts 8 = [1, 8, 15, 22, 29, 36, 43] := rfl
theorem linePts_9 : linePts 9 = [2, 9, 16, 23, 30, 37, 44] := rfl
theorem linePts_10 : linePts 10 = [3, 10, 17, 24, 31, 38, 45] := rfl
theorem linePts_11 : linePts 11 = [4, 11, 18, 25, 32, 39, 46] := rfl
theorem linePts_12 : linePts 12 = [5, 12, 19, 26, 33, 40, 47] := rfl
theorem linePts_13 : linePts 13 = [6, 13, 20, 27, 34, 41, 48] := rfl
theorem linePts_14 : linePts 14 = [0, 13, 19, 25, 31, 37, 43] := rfl
theorem linePts_15 : linePts 15 = [1, 7, 20, 26, 32, 38, 44] := rfl
theorem linePts_16 : linePts 16 = [2, 8, 14, 27, 33, 39, 45] := rfl
theorem linePts_17 : linePts 17 = [3, 9, 15, 21, 34, 40, 46] := rfl
theorem linePts_18 : linePts 18 = [4, 10, 16, 22, 28, 41, 47] := rfl
theorem linePts_19 : linePts 19 = [5, 11, 17, 23, 29, 35, 48] := rfl
theorem linePts_20 : linePts 20 = [6, 12, 18, 24, 30, 36, 42] := rfl
theorem linePts_21 : linePts 21 = [0, 12, 17, 22, 34, 39, 44] := rfl
theorem linePts_22 : linePts 22 = [1, 13, 18, 23, 28, 40, 45] := rfl
theorem linePts_23 : linePts 23 = [2, 7, 19, 24, 29, 41, 46] := rfl
theorem linePts_24 : linePts 24 = [3, 8, 20, 25, 30, 35, 47] := rfl
theorem linePts_25 : linePts 25 = [4, 9, 14, 26, 31, 36, 48] := rfl
theorem linePts_26 : linePts 26 = [5, 10, 15, 27, 32, 37, 42] := rfl
theorem linePts_27 : linePts 27 = [6, 11, 16, 21, 33, 38, 43] := rfl
theorem linePts_28 : linePts 28 = [0, 11, 15, 26, 30, 41, 45] := rfl
theorem linePts_29 : linePts 29 = [1, 12, 16, 27, 31, 35, 46] := rfl
theorem linePts_30 : linePts 30 = [2, 13, 17, 21, 32, 36, 47] := rfl
theorem linePts_31 : linePts 31 = [3, 7, 18, 22, 33, 37, 48] := rfl
theorem linePts_32 : linePts 32 = [4, 8, 19, 23, 34, 38, 42] := rfl
theorem linePts_33 : linePts 33 = [5, 9, 20, 24, 28, 39, 43] := rfl
theorem linePts_34 : linePts 34 = [6, 10, 14, 25, 29, 40, 44] := rfl
theorem linePts_35 : linePts 35 = [0, 10, 20, 23, 33, 36, 46] := rfl
theorem linePts_36 : linePts 36 = [1, 11, 14, 24, 34, 37, 47] := rfl
theorem linePts_37 : linePts 37 = [2, 12, 15, 25, 28, 38, 48] := rfl
theorem linePts_38 : linePts 38 = [3, 13, 16, 26, 29, 39, 42] := rfl
theorem linePts_39 : linePts 39 = [4, 7, 17, 27, 30, 40, 43] := rfl
theorem linePts_40 : linePts 40 = [5, 8, 18, 21, 31, 41, 44] := rfl
theorem linePts_41 : linePts 41 = [6, 9, 19, 22, 32, 35, 45] := rfl
theorem linePts_42 : linePts 42 = [0, 9, 18, 27, 29, 38, 47] := rfl
theorem linePts_43 : linePts 43 = [1, 10, 19, 21, 30, 39, 48] := rfl
theorem linePts_44 : linePts 44 = [2, 11, 20, 22, 31, 40, 42] := rfl
theorem linePts_45 : linePts 45 = [3, 12, 14, 23, 32, 41, 43] := rfl
theorem linePts_46 : linePts 46 = [4, 13, 15, 24, 33, 35, 44] := rfl
theorem linePts_47 : linePts 47 = [5, 7, 16, 25, 34, 36, 45] := rfl
theorem linePts_48 : linePts 48 = [6, 8, 17, 26, 28, 37, 46] := rfl
theorem linePts_49 : linePts 49 = [0, 8, 16, 24, 32, 40, 48] := rfl
theorem linePts_50 : linePts 50 = [1, 9, 17, 25, 33, 41, 42] := rfl
theorem linePts_51 : linePts 51 = [2, 10, 18, 26, 34, 35, 43] := rfl
theorem linePts_52 : linePts 52 = [3, 11, 19, 27, 28, 36, 44] := rfl
theorem linePts_53 : linePts 53 = [4, 12, 20, 21, 29, 37, 45] := rfl
theorem linePts_54 : linePts 54 = [5, 13, 14, 22, 30, 38, 46] := rfl
theorem linePts_55 : linePts 55 = [6, 7, 15, 23, 31, 39, 47] := rfl

theorem popCls_eq_col (m : Nat → Bool) (cls : Nat) (hcls : cls < 8) : popCls m cls = popCls m 1 :=
  match cls, hcls with
  | 0, _ => by
      change popLine m 0 + popLine m 1 + popLine m 2 + popLine m 3 + popLine m 4 + popLine m 5 + popLine m 6 = popLine m 7 + popLine m 8 + popLine m 9 + popLine m 10 + popLine m 11 + popLine m 12 + popLine m 13
      unfold popLine
      simp only [linePts_0, linePts_1, linePts_2, linePts_3, linePts_4, linePts_5, linePts_6, linePts_7, linePts_8, linePts_9, linePts_10, linePts_11, linePts_12, linePts_13, popList, Nat.add_zero]
      omega
  | 1, _ => rfl
  | 2, _ => by
      change popLine m 14 + popLine m 15 + popLine m 16 + popLine m 17 + popLine m 18 + popLine m 19 + popLine m 20 = popLine m 7 + popLine m 8 + popLine m 9 + popLine m 10 + popLine m 11 + popLine m 12 + popLine m 13
      unfold popLine
      simp only [linePts_14, linePts_15, linePts_16, linePts_17, linePts_18, linePts_19, linePts_20, linePts_7, linePts_8, linePts_9, linePts_10, linePts_11, linePts_12, linePts_13, popList, Nat.add_zero]
      omega
  | 3, _ => by
      change popLine m 21 + popLine m 22 + popLine m 23 + popLine m 24 + popLine m 25 + popLine m 26 + popLine m 27 = popLine m 7 + popLine m 8 + popLine m 9 + popLine m 10 + popLine m 11 + popLine m 12 + popLine m 13
      unfold popLine
      simp only [linePts_21, linePts_22, linePts_23, linePts_24, linePts_25, linePts_26, linePts_27, linePts_7, linePts_8, linePts_9, linePts_10, linePts_11, linePts_12, linePts_13, popList, Nat.add_zero]
      omega
  | 4, _ => by
      change popLine m 28 + popLine m 29 + popLine m 30 + popLine m 31 + popLine m 32 + popLine m 33 + popLine m 34 = popLine m 7 + popLine m 8 + popLine m 9 + popLine m 10 + popLine m 11 + popLine m 12 + popLine m 13
      unfold popLine
      simp only [linePts_28, linePts_29, linePts_30, linePts_31, linePts_32, linePts_33, linePts_34, linePts_7, linePts_8, linePts_9, linePts_10, linePts_11, linePts_12, linePts_13, popList, Nat.add_zero]
      omega
  | 5, _ => by
      change popLine m 35 + popLine m 36 + popLine m 37 + popLine m 38 + popLine m 39 + popLine m 40 + popLine m 41 = popLine m 7 + popLine m 8 + popLine m 9 + popLine m 10 + popLine m 11 + popLine m 12 + popLine m 13
      unfold popLine
      simp only [linePts_35, linePts_36, linePts_37, linePts_38, linePts_39, linePts_40, linePts_41, linePts_7, linePts_8, linePts_9, linePts_10, linePts_11, linePts_12, linePts_13, popList, Nat.add_zero]
      omega
  | 6, _ => by
      change popLine m 42 + popLine m 43 + popLine m 44 + popLine m 45 + popLine m 46 + popLine m 47 + popLine m 48 = popLine m 7 + popLine m 8 + popLine m 9 + popLine m 10 + popLine m 11 + popLine m 12 + popLine m 13
      unfold popLine
      simp only [linePts_42, linePts_43, linePts_44, linePts_45, linePts_46, linePts_47, linePts_48, linePts_7, linePts_8, linePts_9, linePts_10, linePts_11, linePts_12, linePts_13, popList, Nat.add_zero]
      omega
  | 7, _ => by
      change popLine m 49 + popLine m 50 + popLine m 51 + popLine m 52 + popLine m 53 + popLine m 54 + popLine m 55 = popLine m 7 + popLine m 8 + popLine m 9 + popLine m 10 + popLine m 11 + popLine m 12 + popLine m 13
      unfold popLine
      simp only [linePts_49, linePts_50, linePts_51, linePts_52, linePts_53, linePts_54, linePts_55, linePts_7, linePts_8, linePts_9, linePts_10, linePts_11, linePts_12, linePts_13, popList, Nat.add_zero]
      omega

theorem empty_agree (m : Nat → Bool) : Agree m ⟨0, 0, 0⟩ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v _ h; simp [getT] at h
  · intro v _ h; simp [getF] at h
  · intro L hL; revert L hL; decide
  · intro L hL; revert L hL; decide

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def subWords_0 : List Nat := [
  579312370389926065, 632106366848697824, 630514258088265361, 325597317897273905, 325424811340158385, 523127052158064049, 722160767558750673, 5050589492038369, 309307620665492817, 271606001010098185,
  289378959124107284, 23104468674450053, 522983360298636529, 451768458809639377, 451750901016920565, 162394827262494145, 379797765720638720, 834715198785889284, 451543524007022644, 163414333140293057,
  559995824571122912, 77147664337145865, 632246146975532257, 558457041267704836, 722195779981201905, 451768458809638921, 4768839862593169, 510403317827507457, 504413845571486836, 433894572554633665,
  4962543329575940, 451490468124448145, 4768839862731285, 289483841558807572, 5230635706765957, 162835061426865172, 600545933793480849, 795608247424058388, 433859596286935049, 361626132112900837,
  4716012089263457, 10452577503544673, 22555691038507152, 361471600229712948, 361471066735265121, 433824429384271201, 22522406151800305, 542086120549717313, 451909570835711168, 252359918809056817,
  23157159084691681, 636380858961941761, 559576927967577280, 361435870598284801, 450370771543786865, 289638443868246417, 252360481498711092, 270925473206292705, 59133231367229681, 415810031008908372,
  270428390049677845, 632212040740507889, 632193901919617033, 288478006795749953, 600510443189995808, 94615798774059076, 654500862732076132, 4751230413030640, 288240463437628913, 23104434066166017,
  578133114343507028, 560117621319058961, 252211511648552020, 22555691038425313, 361541504198886516, 5142760642335301, 289449259215966228, 270428389554668929, 632212040740507889, 559576927967389313,
  451925677564249601, 95140191988319236, 4751230854464612, 325477437025846356, 253573924515988101, 309201929976136708, 325701742359740425, 4705378803106820, 10856872573142513, 722319234857157636,
  361765868705939465, 10329380779181060, 415862064213688544, 451543575613722628, 415514812920943125, 5090035590238741, 559576848797271537, 558456441130206721, 453316963130757617, 636380842181394441,
  4821667961602192, 94580614401970196, 23227493536830785, 506022053175432513, 163414505106654672, 271399091044581408, 94650397873128005, 361471083360654657, 95249937726493253, 162165115964691777,
  668117571681667217, 469941170502565897, 469941169621125298, 469941169620699729, 450370771578178129, 666749504422171025, 36703108160574033, 690494660581409936, 669454681333023780, 654413035464560649,
  794921207543088624, 672409841787998217, 36245556573832512, 686307703139746960, 453281984917082519, 722405739407151113, 40691980687343648, 5142674693231857, 4514253848773873, 594485614763820257,
  270261316542829073, 253573925487804657, 23192309147406340, 469818110851187780, 10803338976170469, 325424897323058320, 288265570374714849, 654500862143792416, 5142760625573892, 76600781021938756,
  200450402603865377, 524054254257737732, 217321103243576800, 217321309603419361, 415461808678737185, 112612136760410645, 636416280664528097, 708737895129875556, 217356132845897232, 11067721208071409,
  704322101682783376, 253573975836613890, 113229065749549314, 253437468878673185, 253574428151009845, 36720923487012128, 361541672468890768, 451614098825728613, 650085306225141313, 325544627154518423,
  270251171865216401, 4786449145807089, 130614818751123481, 559890288517682465, 559890288765571081, 360834960549445641, 164787347933696321, 22677581975267010, 650050207702635745, 415704611505055329,
  162711795599509057, 10417014988374161, 112595012911629412, 744484859989525729, 434915381678229040, 361661281839759369, 270251403841307237, 5177944964080881, 690529608211432468, 451034308271951876,
  271606002166534545, 200763437231378441, 200728218482774025, 36294037255454729, 162821713053353216, 41241892062531729, 685239269828728097, 489222735139967585, 654500794075840521, 4856886759522336,
  5195726095767025, 5142760559023425, 289361294258672961, 686341556555728161, 489222735140209668, 559837240970838025, 360447554028772881, 4768840015003984, 77182693691413761, 415532439349301873,
  77288229644014193, 704093234591810929, 163330963278991364, 522911718542263665, 22836066840543697, 36476832338642113, 451768678728533184, 253573924273080737, 289378270612296082, 469941441503695493,
  451768678728344754, 684557470796580257, 726488104798716513, 289603756390499728, 4751230412817029, 726488019373392932, 672409639422493700, 830440672313443808, 668117145923076279, 596182425750177409,
  162165566802530308, 217321313513001105, 558663113298760929, 452771346961203697, 252237456337817604, 10451065376229601, 577834115984262212, 163413851165524581, 40577481339798752, 253402955826434116,
  541088605470265941, 830511247581516257, 41185042706925858, 163413850733036644, 217509798338659364, 5230635690004484, 40537504689000484, 722406147881669825, 668099587727310880, 217338274910488658,
  216759252617794277, 668187940724183233, 452859393336157362, 469522909892743188, 325424665464505873, 686341743453898129, 469888664797906112, 40780027590755857, 36470131187418513, 76601365938328146,
  721109651307500801, 451874029055394433, 217509815101572689, 744484860073329700, 271381701794661568, 10786400766494097, 76601414139494432, 614144744930973025, 614179929336063154, 541822876703539383,
  253573779494603297, 397464916371587104, 23122009089135141, 744484842893460516, 540943727100937236, 253539706679476705, 253539706864206389, 686078767588934197, 163413826369980017, 217509823256003604,
  130626383991013616, 690494526313829665, 23139498229518340, 672744196419458369, 217338953379366416, 578149612432967153, 23153035028087828, 636416060661317689, 253455061245689888, 23139498195964469,
  649192657516692548, 560030771676594753, 217509823040325217, 288939837124478176, 690494423234012417, 289568503954146324, 77108184159453829, 22677582567933073, 216207976688798337, 289378873224810689,
  672409841804792453, 22959144013333696, 289638009409897588, 452649680033252372, 22765628922298377, 22836066911552548, 564516796671345780, 801220257968981012, 309201998678754324, 795590655271260169,
  685094133720121353, 649174996527157857, 36245556573524545, 22522638010303632, 744484893761361137, 76571674846397508, 594485631994004625, 253486981879267857, 163330839043151201, 22677581975444705,
  253539757819745505, 648735105895911989, 685168609224315457, 162786236771144289, 217510395153240209, 23245034115794144, 559067819477193969, 452859393790771697, 325702528271487060, 36597692667937860,
  415739644829910160, 415739644610806293, 5090035805196821, 36699052994577665, 46604141681853584, 253402887409206340, 216829432299590229, 289621365971189953, 36038729702852001, 600510749290513648,
  415532405107295348, 252212388090643969, 289396117500625121, 95017751027238241, 289466318092239972, 600510749438153349, 36650297078597136, 162751086644675824, 325495062921479424, 636416146513892705,
  270798186821714980, 613111049546141937, 216794282337538593, 252360515740799169, 289638443868262625, 41241891995427860, 216208586639463681, 577904687258276033, 452859393336157362, 325667652537418772,
  325667889162149377, 325667889162149377, 36699052627953153, 289621499957150912, 252359919094204961, 57017753781965025, 309096084516376585, 289621499956962818, 271589271970253345, 216183230395090177,
  271605794935636161, 290678577875649540, 40554391443603465, 325424676975711585, 740421611476226693, 5209073785718962, 270243470299890929, 22522672403480817, 397570231943861601, 36650297061282341,
  618507197940499712, 5107610663538692, 270463608869356564, 200447946113716465, 22800847654125577, 726523237450159457, 726488036553262100, 270943013621204224, 22836066385953009, 200465538068551009,
  40554976733319177, 325701887079355681, 614179503565276180, 726523220252959922, 692866535428
]

private theorem sub_0 : (check 26 ⟨0, 0, subWords_0⟩ ⟨159268723179309706026988693893, 47591956568202716218923171398669299472341147844635, 58657252260024019806889756024619247403968851083339⟩).isSome = true := by
  decide +kernel

private theorem ref_0 {m : Nat → Bool} (hV : Valid m) (ha : Agree m ⟨159268723179309706026988693893, 47591956568202716218923171398669299472341147844635, 58657252260024019806889756024619247403968851083339⟩) : False :=
  refute_of_check sub_0 hV ha
private def subWords_1 : List Nat := [
  524054182367707441, 451490674484151776, 271589358011826677, 451490433731122577, 834504109749965301, 58794425941984992, 270259409846011121, 59168295298830577, 289378873224843348, 578133114053984901,
  577591481246688833, 163413826502985265, 253455577916884020, 162940717433848373, 94585746803098848, 654412918443988369, 271606384520561732, 10857180720251908, 650261623105537424, 433718944597164041,
  253573975970928049, 76601314482914340, 433718945037681748, 654501030771807665, 559576910771488480, 252930850219935233, 94580266441523425, 451838896125760913, 650208829367653793, 270925438681884289,
  722319217660006641, 559576927967389330, 4944933296866817, 253419993860461793, 10575157195621761, 325701904461168832, 130609411420934148, 325512672265704769, 57000247629533829, 722178342447566857,
  450925697473455154, 4663183937077649, 487519230750332065, 217355861330904625, 46321480574223077, 23245034216391840, 162856622745505828, 216688918300496017, 288406557035823297, 325407090157848833,
  726488035881342385, 325650094711145508, 540948091471172229, 834468856789615073, 740333529753355424, 631318893184427394, 270393170965185073, 95285087607754993, 487832457720530036, 722266014793286101,
  271605933380017889, 130627072292933652, 487098255139280161, 162174977075876273, 469870801035886737, 469870800877012609, 5314730264249985, 10347110538315089, 379432925676109984, 289637991762757025,
  744731559433637892, 130644681843573780, 722160698490754337, 469870800876538513, 522858890643785345, 22677582446559697, 181446465402700961, 217355878692783140, 23082597967185121, 289378473724810385,
  58569096002376993, 181292031078552721, 542086416584168165, 360909435889190080, 834468891001751873, 636380993213040000, 685955790649050256, 181309488904833681, 22677582480147173, 216349975961142433,
  41171471711831264, 636380876158604529, 632246267083424788, 180958896087778448, 4933819237929121, 505533715243046081, 216183487019484769, 163414509033132225, 690494440414020768, 830493672810677252,
  524054322943660041, 433476207188084192, 650261077104788197, 22677581951911649, 181445817298879745, 216182989406864404, 636380944877490369, 685168609126797316, 5314215800754785, 94735176568455193,
  22695191984243953, 271469442982200436, 4663184205775429, 289378271195546676, 650014786500166277, 163413826722317953, 957052666332300340, 957052649152204809, 162747014408798217, 361766423813509265,
  270427256915043714, 40647935632888049, 487832525918950833, 217510446760006133, 325424660312474660, 271501346029011557, 271501345793901125, 4680792950325829, 650120339687457828, 577099827368699538,
  271554174076371457, 163413826034337201, 559890051468869856, 271434929358852135, 217338884592899329, 325650094203503333, 325650094237090437, 631213443395916421, 94735176753185329, 270226168091165937,
  690494474807169265, 684557247909905492, 10855943383306849, 722178187680957584, 22783238304966370, 325701939110528289, 10452165892424788, 722178019624813588, 325407073278036018, 271027108511663425,
  162140016142749937, 379746066390843537, 58557380524836337, 162839081935017281, 289637923086909585, 325702390933131268, 510403537927163913, 10838540545360900, 559943099468743936, 324435105368394305,
  654500879356956961, 10575722906469412, 23188254196302900, 648563448482284801, 270427776741315137, 40537070913093873, 564552252195804497, 325425348329099268, 709495564046981
]

private theorem sub_1 : (check 25 ⟨0, 0, subWords_1⟩ ⟨159268723179309706301870795141, 47591956563449396581556964981178221615519820152915, 58748596117801719434531077161169632773283469328467⟩).isSome = true := by
  decide +kernel

private theorem ref_1 {m : Nat → Bool} (hV : Valid m) (ha : Agree m ⟨159268723179309706301870795141, 47591956563449396581556964981178221615519820152915, 58748596117801719434531077161169632773283469328467⟩) : False :=
  refute_of_check sub_1 hV ha
private def subWords_2 : List Nat := [
  542086173247963505, 253455229822420464, 181274524875642097, 58551350119662309, 181397502142088260, 216251346898195173, 451733377802256577, 112629814929663154, 271605932172662001, 23139498279882772,
  271416666407306356, 816718612646646421, 636381010376213968, 40554628705846432, 23245034116240625, 163414350336939233, 744485062438978720, 130661602874852576, 131331425273795825, 252413991728694497,
  487955688632598753, 290958695192339714, 252928615212132050, 40797636815651041, 28151932712797441, 523984399769010320, 130644664478896789, 523984636834616577, 830229260547867285, 41237870804224178,
  180153969435624609, 289484078430961825, 130614733809649041, 130614476462769409, 40554645903004913, 812391106628605185, 542086120549132114, 685168609043646176, 450981428601049697, 36650262882963857,
  253573941596144784, 94598206504079380, 253367083542496372, 163383636741182005, 217510339620164833, 36205990782403700, 451803746294530192, 451803746067991105, 253455032239326769, 361436467229217333,
  830597482456679921, 957561722787628320, 451768476023095305, 130869629345104373, 4664404545688833, 131243550242246697, 360909470333195521, 10574245068394817, 217356390795281632, 324269243360347377,
  162165395054137633, 40537053716447377, 726488053061391617, 271470044994621444, 654412983992062533, 451613665016300688, 289637922867521121, 4619104203837586, 325667651870770465, 325667651870411249,
  686307892168500721, 685094133720121353, 830598267746144865, 36276428246058004, 82195523043476624, 40536804894688292, 22677582551172241, 216348738876474689, 40665510588957936, 433824429451314292,
  654412952803234309, 685186218509537316, 812038820019618401, 271381667401180897, 181309624220271173, 40554391342842597, 271589289144964321, 830598095997801109, 162377217812431892, 22522655206965393,
  654500828305294372, 291275629701432340, 10697579449847817, 433493610210772208, 180179196315387441, 22522553219416256, 812197201187308580, 636416077709976834, 59344372060246036, 36188381416522868,
  10188505717231762, 22522553219416224, 361506233977734180, 636416043333981569, 578027901082141952, 324470451235464338, 4927324290352448, 40555165762244644, 58586399809881140, 816718375283070337,
  11068458751296516, 4514269938123780, 361419047026623524, 560117622023865857, 217391643954251264, 130816801106429169, 252359943776355553, 289621348593322209, 95285053379138181, 829318981558555873,
  744484876796003041, 36650297078301936, 46166451263111312, 5177910654717956, 94632771667100756, 271606002167108865, 162164781293863940, 289413489339287697, 40815246214070917, 361506285550863444,
  726488104650707557, 59221106364633140, 271606418880332993, 36056289743357044, 164664235933189264, 361731633294888964, 164734640212414473, 4514149745938441, 578149612164252929, 36822886241207488,
  130643976160264352, 726488138994291969, 5142674692657156, 271606384436563988, 206095261323527284, 130644247832592416, 812127086382224705, 636416146412676946, 253574376577945604, 451768610042660080,
  325424828536471591, 40554663099007621, 726523237450192193, 726523238105220116, 740069354921788672, 650277575501056721, 36205990966887428, 56735955592396944, 5296657826587826, 5230635639640105,
  270374342369723444, 5213094976442609, 271363872753222676, 829389367414887061, 325650060263604961, 289396117500602065, 36038884371875105, 40815246248738960, 10328866523858209, 289361366971617284,
  4513652754679073, 291275268823450849, 361731905144492041, 271346878551959249, 5138636322063649, 10417547632706785, 812496848706372896, 162377217253319938, 57000213118750865, 57000213118750729,
  361696703360804434, 289621499956963025, 10175809
]

private theorem sub_2 : (check 28 ⟨0, 0, subWords_2⟩ ⟨159268723179309776945492879749, 94268665148570052980323935602243456760253796844051, 58839939970826099424806191880228940285776759881875⟩).isSome = true := by
  decide +kernel

private theorem ref_2 {m : Nat → Bool} (hV : Valid m) (ha : Agree m ⟨159268723179309776945492879749, 94268665148570052980323935602243456760253796844051, 58839939970826099424806191880228940285776759881875⟩) : False :=
  refute_of_check sub_2 hV ha
private def subWords_3 : List Nat := [
  524054061067404672, 325407219154126304, 94615416420336229, 271605966532318449, 289413489377677906, 58587001671176757, 631125447941887217, 130608943083848241, 5142674777117937, 163414236789507313,
  597379305714255136, 253573941476468562, 23157073286030882, 130679178085500020, 253455367395693793, 180154518538224929, 325477454101841120, 130697007193948773, 131278700255253761, 541141416324699377,
  271501345625965025, 40957153141953857, 180303568933426321, 289448673711211760, 5125099686466101, 631894869389067284, 163295079197706849, 632245584553100529, 162560304462676996, 289603671075389585,
  36039124572374305, 325650094270677152, 4786449246569093, 690494406692996132, 505534149051846660, 505534149085611044, 216438022740345892, 10838522848692256, 325424660027244704, 505534149085401701,
  325425299340232273, 325424897323106949, 40815246180385413, 4513549524485409, 4513807088289057, 10452439980606721, 325425348329115652, 631033328808968837, 112612136760410673, 690494526918559009,
  650277776625094756, 10803338993091620, 690494557569762896, 325424659943276576, 685678099820483173, 162747013914150513, 130738222775124113, 686308029608089073, 324418757001744466, 379485482470932769,
  40780027448558021, 708737980915193169, 253455663648329764, 130957676683707841, 252237439410046177, 270392592335655137, 131296516128231665, 654412953391973825, 130957676700238868, 666542917951980769,
  288266219030696529, 325424914519752961, 40555045385704037, 28835002771379441, 540460114467095572, 271501345625965025, 163295689064420673, 10223913646212593, 36245556540573280, 559837309055419536,
  559837274667828785, 76572002355856945, 636627386930074353, 162941285190649392, 921304192063144081, 559925235592242180, 726523306185855687, 487642213196792836, 559577306293610081, 163413826000897553,
  41432107771396128, 559925201837818964, 559925507248891409, 559925507248891409, 595729128238360081, 180179179435329089, 4549558228254912, 325424660400636964, 291064162590659205, 595954304267855698,
  271605916183308114, 288939871500993760, 668205464190750977, 76601086697439241, 41030837302924625, 325424897323570465, 379746066390844037, 10839417893225969, 41171557611242784, 10575740170388817,
  40780027482326256, 325424931716863265, 324269982078190929, 41030837386383649, 40543205553849681, 40780027482740001, 325424931716863265, 957721444615701841, 654500828066119689, 957667551282021412,
  451926360161554441, 163414333140190672, 361766372357866516, 36843708028555650, 22765628972762272, 271606384436547668, 289466231542518354, 686325639121228341, 613898230970721570, 181291885521372753,
  10452612064773377, 181309623264396848, 180154759207519521, 216208590582698145, 40555010975715521, 325597317497984289, 22677582547321445, 181445841898439841, 40560470936223936, 76600798201807988,
  726488221655586017, 686342239169971220, 253504539218559008, 217339060250825301, 253455229822522593, 36073898475342273, 4699623046481120, 200727981727040532, 672409673282981924, 36453811464144352,
  686272449997849744, 613792492085660305, 22522405933696609, 216597538608977041, 201062779255296193, 271381633008025609, 22528342752839201, 613880470879585505, 180303569092314705, 654412867068723361,
  10452663621157908, 10856132781507604, 180958930481514048, 216847093305741473, 41259432692191425, 649135774303028465, 848613521054765633, 613880436465696951, 36188380834023137, 130644230635947168,
  726523323332826401, 10329518050149412, 201132941891503140, 271605795473031177, 22523089049915412, 271381481447363873, 130661822821859989, 722266268904330529, 325442257750886482, 40744809154544261,
  181445962706326817, 253573804680578084, 505847092988634514, 672409655980514817, 40691981127812132, 271381651132073249, 217509798775129425, 726523457583678688, 397570848519864352, 325425348362752036,
  41241892210381445, 613986243457926433, 542086120549310177, 577714402993161776, 130609202041520741, 4663183466534049, 5318510620939425, 217510408406946961, 36188381466887204, 672409673160361120,
  5160249698832388, 685221454338036897, 40536950536438369, 5318545014232225, 4663183466386657, 667663215845151905, 5318544980794993, 11068493346227793, 577714402993161776, 577746206253679205,
  162139674089424401, 668293596785447057, 577714368599303570, 10785729627066981, 253573925488363072, 469189272272916882, 726488187379534241, 289483823871328288, 325667772124730657, 325074084280930917,
  469870835395625249, 130644179045876229, 510403231894557921, 181446602707292180, 963349844554236964, 253455061245689888, 253455715221410389, 686342222242055585, 505811805571007632, 36241208931599857,
  559942828010209440, 726488138966190721, 253455715221603444, 46814440263914753, 41026319080948928, 560117922082198817, 852465783258302032, 181309471867420704, 5318510653739749, 41184446490231844,
  668205141485306996, 360905398013100073, 180303568933620033, 618507215368863905, 704286749204251684, 704286848557556756, 181429387245130546, 163413860194829857, 40709589850899696, 690494474807776545,
  180179828208731204, 290958643834130593, 487903097583052434, 834468856647534850, 216349975318349040, 58586422455862560, 690494526347318625, 577763747240084548, 834504076008456805, 614161945331925024,
  181345276207895109, 163414436320187937, 834504076012323876, 559890271370937536, 180303568909714977, 614162217072365729, 271381701794473553, 271605770575398177, 397760464783704320, 397517438504436261,
  41206741983040037, 559890051791947041, 325650094044562977, 630514635406607857, 324418757581144625, 92976268123918625, 181445841232120066, 40537350254661636, 325074084164015521, 93011435047686433,
  559612009159599922, 216207977040923217, 5072494927024321, 834504041552053284, 181309623264446048, 10223965185754465, 397570469487903936, 559611862967666097, 40543205018125857, 163413860194797041,
  325424914519721120, 325701742712309089, 397482839388573732, 668205481370620453, 180690974959864465, 216208676482044065, 271606470335910081, 397570903330902052, 76571848004355585, 216217867058185729,
  577974904621875393, 130643981547210257, 41184717391402273, 216807819491656820, 163414509033132225, 252911074481964192, 40815246055983329, 723270381117719841, 510403232176308233, 726523237903975460,
  668205412385965200, 40780027483324457, 288495616828671217, 614162268662305025, 40850464754715217, 559942828249400436, 325424666051692065, 46814440528581253
]

private theorem sub_3 : (check 24 ⟨0, 0, subWords_3⟩ ⟨159268723179309847314237057413, 47500612710425016591281850262118914103026529599507, 105607992408971135813848277220353482943004027126419⟩).isSome = true := by
  decide +kernel

private theorem ref_3 {m : Nat → Bool} (hV : Valid m) (ha : Agree m ⟨159268723179309847314237057413, 47500612710425016591281850262118914103026529599507, 105607992408971135813848277220353482943004027126419⟩) : False :=
  refute_of_check sub_3 hV ha
private def subWords_4 : List Nat := [
  579312370457100593, 541562529458341296, 4962542662928017, 540442625746535985, 163414595049886177, 58569392288485396, 235542295922398433, 816718341070798857, 235542488944840708, 162680872485782784,
  252413292265377937, 130644681608433889, 631125413531899121, 721302976489181745, 162856863263658625, 40537053716512913, 451613513405158801, 113317026763674101, 468850914331182196, 221961715885019553,
  253332101716870752, 162140412555035889, 541840688687354001, 289621499956963025, 4768839637878241, 541562529458558433, 162139794331731457, 379746269277540497, 252431600602635649, 5213095026757857,
  325632554064708692, 235405498983515473, 540492842168255713, 23135426094662113, 40554542722651281, 816507269067527377, 397447324185609424, 40780027432944085, 289448674299544628, 271606367239836213,
  162346346073179536, 5125065377058961, 217391643954206049, 252361163463345537, 112647203979559168, 361506284946019681, 528435528673055301, 112630197283541028, 234751780336272705, 528435188461715665,
  221961749493187840, 636380927731319952, 46167069704814784, 40555079745458212, 289638010059281633, 163414027845881860, 23227493684170772, 112872840643183732, 163414320121971857, 252413378232026196,
  130696809378695393, 325632553409713441, 4768839847068293, 10945193240413649, 162856863065703680, 252413343905665169, 325390129664413921, 4514408434189633, 288495616744719412, 325701944105505025,
  163414027845881860, 361435870413521940, 361765990037464465, 58706379167384580, 325701973146440993, 5019649666224132, 5019649666224148, 22523054690177044, 325702390933147684, 451874334974297232,
  564517136757805781, 162346346073179536, 23192343490351249, 522858890444555585, 163414403102409169, 271605984970080297, 40555045419257876, 41206741966853441, 163414367533602033, 234399031178055684,
  548948275564122321, 22523003116998660, 217409236140479697, 112630193256469825, 433476224384439441, 235352667395867173, 541036000861786805, 253486947485942241, 221961750127936053, 162346346106717568,
  253367668358287505, 41167433869296181, 253367217301951633, 271381701794660917, 726523457584108833, 162729405130703908, 234398893755895953, 690494677959332049, 726523457583678688, 253367754324952100,
  4663184021045813, 4733621097911505, 271346286033405169, 40536805214962977, 505533715242996945, 669104212287293025, 726523237580816393, 540908508352381988, 4663184004252129, 4733621097944273,
  253367066345833508, 631301318211801653, 162768747714679345, 654412867051929745, 816507269655282724, 163414419123471872, 235541985133335186, 744484911529051156, 650278274942059604, 40691980657902628,
  22748019607426257, 271382152800879652, 613286919702975777, 22748019557548577, 636380876729713700, 631178259040814100, 654500896634454577, 654500896701628608, 22522423031350512, 654500897125336100,
  235317737600205968, 726523237647991509, 216438022790743076, 289395879956399312, 726488053077512837, 234399065537810436, 325425348362670289, 542086399454646917, 235317634420737568, 4513719862362805,
  235317488929834545, 112820012541592245, 22677582551254209, 271605967191524436, 747036067035713556, 22528806491735076, 10452663520265505, 41325300260947600, 235542216567031073, 848472852386907140,
  4663183442544930, 10311874559477089, 397447324185624768, 40542603806606721, 40559889623353809, 4514407982253297, 326689748382254433, 162747014442385417, 654501099457890449, 722090192424649968,
  324470504034114754, 5142760591986977, 40537418873475092, 722336637648508193, 163414436319894722, 325425348329132068, 397813207048340101, 163414133710669441, 747194706015110148, 397813207081926848,
  288476677311498881, 528435545802543361, 379555850613982496, 379555850630468037, 379433359519027653, 614213900998149473, 130644127456478768, 744485045259687121, 40537019323139216, 4768839863211297,
  523896456392016948, 921059191157723797, 726523238118211593, 726488035881075920, 38563446450782400, 690494526330004484, 289484512240455700, 219130023143019141, 23188254142021641, 163413826519385233,
  654412935606781136, 136343930106266864, 234896676056289332, 831636855363490001, 957737644929863689, 360553210342162441, 289413455177531713, 289637777914692229, 325442269183217698, 361471548656243333,
  685256604366442849, 327233628294632033, 816507252538736649, 812285467629782592, 235541986004060354, 252244959729796132, 379467892921713904, 271382378220390865, 41472687430124881, 43655609271537
]

private theorem sub_4 : (check 24 ⟨0, 0, subWords_4⟩ ⟨169017500988682075966568294789, 47603173838963493036399443201734309419160594022483, 58737400751707912714110930442423846632214768910419⟩).isSome = true := by
  decide +kernel

private theorem ref_4 {m : Nat → Bool} (hV : Valid m) (ha : Agree m ⟨169017500988682075966568294789, 47603173838963493036399443201734309419160594022483, 58737400751707912714110930442423846632214768910419⟩) : False :=
  refute_of_check sub_4 hV ha
private def subWords_5 : List Nat := [
  613018930265899377, 163413851165524513, 253557350027235474, 816507386154979925, 216794247796507792, 36650262701753552, 118259094116336864, 77288229744742420, 636380859549844580, 164540970238051936,
  235541985867547652, 11085914286818308, 10417547582342148, 271589272720720900, 271606002166539985, 163414099317228548, 23157159084901584, 361643707290944548, 162394826611888641, 216208745167868049,
  56912234777101520, 957808271472743143, 59344165552541705, 162165545880835329, 361453548082448529, 94615185148921345, 164540970237629585, 216811943128748036, 22522553219416272, 28152446883729449,
  5125099686481924, 361696449472496660, 271606311706174977, 812373071235383714, 234346764461679874, 40554976733319377, 59168260872607009, 216420413340877969, 654501065114994881, 726488070257935904,
  289637975665557536, 5142760592003076, 325425348362686484, 726488238868435589, 650278189126648884, 288257868993659908, 327304100101247233, 234346764461680466, 5213094959648977, 235440680390132852,
  163312665450120545, 5138637072516385, 10417547632706785, 613620157889348832, 41325917900588689, 270251206042322113, 289361366938030321, 686342256332903045, 10926432504235012, 812373325447300736,
  163383615600763908, 235541814001779921, 4663184125576196, 744484945284191473, 613018930504778756, 131221817151554081, 234197782096987281, 744485062519574737, 82195248164519968, 130714981616439396,
  131221817138578577, 810658534400410769, 165104007282545361, 667663576973977298, 162140360664598161, 216208710808129681, 744485062338364624, 23174648292282388, 667923851577578705, 559116609220593842,
  636381062096769521, 636381044736214736, 636381061915493520, 253573804223316160, 271363872136368994, 528435442921509525, 253557299037307924, 270463608496013877, 22678682678100209, 324540854797960308,
  131120439299690530, 528435308489299297, 5019649733316612, 217321172030149985, 164540970238022977, 361454076695728148, 451838961607234961, 22677582194655733, 289637957227730273, 131120439299690642,
  528435205931140449, 23029769852683380, 163413851135870145, 41171557661298834, 40542963928401217, 10820896836355217, 217321103243314400, 270226649177785665, 22678682678100209, 397570714419449924,
  433859747553744257, 163413851014382085, 112682388375474322, 163330309155788097, 58707479697064133, 361523860523516996, 654500944905540165, 433824614620480912, 130869629204186673, 522986418047550609,
  582513839918141905, 100280015299691664, 36720923886486612, 433599051660002560, 577152879103611397, 522647578649100801, 36245556573524433, 564517033678475746, 450911248902751236, 813622800350728593,
  253487033267732489, 112647407116358913, 4663183465976977, 4513806770750721, 221961715805586548, 740437760250430672, 326793822501634770, 325495080095867908, 23227459126186629, 4892105865692196,
  270375561481147793, 451613427472008448, 23227493485924853, 289484512240406580, 726488170216034949, 726488170216506832, 164540970237691136, 130644681608433684, 221961835426501873, 40797636680369296,
  22836066911552628, 40537384547373092, 397760465206608996, 397570220315264625, 524053640430355857, 631213409019511924, 722143123631886897, 325702163416229521, 672409790315598002, 672409673308192800,
  112630265936069732, 253573925487973521, 726488139208835104, 11033171333481572, 289484495312421924, 613199010510000773, 235472634573521441, 632245584603268321, 740386272166691956, 163383804763841618,
  36575787550508257, 523826272799966352, 744485062536450709, 744731387517666340, 40691980485412496, 235440663210231009, 163295073882342625, 253367217301782725, 131366575251951873, 217338957272417489,
  235541822976558305, 288265819547469024, 324951300121825537, 5177944930526497, 59093785670829521, 288266219064394945, 654500793706381569, 361731633861428228, 361731904912762321, 289361294258087377,
  686341556522140961, 10680056000267268, 726488170216506832, 288389960209514528, 130714344661076225, 5213060701230369, 289621262665762049, 271606002166539761, 451874146062992672, 36470130687920162,
  726488087420617872, 163330258254431236, 289637906878857413, 130627037966749716, 131313850267571521, 522735625549644945, 450911248785199569, 162164982636614033, 332196119525249169, 361626132335281268,
  450713249876331121, 36245556573507985, 113299451690501264, 289515830475228276, 221961715549880965, 36738258025202832, 397499863464673472, 58568789992721009, 289413472142710113, 270925438614770309,
  130887238712180977, 130614339124479329, 130614339124479329, 361765990038115585, 450911249003332724, 163414027845767569, 10452663637672980, 325702408331428980, 36580083285247092, 560083871283168400,
  560083871283029842, 211679187799
]

private theorem sub_5 : (check 25 ⟨0, 0, subWords_5⟩ ⟨169017500988682146610190379397, 94279882424084149435166413822799544563894570713619, 58828744604732292704386045161483154144708059463827⟩).isSome = true := by
  decide +kernel

private theorem ref_5 {m : Nat → Bool} (hV : Valid m) (ha : Agree m ⟨169017500988682146610190379397, 94279882424084149435166413822799544563894570713619, 58828744604732292704386045161483154144708059463827⟩) : False :=
  refute_of_check sub_5 hV ha
private def subWords_6 : List Nat := [
  615446823772307857, 40554542722975232, 235441247975851076, 163383374848267505, 235472600381719285, 40536950536438453, 271571800760206452, 577064797830386245, 361643689653715457, 253557401877561369,
  136256481917474033, 216208010530850368, 206691783546193104, 5160249782784004, 235352667970552868, 130763973587419829, 271571800642798801, 41061777740988997, 163413826469069969, 94632788473626656,
  253402301686437089, 95337778182640213, 684645004912968993, 378835993841717857, 163414629141303633, 5032555134009376, 130679797244301332, 780478523638371553, 542085717058618452, 163348500015777312,
  22677582534411473, 632245601098712305, 36790983110742036, 22765628990636224, 271381481483650084, 253367258641944759, 253367257989039345, 632245770781115633, 780724982753363552, 578062896475997760,
  40957617450788018, 23276300925273329, 162164982636728388, 744484928153997457, 5230635690020884, 36699052642026516, 654413069807666320, 654413069989007396, 41167433537569828, 10329363515147409,
  234434811291387024, 41101257801240785, 433736485784765508, 582513822822076933, 235542020775673888, 271382015496143908, 582513822624388481, 41101257801434148, 578150157692159201, 325390091277616688,
  130800412877575601, 40691980485514385, 234398297208833377, 59082569392640209, 487779681313211508, 487726904071588385, 36663833763270660, 726523440403727504, 163295761777525796, 253573804156141765,
  289621297036739792, 41294823437668997, 325632502040806689, 40728420329643441, 38880295953614049, 234434811459043337, 722301436226998481, 487885453890954722, 614091899867796149, 271589306329893505,
  40542981091411281, 722301539407086817, 36646224909598729, 46166450070628146, 163414526162846836, 40762418150998048, 487832457188264225, 5403465372177077, 10609498243764249, 379711067595048544,
  95281066332686993, 36038918798656721, 22765628990636224, 130644013841892388, 744485062439490801, 38757047471408164, 487885454089163575, 162165373913801762, 234399031178039441, 921797873942663377,
  927373497407115273, 325650060401656836, 163413826688763569, 235317789190243568, 235542020775510709, 40537487525842948, 487885234412717124, 379675697386408577, 686341556053607857, 5209074502419460,
  234434811291948241, 5142760591986897, 361454076695744548, 270855138805060165, 289586164822278385, 722405537695713617, 36038746664289364, 5265785602263232, 235352667970552868, 252412720028353205,
  654500827982151905, 654500828372337700, 253367685639013412, 253573975836792129, 722336620384306384, 487885233746053170, 722336723778966197, 487885436711085106, 253367071174952513, 10188763616953681
]

private theorem sub_6 : (check 24 ⟨0, 0, subWords_6⟩ ⟨169017500988683342878841399685, 47513260021224971423552311133658333841360133554707, 105596797042877329093428130501607696801935326708371⟩).isSome = true := by
  decide +kernel

private theorem ref_6 {m : Nat → Bool} (hV : Valid m) (ha : Agree m ⟨169017500988683342878841399685, 47513260021224971423552311133658333841360133554707, 105596797042877329093428130501607696801935326708371⟩) : False :=
  refute_of_check sub_6 hV ha
private def subWords_7 : List Nat := [
  614214100528317872, 684763902881531104, 163414027845800545, 505794062168834080, 476908273611608629, 235541985699824692, 4786449246568480, 58551834780946468, 672743925283751012, 271382101546484772,
  271571714578138673, 40780027724908081, 686341590613181585, 654413052627797136, 650278189042713636, 668276021829714980, 235541813460615177, 636416129300153584, 76601383017582628, 289586147595912433,
  270251386644660789, 582513602738782449, 40857389843809380, 582513822624388481, 235353218477179940, 270780577405601009, 235352818792696049, 234398297293899041, 726523237664784593, 379485487503769632,
  41153896722239975, 726523423224370465, 163383615601296944, 76565747555402485, 722054857293513812, 4514408183188177, 327339679962957089, 163295689063802706, 325614909814620357, 613199044852880005,
  235525325165134369, 234346764471128353, 271381736187789521, 271606401918649633, 5177910688321572, 325425314003013652, 668275781130606097, 235352939168802610, 11068321127761137, 130869629227844816,
  22528532183270849, 325650077497721972, 632246284246438501, 812355784800798272, 686341556858522353, 291310882943910916, 234222520838924002, 5230635689971921, 76566301707980868, 36258819047900260,
  136239079448887488, 112595081597407236, 744484928104322289, 270375562140435572, 40780027500118257, 40815246046795041, 112665415981830212, 289466300274152769, 235542471815238277, 36738292368245984,
  595971896487707904, 596095076414788181, 41241857635651593, 234398545879897377, 726523237664784593, 379746066390843424, 40537105306834449, 595971625268364388, 325425348362670677, 216882277644276357,
  325424897323123920, 325424931716235909, 40850465370948945, 361453457419600964, 325425348362670661, 541141450814952069, 36646224909599201, 848595722659959602, 780478437819301897, 686342205078717556,
  40537053502522512, 668819987846845649, 40537539015200804, 4733621622752372, 10452766750787153, 740404070296208528, 252412719735294098, 326795353088069857, 740298005011024594, 327234023834259527,
  740404070296069938, 685164570689227042, 595830870276981345, 4733621097235029, 672743908120446052, 235335712341443604, 235541934792857105, 4514287906439200, 4514288057550145, 271605795308946532,
  921303287101247556, 5019649948340228, 523618727427900500, 270225944719394289, 582513943064465649, 582513788348483024, 361488675761242144, 361454331138413953, 40885683678205425, 433511051390485620,
  654500879340147205, 812461596148565028, 41255480799625225, 235335226606425233, 396527884013520097, 235542403045429601, 253573804664013908, 130627003523043348, 672409759076931089, 234346765037585444,
  433859596286935249, 524053639894517329, 253573804630180868, 361488676151428132, 270872627747263045, 397447306988781809, 76571658624288129, 10293699264628177, 524054271336976388, 361488641418297376,
  5142760625541701, 253573804630180932, 578133183113266212, 253402255798192705, 739038152111949297, 648563977484276369, 36068930754744897, 40536804862149840, 780478472031655137, 253573975836411088,
  10452629026341892, 397830039108059376, 433599011854749986, 5019649649414661, 130609291195437092, 397482254371521889, 704339865932665301, 668082335769437474, 131257035253910129, 270427118777009505,
  433511425953300768, 957598333471298053, 433511602081271817, 40537350221107717, 704111132788872545, 632246125616702754, 397672620860097776, 131116161096615441, 163383615601497233, 163330257797202677,
  130696752617636037, 649210472927204641, 452859393337344577, 235541814035301412, 379468127244658146, 379746032421422545, 216882277462844769, 957526555612153088, 253402470460498948, 40780027974337985,
  40850464778622241, 40537281451380804, 130643976382661748, 162839081935050017, 5015370969858193, 11068372969669969, 559890051452076064, 41224523412968053, 253574149044786401, 270251854881080356,
  76601468916928753, 744484893778121985, 36755833098946128, 722389396908918000, 4786449228506386, 130609273998790692, 726488138960737569, 10856167225246724, 216208345886049488, 726523457583678688,
  253367754324952100, 668310196901155413, 270427118911095924, 549018713027776753, 379467855589277920, 5213094943544785, 704057982166762532, 704057982001497729, 131116160326977153, 131257035920770273,
  252466819335066881, 510403317810332928, 10452646273320052, 726523238105220212, 614214276421501988, 595831004464727600, 163413825916913249, 325425292845991120, 324505498795099601, 560083565272680737,
  708737998276039285, 324951300122117156, 252928615326535969, 4946137439047905, 270251854847315988, 289484512240455921, 324951300121858693, 740210161327657249, 289586199165223207, 780478472716436101,
  270462474439050448, 361541503677629696, 23192343557460581, 130696787501777956, 708737860572419329, 131313850266980372, 163414419123606785, 5315298232321232, 921304191929000996, 5142760625590276,
  361731633744020801, 397570469488186721, 36162148539946481, 528435188335969600, 271606264295130116, 837213801745171572, 559960605839361312, 397672589936624245, 397447289792746993, 397830056187036117,
  326724452741530628, 5230876224918327, 528435188700906516, 163414320121663492, 325701991449969872, 22555656646262816, 58569272146841636, 560083888530462033, 560083888694693897, 41344404791122978,
  252237439410062673, 708737998326370529, 41224523597825060, 253574080258200801, 288266047282545716, 523914065152902464, 59045235828757141, 94650398229726276, 379468488374818113, 288476701776135633,
  59185956137242881, 560083888497071425, 708737998326370933, 252237074118460656, 379467872535314657, 130679178119333329, 510403317844088145, 38827553755202628, 289637786017415575, 23192343507144724,
  40555045419339844, 289637786071598148, 560083888795324436, 22546157352800885, 524053940691145985, 36720923953562740, 77200354630141152, 77009006888469841, 458560740527523041, 379468092851684672,
  288265998209369553, 510403317843661057, 76601262842433604, 58794426466829428, 10452646457967969, 668152704564200704, 4874495857041009, 22522900138479636, 379450263625630772, 324524413390373317,
  288441724211069217, 708737998326370338, 41349645642073204, 397570886369494353, 397690182095619521, 831496340145998273, 36720923970454564, 523914030991245504, 726488138994275825, 253455061669348388,
  95087363601236565, 253573975836661073, 654500828372337700, 672409673782232100, 560083888497051216, 289637991754793589, 360980097141130276, 528435545802559809, 219112155780564304, 397499880384727330,
  708737998326370773, 41224523597825060, 271606436244964689, 505917427490784544, 289484456757337122, 40815246213939845, 22528806943671633, 523914030781941057, 289378293139506673, 522735624899904833,
  708737981029142993, 654500827998945472, 130644316619276320, 708737860572222801, 361454128420291700, 361766337998000709, 523914030991245504, 289637786292192753, 397570697222803492, 289483858722145729,
  668205601680036485, 252237263282200193, 46184557771247841, 708737980914992384, 289378753049645076, 253573975812720209, 458420071758644260, 559942828043796512, 559594248582021749, 708737537358697077,
  379468526929658916, 10311308764857841
]

private theorem sub_7 : (check 27 ⟨0, 0, subWords_7⟩ ⟨169017500988684468778748242309, 47511829985939113046124328482675001906667303469075, 105598227078163187470856113152591028736628156794003⟩).isSome = true := by
  decide +kernel

private theorem ref_7 {m : Nat → Bool} (hV : Valid m) (ha : Agree m ⟨169017500988684468778748242309, 47511829985939113046124328482675001906667303469075, 105598227078163187470856113152591028736628156794003⟩) : False :=
  refute_of_check sub_7 hV ha
private def subWords_8 : List Nat := [
  540838070582608177, 234346765067321825, 76641496673913041, 10891282643027169, 162923108289954884, 271416700179204241, 216811943276646981, 780478437920063681, 487867641786237104, 636416061271476737,
  162394827178345508, 578133114003603632, 578133114479626801, 780478438362499633, 95193020220261380, 433894214965003473, 198317457600974852, 23157159084901584, 235405478771098708, 235405478183114049,
  741635660218630837, 654412935556433088, 632246198347059204, 235541968129819282, 58568789693023472, 654412935573673249, 361643690110993444, 559576910771246513, 217509798690342529, 62559343925740644,
  726488035881305520, 58569010018697360, 726488121797645569, 40555079711903780, 487182281460630628, 163414027845767601, 690529862331454098, 216987727466579184, 10927188383633601, 11068029019620356,
  487990255619723268, 975276949965079556, 289360684021694473, 217509798103811361, 780478437920063664, 780478472031307008, 361731870553228496, 361731870553023985, 780478437677287921, 10750355810354752,
  198920569578849536, 740139861121664224, 10855891994710025, 540873289536603172, 741001723096121825, 199478541879971860, 271382255812775956, 271536529964466837, 130644626158658993, 163295482704811153,
  235335226606818545, 40554703669052737, 163414367533782193, 198867844775039634, 726488238835026097, 253573994274555072, 76601400180641796, 23227459109983473, 649135774336550097, 848613710033326657,
  433789261801734153, 325701742143096241, 199478610565861380, 40537590537949188, 271605916184057025, 4821668452320260, 252431600586511569, 361541452104467712, 654500913716662853, 361471737534124036,
  379467861360838065, 199478056581830017, 834504041786704900, 726523388864726752, 4733621097383088, 11050780766832065, 776450477282231300, 41294582654177289, 632246091224061217, 654500897172374672,
  198920569646024000, 217510532575465649, 747229821835658340, 747229821835658340, 41484798346757728, 163414027845865540, 433546855021875252, 162139794365400641, 649719720317763729, 4768839670698386,
  361453866309047505, 130609011870581317, 564552032062084417, 198920569662509060, 834504041262465201, 578063085454165184, 361541417959637001, 432914425217815109, 39073809899229569, 834504041228877833,
  5266026120021184, 632246125617403313, 112802402772632210, 112682371862938913, 162856622615090385, 487572454421186705, 200728251751120921, 487554986403729412, 487832457221001220, 38756995716621490,
  23276300568543241, 4768840304297153, 217510584098295828, 22522672403677392, 325495080096437569, 726488087470838405, 23227459126185988, 270462492877657345, 77376139034628337, 721302976408982817,
  270767298234569345, 216987727533445361, 361454076695711937, 741001723096121925, 453422722274510032, 58662282784391177, 271605950577251617, 76879262540563556, 40537002127054033, 58586382596260964,
  216402804109165652, 361524445439955137, 654500862425858629, 270890322962351296, 690529659162464497, 163414474706997252, 235542123955602672, 801325862624887812, 722248779679581360, 722248779680128737,
  59361946717136609, 379711033201575233, 648713148887517218, 5421057457574465, 325702425259331604, 5265785601852608, 217356597155517649, 800728827760542961, 361488913107484880, 271451850389258853,
  361489123645690517, 235542437489087077, 22522603617109232, 686219982661096705, 360298795858888321, 216987933890072897, 59221106364534977, 10452611896788225, 217303390680761584, 361696466262229733,
  4541259243029093, 361436347087491092, 325074325030867557, 40554391628333345, 40554594313147585, 654500844980999489, 834715418920027456, 564552217835799744, 10452646273401908, 486954563279373680,
  235472583235436977, 632246011868611809, 162140274293982212, 56577828787900561, 4716011715739657, 654412884017222897, 56736175709422644, 235542295921829458, 162751086859584564, 253403024478752913,
  162140102227019137, 5120856473784465, 58794425992806441, 271605770626680049, 632070808412619812, 10750356007997449, 271606225723327872, 4786449670439940, 163413826586871265, 198692008931542068,
  4751230480089265, 726523203745514548, 58568790276015108, 546432334963463393, 163295671867639264, 199341613960025329, 198168316439053553, 58587087570505905, 199342078269478129, 59340316726265025,
  289638357969126593, 58706379654251524, 10188815139751153, 271399276784058544, 253574567487391121, 271382169963778052, 59168260871983765, 957070636794397937, 631033328775381001, 163414027845784113,
  271554105377539092, 58706379566285381, 22712801266238641, 834504093225714881, 253367217302488784, 162839082132640309, 23227459341144209, 542086313605842113, 199341613959939648, 217338454676657409,
  811462878379954917, 740333069265945297, 834504109733193362, 4733621080622272, 451490271043569041, 235317488998041137, 271381482031334069, 4733621080572565, 740157147946664980, 5265785601664178,
  162764623996732436, 198779883811295377, 58776816626892977, 112647407116276993, 59256256145790209, 636416229141697793, 253455229822650064, 271399293981185265, 271605914999981313, 130662170732122148,
  631230983911822593, 28870187324314161, 744731318600468096, 271606001042654400, 41259673160031268, 198885419600467185, 162172506446479584, 564516813346653392, 40554429293151284, 744731150678181281,
  450783687724188708, 113207418507723153, 271606384520529073, 44421679804466260, 523773410393294432, 780478489358910101, 631020084052280356, 199395027348341297, 11068424525776065, 848155883401037232,
  235370293941649417, 726523237614404277, 270375562123707428, 505533680849174769, 505534100062963153, 235318122420733393, 270226338513736373, 4698402383413489, 5162895999976897, 674628038362088897,
  44421731428074580, 22522861566854432, 235370445372380337, 361050156214293173, 776256584858751297, 487744513613414409, 234398297394644417, 23227459142963409, 58587070407462964, 542086086156539089,
  631301283919414512, 199341613959456305, 22522586420843841, 816507269688886308, 199394390518056496, 271451850372465365, 162768661717733957, 361766423813476497, 58741598452892692, 22748019607360753,
  59185870204900593, 632246091224077553, 198955719691748496, 113229065816674481, 271399207997871425, 847860424610161985, 198920569628954946, 234399031178039473, 10856132214006993, 58706379687543812,
  64181485746586865, 59375329835812416, 632245584118072929, 58586399823316176, 271399242391344305, 831179371452175649, 130626509453955092, 740421370525619489, 361678908419129353, 780478489211783220,
  831144152771313856, 252911040205967364, 325407090189534464, 361471703208022629, 957228966233769012, 289413795587084297, 450370771058607441, 162747014408798609, 848472439686980753, 199478417710670852,
  325614978470184128, 22748019557029329, 58569443895250996, 235440645996840036, 118277456390099637, 523773410393294432, 523808460611142293, 22712800683002545, 668822668355814593, 780478437869682697,
  632246318572523524, 163277942108522048, 163413826251868769, 23280184161505300, 325424811340387537, 271364092412253617, 271605787188102609, 487832625793385648, 528523455357817301, 650277575248528404,
  28712012120999056, 23187876691232176, 199478610565845028, 28152087381738548, 41241891995583680, 216843038206723124, 523914268271268033, 162359608039621269, 487797273058853088, 41241857652445653,
  289621280327910657, 722195986189963909, 486904895677408850, 4786433039552945, 289515727409004569, 40691980477403825, 10575293998105857, 22555657505031376, 289379079299354660, 852500933270065186,
  632246091223844272, 198797458652939408, 112612188350342321, 654412935573607665, 130661719642539584, 5420782562530481, 112647204146184217, 235423087565952209, 740385845857665749, 235317634420188897,
  816507234888647381, 360905398268675076, 741635145509916993, 613774951733035017, 816472084825915417, 650277592428479556, 939195324903343248, 217510584098279444, 289414229345226772, 162799842644985169,
  199306983739805841, 22712800825721557, 22748020081951985, 505811672008737828, 271363877866867345, 834504058194314497, 650278167902651872, 198955719641416848, 834504075390226609, 685221454518879236,
  198990869670400609, 163414526162636977, 235525291296113668, 685677700337784049, 199341462562947076, 10363104509563605, 163414521619481920, 217493300634108932, 577643982658479313, 811445268963660321,
  685221454501909201, 848402088304104033, 834504041195290633, 649135774437147652, 199477858913108545, 216882277644436532, 22545490441879745, 685221694872851745, 199341496922686049, 76618407110427349,
  22730410766320833, 162856863099704529, 523861254382731409, 234914457402249877, 40555179553083601, 811796529203106993, 726523237449601874, 217426264045307056, 10944128037802725, 848366886604834368,
  685274420189856820, 199477858913108577, 722195779998123060, 271364092411782738, 744484842402677397, 162140170929554484, 271399500340592785, 816472101858068532, 740421387604411600, 379432856889337042,
  379432676604135041, 271399062105376385, 199477807508673025, 5261439112201872, 217510584098279444, 780478438393988100, 22522603617076432, 722160698490770673, 270428389554457233, 224759316518801649,
  469870801136648416, 22528806843779729, 469818145261438241, 469870801076241857, 10110593
]

private theorem sub_8 : (check 29 ⟨0, 0, subWords_8⟩ ⟨657655645870358580280060293, 47591755856741280577873678076604232871267803332683, 52811267619441459726007177575841479813313795194963⟩).isSome = true := by
  decide +kernel

private theorem ref_8 {m : Nat → Bool} (hV : Valid m) (ha : Agree m ⟨657655645870358580280060293, 47591755856741280577873678076604232871267803332683, 52811267619441459726007177575841479813313795194963⟩) : False :=
  refute_of_check sub_8 hV ha
private def subWords_9 : List Nat := [
  685094133720121713, 58707479697064545, 235388625969336388, 216934968235987637, 649926928296493249, 234222374996822609, 252840740329197777, 22633485533450465, 361696552568554564, 975276950179496517,
  23157073218916356, 253349659509593329, 271399073864712757, 685116004599091861, 828673157120606817, 94840832202214113, 163413851119027345, 5300935614014610, 830598246824088721, 36276428246058004,
  82230297246188688, 112665381571760164, 164540970237629585, 22783238338585620, 289638357968965700, 94615178931343506, 582513908507022657, 776501510083707972, 271606367239996436, 163414423066838036,
  234399593118532628, 23157159084917984, 23139463820023105, 578150136334046433, 235423221929936064, 76565816342549745, 654412936144716900, 112647407115912400, 794920707733132529, 4531091965984793,
  744484894332421140, 199478421654442052, 252984038020940820, 36667872151392481, 289413489339122928, 271434929358852661, 270445999113306773, 198194209236291825, 4513805779342018, 4513840206447841,
  252211819711825121, 5280045073465569, 58556949783962644, 271399710660756580, 289551014423675541, 10909544607679109, 199289374390734852, 361678908469510869, 649333498117801012, 685867713248154177,
  162359607863364273, 690494677811709168, 289378271326552096, 5125099703243317, 289466237658105089, 433546541539104033, 36039606044608562, 22523154430869648, 636416060762079289, 10294419543819268,
  690529659784594500, 632246349173622272, 130608994673787538, 271434258005431537, 217426315584737941, 253573804206523109, 5142674776532690, 253574410904129636, 22522655206948896, 813183598135955497,
  23245034182692873, 487867625063564372, 776501510370117249, 819252300019336212, 5208593834165488, 654500810735108121, 252430466732458016, 289360700953544929, 253349473576732993, 813252952160473685,
  217321365086162953, 217510563176649985, 5297688850121732, 271346285932021313, 632245584805528833, 921797203978339332, 289603671075389449, 36039125041333537, 776468051687408928, 253573924272622305,
  10891368525464612, 830546139795407876, 289621499956962450, 775749444298261825, 216829432185230049, 5121027130556609, 5280199843960017, 253332101716956369, 253331887053079793, 4514235343439089,
  252963765107741905, 198316747891392737, 830493672209597648, 722371448075995314, 4513789624682161, 5265785602364625, 235318133123634385, 780478438339904181, 4733621080571936, 5142760559023425,
  5265785602364625, 235318098730341585, 780478438306316981, 775381321882666624, 162165480953500337, 22522655207014576, 636416043334030593, 271346985591656452, 271346985591640725, 661
]

private theorem sub_9 : (check 24 ⟨0, 0, subWords_9⟩ ⟨159113981265271393114185165189, 100114470996640700344166586291255348698650618364939, 53644961466993335936331888706789344616182096601235⟩).isSome = true := by
  decide +kernel

private theorem ref_9 {m : Nat → Bool} (hV : Valid m) (ha : Agree m ⟨159113981265271393114185165189, 100114470996640700344166586291255348698650618364939, 53644961466993335936331888706789344616182096601235⟩) : False :=
  refute_of_check sub_9 hV ha
private def subWords_10 : List Nat := [
  632246091223811472, 163413850931397952, 235525308475982868, 162346346139898549, 740386254986694801, 22712800707093586, 93046825813230785, 4733621098446857, 94597587311772772, 686096579677459697,
  235525307758627473, 10224068332193153, 235541934792869472, 654412866853540706, 95390743917580308, 326706774874326225, 252431600553444199, 4768839662143713, 76583808078467097, 23157073185936625,
  327233817458050273, 217510047276606994, 36230044692202580, 234949366614508720, 94598223667155153, 780478523588039905, 361661450303178112, 23276300392384945, 199477832543601857, 217510429513155604,
  253367083559257124, 577117402539512405, 632245765562089985, 271606504897102852, 36685447271957588, 654501030737888400, 41189046899281956, 162325610268660881, 668011864161013905, 234398321225271953,
  289378907550978257, 22843060137674049, 40554993779164196, 162747014496617681, 780478472047825041, 201221314454996036, 650278189126616100, 163413850733036580, 722178290924880932, 487885454089162761,
  630720707352864385, 776062799575581233, 684557917473195745, 848613709982995041, 234380729181683721, 206850333585969361, 206850763133273092, 780478438393988100, 4698402198308528, 130609583085441044,
  852500864517772481, 834504041195290656, 852500848110142468, 325701991449904272, 235317488427122720, 775381321898791605, 22765628955853489, 76601468916928548, 672409707554149633, 252858229237780500,
  289637974558146785, 22523054723715076, 726488035881489729, 22523089016360964, 288459263583065345, 40537453233180929, 726488053061358913, 40537487525842948, 776501810428515585, 200603732433765396,
  253573993608741892, 5142760608780292, 253384675123860801, 361766337997984341, 672409707537417904, 253349474307588128, 22523037443166805, 235541967961412833, 201221005867451396, 289603670480095522,
  10452149433189825, 780478438393988100, 235406094053393648, 975225086855693569, 379658157403275273, 776501509664852705, 198194363821543444, 5318544996700337, 852500864517772481, 46358401370064160,
  234398321402365104, 253332518345904337, 5265785635213909, 252412720451896356, 361453457029415137, 41171557610951237, 654501030738335041, 361766337998193700, 379675848813020896, 199477831975699889,
  41294582654177986, 40593558508750049, 726488256213075028, 4698402198308528, 5318544980677825, 4698402198377649, 5318544980677825, 632246091224175793, 5456001327793760, 163413851320271972,
  433546872504058948, 162962072652043793, 271605984969916561, 360604818543219426, 433546252426873153, 668293614250594821, 577662043181617239, 235387874169211457, 76791214943831553, 36039485700834625,
  270855138640577712, 361766269345665265, 582513637371282500, 234857436649161796, 112682608685320401, 4663183465976977, 199324404328468500, 221961749493437873, 41360948522993232, 163413851303511108,
  198204393863578692, 776432850534731953, 77376139051410866, 163413861098833473, 271168396538889424, 198727244611326193, 582513602805956896, 654500828305294372, 271605795309028388, 360482039764422676,
  487937993141324097, 28152515804598773, 36056289710179396, 76984918261073120, 199324331313452465, 361436050566485233, 271606077163455985, 577662043181584393, 577661463045753409, 77112513992348225,
  198186303644763361, 235541813561376945, 433581420500452576, 253402801358574085, 834504109749965313, 11085827296937028, 76601120793167232, 486433844768244945, 361453659948614065, 23174648208314949,
  668310196901315652, 216208762330976276, 201097997953634497, 23280184127923490, 41167434057729217, 41343527033734657, 975259340627953905, 672409707553493001, 216934968155213828, 487989992585676016,
  235542334477124644, 36039364334453764, 76600780414747872, 582513688440214913, 41189046801731588, 41101257586775425, 582513822624388481, 163414419123471872, 487832526150419090, 361488861517497013,
  10909545583478385, 82195282675400736, 5142760659177476, 361489329753755668, 234197164997871217, 324986209314083025, 201168418354827553, 199412085883479044, 76565781949371825, 672744230779327681,
  271605984970032272, 726488036112826400, 379503057141235888, 77270689081479621, 559155814766941521, 58575041192821233, 289413472764265540, 289378508117934725, 76583460118119045, 654500862144091457,
  726488036553262148, 40554852262331632, 22712800707826865, 40554628706342145, 23227459160380673, 198194033360246017, 325425348329099441, 668310248474301061, 289466248881946656, 361453474259665541,
  726523254629470789, 199477832593966100, 22800848179692564, 361471066785514532, 198867844610413125, 235541970378064049, 216208676482155588, 654412935573243104, 487867624979678276, 270872627747246581,
  289568503732027633, 235423239126418053, 23280184211821237, 113136981266089153, 668310042399999185, 201168435669173316, 40744808582489794, 94615196795094116, 235525376490263761, 270463608496014005,
  325460532734791921, 271606470335861381, 36843742405510576, 726488256115573952, 726488053077738720, 289603791405450356, 834504075823727237, 40744808583087696, 726523238105220212, 217510584098344996,
  726523238105252900, 235541934792820272, 36144285168682224, 795238621364125872, 58551989248741380, 559925202005656644, 361731633998169617, 325389481561048561, 324269860678255937, 704110827372876065,
  76914480505473713, 4698402198214161, 10910146273723633, 10944007762068484, 270410780939305988, 690494509331710193, 4980152661738596, 217408978190832833, 235317686010151653, 217303824389378741,
  831179371469554405, 36843742489055300, 559925507249079488, 361731633262070289, 217303090504156657, 130816801349288677, 325702530855617969, 112943277547840580, 596147513071109236, 690529710685300449,
  325074118523667888, 216208762532385057, 219006757564846273, 5318751470752599, 235541934793004225, 198193878590014704, 433493491142853856, 510403300613936561, 834715250392908868, 76571521267762244,
  560117621553710305, 253573959249003620, 10945021256926244, 4856886727016480, 112647170059224132, 510403300630664529, 672744368550183972, 10785592070898724, 41184751767766512, 36681443372728377,
  22522741190295728, 510403214697764177, 40537418873458692, 654500810587706689, 22871285235367968, 40555182925628452, 361471066651313204, 23157159118279237, 289361311455319361, 198168591367341377,
  654500844980667648, 10909699377692704, 361418754901463044, 361418278547719617, 433842038217868737, 76879262016324325, 4698402235696353, 40537590739308596, 199324331313698177, 666543277655590145,
  198194260809421393, 41347548489765041, 10716374445196545, 560118304301191220, 112664813931660340, 252237074118956209, 487867658915725537, 40542861604866497, 650120696705914177, 379675731762877153,
  360298298211894705, 41308842092429633, 379468492284432436, 198815033710056833, 722354333245558961, 58586619401240585, 596095007396926801, 253331887054620337, 10452749604291841, 325701991449937072,
  216420412967567392, 5002040350609601, 379503522155171860, 76565953798803909, 379675883206317249, 41343527444463625, 253573993184498945, 289466920054394916, 726488104634357073, 668310196901220388,
  235423070550163488, 41294582721319605, 112802403364045892, 379710950943835393, 201221314064974277, 361661333446541344, 41189046751384133, 487990393008361524, 361453694342086848, 4856886725739077,
  379467855794881572, 5142760625541573, 654500828372337700, 41185043306316836, 235541985141265729, 5280199843512544, 510403249090613273, 112630197283508244, 704181467223758145, 361643723871242530,
  235370265103156673, 360298177835238721, 46184644996481345, 722072600188634704, 76618407664976583, 722072600188785857, 235525342630494217, 666543399189956033, 217510584098230865, 289395862991487008,
  726488070274159237, 235370999457042436, 270445998920828353, 253573804307284209, 510403231877366976, 379503522155106308, 594973591667282373, 36843742405822993, 506005560219665664, 506005560219411746,
  324968634243916804, 40744808785084705, 77200354630505793, 10452629093483841, 650191065416697568, 253573975812736593, 453317169574659108, 379468127244681225, 560066279097488817, 40536805097114129,
  650191065416602881, 324524413181101649, 217510030079983905, 11067721073902628, 379503831443391524, 253403041876791364, 834504161339904337, 667347690237380016, 217510481086239313, 28152584507573284,
  325702528473056292, 829477276822717872, 252413309545911009, 288266184704430305, 379555885007308096, 77253320482263493, 130679195114488948, 487027920721220929, 830598267746161073, 722354470751912996,
  379468092851552265, 36039124940555761, 708737860572022016, 136308694194652480, 559942828249400324, 668293596969996917, 9857
]

private theorem sub_10 : (check 27 ⟨0, 0, subWords_10⟩ ⟨159113981265271463482929342853, 53346418558495663955124500951130806041423351120395, 100413013905138372325373974046913887273409363845779⟩).isSome = true := by
  decide +kernel

private theorem ref_10 {m : Nat → Bool} (hV : Valid m) (ha : Agree m ⟨159113981265271463482929342853, 53346418558495663955124500951130806041423351120395, 100413013905138372325373974046913887273409363845779⟩) : False :=
  refute_of_check sub_10 hV ha
private def subWords_11 : List Nat := [
  378778921494511985, 650277806772635985, 10802977897104436, 296905128836105504, 22712800825720864, 235352685116900468, 131331425337201365, 650278274942026897, 684557813436122116, 669577568752505441,
  199477953401225225, 58569478255133716, 271536616421672052, 744485010929734293, 4698402198259328, 163413826167096545, 816507235446506500, 10926191969272836, 163295310738310864, 270375561481311473,
  636416043333477617, 325544575921062980, 4768839863861861, 163413826453734881, 458296892180562964, 324540871687192608, 361766235019432225, 546520041416298505, 56335098962808852, 546519972652337330,
  22563082628810788, 22871285475738660, 830969709637911745, 217320931276652553, 5162261418657185, 4513652502988033, 540442367662228721, 162377217976517089, 36703108210938001, 136326252252610752,
  325650111857460276, 271606418846634597, 361766320751133812, 36245556623904788, 289360683921982608, 10487299193652513, 270463608483365892, 776414643212501233, 163413850536364434, 780478523637780626,
  776414643417728084, 217356390795060818, 217321017260561617, 164540970238137553, 235541985291723796, 23192309130629140, 58569443895201828, 780478489245177041, 270226305077953636, 217321464894013681,
  361436016173225281, 289637957378277989, 130696786918527122, 636416060530726177, 130644578546077780, 162165115964675329, 289395902521690257, 163295078728222321, 40693081187582149, 685955657137079348,
  163295078728222321, 10294333963601153, 163383288865179344, 58794425850627297, 163414474707174593, 59221106149819648, 252893705718568257, 271554139649458401, 649280532433129793, 200603732026643009,
  289413460999226420, 10927584412616289, 36346865810621492, 162856863065654480, 5230635639640209, 739317615369541073, 235370410978345617, 813111027961562433, 5213060667052036, 40537539015135268,
  217355861647115348, 198193723820659921, 10838230874408144, 94586057535063092, 58557260566758721, 361506239409358033, 234452420633740929, 198317967443462353, 559890102908880128, 58568789986672649,
  62594528149803129, 690494526952080500, 163414474673505396, 451768561989615792, 164664235798832306, 5190833109241860, 41120963984950308, 686114072576656500, 94580644550660105, 560117887688824065,
  957368174579483700, 217355861559443465, 164416726615381201, 235541968654124084, 5142760608780292, 40537418873491476, 234380729756369972, 206095364587114705, 130805654198223988, 685309329452750033,
  5261697276187233, 217356390795109412, 235541814205662529, 162139981816824836, 345036989374926993, 726523323332175378, 10891162299958276, 361766230790948272, 812566088105788436, 296922274446148832,
  22522553101860896, 690494475378869316, 163414474673505348, 252413991628014612, 271364491878355169, 650278171845874245, 253332084520339152, 162165326519502081, 4513927146996960, 253332432648176897,
  58551748764402945, 217320982867137761, 217509822622747041, 813430248444232708, 253573993167208457, 577869231019790738, 22522406352636050, 289603671146366177, 577869468295126529, 289603670479702194,
  686341556422804993, 40691980485478096, 77217843770873089, 5121027572204689, 216217867009098993, 253574462477258945, 271605983862734880, 22965690548093988, 57017650471638273, 57017650471394482,
  726488273194998994, 271364577777717268, 812565525233191553, 744485062439011520, 270374341719590112, 23139498279866609, 308587423285544052, 289396568473325577, 469765265082696245, 61964099391607425,
  22765628973842464, 198423624281228529, 469522278499221712, 200537737321826945, 289484457331664466, 271364474715263621, 289621465614652673, 811282970116063877, 217408689254138577, 744731132956918501,
  325667652063395872, 22522406000641489, 834504109733762305, 325425258452681920, 523790868492272229, 234914457335124629, 253350076172226769, 36822318635909685, 253402307186803856, 216829432299590229,
  289448859665465537, 253367668391891509, 271382062924715249, 271589289359524501, 811374969120379541, 739963753668477649, 28870001953391319, 58707478506079456, 703691849674114289, 740403437868108433,
  739317374867482322, 216794247977783953, 235440663122460865, 253349693902478737, 559819665301375473, 253349693902300226, 650278171845874229, 217356098452801232, 130816801739638017, 325442523902891505,
  217510446994870885, 324700506863928544, 198920569679270177, 740421576666858704, 726488121831038130, 523601375608803412, 721303217275720341, 10223965218837121, 325701921674625056, 744731559101416656,
  523583749331780628, 41259673425318549, 40559889421550881, 28152601821611265, 200974663508264160, 577644360984749060, 22800847562904113, 235335381376750801, 235541968078275253, 582548753023927300,
  235352667970552836, 685309329368158901, 130816801853096545, 58794426466829537, 271605915635156209, 289637786071598196, 130661568153129106, 560083802564220369, 217510481086239127, 776467948692047104,
  198406014248896946, 95302868738983120, 36790983077811665, 669049784884215984, 131155675127484425, 451715785756919185, 631230983827971729, 4594465684623921, 271571731835502617, 740437562451691089,
  253349693902471200, 253384675128920705, 10575379023565397, 36685447271862308, 721794423893180560, 40780027306971410, 289395880628585524, 95023369594901125, 40630291857589889, 810658483935642849,
  270463608428839633, 130887238593663217, 43949700264905217, 41241892079325220, 59115690687320116, 11068459942675713, 131296515779609716, 289483876015424737, 253573977078355441, 451803746815968768,
  58569561319555255, 36258818472678657, 451613496456773872, 59256290588807669, 59487532767134977, 726488139632477300, 234381387502929012, 131045418163486929, 288851876294774962, 963191377356673281,
  130643993390514208, 5226649893721489, 131313884542816281, 451715785255699857, 558693984555258513, 271399276784042481, 36073881326847233, 744484928137611408, 44192795447248112, 41241857719636020,
  289621314889008385, 740437528123459073, 41237871471100948, 235541933601772753, 22965793610695700, 235335508062931361, 722406272050156213, 469539865736365092, 469522957522263729, 36091474199758321,
  136429791432261920, 632088365781696656, 636416146430287122, 40734158373471348, 235541935866024193, 40554925244059668, 136273662310864273, 235352685079168036, 40555058237051573, 709841
]

private theorem sub_11 : (check 27 ⟨0, 0, subWords_11⟩ ⟨657655645870464408274233733, 94268464441861936976640648697669468016001780023819, 58748618027244603083808229888486668008455924089491⟩).isSome = true := by
  decide +kernel

private theorem ref_11 {m : Nat → Bool} (hV : Valid m) (ha : Agree m ⟨657655645870464408274233733, 94268464441861936976640648697669468016001780023819, 58748618027244603083808229888486668008455924089491⟩) : False :=
  refute_of_check sub_11 hV ha
private def subWords_12 : List Nat := [
  631033328741794177, 360386619398930993, 36245556523567425, 780478540750668944, 5230876406531156, 94840832969065572, 200448066406532241, 163348500015228434, 234346765121701073, 453246680285860049,
  58794425974816777, 361488658971558980, 77217843770348101, 288460398046446676, 361506420385038624, 487607364585816645, 112629594813858261, 361523859935532353, 361506870333051461, 361506853253894725,
  831179371839013445, 325701921438581904, 523896490112853170, 325512723888607767, 95285087590945381, 486399568228336929, 10961376391467441, 848560692658800224, 235441433195062866, 162164865062536769,
  58551417832652945, 325512672265770273, 780478557980725893, 98676359908508788, 957772983954605060, 360553210342162441, 487989683399508289, 672409724716585010, 253455112802091184, 38598597407282465,
  325478176376606903, 325478176376573956, 379746118387811412, 486706828581192788, 452667375466074545, 780478489393545225, 59305098128606260, 523006484386612545, 198194192157069777, 22800847739257040,
  58568790292890676, 505882277361292609, 361696686180935186, 253331887305935297, 10716272439657729, 453105788212446212, 325477691077699090, 686342290894049617, 289586164872332372, 487989709893617714,
  36667958034564736, 56947625307587760, 253573993183863812, 288240703453594644, 379450263470407968, 5002040283500997, 361435865233556500, 649666860661428805, 668293084451228241, 234892654780926705,
  361506853253894353, 654500879521759813, 58742698462707968, 216208607745790036, 510403537944151264, 58871857139876980, 505776573317989697, 654500879612397121, 540908508285305940, 163413851115143649,
  199478576206155844, 113229065816707076, 162926922673231169, 253573994274390161, 288241064430780592, 654500827784054048, 40555011059519508, 77200354697647393, 253402255647671873, 235387857406625345,
  270226305530266849, 199478576239694065, 690529625017909456, 362857838370029600, 361506250552271876, 690494440430637637, 5177910637907972, 94615833100193812, 690529810577462561, 5315263839389232,
  270226099522569505, 4663183466531057, 130697526818967588, 221961835493676209, 36826133005747344, 361731633261495472, 816472051210783249, 667716439515481232, 235388157934232658, 271381481447048417,
  289586147625616021, 252430467788210821, 289395880726086896, 726488070274175621, 76618407601243204, 744485045175735537, 198885419781263412, 95387255347331249, 324968634210981121, 22765628972630305,
  361765988913651265, 77059634405380116, 361541486481184081, 23157159185420869, 360944946662430225, 36685447174312257, 505586474603987136, 379710847398972033, 672409724750139845, 58551834462179332,
  235542037972735201, 216208659318919906, 131313850183288032, 131313850183685409, 216490850854929633, 22765628805039312, 505882075028849700, 672743907520710866, 361643707290944548, 252236988135178821,
  288939837141045473, 5160576431984897, 649926842820920340, 650014820330981969, 235352673504331345, 540442539780015441, 831144153107186145, 848349586758337540, 560083599774334985, 271605770425566785,
  4698402291012322, 10715274950280481, 58901148513533984, 654500913666450500, 596148007625589764, 162803897646190601, 253557350321160337, 253573779729925585, 112664813965132852, 198388404907103409,
  4531092487128304, 112647170226947124, 650191202889045233, 235387857406151265, 10575757350258129, 235542037972305072, 708737809082574562, 704339676639102560, 523896439191453705, 361471269331468949,
  704040440903504497, 235542523270976023, 668309651978437872, 252412720368124964, 40537140741046528, 690529642655204404, 690529625424823348, 690529625424823348, 216420412782003440, 40536831503401216,
  361541504299680852, 5177910688305765, 130614922872211041, 690494643469128993, 253573975836525888, 76572002472117284, 253402285178569844, 744731353043505749, 686219999874090208, 324540854339380626,
  523600669945694497, 10786520923378325, 5230876224966660, 4821362792532257, 40537504923832356, 271606363296732449, 10802891947365090, 163413851300381904, 199478456064462852, 963191377256285188,
  963191377256285188, 848349586758337540, 199477953401202514, 325701767462683700, 5177944980852793, 458823437873644833, 198990904080762144, 560083871333355697, 136587175759217269, 452825636337566724,
  596148007625298775, 162768747633840983, 361678908469510289, 289551014225791601, 325701767039008807, 10945072746153028, 361541504413680848, 505882057425207909, 505657176645813841, 704339796898207217,
  668011643835075090, 648713148938340977, 36086643334107713, 289448690874270928, 726488139010413189, 325021359262453764, 234398321837949217, 77288229744758993, 379658140243969140, 130679166539908561,
  252431600603288785, 100227087010612464, 559942879789007924, 704181381323826833, 505794264941209106, 36681443079588465, 744484945367614672, 780478558619550836, 271606001077272768, 704181467223254754,
  559943133878560385, 271399062558361217, 10716529248634177, 704181467421557812, 270445998920927873, 325632587836655857, 253573976105976421, 288266047282545716, 708737980915057984, 76618855028428852,
  560066059585258612, 360786411144663669, 708737981029142849, 726488070472564928, 379520683687018528, 5002040300278213, 289413937421878388, 253573804256903813, 452649628178089248, 669454629477557842,
  131278700254635012, 666850813591979233, 216864909048271441, 378548694000402688, 58586438782765393, 560066059635770833, 59238922090304117, 510403537944384849, 361766200576115764, 216864909048382580,
  722389517218317536, 289637785454792708, 957334450899190836, 130661568447070217, 560083582447146449, 59238922090304117, 10584529126849
]

private theorem sub_12 : (check 26 ⟨0, 0, subWords_12⟩ ⟨657655645870816251995122053, 47500590758127632884777061188918994771565967573515, 105516670465389639472850315228611210665683191334035⟩).isSome = true := by
  decide +kernel

private theorem ref_12 {m : Nat → Bool} (hV : Valid m) (ha : Agree m ⟨657655645870816251995122053, 47500590758127632884777061188918994771565967573515, 105516670465389639472850315228611210665683191334035⟩) : False :=
  refute_of_check sub_12 hV ha
private def subWords_13 : List Nat := [
  360905398013100433, 162346346089941313, 235541968565850257, 22523020280090628, 94597587311772756, 22712800707794129, 217509798540313793, 10786468092134608, 95249903218872324, 5173224377107745,
  217321416575504404, 162764623280064097, 487762071473307793, 685063279479902677, 487116036451160673, 36685447255052721, 780478640625468592, 206551197488972992, 217321416575455252, 163348500015928529,
  22677582635287761, 28152636013528289, 672409841754883504, 672409841755113104, 36790983077332160, 234949366614508720, 672409724716585169, 23174648258646020, 650278167902868689, 235335381376189584,
  4733621080457909, 5072494893995425, 325021359145669841, 4699502933999905, 23245275050086441, 4980152745542849, 199477832711324740, 834504041786704900, 216843038324081668, 523144833470124225,
  162165583965622737, 200501049273913489, 200501049039081481, 163414629174775817, 469765265149870112, 270226786215396817, 4699623310672113, 130644475651330153, 722213560965010721, 469765264940813106,
  11067978973578705, 469765450709255600, 738601147797587585, 776450270720709265, 198169192747322097, 830493569345245361, 830493569345245367, 252361163543216311, 325021359162149089, 58586568885043489,
  58569010019226833, 510403249074279761, 59305098128606228, 10328900950820289, 379710847811224992, 289637974558147013, 379450263608837140, 5213060599910853, 289378271061427457, 22994550831481477,
  543003422620026049, 22713901443481609, 234399593252733988, 672409724766933201, 235335780994024468, 487150945928499893, 199359072315113905, 726488104798716661, 253349473752891424, 510403469405852245,
  578150415171866628, 40554578190712864, 130679194841710713, 235387885997184209, 216934968286270133, 776468103575982273, 505758912122896393, 36038883836298833, 253419893855306960, 5160249715593813,
  162799842728559652, 308867200340705425, 379798448835219508, 253573958842138656, 289378959124123668, 487572527100514949, 94585782071330385, 780478489244488337, 200692982407119956, 830510972421563396,
  28152087113319508, 271364333164971152, 289378972428014849, 505776487616086661, 234222375282297010, 687452690247078097, 669437002831112018, 780478454857288498, 22712800707528112, 217510481086366913,
  726488273194812640, 130643993710281968, 23227459110049025, 271554105444664561, 740438207363683585, 848560830530389012, 780478523769028617, 235352684609323040, 5157191880315573, 739422859281059865,
  776397494162576017, 94788004087106289, 11067875894232401, 780478455032758304, 469870886787433680, 921639870870344197, 762185991071570
]

private theorem sub_13 : (check 23 ⟨0, 0, subWords_13⟩ ⟨657655645872223626878675333, 47501842039002758965026546008528257293467342864907, 105516849219800371770028813059985280078474646128275⟩).isSome = true := by
  decide +kernel

private theorem ref_13 {m : Nat → Bool} (hV : Valid m) (ha : Agree m ⟨657655645872223626878675333, 47501842039002758965026546008528257293467342864907, 105516849219800371770028813059985280078474646128275⟩) : False :=
  refute_of_check sub_13 hV ha
private def subWords_14 : List Nat := [
  632246091223844272, 92993550706869824, 595866054649069577, 216200460141363797, 271451850406052033, 23245034165932693, 217373470912693489, 163414436320335057, 458911106279326896, 685920455077609504,
  672409673177390338, 198406014882022452, 674698372309864625, 41202073019286564, 162799842795635780, 94597772644221073, 235352685116900577, 95232242427695829, 253349625116447953, 199477807492580593,
  668310196901315604, 957668805143888916, 235352870382239753, 816507269067005169, 10417547582309396, 163414436320167472, 469818024494546976, 199289460239634949, 686341640391037653, 740368439281075344,
  199477831927023698, 217510584098295812, 40537573374840836, 672744110520227025, 22712800707232912, 235353304527701233, 22528119916807457, 198194209555383537, 596059806042706097, 667923648754172501,
  834504161339936788, 41259432725906624, 22545490912036129, 648529155383182577, 253573804156142145, 325056543567401362, 46166485823983905, 199341462832711072, 379710847575048917, 577644605496889797,
  325701742276725329, 199359089427579972, 505604462313444545, 36223599647524449, 726488070274352320, 23227459142979604, 834504076146443316, 217339039362680416, 94788004087679569, 252430467788838145,
  237161841955999969, 40797636680230290, 288389347405137153, 5002040300294401, 22522882941816852, 505811671991977012, 668152601468556817, 162175303328736913, 505723711057952913, 198193577860941393,
  672744334039208113, 596059805861496016, 5226615966569045, 672744334039207961, 252413991069074608, 270925438846521569, 379450535058817265, 325513103184777669, 22528532099302817, 726488273195242753,
  667242206055302164, 217509823285690961, 23315368600735764, 40555165560934436, 217509823390090356, 379693289584149712, 23245034216264133, 271554105243419889, 234399592559875409, 5067925296795857,
  41241892210380825, 289621279862195409, 541246900670583505, 198793420877644257, 201221263598817457, 235317634420211721, 10451082636432053, 36699052642026500, 830546053630706864, 780478437819301897,
  831567500147885060, 704339456719589385, 22748019557548041, 360323796140803313, 22522586420692432, 708737623241905649, 560083600282207300, 811340059877905013, 10944145234449105, 596147715252569744,
  217509822798676565, 22523140505718788, 217373470291055825, 831725039548224229, 252361163543216137, 58569336272865505, 22522620814251185, 4698402198230305, 325390129630859284, 816472050323835026,
  217356511171757232, 666542729158280401, 36790983191450193, 5265785601852608, 22523140505653268, 216208191116776641, 543126069319831745, 543126069319831561, 216208762330943497, 325702007540383937,
  40537504923815940, 690494509134009809, 740404070296355844, 10451099618125090, 684557349512479748, 36258818439660129, 4514425328599216, 672409690340742385, 58741598318724100, 252236773824480497,
  5230635639640289, 234843830661829873, 199478507788652753, 217509823306482772, 672409639489848404, 163414457426576388, 253573958656541904, 22528085557101572, 667663119595062513, 667663052621629041,
  668309565492315761, 80485850026231840, 198193644733678660, 10329518335070385, 40554391863411716, 199478576206057543, 234399592560019024, 5230635606085841, 776291751887000817, 559837443256230978,
  216207977040906929, 235318222898860225, 235542574793757365, 704339456669450272, 740404070296069777, 216208762330943497, 740403438094090433, 4768839637879042, 704339457093420148, 704339457363708561,
  704339659408287377, 650278167902168721, 4946051488433296, 4733621656273972, 36230576177890593, 726523254612870320, 458823437873611780, 76879262523769860, 136308677716592081, 582548955423524560,
  744731301454022144, 217355861106016288, 199289477402727141, 234346765067322101, 831179371434770641, 560083582446511108, 744484876597596789, 199478507553722372, 36125126241272884, 708737623275062512,
  5230876224966660, 131397910864839716, 738600323313714705, 217303270304023185, 199289477402727141, 217509822798676725, 595641309043311732, 595813295161610865, 830370097527793265, 235541934792255202,
  559890051990013168, 469522561999340149, 360482125815203281, 672743942308397392, 672744420173434884, 5072494943817732, 58586382411924532, 560083974379541921, 199478503694489105, 469627826280366112,
  40555062783676933, 198850510190155041, 130922457543508145, 131296515695695345, 708737809032795633, 131397910831547508, 10944145352312321, 22748019439584912, 199411899895989745, 708737623422845685,
  668205124171580532, 198291497563476657, 559802176387612849, 831178238670701173, 23227493569826836, 708737623779607668, 10329483874960420, 830493586843976820, 163414436319602402, 199342129826759732,
  198168471057810689, 253573804206522545, 59005738874782772, 289360898735887825, 289360684274500897, 523600641405568289, 201098015452222101, 76879261982736393, 577188029250569441, 217510429513028097,
  289413472374194208, 5213060667019909, 289414091923050516, 36681443372728965, 59115690539549888, 216741677497783633, 58917691620098241, 582548804059420113, 510403249528194100, 36593396715177012,
  560066176135398592, 543054566704288373, 216987727583776777, 505586474603806913, 130661840019150289, 379555816943338945, 59274072102588869, 10223948039538113, 253573925488395872, 58848117832008756,
  59093785771164756, 816472101891949809, 58811833847923104, 235541840156772626, 198194260809437220, 41259432658636977, 76601486315291905, 41184665868653745, 666727548147909684, 559942879516230225,
  234222375382173313, 740421559752151249, 708737981045854217, 216900059060765732, 379520852212875457, 271399062506964465, 59273831332762261, 10838557674685649, 379520835016410320, 270226579367937521,
  722284015940358385, 58794425823798546, 4874411002434817, 726488256081825849, 130816801130497616, 289484078431474945, 131102830081610373, 216208672622777601, 726488070274175169, 58569272146841636,
  252236970939094209, 22651077720099056, 289483910278284340, 726488139010429573, 4786449245503520, 379467855794881588, 5213060633465285, 726488070241260801, 668309780271613072, 744731593478375040,
  324540837378900000, 22546398961811776, 510403215120385441, 40555062784099364, 708737980831307089, 379693272858444820, 726488036566254021, 708737980831499904, 378654487549755424, 559629466996015441,
  708737946471125621, 687241138630198276, 458314363939344393, 22965570757886996, 379433103735113121, 22522406269207969, 668310231546496337, 40727199217223296, 524037176750982593, 739387674942542485,
  379450449075405457, 23210125071339973, 36223600030991428, 379798048412532976, 458788167135291218, 560065973551711252, 510403317810090613, 40554873637425172, 708737980915193169, 252236953742345856,
  708737980831089904, 524037176532747316, 41259673593090709, 36751881226634689, 582548804042146992, 40903293177987328, 559629467620197428, 41030837319258741, 58586399524602932, 582548804042429777,
  324540905879159984, 582548804042000608, 58586399402967360, 560030771529127329, 510403249073820277, 206112922346652724, 22965570757886996, 58568790225880116, 378619302959846737, 4513927397413201,
  40543170993964449, 505568650676651457, 469870800876751345, 666727547397360241, 217509823285690961, 131331425273332944, 744731593478395121, 739317615835677732, 216671222934557329, 708737981012365505,
  510403214912471072, 40554873637425172, 740438207363732689, 795643431829570580, 235541813510995977, 11068355571434500, 11068355571434500, 235541814035301380, 5002040283516932, 22522882941816852,
  23241082377815076, 10611027537724609, 4733620929627328, 379432676971939153, 780478437677188513, 379450263352852512, 379450263793550753, 235335075717694881, 36681443288761013, 505987864954340544,
  325512875449788049, 289637846602941857, 58569272146825236, 505987864954606929, 23241081661130385, 217373487487501569, 217509823285691109, 5002040367403012, 40554391649207332, 4716011564274881,
  379432676971939153, 834504041019590049, 830511092714784336, 722406220594532388, 22730410073671312, 379467855794881572, 36843742388294085, 5072495011103936, 217426230139765796, 40744809238512357,
  136343895763567953, 469539848388428836, 505656808954692101, 469870800876947969, 469871003808310897, 9841
]

private theorem sub_14 : (check 28 ⟨0, 0, subWords_14⟩ ⟨657655645873349526785517957, 47500412003716900587598563357544925358774512779275, 105518279255086230147456795710968612013167476213907⟩).isSome = true := by
  decide +kernel

private theorem ref_14 {m : Nat → Bool} (hV : Valid m) (ha : Agree m ⟨657655645873349526785517957, 47500412003716900587598563357544925358774512779275, 105518279255086230147456795710968612013167476213907⟩) : False :=
  refute_of_check sub_14 hV ha
private def subWords_15 : List Nat := [
  324682897784357121, 505534162272260385, 361765723819197921, 560101600908690436, 38526891985190921, 397829705327527248, 162140016344499204, 76565601762787473, 415531837236331620, 524037141867532741,
  252713350265849313, 217355861273952528, 130763973049472369, 415861892571366769, 451613427471770628, 510438502165385717, 4513943403217924, 600510577424470850, 379797715051251716, 130763973691982852,
  396563264480642417, 744520078116373872, 469906106007061620, 131138100470600165, 324770944802784625, 469941561880219937, 4856886467462721, 10943887402452305, 650103173172102592, 5032980996950753,
  10944093745464689, 10767724641142160, 600510408944664624, 650103138812101824, 5090035573461001, 648529033899181425, 163414712138531393, 217510343815234676, 10856132647470084, 55222530500317188,
  415669396427998018, 217509798674433521, 306491603631228004, 10697579584082193, 131404285397550132, 4944933829379441, 4962543296054753, 489451605726873073, 163383103494651913, 487814916683743429,
  217391114021276129, 739720947456169233, 10839347829936865, 415531869158081888, 5002074676793797, 217509798354503025, 5225983398707248, 415862172662436562, 578027935757517892, 939494684826322978,
  10855926472213508, 76565628471984352, 4804058935559505, 379503040217367604, 397813495737390433, 378312970390737445, 307410261702492497, 46199538599559829, 397517472596772112, 600510749206926705,
  54449311149474852, 40570039065346192, 397517470699896905, 397795683871393169, 76571864916821393, 38845077238646033, 397795903550793090, 361714109826729361, 560117653882422625, 10856132647420932,
  38527042106672368, 397482839388573732, 469941544351716753, 451873994553756257, 469853328950003105, 594986922340123141, 650014786265055761, 4856886466972273, 162165431579821393, 469522772587991185,
  325701944105521637, 559138480262038864, 672409841754444273, 307618086311313440, 415461705498428021, 22523071853253061, 558944828776862945, 4962440849674737, 506022280641482772, 360927131402912852,
  165069218399654209, 22677581992043906, 379728526134494433, 708491449872699877, 325701991450265072, 162786563541369860, 795467423968940177, 794920863609847817, 4513532294366228, 596059569169597508,
  596059891760653316, 379798015126283970, 22522792779982466, 163413851152549057, 77288264218808388, 76566301741646948, 794920863609853073, 162183073173275668, 744520246760591505, 510403486585819204,
  162786236821426180, 453334710136885393, 469522544802856969, 252254390076838417, 112664767492341985, 23016438826997105, 253402255949579681, 740298328218473809, 489011456320749577, 10417444855268356,
  38580970810836288, 271501345693139207, 221961749741683349, 130644127455952928, 41259467002205457, 546520158521463953, 253573822262101328, 4513772913361924, 271605770340287729, 4751230313218080,
  669068890392200641, 690529590708551689, 542051540850246660, 10786366490773073, 686325570603107332, 54078673317275249, 654500793639206961, 542051540816692228, 4513652637517377, 939653152755876913,
  505776453222760457, 54259955049435617, 361418509969817649, 253332501266698821, 361418509969818197, 253332501266698821, 324841382245515861, 704322308089581857, 4856886466972385, 692712908711691601,
  307582919422330192, 217509839826851233, 290728621798310916, 654412833082295300, 654412833082295300, 324894210464662532, 560031043383480609, 307582902325477385, 217321206422971889, 307392820644201189,
  94597789840867957, 307618172080051425, 546432232031621749, 216843038307320852, 504936783542309057, 74856367886782913, 253349986245289730, 253573924297233681, 708491247392932900, 94615712958792788,
  506021846815692001, 704339900342780932, 55174010455563858, 560117774259144081, 54078935462364164, 957052855327477809, 94580545783074825, 55191757411095601, 55173976062270881, 542086453544781201,
  36685447104057348, 162786236656829488, 564516796150023392, 451490799055573012, 560118252727996917, 253573977078302272, 36527272068678944, 543054651580497968, 113088465700130825, 113088465734145361,
  510438451080152337, 452859393336444192, 415532542445309972, 576959227517538757, 306298261248954881, 867420684761977105, 10610855654739977, 505073414375228436, 613915857647636929, 253573925487804425,
  415845232137191472, 309096204876239381, 397813461427490825, 614021531157205541, 307618137708447890, 163330263518397777, 10732729563104481, 76566074291848384, 253573804630180913, 546432249113920560,
  740175131725612036, 379728508304951938, 253402256065955185, 38880381886612753, 596181955062539986, 55221907046548516, 252360550067048484, 41259467001565409, 112682354649318500, 595131800884958433,
  740175114226635281, 271451881375540930, 162164780908971489, 469906359979312352, 744484928109611665, 397447706421858308, 594485752488166769, 271606226982896145, 546520330484778020, 614074070284255264,
  217509839802468977, 130644681642004516, 217373504684283153, 704287123566613221, 252361163543216137, 130658316879923232, 77288264004244817, 76571985041802689, 378329861055956417, 306971845181083985,
  830247106774044945, 55221906363386114, 10855995141194788, 41259432641971344, 577746155187930180, 650277574880070177, 325702025843246272, 54079021160353796, 578115999417730272, 690741209300210277,
  112595029990592516, 469522561999918305, 378549999383904265, 510438485002298705, 11050643193529348, 10697665567491076, 813464299146281988, 307392975413978946, 744520027110638229, 866998351621801232,
  253573924313399305, 469906105507857744, 164910733606266114, 542051777508288322, 469747672748664642, 939529869745721829, 306457187202990089, 270269275318604049, 252237284623077617, 291081926743167201,
  614144796436473426, 95232242212677202, 270269047617590609, 672409673160541520, 397829937035362336, 23016473186291716, 397552640228443172, 618507418158060069, 397465247202640996, 379798294367326757,
  252262758342820900, 271605915008925921, 397830182000755748, 23016473152737284, 618507249951032356, 618507250051679300, 22783238288228384, 77165204601345377, 744484893761246561, 306457187139814468,
  253573822307926289, 270226458940998660, 415514250246963520, 669384295442289093, 5002040300277769, 4514132532889025, 10785695250973745, 252255506776016208, 744484928137203937, 614179503682601988,
  577640532585104977, 468385032782300705, 397535078755893665, 4513772310513009, 55243867096974420, 252236816169129185, 59273831218467041, 672409741930681585, 4768839661487328, 40554976733335572,
  58568790259369060, 306971810640581873, 577640532928708881, 469957957718197793, 309149170530305028, 36276427704812295, 397482271044780176, 5107610596430373, 58586382445413428, 23122009072899425,
  54414092300289249, 57018011580665905, 4751230412816393, 744484842776134692, 201133199858336772, 740368834918092809, 55222320179979442, 510438756659201248, 22522655206948896, 112611985787814948,
  744484893744469345, 162165480953516036, 740315954747245792, 5230635606091010, 5356427209639361, 54896023110714817, 22783238373343281, 618507198512071716, 271589289833514004, 661
]

private theorem sub_15 : (check 28 ⟨0, 0, subWords_15⟩ ⟨201358684515012635343496241669, 46861386594642713709702257358416280067656101396570, 100959424629058686474058681404575839731346419744786⟩).isSome = true := by
  decide +kernel

private theorem ref_15 {m : Nat → Bool} (hV : Valid m) (ha : Agree m ⟨201358684515012635343496241669, 46861386594642713709702257358416280067656101396570, 100959424629058686474058681404575839731346419744786⟩) : False :=
  refute_of_check sub_15 hV ha
private def subWords_16 : List Nat := [
  270639702255911201, 542069132981440753, 506021649366664689, 397570779699626064, 649648937711632853, 360534287642855746, 4514185263190337, 361435865149752340, 939707114825192005, 11050797912559625,
  487116036236526992, 650261640785170865, 41044167779224209, 38862600671560849, 94735176063526530, 5125065377633505, 363262769280599521, 4768840098971657, 10980514900362593, 5050589492233680,
  729268285850682721, 582549092979328144, 307669982333043904, 618507232316756002, 397482271013406016, 618507249496625701, 130609377094993012, 582549092979774785, 415461980645049808, 350351376051127697,
  649891843634775440, 253367217301831689, 216183367482803729, 636380876158013633, 5125065377091588, 345336331701224817, 95122582635347977, 468908072422835393, 163414423066644897, 216261349944184916,
  112682354192122049, 307463072204346641, 636380962124485269, 217510498282963988, 723550123863539792, 378906379718512644, 4804058369624401, 618507249530179890, 740333069689783364, 252359995127382025,
  206762647785312481, 618507215120352496, 546432028896412944, 541562774439940100, 541562450422056481, 740437715607668257, 469958179192800340, 723445151960646660, 4751230412865545, 94585953096926545,
  4513532311209393, 345142662834521425, 487920758837743625, 504826882569161265, 77002527812829633, 37190522557891617, 10820931263300612, 559103004030078980, 307618271951131121, 162165904838560321,
  650085443778449553, 271381701794660361, 253402921500218005, 307618271988405521, 524053640079017361, 37190037141997072, 253402267964949524, 723374559575708213, 4539918106984457, 560101123748775393,
  163291809535459957, 41079387027031281, 4539918077543457, 221961749493519601, 5209848296228336, 77267786267186705, 4751230468506708, 76583219364975649, 221961783886419089, 37159353996297744,
  307530142443405397, 253402401673921173, 40537504722489909, 4751230854464657, 271346311062705185, 307635661175227665, 524054112656958945, 594568644739450352, 469957749293191697, 37190092977112164,
  22522607862566916, 91286387554456721, 668293511087395458, 4716011564310241, 253573924889265220, 458964261211046916, 76566215808618564, 469888393679176804, 649371259890124353, 40568715092361793,
  307618138324960324, 253573924297671285, 23209884203913236, 76600798218568772, 216741677497930977, 271430977200865473, 40780027315389077, 76619078266064948, 546520192814568689, 10980171301799184,
  668099927955506208, 618507301020245170, 40780027431781408, 614179929336730865, 77217843770331319, 522619353130484961, 5032980671644113, 559611991963030561, 22554316406526529, 11032947760317633,
  344984212800209940, 37190501450917506, 10680004477387796, 469800449454784592, 546520244501369317, 468586773355840532, 451786270995239329, 37159336799118642, 307498273786069077, 307498273789678929,
  253363802099663477, 469800449337229909, 672409673166276642, 36735389620749808, 546520330286548112, 77182659529363524, 36663833910199380, 469906222688047137, 253486981913330149, 253486981749048689,
  162835560107840849, 76600785983733905, 577992613664691553, 4751230271261217, 795696122438190417, 306508813295452169, 77147629612108096, 40839746118075729, 546432098120320068, 10732884215546948,
  614179895258530884, 36663834258718729, 296799112010993697, 307498239543885904, 307618271987782261, 216389541668344437, 744484859414610113, 76618407160807504, 744484893794915569, 36650262751924260,
  252290250092613665, 270375017346273505, 307670417400697073, 379503074072372228, 307410932656574949, 4962543258370709, 217320707720303649, 22677582026265873, 744520212351178001, 217509999932362756,
  739963664400352736, 37159336799119058, 4768839662338133, 307427854127481908, 722883421660041845, 4804058595688457, 397482285001167905, 270374393226085857, 546432028912914673, 22522917301538820,
  40554391867212868, 37190174715303153, 4874496158974096, 618507198512071716, 22522917301538820, 201009933729633617, 28152412557578249, 744484907719820768, 4768839778731040, 22522986037809172,
  744484842204861793, 22522655206948944, 397464662218998820, 5230635606086181, 709996089364
]

private theorem sub_16 : (check 25 ⟨0, 0, subWords_16⟩ ⟨201358684515012635416510685701, 46872623382716002377986030420921799121558705274970, 100959605822613445304559297681953887037460328218706⟩).isSome = true := by
  decide +kernel

private theorem ref_16 {m : Nat → Bool} (hV : Valid m) (ha : Agree m ⟨201358684515012635416510685701, 46872623382716002377986030420921799121558705274970, 100959605822613445304559297681953887037460328218706⟩) : False :=
  refute_of_check sub_16 hV ha
private def subWords_17 : List Nat := [
  506022053175149872, 163413902940882352, 270462474532229650, 690529676342333681, 76583893927579668, 130679160972756052, 649228047815955697, 469627960346610241, 307392674886305233, 163413868395774613,
  361436518869487684, 221961835459400293, 451508422043649168, 361765954385880545, 22528341912683524, 600545899202499985, 10803149914080260, 10558027540530196, 163278045288285648, 54572576027411777,
  58586399201443920, 253384692320490721, 221961766689575477, 163414027845799940, 361436398694401060, 650278081918936465, 10750459221574772, 740386443750688144, 162217599744754055, 59168260939108497,
  58551800102490180, 163383102859842705, 4751230345724101, 40554542722995569, 58586399692358708, 5090035540530497, 252206408169706865, 11050797912559841, 270226288048063492, 252361163021533425,
  183065956020392161, 564551980527405250, 10188540060435476, 183065990414189572, 686290437820911625, 90125114112222402, 307375314441487504, 307393374830203541, 22523003083428501, 162217599647843473,
  4804058595688593, 596147512852988948, 559872424680229058, 487920400937945617, 307618069859060369, 253331886920189425, 506021649600464145, 130763973873698368, 307392872234620321, 487990204247954069,
  271554208352142146, 686341556070286657, 668998435362505844, 744484842402676745, 397482508557713488, 41136407683028369, 271469460245955700, 40973730995389077, 54054021498242241, 541946021602803792,
  4716011540285506, 40537453233213460, 217338269377299572, 542086279312970469, 981469813259207684, 528435391184127376, 397482405377687600, 361435864826577365, 5019649649414757, 469888393830138916,
  11086103216621153, 217338695429604816, 163413826435777761, 74944380574860324, 270463608479219721, 10206235442843889, 40554391510777904, 4840342327629137, 379450263642391572, 650103139161084389,
  541597958728093705, 253367071191664145, 540441922361640417, 415669396528759265, 217509798505612785, 744485062372115856, 271606002166612016, 981328886758736900, 307446099899335780, 76571504289350977,
  38862617851479265, 397795903715479561, 131274644619561489, 451926205694067953, 136343912943323184, 739020850876105844, 54594516020187793, 397447306988896336, 397535065660638577, 632106332854424101,
  253419842321123634, 649139812091040309, 4944933489410625, 11050867638944993, 23245068476155952, 939053729855460625, 4548684588221476, 578149612365563105, 253124534605153364, 4946137338466529,
  307463073074036825, 564552235082584725, 253574200634311872, 40537053716365360, 40537088110138721, 361523859918787905, 5230669982601829, 10855857370273281, 112837621403092480, 218462551067247857,
  487902826175119369, 614197556096897525, 596077398131221698, 23241081660950049, 90319623232787777, 618507197971972336, 361436518869405716, 41136407598600805, 690529608127661409, 740104608030279056,
  270304180399285252, 306831210939715825, 41118832924856593, 744520044311332193, 433894214998524964, 361766213594318272, 451733360690218128, 37247129337872917, 541805352716370005, 451016612842315377,
  307530193983013265, 596886534515376757, 95232242296623124, 253486998424769809, 163347918488147185, 54079514008060101, 23051709047784592, 23157073169061281, 4514064971039889, 558457076617331953,
  217335039255708145, 668310319744173281, 37190402500183044, 307445462985752624, 77288264054100629, 740245259602302097, 36558177760952329, 77253079762817057, 675084077637010625, 221961797845403152,
  708491363859072032, 10715996167946288, 163347850423714900, 163347918488163553, 361714041688244421, 37282757247772129, 306491075585180865, 361418892323590417, 595954287087986193, 595004531790004233,
  221961732343497233, 23064988198519828, 253574376544470097, 307635661774767108, 596181602927954241, 40554542722483232, 291169715425498385, 597414490217140233, 307618069584871433, 37194813514196465,
  54079514398131393, 216829432185373840, 307463072203900128, 5195485610513013, 307618069605483556, 672409841771226433, 650278099116066272, 252788015327577092, 95737900624253153, 221961783869473824,
  5138636518605892, 668309565859972321, 306255015223477252, 253574376544276753, 744484825713591300, 307635898466846096, 253332497239123265, 668309565860201745, 10679901398221828, 361679093995521648,
  5226683151157777, 559611991963522273, 10909922616181796, 253573975853007904, 5177945031217156, 40554391816963172, 253437468861846753, 56771480424305205, 649030117935742985, 307618069181825601,
  253573924272899473, 873031354726761744, 307375082715890692, 307618069792327057, 540644368000124305, 451926308554805729, 37190556967846996, 795538515626837028, 253573855593899778, 40537470362750980,
  672409673160840465, 596182234119049220, 558524935875675172, 37189972600590833, 672409673782232100, 37190501451417072, 10803270256837732, 469627960345837616, 112595081798717957, 5037310803674257,
  36241209698747508, 614197607602950177, 54290826246823521, 690529624786191600, 40537504722489348, 361714110478664772, 361679094095614565, 253416647293305445, 112630210453198065, 307410292453757985,
  649245382420763285, 217335090963251777, 668309565960963585, 37190436859954180, 130644127456757808, 834504144127120657, 469712591658304548, 36329255953695237, 582549127553962017, 360552094807179312,
  397535581654012225, 59150806124892709, 361506443386963361, 397795701084816737, 91238043436455329, 91290699618211057, 37189891650848065, 59256496996025428, 594485752538694881, 306971845063643665,
  672409673190637841, 40568715516019748, 28152601788253537, 541946021686771792, 541946021460937361, 672409673182220945, 596182109832824272, 74944345748423824, 40537002126393353, 636380876141810913,
  216807819575493668, 672409669972529345, 41153862328943648, 37194813514798305, 162165905455023297, 253385294904070289, 595131801049010773, 5138551688696337, 217335005080698905, 163413851634226401,
  252413991661569060, 649684504336699617, 41189046717785713, 558975734909207745, 54079514377519601, 632194293536277648, 5125065393901719, 415669396700333172, 217509798674482689, 672744144912811040,
  40537036519718960, 271416700212192308, 636380944927871637, 130852020454392868, 10732729546294305, 40797636797695008, 307669793829668193, 22523054723715076, 744520026577016129, 397482908074656836,
  271606328903423505, 632018268677293092, 37211910387728393, 744520043786698837, 216807819407852660, 813464075572875457, 252359960381390857, 4636747946283233, 307618069672641556, 253455043867452929,
  93011590035657269, 37212078963959170, 252212250668532961, 744520043786698977, 435285144334746740, 271605914993197065, 690740748837454900, 740385897904849972, 667167782057000969, 216741677661950545,
  596059840285085889, 162165904838429233, 94650398041933024, 307481335760457833, 253367071710660001, 668309599669601809, 795608092603614244, 40691980485820425, 271452036145927393, 10803304684078497,
  253539724031132708, 596181603212346721, 744520212367311904, 744520043904254032, 307410498813625536, 306297595495694997, 361453456853061905, 708491263950721605, 307582919660291108, 307618069584872085,
  684759555273098753, 613915874911326817, 577834047311069193, 252237897386379809, 582548804063989985, 253573779745375284, 37190591327585316, 54735081511830768, 40536839002800272, 361714041641862465,
  361714041075828225, 704075608045946369, 9873
]

private theorem sub_17 : (check 26 ⟨0, 0, subWords_17⟩ ⟨201358684515012635485230162437, 46861205401087954879201641081038232761542192922650, 100971023804241492803343687021837453397476840571026⟩).isSome = true := by
  decide +kernel

private theorem ref_17 {m : Nat → Bool} (hV : Valid m) (ha : Agree m ⟨201358684515012635485230162437, 46861205401087954879201641081038232761542192922650, 100971023804241492803343687021837453397476840571026⟩) : False :=
  refute_of_check sub_17 hV ha
private def subWords_18 : List Nat := [
  579312370457100593, 163365490319312528, 180303569425450401, 5037310622044321, 181379909687788612, 4680792849564389, 10609635800126161, 10435139519792272, 830580984298800132, 54607795237371913,
  4680792950325297, 379433290749284372, 44720970339029477, 4821668234347524, 216183469671695841, 162663211912417473, 546432334929495200, 4541242046382128, 379485964328800276, 361435870163322465,
  650191220001707345, 546432334929340129, 55173752505763328, 217509798690145761, 564552286837425252, 112767184006071344, 813146561744012561, 307463554663010308, 564552286820471445, 10170999447503956,
  560101171411535088, 325701742260618849, 830511230553129988, 560101123425632265, 4944933297030801, 379450466272695569, 379450431878873573, 4804058594460133, 76618373073814548, 307445462838252881,
  744520078166332053, 450783687539508244, 505582938790019473, 324689891383805393, 361015247136362785, 162856863532060993, 306456402095788177, 180197282855014673, 58586387591807200, 379485481869989217,
  510403249073820101, 510403300630220804, 54554967160554516, 10662309077733425, 690494423234135184, 10170999363634196, 469522905932383376, 505582938790019557, 4874495998805473, 54227520024200241,
  38581055799853105, 23157159101473954, 469853329549493364, 469504952616780261, 469505283380515301, 542033965840171493, 54308435571790481, 434635264360468529, 182942759128141833, 55209194827031842,
  434775521953645841, 654500810634346505, 22522689600290976, 5142760592577857, 560065939410011172, 450370169930925633, 4821668213506449, 10961823370478929, 542051708822504592, 181274628054853185,
  252377708426740453, 40554391209755888, 113158886051485009, 379450263676028145, 113264542394454501, 650278223687697601, 181397481014314128, 740280396177376593, 181446117475509252, 76566301741453316,
  40709589868188865, 40744809057830161, 307498257080468753, 686342342181950101, 546520244336870544, 270462440096072896, 58586387860982001, 744484876598269201, 40537504688951300, 546520244337399025,
  614179551312168272, 468384672105858705, 54647206494343585, 181309471867420721, 397447860973523685, 4821668213506597, 10961823370478929, 830247089547314496, 541580052857366257, 469957667723970049,
  163413868500108308, 22523191994896388, 649350832341095585, 252519647383011905, 307463554746896418, 487537098082456993, 181445833710601873, 327233903458173972, 578133471461910162, 181446117475493522,
  546432028927819968, 307410266954859588, 40570262223557969, 740192349242949705, 76932089887331041, 326794821620040865, 307410430026891273, 40744809192228337, 130644630354511121, 685362088747095313,
  180444443979170401, 397482839388475553, 378836079627179425, 271364040821883217, 77165204866142869, 180197351507641505, 38545837068058785, 23122009122705428, 271416666507985956, 77094904807854741,
  307547769530582289, 542085776616756577, 55222667804984324, 181309472236651556, 397813206997959397, 379432677005510049, 378312970206610785, 40586324945289553, 829477276823033025, 54365405086487265,
  38544720342974513, 23122009122705428, 618507198512071716, 40537384547291140, 829266342355440993, 487973535093887713, 180197912713923217, 469888393305899200, 307410266954598833, 4513669750179297,
  469888393746301988, 4513806821246385, 332354483677201761
]

private theorem sub_18 : (check 26 ⟨0, 0, subWords_18⟩ ⟨159271143392132176964978043397, 46861386589889394072336050940925202210834773704850, 59398150581996762467128615477969168572480324960275⟩).isSome = true := by
  decide +kernel

private theorem ref_18 {m : Nat → Bool} (hV : Valid m) (ha : Agree m ⟨159271143392132176964978043397, 46861386589889394072336050940925202210834773704850, 59398150581996762467128615477969168572480324960275⟩) : False :=
  refute_of_check sub_18 hV ha
private def subWords_19 : List Nat := [
  540943726811677041, 361731870751216097, 560117621168129425, 38633850612679700, 649648954908092242, 162139639712958033, 704128690846453905, 22765628972630071, 307463055679439956, 253350110531965557,
  22571926267871829, 57017736669398209, 325632484820796119, 216884220513305921, 271605932172215520, 40542466483699721, 650173116145026132, 325407067615151713, 740087119188349541, 361731870570454066,
  271606455103800657, 164540970255302688, 4751230463279113, 306429167926871521, 690529590431615249, 812461682131960836, 704357681591226519, 686325570136596177, 541611735715104369, 182557088429999697,
  55221906639699977, 182571716585866384, 541562894497615881, 4670400690210369, 165174771617072177, 541805250241724583, 540442128084519633, 55221916169961953, 5160249813209092, 54079021160481828,
  253332518345904177, 524053944734847573, 217321189226907200, 216864668164051169, 672409656497782977, 307480664436949024, 668099859518100085, 252893465183004130, 307670102659072225, 54365405153612258,
  41347307723067441, 453070281151513700, 22976516053831700, 453070281034187860, 112612428688221204, 542086275319239729, 23064988768994324, 181309623264580801, 36038850012136721, 672409724864593968,
  113404936137560100, 10786486749463713, 10804472579261540, 55297086970856640, 560117621552596193, 962823178316465156, 667958918857670688, 253573941453211794, 130715016026492932, 672409759060186385,
  450403480722752612, 181323783051116945, 55221906394334433, 164540357333386276, 181275078859722756, 703218192072348389, 668187820330881649, 22522913156506770, 40586324289557553, 4664283570078881,
  181397433422611492, 559103003996492517, 23047379231506929, 163330804650054849, 54053867063837857, 162165566802513969, 94673504565348497, 221961801654568129, 253349625116329568, 181445858435945713,
  672409741946802338, 253504574052336708, 216829432316367445, 55221906790842561, 22528669219258528, 58551903198449716, 253455027309610052, 672409687185953365, 546432300654151312, 379675680248479776,
  5037224622593377, 739049282423047217, 36685447104123537, 834468891018183728, 55208682926015492, 55221907042746661, 181362266230391828, 54699845613605605, 618507538548150321, 181274292865089568,
  650278360757310181, 307481177097438400, 306255187963102497, 22522448847077649, 5160249665869025, 4557527270593585, 325632468114965604, 112594398665721313, 469957951407559729, 10188316503753828,
  451856639675384880, 164539750491588097, 181445919676338180, 22523037443182596, 325074084264760545, 164539750602146081, 672409741913231369, 253350110532046852, 469957717802779985, 164539751210320900,
  667769391732068388, 667768605737977441, 686341556154369633, 397553324414665920, 542085630489347489, 36685447107219476, 40537036519800880, 307427854127481908, 672409690373624437, 5160249715625988,
  180444444453209140, 618507538548150433, 180677696405472292, 451874029139361953, 164539767647081889, 744484928170758153, 76566301707882500, 451874029596558436, 307669949164787105, 253573941494333472,
  812232691087845074, 812426428922466313, 812426428922466455, 668258395116015767, 54078828087092945, 10927188383793201, 112629578091185156, 740368834384975073, 55173504003476177, 36039467480991265,
  668047031238968368, 271452070538650770, 112647424312384865, 10294006995457361, 10785488891004004, 55173941668627728, 181445859526546593, 58551203019243552, 672409690340676833, 165033913684952100,
  4513652149354887, 469189272240100513, 397619727193653665, 36038747000227217, 834468891001505936, 834468857414583300, 162164943997682736, 668047031238960274, 397707756801788050, 397482259636177489,
  440388098343798161, 162165012784383136, 5230635622862994, 112595098726928420, 4664282978079985, 271452538708004900, 253574479640367765, 10855995191690276, 693355540
]

private theorem sub_19 : (check 24 ⟨0, 0, subWords_19⟩ ⟨159271143392132247608600128005, 93538095175010050471103021561990437355568750395986, 59489494435021142457403730197028476084973615513683⟩).isSome = true := by
  decide +kernel

private theorem ref_19 {m : Nat → Bool} (hV : Valid m) (ha : Agree m ⟨159271143392132247608600128005, 93538095175010050471103021561990437355568750395986, 59489494435021142457403730197028476084973615513683⟩) : False :=
  refute_of_check sub_19 hV ha
private def subWords_20 : List Nat := [
  524054061067404672, 361435912992867472, 180179830374516129, 112594647754441952, 654501082345100561, 708491230162699364, 686342170433782884, 379798225631331412, 654412918423601184, 4514166943056900,
  94629520091432020, 216348738943517969, 270749688536466656, 112647203953658097, 5037310522021137, 546519956122256468, 55173855685264528, 291169990286214368, 10486335778328585, 180197912737989872,
  708491246737523936, 4564744293123092, 668187514805437476, 541611735715006049, 307669752050452049, 361661281738997792, 5160249765925445, 55222513253270628, 10294265193661476, 165034016847987748,
  4821667978395657, 434916894124246465, 686325058311111255, 216348755548003953, 541858060580164178, 94632776848018001, 708491298311066849, 324559632529065012, 668293579907535137, 58551538209332514,
  182571758342722785, 253419842937521156, 5160249749148245, 216226710349382676, 36562422047409376, 4513910033285280, 361418688280626625, 361453457220535745, 379468372142756421, 163414315943077457,
  596059891760677936, 22818457514429041, 10171051003938081, 36382084016932128, 46183890743952608, 5160576600065092, 560030772150633540, 708737946769969781, 597414713840960532, 36399693518110729,
  271605966734327968, 361714075468566562, 654412866853540421, 10663683870180468, 542968048933635188, 10767810738376713, 668117434276316736, 252412857198320802, 306534617745199329, 867121686318682385,
  5037310638827346, 469504669519529377, 469504669755491921, 361765724372977233, 38581005220922704, 130627016775967906, 216348755548034321, 546519989858058464, 469522927055835156, 708491246754075109,
  40537470362750980, 546519972647130385, 469522493212917792, 510403214979645925, 546519972668851536, 546519973151278100, 560117870491747472, 10171051003905044, 36351006577345872, 668187803019953200,
  668187820448321687, 685973451604909090, 55222165410161826, 252519647840371732, 510403231893981409, 23016438776530240, 324898334118974801, 654500827998945569, 76601121090732064, 77094818694010193,
  487885268621641041, 379468092851405301, 379503074388279781, 40554391527571941, 546519989843645873, 324524413679911972, 306289891381313825, 36527237708679441, 40903293177888928, 76601314482704452,
  510403266270959009, 510403266741617700, 41220261903942724, 54078742104347985, 40554628705878176, 487867624895989057, 672409673177585169, 40542466819474468, 253349479106299377, 40780027482128981,
  36038866605950433, 76618407094796448, 690529659179734433, 361488659005113412, 183048329457865317, 5156144176730121, 379482183986429977, 252519647273816657, 559943134076768481, 361766007234265127,
  22522758386876448, 41066107607486537, 41030837336511825, 379781250968536132, 361488647224641009, 54396482434929089, 379728474171211968, 182696243808469477, 41030837319274500, 379728508770141252,
  41030837551043013, 379728474443957521, 559872459534729701, 252412736938614353, 180871055450067169, 379467860858389776, 740209992706639345, 307410278504468642, 668205464173974165, 596077160739342498,
  649030117885362773, 163413868830294593, 217510446995047524, 307463106795372704, 77253079698838133, 577834150326928468, 5067890886808165, 577834249610170393, 162182398142414857, 10786503509774481,
  253539792935093332, 5156951328658007, 40903292994338873, 55221906979390625, 704339899926611104, 672409741913231975, 181323766143550468, 5314730324738789, 54078694558355492, 5160249749196849,
  94632771700622452, 181362692165243953, 181327112270021349, 58551989013844709, 163414436319892529, 180197912738022672, 112612536478617761, 253504608294749409, 253504553130366289, 181292185848091985,
  180196771620768161, 252237284623028385, 505533942977302753, 253331886903395809, 379467861226653121, 216349975571087845, 40586324289488096, 325459878998262852, 469575342601835109, 77094904791110117,
  180462053701879009, 216208487604064417, 40554907997081793, 546520158421095761, 546432029060923440, 41066021674747072, 685362088746915153, 40780027432944225, 270268789069088017, 307547803352647921,
  271452418566361717, 306971810723828373, 379520800622952721, 181362765096636901, 41185541115544293, 252377553159029812, 41259432658637025, 253419894544254004, 41189046768144981, 307669897574847905,
  329942587433895248, 329942656153453984, 397690113117700128, 58551989013844517, 541597490273883185, 252246663809354321, 613880470690631905, 379798013784137441, 10188780561663012, 614144573131883680,
  541598147605975191, 181309489399500951, 59076175931392741, 828672264321139937, 614179980855743201, 55221907166202449, 505533942977496116, 4514133657028097, 54414092031542324, 64216514039943217,
  668258137404507296, 4716011563557892, 271381464955995172, 469958453835600533, 41347342032487472, 58600722799498433, 180189070139999457, 216829432202039457, 672409724750172353, 434793714411619364,
  830510921029832713, 162764623757918217, 559626237767139473, 40903292851735041, 181309520084243505, 325702528237867749, 672409807445378384, 834468959754814880, 253367065922142240, 834504109766742613,
  54414092501419012, 183048088473207968, 834504109766747618, 704374332843954212, 22976941939393572, 180196796789851236, 5160249682038945, 181344656864511044, 685362054369907429, 22695191459807841,
  40542947889399201, 180514881799619857, 253573975853007009, 130627055096205332, 253419876692645137, 23174648292217429, 217338905699143764, 704373547587945745, 23170644964443220, 54079175712149572,
  546519972646651040, 76566387556945924, 834468873822246049, 181309829623727248, 54078390186312977, 668117145570410545, 708491246737923697, 181323766143550468, 131257035597890277, 54053883019019313,
  10311513345658929, 130643976076296224, 834504075374089489, 5314730748183556, 36705668380918833, 253573975970464816, 306508940501746692, 867121686318682385, 693116274641736535, 668117146061259780,
  704339899927076465, 957702752749752935, 704339899973636105, 306404359071662695, 253504573779820817, 469957667824698785, 559819816740950084, 253349521935859879, 181446090029532593, 76601417343733780,
  253504574052336740, 181446117476111873, 253573804512855076, 510403266708063268, 180197248411599940, 253574290762404001, 379797739347985444, 708738015224172585, 546432029367288900, 253573942684697872,
  41066021674599472, 546520024690804001, 325702253628589124, 77094818693678240, 180196806332187873, 217510309371351201, 546432029400843300, 703231798063334436, 162663297677562481, 469800466718621841,
  271605933379977701, 510403215168455700, 181345138551047236, 36399693690127633, 253573975853139104, 76745397817820196, 271381469801776401, 271381639904921073, 76571263838488049, 76606295688627425,
  28152481193362593, 252412737073872928, 77094904807854305, 40542930224055569, 469765282619360497, 41131923850990053, 613915857664413769, 704373692875957252, 40693562577552420, 379798500324479028,
  744520178007589936, 271381701794628768, 397482508557517461, 77288264104448549, 744520044277843217, 40586324289684896, 180154708102989073, 668258412497244321, 38880124037304359, 307618237628032770,
  36681443078867489, 487814865043374226, 271381464431624693, 77288229694345877, 54078390135964833, 4514029168005169, 834468904960758945, 181446169065702672, 397482302197957856, 469575617798509093,
  564551980538694177, 468417827826795588, 55222045033660833, 867121686453404708, 44562692472606729, 181344694239986756, 5314730012476641, 10980360298267697, 252412857215402016, 59150806108082401,
  397482254004667889, 10785574857216549, 10452594716935172, 327163448680039428, 40586324609417225, 181445851507836097, 10785695267537956, 744484859582545952, 577834116034315300, 36487740054423073,
  41347342032487472, 613863012289975489, 36575786883648113, 271381512631518368, 4513909766178337, 613862913053279268, 613863012289225794, 40586324265437250, 814945386861761
]

private theorem sub_20 : (check 26 ⟨0, 0, subWords_20⟩ ⟨159271143392132317977344305669, 46770042736865014082060936221865894698341483151442, 106257546873166178846445815537153018742200882758227⟩).isSome = true := by
  decide +kernel

private theorem ref_20 {m : Nat → Bool} (hV : Valid m) (ha : Agree m ⟨159271143392132317977344305669, 46770042736865014082060936221865894698341483151442, 106257546873166178846445815537153018742200882758227⟩) : False :=
  refute_of_check sub_20 hV ha
private def subWords_21 : List Nat := [
  270639702323085617, 632176821975126257, 523548285718242610, 632158717581116053, 163413826168571457, 90605703723713620, 397742924220301504, 23034048407491029, 469853226453402708, 162764623757918693,
  546520381973942417, 90693458314036384, 253419876692198592, 636380927714415157, 542086416617771028, 4944934047466500, 163413902843085860, 44368834476462116, 253455061047477408, 5318545013477941,
  163414436320122273, 546520382024418388, 112837621486650560, 307463571943884049, 307618155387585937, 307618155387585937, 450572375148627345, 740333650512449937, 559577099933853058, 252378196393641505,
  4541242046234849, 618507469697667129, 271434946521960452, 253419880464221617, 558489820441527537, 546520210175250929, 253016490125985184, 4680792949211361, 4514270089348577, 4514270089348577,
  95390503168349345, 10171068250998001, 271606191330035072, 4874496416089092, 22522895960528337, 163413902272644148, 252412857756877828, 41259467001565409, 253384658632590388, 636380893337883189,
  23029769852879876, 163413826334950545, 487779883645486416, 469765334238806055, 38545837068026341, 22555674948969476, 94650880167563300, 564552235066299809, 271606298738705476, 28151932729607188,
  180783146042934544, 23069318413878592, 450999123685397937, 22730410527506833, 10557581553009985, 44474404708779232, 434635350343926884, 22730410645061641, 112837621403243793, 112635075629827585,
  10857267844400641, 378461953096647780, 271606556151255377, 253384658108186704, 181274872902586933, 136238838074954469, 830510852129392096, 740174791567785993, 181445892771547873, 10856064028705796,
  834468857414616068, 469505141780202960, 10979932211217985, 830423251926091232, 253419993859892977, 22695191348937969, 22527964644640065, 10205704209564993, 253419993860474432, 94946488879580433,
  218901118499128513, 834468874254974985, 253573941526987968, 307463043729867812, 253419859700286897, 632176598187660561, 4979981529731081, 94946488522784809, 44509795571713249, 546520210027890224,
  469888393221931088, 469888393063056817, 834468856647534001, 23224590738474320, 560118407279759396, 397464661811954306, 180958930464150053, 397465247202431137, 77178621421584933, 740438108278113441,
  90886903624142868, 618507197940401312, 181275078893260804, 487902792335983333, 180231956379354673, 487902791798587584, 271605770307701393, 306796095287119876, 564552320948375825, 397447655016452100,
  4514202443630001, 741056149995308385, 740333530119147529, 9874
]

private theorem sub_21 : (check 24 ⟨0, 0, subWords_21⟩ ⟨159271292146676387431816716933, 46872623377962682740619824003430721264737377583250, 59478254553930035378038927350051413430523600633939⟩).isSome = true := by
  decide +kernel

private theorem ref_21 {m : Nat → Bool} (hV : Valid m) (ha : Agree m ⟨159271292146676387431816716933, 46872623377962682740619824003430721264737377583250, 59478254553930035378038927350051413430523600633939⟩) : False :=
  refute_of_check sub_21 hV ha
private def subWords_22 : List Nat := [
  524054043870741872, 37159525962450144, 40554391678713941, 22522431650485281, 94597586909021300, 540873289150645364, 36122290978574817, 654412983992061985, 130640708046668804, 10294247912916113,
  271605932290621520, 95109217451626564, 379728559906346257, 131138100369936869, 560118132670481553, 163277481693234512, 162165460989264069, 41153862362484881, 40537401592991812, 22554316587025460,
  163413902658602177, 636380859549844500, 253573981323415556, 704322376459912224, 704322376460148433, 650277574947375825, 4804058448692228, 271346311062705185, 524054340073165461, 253573977078302272,
  36597692567159908, 307481301400801313, 91220313677239713, 252211803739931809, 36720682999042273, 28152447068377121, 217510463923130452, 451786271031854112, 180391615813133793, 76565628505571568,
  451613513875801172, 5072495175635445, 451786154532160628, 307618189248088545, 702809172514145681, 541998932311446129, 95737815040933897, 834468891001390112, 469189272323264516, 830229428722323873,
  36470130688657714, 926986452050399265, 37190677109461028, 10294419711607924, 307498390957211728, 307498256897739233, 131419300304081525, 740438052593964193, 253419993859916418, 672409759224332885,
  253539775604294724, 162165905434411605, 77376104742015121, 253539775604294817, 217510477680427605, 253573924855710772, 95390503234736132, 471278722407175585, 397690181988319241, 40780027290225121,
  162164781125829793, 41066021758600352, 546432114950112609, 649051971500724260, 112837621521252929, 10416827286176801, 812302991062238240, 10926363801292809, 37159388389278944, 181309471749865557,
  469189272323232485, 37189972600557985, 541858026329637008, 307392669105146577, 307463829356286613, 59076175847424629, 813184181597340705, 4539918106984457, 451543042236859428, 58812035190784725,
  708491333292278900, 306492406056240180, 181309471749865745, 37190677109412581, 740245534829347876, 270374480356917257, 546432097649168625, 5037224722731012, 41259432709001252, 11085982184392033,
  740245534829347876, 59076175931392009, 162165905404822561, 618507301019616416, 130609377094701060, 181445961565574305, 40537384547307524, 112647170159903844, 181362282638054561, 162165905266475749,
  40536805214422176, 834468976901379313, 271346448635936848, 94580700217348757, 36843708012532897, 271605915127545889, 378654802274763828, 618507266693271889, 22522986037809172, 618507538367223121,
  546432028913157360, 180302904623973396, 270819988910166177, 95179603442716913, 10557702347916689, 433894266454230068, 163414315943478672, 23209884103246880, 37190123125331217, 708491230213063700,
  654412915272926544, 59185870237893664, 379797860357051633, 76808824388879364, 36038746916013089, 58551452225929249, 708491332637283601, 307446065455501316, 253573779360908849, 36122290945246448,
  56665875718115361, 307669948057075721, 5142760591986697, 708491263917806865, 271606436009644036, 379798191271347252, 58583113488434180, 10188780796839329, 57017994501850164, 252361163425660937,
  469853225895362785, 505095044282208741, 672744179202331073, 36122290962269664, 23157073286025249, 253574445314327636, 271605966665974816, 40559888767927568, 361714075900920948, 546520295860016465,
  23016439041737764, 379797714832426305, 723462726697960564, 40568715495407625, 505551655540262161, 505829349435408949, 180231955758466529, 505551341821870272, 23051709148369461, 672744179239540161,
  131138100369936452, 252361163446584593, 379464626160124129, 94946488646421057, 36089307119993889, 22522655206965281, 76601486113542185, 564552235066397937, 487814861842482624, 379464626160124405,
  740437528945101377, 542086141974709332, 22554316469470228, 94598223986345281, 253574411223221489, 307635743881659872, 37176980575133169, 36038969685099841, 180232570121785377, 379467872752353472,
  41171557661315525, 487867624979678292, 271606384436482549, 307498253384238416, 90082165230421425, 76571298130612866, 180180303998108788, 487589908635206928, 76606945201558005, 505604118166492433,
  307670280129548308, 182748815185757520, 361765885650698249, 469575067107755076, 90711153545613797, 469575049755820192, 77094904626434533, 505042319264257345, 560031094805664193, 41061777145465425,
  36459343315797073, 40885683677724705, 40537333091651652, 94615179548410948, 361488675546666305, 10188711925994053, 650278064722691472, 636381044819395616, 163414423066838116, 22522431650628832,
  22523191994978340, 37190677109510180, 11032914726224996, 28152310770697316, 830035656947762656, 37282296698028041, 37264670336974933, 253455112617361493, 510403434865349905, 253573925488363072,
  307547803335296032, 307547820599038613, 632194004612579957, 740333615753209489, 307669983557592706, 37190677109490756, 181292671045767188, 91272952662168993, 4874496332170401, 180180303427437636,
  546520007039783073, 59361740558716932, 253573925488530625, 307547782951290192, 40568715142742677, 131138100138841249, 10716117536982529, 740209955004974560, 37212354110301921, 36039520178292129,
  704251870525378593, 830511058287517409, 37212388503594626, 632245584687416545, 921797169752605748, 180180303624814601, 672409724750139553, 59361740609114116, 36839927837967585, 23245034132361249,
  40568715583145044, 58557328061187313, 649030117939823841, 113242636886884929, 94615536796783649, 40536830159967265, 253016490126316705, 94650397973889249, 40536830159967265, 379117279692690593,
  596059720025968977, 95737883777204821, 834468925361128480, 252361163714757636, 181309471749865697, 379798500324414181, 834468976934290464, 834468976934914128, 469958453802160164, 834468977001399328,
  37190557202809956, 834468857414583300, 37159611945682144, 181358984754217045, 834468856672060133, 130975286166717444, 723638648810259537, 307459860001619977, 830598304824313281, 4539917959988228,
  307427854127481972, 252361163543216757, 37247094910959841, 834468891031797845, 744520043921047632, 181310143090249764, 307407048999781093, 307407049167716981, 112682643078223265, 76600811551020065,
  834468942608831649, 703864550193677872, 10839434988962884, 181344687259665680, 181445893270439137, 564551963573977280, 469747724793054276, 77094904791110117, 469958179192800417, 37190677143045156,
  181445893538645028, 40744809057829924, 253419877297259604, 163414612011684437, 91237837076399328, 41220262121981089, 41255480937579601, 4539918647985233, 834468857414583332, 37190243501491472,
  921638668212536356, 668258343962365961, 37190329484453138, 77376104775651396, 37190471152469092, 632106315308762272, 397517438210968145, 58551366242615845, 618507249480406369, 379117279775887364,
  397619727176859985, 271434931926287857, 10435002648413601, 271605933379978272, 618507215691940900, 10820879656617028, 58551778929706052, 307669983558259953, 181309502887642448, 181327098934280933,
  830598267712606949, 37189972600590340, 397447655016402948, 379797714380440993, 90886903573808160, 36843708045371010, 180232741870145569, 614162423230795937, 744484859582545929, 834504076062606372,
  37190243501491472, 90977476243784772, 10944007677989506, 469958213552473156, 614109302893872160, 614109302894681858, 181445842329151234, 76571657800975412, 505586242510423489, 379797714949916145,
  596059603576374352, 130781582398072545, 291205123652633953, 46849676675190793, 5191380122108996, 76597512346435625, 77466763395531937, 28152567378150561, 181344687259895280, 181344661525792193,
  36039382035629505, 271399090977407009, 46166879887233685, 10944145234789428
]

private theorem sub_22 : (check 26 ⟨0, 0, subWords_22⟩ ⟨159271292146676387706694623877, 46781279524938302750344709284371413752244087029842, 59569598406954415368314042069110720943016891187347⟩).isSome = true := by
  decide +kernel

private theorem ref_22 {m : Nat → Bool} (hV : Valid m) (ha : Agree m ⟨159271292146676387706694623877, 46781279524938302750344709284371413752244087029842, 59569598406954415368314042069110720943016891187347⟩) : False :=
  refute_of_check sub_22 hV ha
private def subWords_23 : List Nat := [
  579312370457100593, 163313092087219680, 830405062149226693, 162217599065000242, 307618120687845521, 10170775924445845, 812937409503331396, 307618237708832777, 253504656175539234, 216895865637341457,
  54594516221530305, 253573924432019536, 564516864902828754, 469610750681370660, 41153862346200497, 451733343547131041, 40973730315291041, 162139947356325025, 564552183623749777, 54290826364355744,
  270304442611421906, 582548804042000656, 23086893453316116, 40537350254743588, 41083716940338593, 253539723964237025, 542086120549635505, 90693458230183104, 636380859126153360, 578027901065331936,
  654412884033414530, 636380859549844500, 578027901065299136, 451838827755339785, 162217720555775026, 451525704086160608, 22871285252014581, 469941187316696100, 451525983427662341, 361436398694207989,
  451838827893786001, 564516999121081761, 451926459414971872, 252289592212046964, 271434309545330913, 253420548012462661, 744485062405936369, 58551624192476400, 22677582025790609, 23139463820006625,
  434650485606257809, 162217759194845204, 180871055648313489, 112611985447944384, 307427870652388625, 636380893337883285, 5125065360330756, 560118218368418900, 54202779540014100, 112612222743773264,
  307463055712994420, 636380962141328021, 130697355070623764, 632053452952360161, 559010953024407602, 38545820929315313, 253539775667651287, 162217599817533841, 38721760003182737, 59340849984855090,
  271589358469104724, 10592989279717777, 38721760003294292, 271589474986318898, 828672675917367697, 253573774360068833, 40537504722489348, 253367320482223345, 162217789342401077, 41083716940088592,
  487814917057332308, 744520044665424481, 94586142142514260, 558456903761675489, 5226323590009329, 686289873838260249, 253573855593899729, 361435865381274816, 4804058527449669, 5142760559023425,
  5230669949719825, 253331887506130193, 253331887506130193, 433893687019504913, 451838961590420944, 23064988001634785, 28152601670648977, 180232101869094368, 812127034959693024, 22783238147164194,
  690529711324202036, 435390714630882420, 600545899201963666, 435038612896335088, 654500810869456905, 54290826364354640, 40554396947645760, 654500828322088052, 218603322915357748, 183030771363139593,
  219059568382103815, 183030771363139847, 22783238289375495, 307669751447307585, 22871285576303636, 10188505335158161, 28152601586762772, 542086120549533072, 90711067579516976, 834468873821635728,
  253384675123430560, 834504092570096181, 848613624436540420, 253504539218559367, 361436033369293365, 181292533774570085, 131028852726530789, 10732884081181857, 686307703123018944, 163312920120272529,
  130763973574624481, 181445893371004065, 130662170698502180, 834468908215358689, 307392872234681920, 469677407550767765, 162217599593611781, 834468942574538897, 23332909196824596, 76583996872511524,
  162217599849088084, 5318510737625233, 852465663738020884, 162962072701784068, 253573942684500113, 744520044445451300, 253504539659043876, 217509874623775285, 23171367067418672, 10346989892964409,
  271382169963778084, 40542930257087009, 22522775383085329, 58586670908346409, 253385205011223905, 23241081661130385, 181445892812543137, 23192343671787540, 58587173419536420, 523232467785323681,
  541910820101226961, 163277924911293506, 636380876158764353, 578115673017353792, 163278131271050977, 506021649333323233, 5032980910326788, 40691980535846033, 5313961764553889, 181310074320359444,
  650278081919505633, 578133282483487888, 487536822936297009, 22730410066331137, 130631881968846257, 632245730094503185, 22695191391897648, 130696821878277204, 181362317014488305, 686342256332985061,
  54594516037043316, 487902791731413072, 487902791572540049, 181274293620591249, 632246370061783781, 397743006733961264, 559629601345716773, 361714109795419745, 690529879427453541, 271364040822457952,
  22730410123379349, 77288229745349873, 217426298959922449, 397447857282110705, 54054021398939057, 271606001059397712, 306796095287119876, 618507232316756241, 559630018159874052, 397447075029125777,
  4513910001124785, 10557719645177185, 434916928316081156, 219147426367279113, 163414436319601954, 740280753211999392, 487536943312152210, 252289591612688897, 4946137422270689, 224548227550105689,
  253419860084065316, 740280753212364193, 506021795225167585, 40797636815650896, 306491116832146785, 618507521170100497, 397795632398828580, 307410967016280613, 90799063033746069, 307410498813592736,
  487902826175120021, 40554680295670261, 361506268303951169, 41206742231634533, 744520178008216849, 505130194244830816, 180231998254236097, 23122009089134753, 23332943523517793, 22695192084775972,
  217509874203399521, 559960420536124436, 559960588575335428, 740438108277854217, 618507198105026608, 834468874393322516, 54647206464095392, 618507198138613840, 4928614006359076, 632176684250992665,
  604010935494018
]

private theorem sub_23 : (check 27 ⟨0, 0, subWords_23⟩ ⟨159268723179309706413539942917, 46861205396334635241835434663547154904720865230930, 53552143678853780574295268389089408138090009067666⟩).isSome = true := by
  decide +kernel

private theorem ref_23 {m : Nat → Bool} (hV : Valid m) (ha : Agree m ⟨159268723179309706413539942917, 46861205396334635241835434663547154904720865230930, 53552143678853780574295268389089408138090009067666⟩) : False :=
  refute_of_check sub_23 hV ha
private def subWords_24 : List Nat := [
  540943726811677041, 253539706293223905, 253349625115787829, 163278083624817205, 23064988227961029, 307375417621304353, 221961732343497333, 4944933493556244, 650277574946342129, 702606626311652356,
  36039605640761969, 40554598558093345, 560118128441496721, 649139812205413396, 10926140412662337, 812127017662826128, 164540970238509065, 59168260871983124, 685920589131109601, 253332308076013265,
  650277574946342129, 10311753981461508, 361679093995521648, 253332583222355202, 4751230271735105, 361766006127433025, 130714344821867524, 4687751723176993, 523091902078752065, 450994999926424017,
  830352574175515025, 834504058224017417, 253349625115787312, 22523192028451381, 577887060480955537, 37190088731404001, 58586399285412000, 690741226064434449, 559819700277838900, 37190123124696673,
  54594481710859300, 361436033369391184, 307498256982197649, 23332909247124085, 307547821271319588, 40973731066430785, 37190677109441588, 10558302653318164, 650278240850707492, 253332308076201152,
  22554316922848529, 252770474416149921, 307547734629449953, 181445961565328785, 307410812548826132, 23086893819253365, 4944934063997988, 37190677109441572, 22522569223716912, 708491246737937681,
  181275078859706372, 829354458068587237, 253574308009382625, 451786236588229664, 307410412830278133, 40832855579984501, 41083682580583825, 41224282630116625, 40973730965636289, 37189925976867873,
  708491246885290032, 163383688582939764, 559784498742953233, 649065336701158005, 834504058224017985, 94597738250977328, 181379858416436340, 163365527870247653, 221961835476160709, 252377536460424384,
  744484876580840673, 253385260544397364, 686341556758267489, 740438125323568148, 22554316469470292, 253419894443574356, 36241209527173717, 813147363542614049, 5230669999378441, 40537401593008164,
  636380944911619297, 577763709137683680, 37190036193232497, 90125444775497874, 708491263917327520, 94580665891278852, 181397518549750945, 217510584064676581, 812496866117714996, 36276427663558914,
  54770266014781473, 685730390912155728, 130643982184826513, 812496865936954609, 744520178008432353, 704287020537775220, 164539751540727505, 41259432658764960, 740385897904849972, 740385897221686993,
  649065336206493393, 22554316582879809, 577029647586825633, 36685447087346177, 93134838500970529, 93134838500970505, 253573977077720706, 744484928137233440, 36593396933215268, 957193627142033441,
  739390373873373193, 690529673221771921, 361541452121015328, 618507521170100837, 36122290978784480, 41259467132669985, 180779022472725665, 812338175666032801, 307618069131444233, 834504041019688449,
  37190123124884672, 41326296274584612, 180231956109559057, 361714092643435760, 271382169997316709, 578150312159777429, 10927721413641268, 54079514024853664, 58551538209277200, 812373071541666932,
  618507521170084007, 10926432571376644, 4566276841767988, 4514269971678481, 10926432571376881, 307547782951175392, 40568715176329877, 181310246303925409, 40568715650418017, 90082594021278881,
  271605915009057952, 361419047026656292, 271346286015841793, 10593469761848641, 812373617837065220, 816718715692262818, 797576870921252
]

private theorem sub_24 : (check 27 ⟨0, 0, subWords_24⟩ ⟨159268723179309777057162027525, 93537913981455291640602405284612390049454841922066, 53643487531878160564570383108148715650583299621074⟩).isSome = true := by
  decide +kernel

private theorem ref_24 {m : Nat → Bool} (hV : Valid m) (ha : Agree m ⟨159268723179309777057162027525, 93537913981455291640602405284612390049454841922066, 53643487531878160564570383108148715650583299621074⟩) : False :=
  refute_of_check sub_24 hV ha
private def subWords_25 : List Nat := [
  524054061067404672, 22522810698532320, 94611910507398228, 163413902725760145, 253419893871895556, 163347901324464693, 22554316532498629, 22528463480636737, 37190456405738817, 704040406720151744,
  669049784674847106, 182696243808485433, 654500844946908180, 307375748284469252, 668011609940378945, 668011609474861681, 271606277312898673, 675083888524035124, 10433507432466480, 82230280318158144,
  848103038123017248, 975857544948879369, 307635661754122249, 5138636722652481, 738601043492095201, 848296655480427153, 37190037141464450, 10980360314962980, 4751230429642800, 40537470362783764,
  76600781038699588, 672409655980938465, 37190522557763588, 4682013927964720, 379781302659023956, 307463709214724151, 704040406720152181, 522915997447889970, 22677582446559697, 361435895796159521,
  672744230728848913, 361436016172631072, 704339796864620049, 361573320884277268, 542085630992696913, 37176980575241360, 253363836274671701, 596077160764047925, 252858556038009429, 95737797726716129,
  54682270593745952, 40554645902524496, 654500828405892212, 40555010975633428, 270855052708091121, 306456052727054577, 636627593353777425, 28152310518841392, 41083716973400084, 506005491399890241,
  505586771175723573, 306254844851144177, 654500810617553169, 40885684085785620, 40568714978952260, 434775573594162673, 396528045323763721, 636627166746297776, 22523003318325252, 487554263561000369,
  5054919954403829, 40537333091569684, 253573925488285105, 505829311857804528, 307669751950379505, 40568714978952212, 360463978000225617, 56771105361774913, 23016438793247826, 510403232482526244,
  37177221328389360, 505829263536062549, 22818457036866101, 379503074677900609, 510403486421127621, 704374212702277652, 602640692641334276, 487536685362775360, 672744350987933201, 672744350987355168,
  307670383309800468, 23170473798960148, 560117638316689458, 28870513876042772, 271381495434937568, 10417478946542149, 5085723393328704, 271430977116897305, 271605966665967185, 10558147416589344,
  957474570985866260, 22522964529385481, 361678856782906404, 595954252728247825, 540943726828470281, 253363818960454113, 434950651499873857, 630597441825067012, 37211893009877553, 162554049647902805,
  672409655980491936, 22523037443182596, 181429421650711713, 577851876273394405, 631138984526219889, 216741677661950513, 668152773313892545, 76597511918275185, 181380631976100964, 162736089119147233,
  253504539101003921, 252823044963209781, 307547734629449953, 577152638417670773, 829160772089205249, 37189972600591073, 510403249528194100, 37212078964442592, 270875291194819809, 685920589110628593,
  58971551651421921, 632246370061812852, 95737900573921666, 253504535950279952, 614213593623692641, 830458075668317236, 163295104377824514, 852465783275099649, 307375675571504704, 10663479020848641,
  253332050126455952, 253331887288157457, 830597482103112977, 543248286959764484, 36276427854872585, 10663425903464481, 28152189134389296, 5002040283516932, 40554391833691172, 578080626067494161,
  505829466442835426, 307618068989184513, 163413826336196033, 307547782951175392, 95737814906585749, 505917358687159328, 636627507286676021, 217338299906491616, 10786691548746001, 58812035358720080,
  307669913580279121, 41206741999849492, 379485487255553361, 307410932656542149, 577152638451225205, 306743215314227713, 58723988361216273, 834504092587332945, 5314730446373940, 10558096310338801,
  270427255723820064, 4566310449662193, 271381464905745460, 271399057041589569, 614109474873938581, 524054116835578455, 163414436320085472, 4680793575293956, 834504041019229409, 40537036519785616,
  4680793575294033, 252893465082975505, 708491212542345441, 5314730748216324, 180196797120632081, 361418561559969984, 58551851742663269, 5195485577598225, 708491213033194548, 80609064498168884,
  37176894592452160, 253573779963856385, 505829397756937248, 577746102881061617, 36522958786365041, 23210124769333281, 704374332844033124, 36861283098726404, 40554542722498593, 834468925378630817,
  23332909277614148, 162140274160043153, 307547734629449873, 252378772387976641, 505568934007710945, 307410864121614901, 505829397757482433, 40568715125948981, 361453474461009057, 22695191391575553,
  40559889387881793, 40559889203086529, 504430650822247585, 667694950755434945, 704373547504207473, 28152532615382052, 4680792848499744, 112629577940370452, 834468959721592001, 867016288006308884,
  181358984754216969, 37177341704709713, 830597481852798545, 130640707526362148, 22528411354809857, 542085631328208385, 253573925488363072, 131419300220142624, 4680793323914401, 37194300823880977,
  40537259909320789, 36276427742544964, 90125564950646817, 578133402658702496, 744520043954635365, 217338940109213732, 307670537575895781, 183065869768803396, 4979692626149385, 217303687202161700,
  36276427805573861, 90799063033745441, 40797636697162912, 744520044328092945, 744520044445418532, 307670451760563236, 40554422346548832, 181344674044347460, 181445858436350693, 40537384547307524,
  181362248849392708, 560118201322623717, 5230635589469344, 181309502887974129, 181445893354358113, 76601365938376756, 505917358687688033, 41220261664752181, 41255480937612369, 5314730748216401,
  37190539838309412, 686219556956767268, 37190174714635330, 596147990163522720, 58759207233587809, 361765971566253489, 618507249479853442, 5177944980885508, 560065990899336228, 10311291685668369,
  37230118263309808, 505706152593490005, 834468925411499553, 40709589867463712, 40744809242281012, 744484860073329716, 596094788052386852, 650277575382943329, 37190123124835472, 180232656054813732,
  40560177853808801, 41259467002025297, 744520178008216849, 91273210611647760, 22554316390204577, 596077161355953585, 40568715361059413, 181445892812543137, 40537350254661636, 834468891001886113,
  37190677109444612, 10223896365270052, 469504832240173104, 5072494927024645, 181362249050522660, 22818457105171173, 542968220984198177, 834504075403886601, 40554559919177776, 22730410565223761,
  510403232348324900, 834504076146443300, 181344687259665680, 22528720693036449, 10980515085026737, 217338299906721216, 22695191391552229, 4716012055741476, 40537350254661652, 41347342032967073,
  91273210612126913, 181445816612406433, 834504041535292420, 91237716699792528, 41220262121981089, 505024864815580241, 307547734629450177, 271605933380027029, 306298089618375716, 618507521170100497,
  744520044328092708, 307547735288202276, 307547734629450389, 271605933380027029, 307670280129840164, 397482787933094948, 41259467002074545, 36276428346770593, 23064748749787169, 216261332898743332,
  397795632109338817, 271381481963688485, 40554920814875285, 559872627645846689, 468868523290279961, 867595574346254753, 37190539838260276, 28152429737575460, 830598061755794452, 867595472684008484,
  37212422896903172, 36056289610581489, 361765971716898849, 76583563298160688, 130643993497781681, 397517489762194865, 23069318762844709, 618507521153865057, 28152532967982116, 28152532967982116,
  506022229236319252, 668205309306635296, 270268961633943593, 469557780764852465, 397499863404135921, 559612425973830181, 271381486816020001, 559611846405424625, 668205309306644049, 91238266992370708,
  10839691697309025, 37177341705176560, 180196797120664817, 397570249371926720, 577974904995464705, 397517472571001361, 131208400179597861, 216348789924582641, 397499880396014832, 58586967428846117,
  76600798134764612, 618507249514075377, 40568715583144980, 90117077508638049, 58586636598050976, 360341388326765921, 378521739959783745, 469539865051366752, 582548786862100997, 41136407598616580,
  740368628260050273, 10856115400118281, 10601675195428
]

private theorem sub_25 : (check 30 ⟨0, 0, subWords_25⟩ ⟨159268723179309847425906205189, 46769861543310255251560319944487847392227574677522, 100411539970023196953612468448273258307810566865618⟩).isSome = true := by
  decide +kernel

private theorem ref_25 {m : Nat → Bool} (hV : Valid m) (ha : Agree m ⟨159268723179309847425906205189, 46769861543310255251560319944487847392227574677522, 100411539970023196953612468448273258307810566865618⟩) : False :=
  refute_of_check sub_25 hV ha
private def subWords_26 : List Nat := [
  270692530420826417, 690741208880779505, 614180015168587040, 578115521935114821, 162140258188281377, 306491117024788625, 5178151589122321, 744520009968354404, 397742941857399812, 307600579930523009,
  578149661657138529, 307600628296255040, 4733621388018977, 813622542820787249, 271501414160711689, 379432822496515425, 271451833767445857, 113313074770379413, 235542437455676561, 252465983041618948,
  40586324365840418, 10311257309021377, 44457001732998244, 10171016644199524, 55173718112618128, 54053265684809185, 162803932036436017, 686307995630440593, 325495062899205282, 523597337265914469,
  324269243327038945, 163414027845767457, 361436381447521300, 524054061067507025, 650014834284824064, 650277575115654833, 22545641771156528, 780478640709883089, 162628027208205600, 38809944439427217,
  379781302252158985, 38527145336685029, 94597619199861780, 94632805909480548, 546520295860180289, 94580648761643012, 650278116312847681, 10452439930192996, 618507229079094608, 40536950536455216,
  614091796574295249, 614214173409153063, 162628027208205600, 216226268701560977, 40554423639064800, 546432283407209681, 271381981086073892, 546432249047258449, 542051588529964272, 10786521243895393,
  650173593455723808, 361766031361492625, 848560899317236740, 776115695939371303, 306491271474586674, 130626383940632849, 546519972646950225, 379728474443957284, 41066021923099109, 576937305203623185,
  379482149223645697, 614213594008733025, 848596083537921028, 55243866874658825, 163413868830463121, 816507269139173380, 332969179631649796, 379432977266411040, 469765265082696133, 162139998912532965,
  235366961147789457, 816507234989408981, 56665875553666256, 271606384520351753, 541911022856881200, 685344513706697762, 327233868812800609, 55173855685125986, 234398339520222417, 23157159350014161,
  816507269739201572, 234751780604560420, 650032735755178193, 4663183742322321, 747194637295633457, 10927187276383280, 4804058369213680, 654500896487052609, 332863471577547780, 332863471577547780,
  55173718112503328, 162140291407119697, 740386203279298705, 216226709733034146, 690529607606322416, 379433376883737620, 4513961406514785, 738600443488863569, 55222183849820817, 235387885996622992,
  41294582654194357, 162209872413934737, 780478506723508369, 780478489227740208, 216226710483584052, 654500827783972048, 546432029501490196, 325424677727323172, 163278131271636289, 54202779343226065,
  546520296057753649, 361435864633656528, 361643689552953925, 379432891282630113, 22528411489076577, 9699820865
]

private theorem sub_26 : (check 25 ⟨0, 0, subWords_26⟩ ⟨169019921201504546629675543045, 46872603865403490527178529161481290014475547574418, 59386955215902955746708468759223382431411624542227⟩).isSome = true := by
  decide +kernel

private theorem ref_26 {m : Nat → Bool} (hV : Valid m) (ha : Agree m ⟨169019921201504546629675543045, 46872603865403490527178529161481290014475547574418, 59386955215902955746708468759223382431411624542227⟩) : False :=
  refute_of_check sub_26 hV ha
private def subWords_27 : List Nat := [
  270780577317568881, 162183514228689137, 816507269050157201, 542721517810828388, 812461613294555145, 541611735565731986, 307669752151131681, 36245556574094912, 10293783702848560, 541562774356182116,
  55173656373446177, 10294402649458145, 235472617141747744, 163413978923763009, 56683467837116562, 668047117252661257, 325615026805154962, 612499602315511105, 55221906639700513, 234398296672715920,
  170681125747822801, 22523037443182596, 686325570137183441, 668187562468335313, 325701911895033441, 271589474919303200, 668187514906232145, 542085630590142097, 816718595631547412, 740368473640813712,
  216225593041307794, 41189046768321744, 271571714827338852, 113317026861191829, 271606418880316625, 164540970255302688, 541562477868154889, 541562416028812881, 4670400707003985, 686325570137183441,
  541611735715104369, 182557088429999697, 55221906639699977, 234398296672715920, 22523037443166417, 816507251870749921, 812444072749270020, 668293579488104599, 5173855218977489, 290660454371919073,
  40692960208584713, 4557527544022116, 253332655768224868, 253331929749815893, 55174134741602901, 703196579092758821, 397760650540061297, 235472617779904981, 22571926255125793, 543125021348021441,
  816507252018135767, 10663288396513312, 40555028138790932, 235423071074468932, 55221907042747093, 162926957032395474, 559960605822437521, 668205481286799989, 325615026805154962, 234197233616536929,
  379482149492342993, 396327180510512481, 36562422060814689, 10293783702848560, 10663221154563172, 379482149479597060, 113031324714238437, 36072315004667025, 221961818229228592, 112594398547690640,
  307530211754476660, 113277855508022561, 451925830052119697, 163365459181223968, 4720359131582661, 55221906660443236, 818566977757053972, 55173705161101316, 740438104183346321, 469730214881625696,
  55221906512102897, 668205550006322276, 58586534492913815, 253557401628828772, 469818244577989205, 324489194449225201, 546431995389968673, 23047379134792708, 687486568848655553, 40693081187581961,
  672409725355443284, 324951059352192036, 451786271062348065, 542085630589438433, 704128690846630932, 36188380874155730, 130626673883447442, 704128690632119569, 708491332670214759, 253455698058511396,
  163383040143672593, 738600888822940897, 5173855263081105, 813078010912015585, 164417087744255842, 40854606271565860, 10820638836147249, 672409638847692832, 329942553695847428, 162165201947624736,
  253437434506922129, 540648714872558165, 654501030902387169, 58551350002336912, 76618373174461508, 708737740397171937, 361661467466368480, 221961715549880901, 654501030721111184, 4514270674993184,
  361661265133929492, 253437451682143729, 36346865336402517, 252412695182197904, 708738015640424673, 560101618088133872, 361453457096589941, 654500879340147269, 5195726595769348, 542086296677877201,
  704128690846630932, 560083531239587849, 451733274387169909, 216207976789232241, 708491298293908704, 253350144942100500, 542086262032454229, 451839116423922708, 23064988001274481, 10170827531322561,
  451733460013909600, 54678232222452337, 704128587733684273, 162164781378799666, 253455026692966545, 54078591579722325, 4513652150517809, 957686397732996561, 55173705160986633, 201873
]

private theorem sub_27 : (check 24 ⟨0, 0, subWords_27⟩ ⟨169019921201504617273297627653, 93549312450524146925945499782546525159209524265554, 59478299068927335736983583478282689943904915095635⟩).isSome = true := by
  decide +kernel

private theorem ref_27 {m : Nat → Bool} (hV : Valid m) (ha : Agree m ⟨169019921201504617273297627653, 93549312450524146925945499782546525159209524265554, 59478299068927335736983583478282689943904915095635⟩) : False :=
  refute_of_check sub_27 hV ha
private def subWords_28 : List Nat := [
  649082946050277777, 163330305946583617, 235423243372138693, 162140000355812625, 235541831612399761, 708491229557433954, 235366961621713924, 55221906706875061, 76566232971694148, 55261459433866356,
  307463086208483621, 780478437676944049, 650278309268079620, 235335123426493584, 112612205546996405, 672409741897061601, 94629520511026276, 94805613952189713, 216208487604323601, 505987847757726944,
  469800535212214866, 253437440724388289, 686342187596747349, 162663211862213716, 325685330299928721, 94629519817744049, 596887516554429713, 307463038059102217, 672409759126655605, 44668176651535444,
  546432283456881712, 546432283457045712, 669048633647400160, 307498893586845700, 5195485694399093, 577152638370911569, 76861653003076097, 542913776400405649, 163295090389861424, 221961749509705925,
  28152207724971108, 10452594733565028, 379797997929776272, 36351006610591748, 22522620813558832, 672409655980938465, 235366961621713924, 55221906706875061, 10855943601620004, 253384675123479760,
  672409759109878357, 740192706664563748, 271589341402939401, 271589289191588501, 397707891030631777, 379797997929636898, 54079124457882692, 95337778233004081, 58557208340038865, 776501862018503889,
  36632808236762212, 327233593770296368, 548632818688774631, 36787099572159540, 112682405533369392, 672409724733969633, 36351006644162596, 327233593770296368, 253573993183848146, 58586420022068260,
  253419893889324273, 253385294904070741, 614213593523176737, 54078673317414032, 542052001078349873, 325407067824406537, 672409724716585573, 542052001145652260, 271364178395014178, 234239992404821409,
  309166625059262673, 76601017911320146, 510403266270926161, 669542762522330132, 542052001078350647, 379521282129012369, 54343654353965713, 94585849849663537, 378313142660580561, 271434289189519697,
  95232242427744917, 487607071303947505, 94805613644645045, 672409759143925153, 41189046899298340, 163414337368868065, 235317789190243568, 780478438020825781, 4541327782151392, 235405512857964617,
  324559632411821329, 235542523270926625, 654500811192468500, 235317840780231968, 253573994274390709, 5142760625573892, 672409708125291540, 378959018952036388, 54079124222775633, 541597662240277728,
  469575066641764929, 165016321532137957, 650173576507330569, 650173576507330569, 95245847844077577, 379064795473727825, 361050156211114321, 780724814206960864, 4928322588951600, 668995685983667236,
  235352667970552836, 95337778182623925, 10820741898522913, 216208277099529488, 650173593455641808, 505533979469056593, 362859368805893601, 40537539015086089, 235405956480685265, 252412736939038017,
  40554391393222881, 361453473994708289, 56929878834975301, 379675697386850466, 10663237765367217, 56929878835168292, 487885436711085538, 325701742259915329, 40762418150998048, 361453462231532865,
  379781251220292945, 361661298876926385, 361765723533919569, 234434811459059744, 5002040283500753, 379468337783083044, 41066021872767461, 379675697885824225, 780478438020825573, 94805613644660768,
  40780027290487265, 546519989826852257, 253367582660461604, 546520192797611425
]

private theorem sub_28 : (check 24 ⟨0, 0, subWords_28⟩ ⟨169019921201505813541948647941, 46782690047664968914331397093405314436675087106642, 106246351507072372126025668818407232601132182340179⟩).isSome = true := by
  decide +kernel

private theorem ref_28 {m : Nat → Bool} (hV : Valid m) (ha : Agree m ⟨169019921201505813541948647941, 46782690047664968914331397093405314436675087106642, 106246351507072372126025668818407232601132182340179⟩) : False :=
  refute_of_check sub_28 hV ha
private def subWords_29 : List Nat := [
  271606311706609072, 55221906505351586, 38774656870859812, 55174272163778569, 613690578223977681, 36038969685395057, 613915840353453104, 58586381879314466, 235367012439381201, 76861652549649109,
  39073930376709345, 253402608033604674, 54053368915068225, 41171557792387121, 76861653007008977, 39073930376709345, 253402608033604674, 10927224338810177, 654501013557920816, 614214207735546916,
  235353025152173200, 271364505131963665, 54053970109695265, 41259432823263281, 324559632596190417, 816507235543843105, 40903293602579460, 216225568841614545, 546520295926875344, 41066107872825380,
  94615184879355089, 921021618783474897, 216706407357170724, 546520209960420560, 40555028138758180, 234398339155838020, 379693289799123153, 361506488096686565, 41066021675046225, 379693290071868657,
  546432249228202469, 162663211828724772, 23188253806149777, 10804472898290897, 252255506961481760, 296799387207602401, 505533977337283652, 307618138325272033, 253557349993711953, 307669751430464785,
  654501013541143600, 4751230295557328, 11085930745529793, 542051540850246724, 654501099441051153, 379675883205887296, 379658105494208521, 252236988135031269, 505533977337041121, 505776452593534433,
  546432028912920033, 271606281458107428, 46199521402979616, 36109098161553600, 10503995693155536, 40537315894956068, 379503074526708836, 77059634502898117, 54414091767891393, 253573804223316160,
  361489312557076484, 41224282679808613, 40542466250196241, 542861930291021009, 56947299088109577, 235541985157457378, 38809755095106784, 40832855412057250, 361506268354463201, 708491247359641057,
  10311857278829604, 183048312060068900, 668187803201343497, 76932090147651593, 216226710366258401, 40780027314521296, 40542809965004257, 253419877280580676, 183048415357211221, 668293579655909385,
  46814131025618082, 252431600602629168, 360323675679920353, 379798225631088961, 379468372226641929, 235353184066900453, 668029404626523473, 162764623808299017, 505776521522397329, 595623093616661969,
  307669768579204721, 234879307107820548, 744731593675968721, 524037379066184976, 523790920166228039, 560083565313835669, 560083565271910993, 397039850732194385, 112643918327482721, 40691981211616401,
  816507337803535697, 163414594848703588, 329942570253894864, 112611985263214624, 672409655980938465, 234509390248480772, 112594441394487505, 5160249665869025, 55221906660443236, 216829759086593124,
  130608797661234400, 672409673160660305, 672744420156933220, 55173718112093328, 36039364334421329, 379432908479317040, 306508667386709345, 5002040266723601, 4514166942827857, 668047134218114321,
  397813255151560305, 36258818297546321, 4751230463165488, 306509181019850065, 397813206838905105, 307445446164989521, 704339831556149877, 704339831556149735, 668047134264660455, 55222234196747889,
  5297653417213984, 22523071853350964, 618507469714920801, 131208400394749044, 54078389934638305, 10927188383825969, 668046776943788272, 668046776666982562, 708491212383095409, 10452629244445700,
  10452629244445700, 327198804850820100, 162852670671454217, 329942587783069841, 164910290198118432, 41294582654193668, 76571967744345377, 234197730658059473, 690494492302983377, 253419876722458656,
  94615815853216341, 253455333002089521, 216226234577159617, 36073899227841760, 560101601025787200, 4531092066746997, 379468372226641940, 379468372142756325, 36258818439660005, 379432908479317040,
  308761117904717409, 5195485660860420, 379433342322429972, 4514150870517329, 309184423773160497, 668029184774537831, 22818457121513073, 11032536735450433, 560101600941802720, 22522690438987847,
  130679160922506308, 690529624786572609, 597414713840960532, 324489194449455714, 687486775023636769, 216225593318196023, 183065749345240288, 379433011659391463, 546432080436239953, 668029185114309636,
  668029184982026849, 686325415518117473, 379781302042855586, 307618189541671397, 378312335206876609, 183065680857387345, 307498855266526642, 54078389734704609, 686131544197447872, 4856886709158055,
  130696752974431348, 690529624786441633, 5177945048043524, 5409153335526817, 469505543545390497, 740437528727373409, 76914480799745472, 324269602661156033, 162175114464497953, 54079124222791825,
  94597586921668800, 23174648192128225, 546519990549038116, 360447554721367060, 559943030930477377, 780478455351836681, 708737740346442960, 253384675170500640, 10820930960937557, 234509390214909972,
  379482183952842961, 216226709757351409, 379520666574323936, 559611857947935205, 41066107573916277, 379520666746307668, 41224523463299557, 325702408331412529, 559943133828449504, 361765920009365298,
  76601297202171972, 654500862782588241, 361766337998032932, 813147363576168480, 708737860605355028, 379468492284432420, 541088605423079909, 36685447090426337, 28941586893307952, 253367083559568404,
  10311857295364693, 684706727791395860, 704269531397247585, 379797929143051874, 672409724747038752, 654412918376596704, 95267478372962372, 325407700660344033, 10804370993481025, 307635747116072992,
  397447244512986465, 94580000540919201, 361435912993018929, 28152551355991457, 596059891760907536, 253573804030169122, 528435545836340464, 546432063588598048, 361488658870993940, 650191203170587205,
  560083888694693897, 324489194449029697, 252412720078733601, 100209526515679457, 271417320009715780, 253419911690831313, 307635747724477681, 95263456966510945, 36039004513469681, 469888393289105600,
  271605770509126209, 10452594700157956, 5037310853845028, 543003250804557153, 668293511087394825, 379521299325658402, 76932090198032869, 54078883855828052, 469888393289105600, 397829987517867298,
  22522917385441300, 76600780887852116, 397482271013557601, 546520330286404053, 10452594700157956, 36562508279009284, 546519972878450880, 543054651579417840, 528435274129105924, 546520024690803796,
  546519973151278100, 253574131847824672, 22555640555831328, 28185174483264548, 361436536234148980, 22528772332882545, 307498227616826689, 650277575215039841, 524002246200100064, 307669947922786098,
  469540364774051860, 546519973302355409, 668310231311224852, 10452474373882996, 397447358578884640, 270463152240626081, 41048446752296994, 528435308539647393, 926935153229792260, 10452629059896324,
  54078742104180032, 291169392443752640, 708491332653426274, 307618189864567828, 253455043872721249, 546519973264704085, 38581055799885856, 396580702031021076, 77094904626450785, 41066107557122545,
  528435256966485409, 546519973151278100, 252412720234005524, 307670262932852961, 28518394342229012, 546519973151278100, 508986388
]

private theorem sub_29 : (check 26 ⟨0, 0, subWords_29⟩ ⟨169019921201506939441855490565, 46781260012379110536903414442421982501982257021010, 106247781542358230503453651469390564535825012425811⟩).isSome = true := by
  decide +kernel

private theorem ref_29 {m : Nat → Bool} (hV : Valid m) (ha : Agree m ⟨169019921201506939441855490565, 46781260012379110536903414442421982501982257021010, 106247781542358230503453651469390564535825012425811⟩) : False :=
  refute_of_check sub_29 hV ha
private def subWords_30 : List Nat := [
  270692530420826417, 632229632909775089, 541562667031502545, 10487916763088433, 162768988034991520, 253573994274439313, 95302662613995524, 253437521090069604, 744520246908506677, 632018320300917860,
  921445067394678793, 4733621421622276, 162140188227028305, 112594630557646993, 40537053716960497, 112682388824605796, 816718698479506705, 738633822732797028, 163365528387715729, 636380841996665029,
  469941406996251792, 632176753104753125, 90302013826189362, 560101618088117472, 270375561457108481, 41066021674553585, 397813461344032081, 578133626446680073, 90513326216906289, 578116016597517456,
  523547864713463345, 10470169857492449, 22976941368951812, 22677582025790609, 361435870531126593, 221961732318823905, 650278064722691472, 780478506407707792, 4997762111456276, 596941065132868993,
  546431994936295433, 130643976059502672, 4733621097911505, 130626384230171668, 235440662538409185, 614214104672899765, 163413826688419232, 921024247505339412, 22748019606765577, 252211923597624561,
  59273831218417889, 776274159700956433, 541822858978707490, 163413826688027313, 379064554673652976, 361766458139611473, 582513688910890100, 235541985191249136, 636627132974826500, 780478438393988100,
  38756978537203136, 468943222186463236, 776502244136718753, 216261367224878180, 361488641418297552, 740245517615829573, 632194413677782402, 253402250135356993, 487010225488925237, 90231576924291505,
  744484842204513488, 927338605277692932, 271364646463623172, 162139931050460641, 4963281640079505, 379099739046237393, 744520246908506449, 130852020047528016, 95302662580933953, 253557367857497313,
  470714381014553873, 235541985867547668, 22522951711608836, 469171731593434497, 379798483194892705, 76583408528195664, 307618154900149473, 77358564095627925, 95193020253815892, 235541865541420241,
  40575828766245924, 235352705362887953, 4733621467906773, 219253220220241233, 379432822496878210, 90977580648809889, 469870801103061184, 379432925676117649, 22522689600298401, 130626384196617332,
  632088705943147857, 379433551015381649, 739495445953824161, 94805613595476625, 253420359218758881, 22748019914343809, 433493799374230849, 469958213518774789, 22522741073789972, 234275297397511505,
  632053539099644113, 578115861995333185, 578115862193524745, 252412771483992073, 650067937609126113, 4768839637633218, 306254878975821137, 546432011716592960, 5002040317071364, 397813207438525460,
  4514013381182849, 543318776080598353, 10697665433063433
]

private theorem sub_30 : (check 24 ⟨0, 0, subWords_30⟩ ⟨169020069956048757096514216581, 46883840653476779195462302223986809068378151452818, 59467059187836228657618780631305627289454900215891⟩).isSome = true := by
  decide +kernel

private theorem ref_30 {m : Nat → Bool} (hV : Valid m) (ha : Agree m ⟨169020069956048757096514216581, 46883840653476779195462302223986809068378151452818, 59467059187836228657618780631305627289454900215891⟩) : False :=
  refute_of_check sub_30 hV ha
private def subWords_31 : List Nat := [
  614214048938313072, 163312666249954720, 59446798624314593, 162165905337697425, 271589289359523985, 40537036520281361, 271416700195984625, 59080420382266005, 253574290762597521, 306338268587476208,
  37189972600557841, 654500794012599300, 10592782079214832, 708491212592726048, 5195485577102480, 469066247196759313, 307669833033453985, 5142760558461984, 361418303610623297, 361418278563218913,
  612499894507668961, 235441502637425185, 564516964844703969, 252431601259021344, 740403864486809825, 217426230168899593, 5032706434553073, 113313074405065844, 810658431421858961, 541858263609758417,
  451856402593579017, 163413902076069489, 235440663042540580, 307600628313085201, 234910264147281297, 95737780697989329, 112594424198038752, 163347850373432465, 541910802753421509, 541910802728748529,
  36276427663345137, 4856886609461281, 112594909849030724, 113229151716513153, 56841900775507089, 4539918291714057, 468591120734164113, 708737654460633505, 379520783426290720, 95214753223381477,
  10487813499126977, 469957899817534672, 36575786963076100, 4720359181914145, 523547890195862865, 4514166926214625, 10820914016388561, 5403035606353312, 4768839712183537, 5195485577598225,
  650278099116168433, 37189972600623140, 546432063272797328, 162218051470741572, 41066021691363473, 163383034644874292, 37190501451404625, 40537006372098052, 270252296545518737, 578116016597648656,
  578116016597378194, 90763878497002642, 4804058611336336, 379485448014480420, 59238681138958821, 252893465082828113, 4962543073640673, 271416800183407649, 22522431650878817, 112611985821254756,
  37190329485038833, 163383085696553778, 650277776624996549, 221961818229212192, 704373748711657492, 37189972600655940, 221961732515578900, 37190329484854672, 4663183516116786, 22523020280139796,
  130626384330736756, 37190501451109521, 163295744580846612, 36039364250535249, 708491229705420833, 76720778129982580, 546432046580712721, 307530190849213856, 650277574662489441, 577957394882004000,
  163413902076201585, 379467873008305172, 37190092977099237, 582513943131604084, 307669999581020240, 379555885478134804, 131138014470541797, 163383585369589009, 451926222823589137, 163414436320069072,
  253573976395318340, 253402767032389705, 76808824451908149, 76932090113267105, 36720683183588468, 77253079829958689, 469575549146383569, 378566457884377573, 11033085299724625, 307600597675181088,
  433476086811148917, 307445445663770017, 469575772266304117, 379798225715007973, 469066247411156084, 708491432575488417, 58776816625681440, 130696804664886356, 307600597124240657, 614214327877030517,
  469957720052123184, 28152051561218866, 22523037443215380, 90972133588669585, 82247889283335312, 163366078914859060, 163291826564186869, 4663183466857205, 94633408039276564, 852465715160302817,
  487589668280485008, 95737848984225008, 77319496420197444, 631143022931528241, 270226752005374513, 708491243583230193, 37211876514825284, 4963282544824405, 470891401720382532, 253574290846322697,
  37190140321777072, 675101790300472324, 476943406696170500, 361503003839316160, 40568715398776193, 76571451158701393, 76826433737430433, 270749688603841953, 235349420753256689, 36487740413641397,
  234275152075507745, 5195485627289809, 235318154246557748, 10593297845260981, 921446322481300548, 56912286732849161, 216473240856218018, 433824494411662672, 487554277549200817, 636627593055491521,
  41026558912529476, 37159543158952993, 487589788657057877, 37189959735578674, 10558061933823012, 487590170775834660, 612966101773455841, 163414694925074977, 23315368550387732, 921603551742100532,
  59344165552669840, 76619005620344017, 307669982455677985, 22677582030865412, 22554316469470244, 271399074388984868, 37229519753515669, 76808824451907669, 433824480651936800, 975117504886089153,
  10398339855270980, 379728508803777604, 36645696066618881, 704111098496600097, 270445998994695204, 546520024191764721, 471261130452649028, 5191208121995273, 41255480396578889, 76583188546405457,
  36399693416699201, 90869362960928801, 271416700178744528, 654412884050186821, 36826167432482820, 38581022498000929, 270445998994630114, 708491229557852401, 271382135637610532, 235352673050724625,
  36103573509260529, 234275219941099553, 271605838727973073, 379728508332549538, 704181536224776645, 504668398467163394, 546520364592714177, 921673732026565664, 113049672554188836, 76571298332312849,
  307669820118779265, 469923917872530464, 361488861517398501, 22871285475739009, 582513636850275713, 504936869559338052, 471278395952501185, 361488672354247684, 235423104745916801, 235542123955438293,
  433528660218430800, 582513619686674949, 433546786453668932, 361489415569215492, 77178092779475329, 612570485163885649, 234276020311982625, 668029184623395025, 253573975812753009, 307498927912931332,
  131331425239569045, 163383102860100833, 10627021693636805, 307669828488447536, 471454868105937924, 235317634420189010, 740298397135786709, 10662188788229186, 5403035606599312, 4663183516718305,
  235541985833993284, 672409741963563017, 253332621408423940, 379433545007923797, 90082697436317265, 216934968088216720, 668029184480855248, 780478437677419121, 848560865074824196, 504562742759931913,
  559819868263748033, 90618982412387841, 636381061966334033, 36650262752085200, 361506284945769696, 654500913750282821, 253402852730425412, 36276427872748085, 41224523463299105, 379797911331390801,
  708737912410293316, 41224523147674656, 252735290094507505, 559942827808686305, 360499162398069554, 729021823195353409, 40559889405527376, 559942862676329540, 559942828453070337, 37229946296533621,
  468384568841864689, 378994495247733153, 36109751231254865, 433599080834596897, 582513636866527749, 76571709357409348, 433824494411892209, 234346764438391426, 36294037255454929, 704111133137571873,
  704111133137571849, 270732027697833490, 524002026398761201, 306281092914924017, 632088757848248593, 528435256933277265, 469575549146383428, 22976941398393317, 361435895796159521, 22528171422778849,
  10716511951357249, 523843658861446592, 560117621201634817, 95737900540790176, 546432334929364000, 523618744590992404, 252431601027793988, 76597512262467809, 270427170266252529, 28151932511338737,
  77077243771260948, 397707722924328257, 576976802540491221, 704373628335034881, 36039209430058004, 543318621427863585, 378941529646960649, 433736519485784401, 270427170434172369, 523966841959497969,
  433859716303375074, 560083940334965253, 560083940251079285, 560083940251079285, 921022442478404213, 216864909065176132, 632141413848696048, 650261571847655433, 270427707971538953, 632176378402668785,
  307375108081656884, 523618899142382197, 76641496673601009, 252212077628179697, 361450175892717793, 379797731361475185, 704251835933819936, 704251835933795586, 4539918476443657, 22523071853269012,
  397447100629636369, 397447075096806785, 379797714732959105, 433859884992201760, 307498476940378629, 307669948431730017, 397570834644979732, 560083974429873537, 433859884992177970, 921022442478404101,
  361436535999025172, 396528493594727873, 4858245261889889, 708491212407996489, 560083600281977860, 37230135459456561, 36039571533202897, 396668903239122977, 505603846841958753, 636627252712313397,
  22522951711707140, 397570215301743969, 433859716297790849, 582513942866170373, 396668903239123024, 10593297929146721, 957193679017477124, 582513942866169865, 76566095666941956, 397517455385646433,
  582513942866170325
]

private theorem sub_31 : (check 28 ⟨0, 0, subWords_31⟩ ⟨169020069956048757371392123525, 46792496800452399205187187504927501555884860899410, 59558403040860608647893895350364934801948190769299⟩).isSome = true := by
  decide +kernel

private theorem ref_31 {m : Nat → Bool} (hV : Valid m) (ha : Agree m ⟨169020069956048757371392123525, 46792496800452399205187187504927501555884860899410, 59558403040860608647893895350364934801948190769299⟩) : False :=
  refute_of_check sub_31 hV ha
private def subWords_32 : List Nat := [
  540908508063056177, 54202779905327585, 253455078442352720, 23139463903367733, 631983049865221345, 271571783549094609, 90125028129609025, 183189187289158050, 577591708998438921, 163365528387715685,
  361541569288913093, 130834410663658053, 636380944878163217, 235335849444757524, 654500996462466273, 4963454511744512, 162139777151845921, 252431600485187729, 361506267732855009, 112683059690689093,
  307618289184986337, 744520246908506773, 632018320300917860, 253332497239122994, 614213593389024529, 40762417998873744, 23139463836783841, 451750867181454372, 54664661227819012, 686289873804673104,
  631634401628792465, 10856752515532385, 631634955781296132, 4513669934892641, 540442625746503217, 41255480732451297, 253367217301799017, 813692722253670097, 740437730102644745, 235541864898512016,
  95197057958105124, 235405478754223204, 113352176742470325, 23188254196303057, 163278251647767697, 221961750094348485, 397690096038592560, 433859833369204097, 578149813842907653, 361643823824782992,
  614214296034329953, 10927720960820260, 162346346090284752, 54682356691275921, 654412867589832784, 654413069988958228, 23069284369646612, 613128624586048548, 739963667718750753, 235541985133335249,
  252212250668139556, 270303966173118689, 816718681332535537, 41259467068706836, 812496251321041988, 812496453602665476, 361573321514106889, 54766279068750481, 162140257634156624, 559925438529619152,
  597273752812654601, 5265785635214039, 5303684910351585, 10927686886425825, 252431600485287056, 40537053716332769, 10486386277176673, 40537298647928836, 650191202821936449, 10767896439432594,
  235335080847148052, 361643689511372097, 524054061067019665, 90125389259048416, 780478454873343120, 217373660490600468, 631634797152228577, 22677582352467633, 216260795310490692, 253419893872084176,
  636380927731192373, 58569529710661652, 780478524293334100, 361643823740618112, 253367217301775364, 271605984969933365, 654500811226022932, 361643690144629780, 631103766289416805, 162217759194796593,
  54770231607857297, 744520061151297728, 41259432709017652, 235405478888424500, 361679076916352241, 235541934792254498, 90640853786412148, 433824666260571360, 40554645902377477, 744520129739558969,
  361436484425830468, 271605770692855217, 433718910304600256, 433718910713498209, 235370898476680801, 744520130290614965, 54805381553636912, 307498442547200080, 41171557859562133, 112630283132588100,
  76601400264770769, 650278116312896785, 130696769797505072, 23280184128623825, 23241082377815185, 10927653801788561, 54664661227947152, 379675714577974480, 510403434864726469, 54643014208013332,
  23139463836353680, 163277504291374321, 776501510201246961, 270226579031999508, 162139827013177585, 253573993066446993, 4513549272810612, 4514064786326801, 22523106213200916, 307618069672641761,
  361435870548919617, 613018930265899589, 577851656139588129, 471190469318450242, 130834410614439945, 90125324634096881, 433824666260571360, 94598292403474949, 271589358469104865, 361643689754477205,
  216402803392154113, 54770265967789280, 361541435206680656, 41171557694870085, 10311840182961425, 219059602909840420, 361436570358763529, 271501328781967941, 271605787187907073, 471190555415692308,
  235541934792255122, 54682356476560656, 582513585315710272, 654500811192468500, 542086244953441300, 631634470415926816, 163413826620507745, 10311926132818948, 4751230463197232, 271015531072079457,
  5177944947298545, 686289874278695956, 686289873594911377, 686289873594911377, 23188253562833553, 738617831663551633, 780478523718648465, 23157159084901584, 235335226606818625, 361643689511486785,
  163277890518001153, 650277592478581969, 5226529815675924, 235472531830177817, 740437545271838241, 235541865000222768, 253367651312619545, 163278221046993461, 235541934792955089, 40537036519718960,
  5019649649874257, 379450263726162980, 5103384315516257, 22824833336558612, 27492657661137
]

private theorem sub_32 : (check 26 ⟨0, 0, subWords_32⟩ ⟨169017500988682076078237442565, 46872422671848731696677912884103242708361639100498, 53540948312759973853875121670343621997021308649618⟩).isSome = true := by
  decide +kernel

private theorem ref_32 {m : Nat → Bool} (hV : Valid m) (ha : Agree m ⟨169017500988682076078237442565, 46872422671848731696677912884103242708361639100498, 53540948312759973853875121670343621997021308649618⟩) : False :=
  refute_of_check sub_32 hV ha
private def subWords_33 : List Nat := [
  613018930265899377, 54079514008060449, 271571714155103376, 816507337803059861, 235472617297036324, 162165905488626929, 578027815165905041, 59344165552531057, 270463609037079697, 22522845092462833,
  162182397709927540, 708491432528203921, 5195485791948820, 163277481226421284, 654500793689587909, 40691980501550112, 112629632764085457, 221961749493667025, 649192691859604580, 10926398161031745,
  235472545204667904, 307635661384663765, 217320707720226113, 740385997124687089, 5138636321491665, 576471422614127841, 162182812052570625, 708491229772595345, 235423088187294820, 636380993230001377,
  46955795149194464, 163313371093025844, 163413867740419313, 235370294228010224, 613915620417946325, 812373359806391778, 812955414190673929, 57017805204148233, 57017805204148233, 361661265197285385,
  234434811267860001, 37190556967768273, 62365778356405284, 40536950536486960, 5195485577598225, 221961715335709732, 613968685597672656, 361714041218023433, 361714041076008481, 613018929821599265,
  54079514461487649, 235423070500832400, 41329767093408469, 361643823824311441, 4751230481154661, 162182398611150097, 307410278465816721, 5195485627322997, 163312699958248484, 162165905064952005,
  813587358414819473, 113281876734529545, 58988129475118225, 11032657078141985, 221961835409081376, 40554542722531376, 58586399709316417, 163383051975672948, 221961835442639045, 253573994275030672,
  654500944905536544, 361418479822295140, 37264889915905409, 4944933929944209, 217320707720418449, 163413902116853057, 5142760625557508, 22523020364058644, 94650363467154516, 253573994274559121,
  90165486490732016, 163347918488438865, 22677581992067269, 94597592726897985, 708491363859682577, 23064988198519828, 360298416960635985, 523966924385734977, 217320707720225938, 162217599065245185,
  10593366648574097, 22522951711641620, 271501362574070929, 217387764458963525, 91220537233691873, 36276428246058177, 112612192596021281, 217320707720418449, 10558182276875585, 451838827503435856,
  10716289553778177, 163278100905381908, 234822217846227141, 54053608711291089, 46167069671227472, 82195866723778704, 40537470362750980, 307618069571929156, 397743075386414433, 163291877986238933,
  163260315529237777, 397742838236987589, 739106389159317973, 36258818439660177, 41153862412832801, 93011589603054817, 235423144523927556, 235541788698986033, 59340849984799968, 40568714978952260,
  708491247392932932, 307410412830229536, 307669999630205557, 41048446685188578, 564516813817611380, 307498274411267108, 704075776651646305, 270375561683238921, 112630072497947920, 5191293789623329,
  307481301400784937, 58988129185792629, 37189891249030177, 59238681253367908, 37190060899189876, 46166725083939956, 46167069050471460, 235542485085488672, 252752865365558276, 690529741854314721,
  221961835425858592, 234197851051328548, 40691980485820625, 253573975853552865, 130644647282298916, 131225854893741329, 10734086839878881, 46166965551825956, 37194710334538976, 163383068530344021,
  36720683166765253, 686114240713576481, 812461234870822162, 235542485084972036, 361661264659890185, 361661264517876209, 650277789576682993, 10680056017028100, 523896641511081584, 690529590658170889,
  40691980501550112, 360587295252239713, 957193575837208897, 5019649632636937, 40554391816963108, 361453473994741057, 217338922979562085, 252875924452675937, 95737797961826529, 162182398610834752,
  708491281113813137, 76566267381698564, 397743041093506193, 37189891718695633, 221961732515578900, 163414247156811072, 708491213033194500, 397742989604062240, 163413902116267170, 22528463112619028,
  163383051975672948, 56683416230416581, 221961715549880855, 22734757641094176, 201873
]

private theorem sub_33 : (check 28 ⟨0, 0, subWords_33⟩ ⟨169017500988682146721859527173, 93549131256969388095444883505168477853095615791634, 53632292165784353844150236389402929509514599203026⟩).isSome = true := by
  decide +kernel

private theorem ref_33 {m : Nat → Bool} (hV : Valid m) (ha : Agree m ⟨169017500988682146721859527173, 93549131256969388095444883505168477853095615791634, 53632292165784353844150236389402929509514599203026⟩) : False :=
  refute_of_check sub_33 hV ha
private def subWords_34 : List Nat := [
  253574269421110672, 271554156846121506, 650277575366609377, 163414337368818756, 22748019455722528, 40555062548844580, 307600546172519492, 379728659764188497, 361714126999814629, 94805613527668049,
  216226079790400785, 361506250834591984, 690529676393157969, 23209884153597972, 307463107219047492, 546432335194706549, 217374068964820448, 576471062459024945, 780478589099364865, 307600508003173520,
  37189891600729633, 235370999457075252, 163413868244632245, 270427384037229636, 58587015411695857, 780478489933595716, 130679212407817284, 309113659341231137, 271554156350673314, 648598666562931249,
  76565747555418689, 234398322323543249, 708491281113813201, 22523071853252612, 780478455573857348, 163413910170567748, 41224282629506080, 91290734011471121, 36039262429578513, 94805613644660769,
  130615197884024081, 131296275177526545, 306455967452906705, 235352684827283729, 434810708355486389, 307410932656541705, 631103766289416821, 780478589099364913, 235472596777583888, 91290905977300289,
  54079514498778257, 235370293810578576, 780478540834460341, 163313405419209812, 54290826315055301, 307600508003271920, 740386306379060737, 270943013671282530, 235541830522929393, 94650415459877940,
  235405512559678737, 780478506441757969, 632106009574522928, 234223498876324449, 5072460866130129, 577816523764466756, 740386444200186469, 271606002166539346, 433824631867081760, 216226302994207237,
  183065852491613456, 4928356122371938, 433701369473433673, 780478558031666466, 11085982318642244, 11085982318642244, 780478468860396784, 780478468860478784, 780478468860675584, 505829229361053888,
  5266026401894409, 650278116312929489, 740192534634136800, 76565747555418839, 487589461921289425, 4733621097284277, 58551868872265780, 235387885980374289, 780478506424341173, 98676273858151492,
  270268996027303056, 397518023760613617, 307670451726914085, 40568714978952228, 397482856669431137, 59164223067325873, 36329256478000161, 548701744307195937, 36787099991753780, 672409741963595809,
  36685447157567524, 253573993183887393, 510403249090613970, 58586864332886052, 253367083559257172, 672409724750156373, 614214070313387060, 37194572761285776, 636380876171673685, 306492405888287780,
  379781436335542545, 234398338430042121, 744484910957351121, 23016439091908644, 235405461708555300, 10891316834620085, 94615210060694800, 487554728840201425, 271347016125699521, 54079514247251265,
  5156968557920448, 5177944947298345, 22523106179502116, 94597587395658788, 5173461002114289, 5121027098165273, 235318098730341585, 780478438356697781, 672409670006785712, 708491212609519824,
  672409639456097284, 776501758838146272, 36039364048880660, 4514133236039713, 307463038499570708, 306255341691097717, 234398338430042385, 654500862143500497, 5142760642334724, 76566336034115604,
  780478455573857364, 505882005919187136, 10891145119797257, 5138637038765060, 235318184713573585, 94611910889505461, 54053145475876049, 58569010018713680, 307445497214899521, 708491432561775221,
  41224282810961956, 234399031178104884, 4513840189411537, 235317488963093777, 613018930265899701, 40780027432944161, 235542488944952401, 4513840189654020, 632245584250815729, 668310334323328052,
  37190659979904052, 90125479101809700, 690529642180985024, 40555096874995748, 235352685116900561, 816507286264108273, 270268996027303056, 433771855305806065, 40568715803642018, 654500914355520721,
  360315463183991876, 577887043331363137, 685748292637697585, 10767810721514564, 10820707390882848, 58551417832554544, 58568790292808820, 235387868800423153, 816507354999689941, 91238181009327328,
  360298796260132049, 307600511187583297, 577258122700658049, 95737849034347009, 271571714154988576, 271013348106064453, 58776816458957041, 10786863532410241, 183065955970450484, 816507286235728130,
  361488672354485520, 58776816625730149, 361471066785514564, 23315368533578309, 5173855804146756, 76791215135872209, 95737849034314289, 59185956120462368, 812390732413666372, 470891401598992393,
  216225593074795664, 58586619401422032, 379503091891061828, 636627507404116421, 636627507404293156, 636380893909582900, 76861652836370000, 163413867739944081, 234399065537794052, 654500862143500497,
  22522882942108676, 379781216893879364, 162628027540312517, 37194301391274129, 253402470460473429, 94615196102853173, 307618154900149473, 614214190454870645, 307670417400693780, 37189972600623124,
  235335694943470628, 36188381395845845, 90799063084077089, 22765628821816528, 271364543451533353, 23245068492723473, 37190591294161956, 271571714155185376, 235541985360069269, 361453474276458544,
  23192343473574501, 708491246754714897, 23139704603100196, 235440645358601809, 471313992809206485, 252361162980610052, 235402179879616737, 306255600682468625, 37189972600574225, 90125255864173604,
  654500862126933200, 654500862160293892, 5300970007318532, 650278343627837476, 77055356182938628, 234197730423161889, 595954287336493265, 595954287336493065, 22783238373343241, 10417444586996769,
  235541985157481504, 650014820347954448, 708491246754080226, 183030565255201828, 650015075017462247, 270855138788266471, 306474795964334321, 22523033248878865, 361765920026711489, 636627149566592020,
  5160576549408772, 22522406402196801, 704339796864636225, 235335677897625604, 306255119745893697, 654501013554745617, 505882005919187136, 596095076115949073, 542086399454613513, 163414522303383072,
  235541985833993220, 10927291463897097, 234346765154993156, 253574376544276689, 235542454618558473, 307375082514383040, 253574376544277109, 306508864270124036, 361418926683328785, 307375748284420709,
  234346765117702773, 975452976209465553, 253573821218455561, 5142760625573908, 361661265117250628, 636380910506756481, 36276427854922960, 41224523513630753, 433824412271445108, 433824648963040546,
  36276427663706402, 183030737171157025, 28941551308686039, 23157159135055892, 76601400264593444, 76914480697054593, 10558113557496865, 361418278111151108, 684706727174900097, 235541870251364961,
  654412901196727520, 10750459322287172, 596165444876928032, 672744437202309717, 91286095211480272, 36667872117789538, 577939617204158656, 4768839678532674, 654500794046153844, 23157073286090756,
  22527965264348481, 648528313468847425, 543107446391968321, 58551744568779780, 77249059107390497, 36039347121112097, 23034048457756705, 23188254045340993, 37190123124773921, 290555415359718420,
  74997139785142281, 37190501450917394, 636627150154695700, 578097960622605936, 505551083871938097, 578150209298649653, 235541934792836672, 548701744374449156, 23174974609064992, 37176980575704593,
  4733621407139025, 37190404580656353, 10927188383825968, 22522919466124292, 672409655980938465, 162852670759486484, 379675663236546705, 252254391157925217, 379503039701797089, 672409655980889441,
  36258818880144452, 76566367154782241, 253402267309774161, 23174648191521333, 91308085444384097, 5297498764023121, 37189891853223249, 22522882941898756, 397813207405004113, 252431600553443337,
  90336551007949025, 708491246737721425, 10663357182951456, 307375559373000708, 5195485610513013, 36276428313216068, 23209884120010785, 397829705428485665, 746650121257649220, 22522845092462832,
  306297586238899236, 510403231893950737, 130609273998708740, 307410278466311441, 235542454618559093, 307669999630386400, 379433189935236100, 307375082784277857, 397830370878296693, 270427691009786948,
  307392669533946960, 542984213880668789, 5002040367386633, 307498222871659588, 307375748284420725, 216209100593398389, 10663648976717072, 379555850614425648, 510403317793296837, 22528171422811156,
  397829722056803873, 306508863660655648, 131226095444840721, 636627201122948545, 307498825051869204, 471313992578028993, 505829349435408393, 470890129800570385, 22545490778899476, 307498228136920657,
  636627421340685761, 163414522303383072, 90693698764964896, 253367082937435344, 23174974924673589, 234223499593597988, 361436518869389521, 235335081284716113, 252431600553444021, 37189972600590561,
  708491247392932900, 505829311857788128, 41220261438572610, 22554316469470324, 40555045419339812, 36258818880374081, 704040406720151585, 307669999479186436, 136273493243528212, 10786863532409972,
  10804472965301268, 10803270223414388, 28152567428350996, 22765628821636128, 130631882137781569, 10311874509210897, 10803184139469940, 738618498390230036, 252431600553443985, 654500810617553121,
  361418892323655700, 37229808723629393, 595623076419917025, 235542420527272533, 361436102155863072, 22871285168128581, 510403214697944561, 361418754901738500, 36667957967263057, 654500810819076129,
  5191431144932672, 704339473773662228, 162768747533182034, 36276427872747665, 28152567142830113, 360298435533145108, 306508709026103617, 77059634388554001, 307445463308911716, 307446117028696693,
  37189891249358161, 672743908137518100, 672744230728270880, 37190522876789780, 361436102156043472, 361436153745794673, 361766217772454481, 112960887131930672, 524037245269017716, 528435206034146897,
  130714362306708580, 5191431145067857, 361436484425830420, 235335200707036753, 27499513153
]

private theorem sub_34 : (check 27 ⟨0, 0, subWords_34⟩ ⟨169017500988682217090603704837, 46781078818824351706402798165043935195868348547090, 100400344603929390233192321729527472166741866447570⟩).isSome = true := by
  decide +kernel

private theorem ref_34 {m : Nat → Bool} (hV : Valid m) (ha : Agree m ⟨169017500988682217090603704837, 46781078818824351706402798165043935195868348547090, 100400344603929390233192321729527472166741866447570⟩) : False :=
  refute_of_check sub_34 hV ha
private def subWords_35 : List Nat := [
  576866867601572145, 55222579272303105, 76566215808618564, 55173752505996481, 10927738627540449, 650173163959141808, 216183573976942225, 361731922307682497, 234380849340006981, 307481249911525585,
  235440731291456833, 744520229614293685, 130609011870580880, 5037224622626113, 235352667970552868, 4716012286722741, 183118784118621233, 271605915009991383, 560101123375251465, 361765954511406657,
  546432063306207241, 541562877418475524, 10927738594067953, 740386461447586820, 4768839638026977, 830546449284957233, 541562563851200354, 10944179728877041, 740263212548949312, 487989659107559089,
  542086416617820164, 10927686886294644, 307600528485007408, 4716011714520465, 40537539015184420, 112629578124706868, 834504092554073281, 163414367533417872, 776115830126593072, 235541967936964642,
  22523020280188932, 270978163617191185, 4698402215477489, 217373453883475060, 379798517521060581, 130658317110395972, 4698402857436353, 217338269511386228, 4768839779893989, 130658317529990193,
  198219596955993409, 690494526313415888, 740386461430776836, 235317489149118129, 198212311466623669, 217303875912208561, 325702545434481381, 5318544980100272, 217426742343341249, 199289026565002513,
  307583005052027637, 40537002126394005, 780478472031753425, 578150398008791044, 4768840317813904, 130658317529990193, 198169019538556225, 654500913666540752, 235318223134082052, 505882074638664373,
  270462346667757602, 38581055641389297, 76755996962374724, 76598887674615105, 813112144693761361, 76583188529741833, 379503056876148049, 361489261067833797, 163413894554633665, 271469937871242448,
  271605802737206561, 830458368044876804, 361541466108995426, 306438298892895569, 686307995596886289, 361731684801809121, 505533465918637489, 975840365482935793, 379728508631711753, 76598817831764007,
  378800809389266257, 55222186651210065, 183189066879468660, 307498273937211401, 306491586468250913, 433563878966724881, 77235504675869413, 270410780821980433, 217426298419773681, 361488861518025937,
  325702390966719077, 234949366664693984, 77200354878492881, 131080942194590993, 58917692045018305, 216811943327122625, 307498442547052737, 4541276439675541, 654500862177087513, 41259467035152404,
  234914251063055633, 216226709976105169, 5177944947298497, 981469813360002497, 76932090638304260, 307445786366022977, 307583004917678741, 469800466685035157, 270943048081855921, 379503056907370737,
  379503056907420101, 325702390966718917, 306743215350909152, 77059634355013905, 216225903679182145, 38527631994409153, 379728508770141252, 216671223018492357, 307670486287929537, 378548711352337428,
  130679217208693073, 76618548106397057, 510403266287703377, 487990062479689072, 11050282096051248, 5300969973892240, 686307977951139025, 685270226884576913, 469730249288028769, 163365490318648817,
  10680004527735985, 379781401945457808, 811445269014024677, 221961715432325841, 546432334929478800, 325702253544801300, 363297953585529860, 560101123425632265, 163295585883924145, 58586533418025157,
  654412867442033873, 486605519293812740, 939054450521735601, 10591888861185124, 252430467788326032, 76600780414797072, 77130089032553809, 307480630719169636, 77288264202031765, 162183017690404129,
  270462457444778129, 379555855982430449, 76600786035099698, 271469459557471505, 38721863132713621, 379728659763977266, 235472582740068386, 468384310574269713, 830581684726403489, 199394442107430098,
  23241081692128497, 162183514501989476, 546432028896314544, 5300970074443780, 816472051074384996, 307481400654235200, 216235475756352929, 235423070399021249, 546432300587046161, 198480593179542944,
  55222165410366672, 325495063403906084, 307481164096049765, 451786253835687313, 113313074837553653, 10680004410262673, 198692094532011152, 216706493206007985, 38827502081249473, 739124049816331874,
  199443820122784401, 163413826351826129, 41066021674730672, 235507802222838884, 810657865811871137, 4663183483650769, 217408637987275812, 55222083672609509, 162140257936147492, 198168316220575889,
  780478472031241408, 217303824389410820, 739031672952324837, 4821667877634705, 198211904484741140, 654500913683317968, 23157159185420340, 58586399524602916, 199478108171719889, 5265785635229700,
  361766458139643924, 198211973170696212, 113352176776089777, 235406340847469777, 4821667877634741, 235317823583999185, 38545837068042933, 234240701503737940, 59045235895931089, 112647652047442020,
  10767879310595281, 686341556605895764, 780724814776452180, 852500895655871824, 198797544619295792, 235318222898860209, 360447554448966325, 510403486569009473, 271469473561789648, 271606001042953553,
  307498325345575970, 654412952836838037, 307446065455534084, 55222062230738257, 216899852502569794, 306491075182444752, 40554413726664977, 5230669983225121, 270714418265265489, 361643689552953585,
  816507234695547361, 939635457006814256, 307392889430762500, 307669982450914593, 112629594603917346, 744520112509916449, 740438228453134340, 541910851091842192, 55222062230316036, 10662446701429812,
  379781522369073188, 780478455486185925, 54365405069919440, 23157159168593969, 650277720789947713, 199341480095040564, 379482149190058709, 55221882297174625, 690529641965995184, 199289340098007044,
  4821667911221973, 235317823583999185, 252431600602628789, 58568789719237872, 95109303119138905, 469765299311711569, 469765467922256357, 542051794903159269, 235335725308978210, 55173718111954401,
  10804319002101073, 10662308946691120, 450370067252986884, 486548344166482321, 582549110340571569, 54365405103605072, 234381250231652401, 690494695008162001, 58587036081472564, 234505249448215668,
  4541482783543505, 112802402772631577, 307393168839968017, 830282360100590229, 505604290346230818, 113154590785489505, 217356218829362353, 199478321259758801, 307463829389955156, 94788004716577429,
  740437545271838033, 130643993239371824, 852500967613470033, 163414629141286932, 469539880331083952, 130714564986716645, 776239164391101777, 94615918915719177, 510403283450795345, 852500933270389844,
  55191241512076944, 199477850221811105, 112612776761987092, 546520158421357761, 325425017699583120, 234380747333916081, 11050557226619089, 40537539250390020, 379064554674115793, 199338164330348881,
  852500881744118517, 5261902667236356, 198212312007623729, 217303875912208561, 487990461694218981, 77478239027136064, 162245040023372945, 76619263956402321, 235542488978411620, 307481335760539748,
  686342204843692693, 939195324893906064, 234914216702709796, 744484945317089489, 235388557350473764, 199477849572590865, 271364075215202114, 235541788648752609, 307445962561012756, 379728659764155729,
  5032980268597701, 23241082411336753, 199323918593725489, 270463046895276757, 510403417701648625, 939494276077995280, 55222667838509060, 816472068254254100, 577887043368453188, 650277574829705969,
  199477850221462672, 307428073802884930, 542051829098681681, 578115810489280001, 939054450101895177, 578115810654094388, 4733621098446857, 10610993295426897, 235370965164412932, 10170999497852177,
  38581055799903440, 112802403095839812, 54053522981193121, 5002040300277809, 469575686450942004, 379640478948426213, 58917691361740193, 216226082122384577, 22522689600323777, 546520058546328993,
  307375782644174852, 685274213880173205, 58706379650253409, 58741597743568081, 22730410816635972, 379658071558014052, 542086365094940681, 816472050466177028, 162139706804585476, 58586567811317905,
  812267552250463441, 816507286235285538, 489451261578659024, 58551383439228937, 834504058194334913, 10610649261589508, 5226031384856032, 5300935614153872, 738601009954358449, 40586324407894673,
  22522947068187825, 22748020165755956, 199477850221614129, 22522508964024324, 217493300650902628, 4698402173912401, 489451639885087793, 4663183483650057, 235525291296113700, 163259894842426705,
  197
]

private theorem sub_35 : (check 27 ⟨0, 0, subWords_35⟩ ⟨660075858692829243387308549, 46861185883181278068652764036351213466582756884618, 53460822083636502758604715892641015612510650826771⟩).isSome = true := by
  decide +kernel

private theorem ref_35 {m : Nat → Bool} (hV : Valid m) (ha : Agree m ⟨660075858692829243387308549, 46861185883181278068652764036351213466582756884618, 53460822083636502758604715892641015612510650826771⟩) : False :=
  refute_of_check sub_35 hV ha
private def subWords_36 : List Nat := [
  577007742545674593, 76791215085994497, 164416581343184097, 54290826772333668, 199359054606977073, 77200354878493397, 216183453682828513, 36276427872747713, 361488641939260464, 5177910637892165,
  77361244672590897, 253402590837577025, 813676041672672529, 199306326407413769, 198957782934045921, 307445445889851569, 23245068525654677, 812955414123807969, 650015075034271753, 234197542401788513,
  55221906606112977, 39091299090138132, 686325570137169170, 668187562468335329, 23047378784978529, 325702356607206625, 36755867424575492, 361714092758679600, 94633476809118309, 541159025690694929,
  361731870734438881, 686341556741572241, 489451605323858964, 199338164128825353, 164539750484591317, 112683128309518388, 36755867425199377, 816472101857937552, 94580768869797892, 812566032572699825,
  812953660383495360, 10927188383654916, 271452504381788180, 329942570536026693, 379781453451412528, 253350250153657777, 10417479064307009, 77355093724431552, 252211632159556849, 76791214943979745,
  22528084920616257, 55191826198058257, 22783238830572769, 54086438619415601, 23312087359111217, 744520027232027716, 253350179301983252, 217510563176666385, 813147363426222112, 307392669348511753,
  776274245864919669, 165139466384581778, 813657812773113865, 55221906606112777, 668187514155190416, 4670417953998433, 830546466582382049, 686325570183630999, 307669904639313521, 361661281738997792,
  686325673715831365, 541611735715120817, 360454788516234817, 830264681964835137, 55221906362861618, 170821966315619332, 830546311627637764, 217510102910898327, 198212311247471856, 686325570136655056,
  686325570136596081, 780478437826152049, 235366961621713924, 55221906639700661, 672409639015628976, 780478438293341188, 235366961621713924, 780478438306316981, 235423188493239776, 55279085862323489,
  235317531240333605, 55174237804040885, 4821667978395941, 164417087744955601, 162183107465826308, 5265785719099538, 94580734543646804, 162182398230086772, 235318222898860178, 235318222898860725,
  4821668011983541, 235317823583999185, 10293782528426677, 780478438393988100, 540750024109409284, 162165515279684065, 235318222898860178, 361766458139611829, 4513652149370912, 5265785602364625,
  164539767647294673, 780478438393988100, 780478438393988100, 163414367533417872, 744520057732384432, 38580816141599984, 55222358751875092, 361541655272308768, 307669930719429969, 77200354613143010,
  307392827591427393, 704339814359618197, 271606470369366025, 703935022016841040, 776501509664836273, 199376698373881888, 199376663967519969, 329942604630201077, 216226709756888240, 253349473577158849,
  5318544996700757, 253403041675396116, 307669802938305137, 776239061442675780, 199359412505158690, 10927138405680353, 112643918327891632, 672409841755215025, 199478112215470100, 361626200446124064,
  672409841754449489, 76883403307290644, 162157078975415521, 36346865369989265, 542051540426506416, 505533619127305809, 170821966466991585, 780478438393988100, 4804917386888528, 5265785602364625,
  36382084575740964, 253573958842138672, 830088471108390946, 704339968645932178, 77217843770449633, 235405513147516113, 253420629452739809, 36346865403576917, 542051540426506416, 505533619127273025,
  170821966433420769, 780478438393988100, 668082301527623136, 235317823583444657, 235541967977611957, 253332518346018820, 235318222898860629, 325021359262405301, 253402268028289313, 433493799373849173,
  62383404636757409, 36382084458415124, 253573958842138672, 76566078470295556, 672409655980791121, 253557350610469956, 378959018952036949, 234223109317595473, 56947453891563729, 253573958673114722,
  76566387758321732, 776274142504342961, 253402250135571169, 776397494364000853, 686341805360293394, 487814917304697940, 55221906706875061, 5318544980100272, 5336119986853057, 94788004871324721,
  780478523637795105, 76598818887761952, 94629520511026260, 199478610565878497, 235318222898925572, 235406231157691061, 325477441905214881, 307669768578566881, 76598818887730464, 199478318760068273,
  235352667446247456, 40537539015086773, 469923917873255617, 361643758725857765, 654500880025567813, 217509822798676016, 130609428500140036, 834504161273402593, 199376716128552004, 379798015126885601,
  100279897207211392, 4716011563697328, 235335075784508452, 77376139034628789, 198194308506539233, 253367857303326897, 852500933303636565, 200604985988974304, 672409759093171204, 198194380984586260,
  4751230480089265, 40537418873507876, 76600780988417092, 253419911035573473, 94615815853216341, 378655656155251889, 54079175745687889, 672409858984821936, 469747741501883584, 780478523621020133,
  94651000225481796, 54078742104609985, 5318544980100272, 5336119986853057, 94788004871324756, 130799191764686257, 54053831563445633, 253455112587134160, 830546311560303189, 130643975917635874,
  834715267589919953, 235541934792771072, 271416937756722400, 270251507021028801, 74856333278480625, 23294442376053447, 40554391649207332, 77112513942459729, 77248870614504785, 505882075028767860,
  36294037095862897, 40570073458640096, 379503522155250756, 76641820151451689, 306254707126715617, 361661333412954385, 253402255530313153, 36038729853764929, 379503380403553504, 378624578324336676,
  76883403256926545, 76641496690509425, 379675731813795153, 234267500844438081, 704181467404636369, 82230280217936964, 361488930304132320, 118294261340489153, 795080136801453376, 38598665406071876,
  217509840569959460, 271381504012063442, 834504109767234897, 704181195987305540, 361489432732308145, 163413895272842689, 325701991449969872, 379503072140034080, 10170844694254021, 378345611790091332,
  307410498813608273, 306279968733119873, 41206742016626961, 307445480656536644, 668205515713581685, 306297793046151177, 469923697755457809, 5456430677611953, 11085930426339369, 76641480127824964,
  306255600765125857, 361661333580890385, 433718927602025061, 130658316837164449, 198815360577078657, 469923883563320544, 469923680576066993, 672409759160275429, 361766355077288004, 704110827121378372,
  36346865127098418, 4874496007963872, 487938044708578340, 77059634338471393, 510403434881946961, 687451418554352976, 433599249310056457, 704110827427841441, 253455095479422980, 307618138035651157,
  199323887408810321, 253573804256903893, 199477849133171984, 433546240876430672, 546519973102783153, 686043652175512644, 23187962855493673, 379728676943635508, 324559631929053793, 199478039384457505,
  10503996134786100, 379503831443099684, 198656824458678725, 58794425840599217, 22522758387438977, 59361946733924409, 23333149698921857, 253573804731057569, 64216239031223584, 506005202727518256,
  379797715051350497, 40956121011250212, 469575067107755076, 77059634355032549, 487938044709143889, 64846259358339573, 325701991449937072, 38528227686432800, 253402921500217417, 253557350025479441,
  594846047049958673, 834504109733628433, 834504126913496496, 58586585007964192, 253419877397906516, 834504092587513105, 36843742455451684, 306297793046332624, 690529659218069777, 708491281752671300,
  76642112209388612, 11085930426500305, 253402608033875216, 235388192328095041, 253402470460457653, 433718927774090625, 361050156231529889, 795256111460585793, 325701810864033796, 379675731956023328,
  77059634519675333, 54078742104560849, 76565816342152384, 58551731601245268, 253557333430600772, 672409859115766357, 235541814035301444, 5456448189596740, 776432644208529449, 234949366664668594,
  76932090114064593, 36346865760142561, 76641496704713952, 708491449742251281, 596130260572554864, 253573804014275297, 22555673792544816, 76601297286025284, 469923917923456321, 361626200466511281,
  253402904370680421, 253402539247637825, 253402608034223425, 253402590837577025, 253573804512937345, 469540051005522992, 41347548274790885, 77519660279907745, 433718927774090625, 325701991450252705,
  379503072140034080, 4541345160040901, 44280925152940105, 217338729822766416, 217426247466697445, 22730410089808613, 40555062548811812, 834504092587513105, 252237559349956628, 76598870477422817,
  76571727243167105, 291240410969346657, 82860588983658066, 253402324852294724, 307669820135539985, 690529827790603600, 469923814793610560, 325701974253142501, 216226354718380068, 469522772587991233,
  77094904958882277, 433718927774090625, 253402590837446049, 291240410969346385, 217509822916231177, 252212111987786788, 379503556514844897, 378800809553498565, 216225800498741585, 819006594788397249,
  58587173620863012, 704110827544970308, 253402255949122225, 36039159350674817, 40744808599487712, 41347548191364513, 704110827544970308, 253402324217924273, 10207712888193
]

private theorem sub_36 : (check 28 ⟨0, 0, subWords_36⟩ ⟨660075858692847110451259909, 52615848584935661445903586910877786636738304672330, 53552165936660882748879830611700323125003941380179⟩).isSome = true := by
  decide +kernel

private theorem ref_36 {m : Nat → Bool} (hV : Valid m) (ha : Agree m ⟨660075858692847110451259909, 52615848584935661445903586910877786636738304672330, 53552165936660882748879830611700323125003941380179⟩) : False :=
  refute_of_check sub_36 hV ha
private def subWords_37 : List Nat := [
  378778921494511985, 54078638924024145, 22522553101860913, 816507321345819684, 165174806010479620, 686325106279982674, 36329255761299057, 253539874857075760, 686325673216251201, 649698126622509777,
  22836066410776145, 163413867740484785, 198955719624511634, 672409724716585137, 5300970007318532, 361661265268098068, 271606535262578385, 704146248672936980, 253539706310017063, 744520160828265793,
  94629519817950448, 170048786135270545, 170698735231665156, 704357681591272452, 54078673317274770, 94585644697927729, 668293579441509697, 650173163958853217, 22836066244512337, 36089890145010881,
  22522553101860912, 5142760642909505, 5142760790361108, 740437528591795425, 112665102482360016, 22571925779977361, 164540970410591332, 113264301728392196, 540750024025605265, 704040626753147361,
  235525342630494359, 4664284168618677, 216367040482578484, 672409724700017872, 40537435952730116, 112629578124706900, 360944620228236497, 4664284168618305, 235423776015175716, 451715816372032913,
  235525342630494709, 162182397662152161, 112682410868623505, 776274142504342737, 163365441960102034, 542086395696174289, 704040695556670484, 217321326799496226, 650277591794173153, 217355878151536672,
  708491415365702881, 55221906660443188, 10311513412879476, 452649439313675380, 325702047084171273, 271381616768026080, 271589423395675761, 162165305127247473, 780478489211062417, 649648868925046960,
  668293067271621201, 780478472031053106, 668293067988747268, 163413850536168113, 216367040482513042, 708491298277115088, 4514166943056900, 5265785602364625, 360298606258374209, 379587788642304321,
  221961749993587173, 4664284168634400, 253419877397906468, 163295073247348209, 702778301390786757, 540965580427055729, 451733477374579169, 164416726614713348, 10804232077919284, 95232242427678756,
  64215899306526193, 812566101358986672, 112629730021359648, 704357286021469233, 830440689774989575, 36276427855953929, 100279863551771696, 325685347769156676, 324269740502618725, 541159025837887777,
  306971845214622177, 54079021160403217, 378548882826741904, 40554395523355106, 40554391716398132, 469539865051534753, 582548821238616581, 10927464638546948, 5072495125221380, 686341556758119649,
  163413867740481232, 77217843770336402, 253486981866292369, 744520095494242901, 307635898483705312, 307463292568355445, 198211316962305298, 4513788648980688, 708491229557480468, 5195485694431236,
  307392669755393044, 307463743574463093, 36241209678316181, 469800686704444464, 290729806610123345, 708491466921496585, 55222513253322820, 40780027974140964, 708491466871821585, 253539737418565088,
  738601009770939633, 469747858553197201, 54078587334777906, 813430248460865585, 237126812471136265, 704340003052851209, 162164823621117138, 234381370339659922, 307410278465897696, 5195485610529397,
  253367066379387940, 253350110531981909, 648528295669171473, 113277856223281729, 540442008428823969, 170821863018172897, 112647322207404064, 307480678394795057, 217509968341452193, 307428507679736932,
  668117434343462177, 306457186573634273, 253367114121904401, 379746269096547665, 578149916821459429, 324810459369915492, 252431600585834785, 546432097682772193, 113123615746068500, 253557384382240145,
  672409859018232405, 253420062646648864, 112682888026231381, 564516982008501457, 162165081571083536, 780478506441150610, 253367582576575524, 164539767647081809, 548877734887084068, 253367582576575524,
  546432231867389265, 253349693902587168, 253350179503506769, 469958368221889873, 559123190594618420, 668223210911748593, 164539767646594194, 690741191868780596, 165051626197042276, 113352176675333730,
  10294282390291665, 217510494390027872, 668205550006355044, 253437452433965065, 58586534491750997, 198211820801377489, 113123615763023056, 253557384382240145, 41066021872767573, 541225476771185889,
  217510584098247137, 162165412217344084, 252255031360786578, 23209884120010977, 672409759715181604, 94788004703601700, 164539750942065937, 235541874550096932, 253574290762646612, 564516796432138416,
  379728525983564884, 253367582660268517, 812566187342271905, 469659797765013536, 164540970362815985, 113158886051074084, 11033291643143585, 668205550090208356, 217352580070080521, 217510569586443489,
  28152671010603040, 40543068148171812, 55221906660443236, 28152671614764068, 10891196760294420, 810676092109292580, 36082724830905041, 76618373322212576, 113123701860454521, 307618189864567924,
  54502138564004321, 307410413903970353, 40542585618551413, 307618189864567924, 54079051643495826, 672409741913247793, 112629615332394004, 162183514228872417, 668029184514199698, 170663258183738372,
  10435002429916164, 55222320180167872, 5298187352163412, 94805613627867177, 253455032088249617, 130614922922312977, 10786639925445841, 560117653999682596, 235541967978676256, 4548684521227268,
  235423036496757860, 55174237804040885, 198193620640781521, 546432283457045712, 957351528762721380, 165033690145067017, 307600579882732114, 235541789503965777, 379432908479447072, 350192616560677349,
  546431995041104900, 112594630557745184, 38651425404343569, 5195485677621559, 36487740704179300, 687486379571070000, 307669983557624836, 235541968078281764, 58586399085199600, 564516813363729809,
  451613944357900308, 130644013526044676, 235441284266214609, 23205231568980369, 325632502575350820, 560117638315936369, 541805284013686816, 4664282954025106, 780478438393988132, 10170999330014244,
  40693079996417072, 234380936497255633, 686995327836786897, 113281876734545929, 704216345565480145, 541805283988476050, 235541805797165681, 22561241227822100, 42229581025
]

private theorem sub_37 : (check 29 ⟨0, 0, subWords_37⟩ ⟨660075858692935071381481989, 93537894468301934467419734657416448611316733575754, 59398172491439646116405768205286203807652779721299⟩).isSome = true := by
  decide +kernel

private theorem ref_37 {m : Nat → Bool} (hV : Valid m) (ha : Agree m ⟨660075858692935071381481989, 93537894468301934467419734657416448611316733575754, 59398172491439646116405768205286203807652779721299⟩) : False :=
  refute_of_check sub_37 hV ha
private def subWords_38 : List Nat := [
  162852670520312193, 253557350321160337, 776501509698406737, 10610941470409796, 36562422097560624, 469610454143156400, 325495028545112513, 112682371140523425, 253437451682010337, 685203793498870357,
  379798225631138401, 654500879353823264, 654500879521759424, 780478524176008276, 55222496174310484, 94805614052836436, 685186304375854401, 95210372387132001, 378461953231078673, 76565645853376849,
  55221906979390513, 235541968536716372, 649649268391497732, 235387851625842257, 55222496090215093, 94840832784663636, 361766023088645154, 672409655980869716, 307463258175094868, 469592629947368881,
  94586057284765137, 95214753190335713, 361506281737491777, 38651222698476101, 379520972589662297, 379521372140094548, 361506973630612564, 252361163392074309, 307600545849606369, 76861652406929745,
  453246405243930049, 270445998944298818, 329942656236982513, 291011523223012400, 546520261583753225, 379658140025963588, 704181196150608325, 54308435714555977, 546432335194705969, 379746117947244752,
  95109217468371429, 252412978782655761, 360516721271931105, 94632788280480065, 654500827784222033, 379482183805781028, 253402904370680261, 253402590837577025, 94629519818167633, 253573993184335185,
  510403266708063268, 77217843787141156, 379675732212008161, 95245847844078021, 253573976311547153, 82230297128879376, 235405478212976672, 77059634502865621, 704181195987305681, 38968273946087497,
  234398580272571396, 54717541063397585, 40554628705714225, 23192343507703105, 77059634322019649, 216490850854962401, 22765628805039312, 469853278009885732, 361453973717144037, 505882243068532049,
  235353025152050180, 216225568841614913, 41171557661492432, 235352673234781665, 235352673234781665, 740437528709498337, 252431600434955408, 505882057290858721, 361731685353113057, 379503610504381889,
  253402256133129713, 10575757350258001, 650191065614337092, 360482772736166497, 559943030930477377, 329942604962938889, 560101209039487008, 234398296975263249, 690494643435016401, 59203445277659188,
  780478507113464900, 253402608033809616, 361506281737524545, 559612077946208837, 253367737362977397, 379675732073579093, 36346865193587185, 510403232109134016, 379675732212008004, 378800809553498565,
  36039364334113105, 23312087359094832, 559647541693567012, 95267718874337909, 708737740346725793, 325701957056611472, 271605949352084704, 510403249073819682, 64198289253483792, 379433153411220532,
  650014786389132865, 361489170608578161, 361506900816176577, 361678908587065925, 94840832185174609, 36038729686025537, 361471286528098352, 58569409568985701, 59221140509906145, 76914481104749652,
  28151932578448609, 650015023330608752, 22571925789217377, 198193595375060145, 542051846476320945, 596059857401044561, 505847075859096580, 199477807977940449, 596181955062826272, 216208642390626738,
  654412918376580304, 235405444461872132, 703323727927972533, 36790983077204593, 650102747111309504, 668293510721447505, 235318222898860041, 654500879958393525, 379520852213171520, 253573975853007333,
  379503045515756548, 5160249732370885, 253402250634150996, 546432080650912341, 22765628972646432, 271606281542026292, 59045235862343732, 469765299311711649, 23157073252504037, 235542300150973492,
  546432283457455712, 559837477666637136, 361714127016608373, 4751230463148613, 270226528885343649, 77253079698772209, 650102747400930625, 469504669503833681, 324269724413806145, 253573804357665057,
  46166330987233472, 40595073140016400, 708737503587533876, 10663683870180468, 10575722671473780, 363174429876405872, 4751230463148041, 271605770425533857, 306288292780904452, 469627877521163584,
  546520024219652581, 5142760625573892, 469504669485958561, 378655655539066433, 4541276390281553, 54343654461964313, 469522255716779232, 94650363430375909, 546520041366459809, 74856367836450884,
  10170775924445193, 702571474268161092, 216208487604114033, 378836079610135776, 23051709047661905, 533710911280545
]

private theorem sub_38 : (check 26 ⟨0, 0, subWords_38⟩ ⟨660075858693286915102370309, 46770020784567630375556147148665975366880921125450, 106166224929584682505447853545410746464880046965843⟩).isSome = true := by
  decide +kernel

private theorem ref_38 {m : Nat → Bool} (hV : Valid m) (ha : Agree m ⟨660075858693286915102370309, 46770020784567630375556147148665975366880921125450, 106166224929584682505447853545410746464880046965843⟩) : False :=
  refute_of_check sub_38 hV ha
private def subWords_39 : List Nat := [
  163414436320003472, 235542089562342672, 469522755425305620, 542719301674030513, 672409858967900217, 77125333560819888, 23082138523092052, 672409725422486564, 469522476016370976, 528523592615810481,
  36258818338145616, 95232242296607202, 668223159208072417, 668223159372140553, 253420286202881506, 253455044317725269, 22748019589956181, 523790868899136596, 235335712022549141, 76932090147652277,
  776415138123318449, 830352371053806007, 216934968269557828, 582549058717044929, 542913776552427552, 672409741963666516, 235507802189284452, 77037746359927477, 379521075769857249, 198193578413573777,
  216934968286269617, 23280184211869889, 235525308475982916, 487885285713412789, 546432080919610037, 672409824625247568, 780478523769028656, 668222818962554912, 4733620905495217, 112682354582193220,
  776397597161641185, 685309329418495729, 94840832327303777, 306901424783247697, 253419877024485649, 379520852213323185, 253419894204613093, 379521372139901525, 162852670193501841, 23276009450131601,
  379798345772765220, 22712800724959264, 22730410665673921, 23280184211886116, 217321313513066532, 253539737418683617, 487832509155279445, 199477850221347509, 217510429513155604, 23280184211886100,
  672409841755051233, 162786236821455892, 36505349763973265, 23174648208344112, 329942587450938593, 307618103390421024, 235542020775658101, 5195485610528772, 307410932656541716, 41224282827690613,
  54502139213661409, 234949607397871665, 10170947773485265, 487519299536338976, 921569605423567317, 5160249765924873, 22994551154377828, 46166331020772401, 307463258174964784, 198193730733297668,
  4699983790179552, 5162501583949865, 667663052621596241, 234380729039112817, 5160249682038993, 780478438293341204, 486759656678704132, 577886909130391985, 198193646380520161, 77217843901386929,
  672409841755051233, 776309378499265584, 216270711700853473, 39038711460090049, 307463258174947337, 22522586420256257, 95144487441487073, 217509830852085009, 523773345344554068, 469958001597532785,
  577223179095000148, 235405630818665184, 4699623310501329, 235541831215170644, 94585902698087508, 94673504549062097, 325477442373764305, 10329483807769684, 704198939183973460, 200974543282513074,
  650278030329078788, 307669983557731472, 136291102626350148, 452895918732379424, 41449579580801033, 235353184066932788, 379622955216737617, 82878542346523077, 77249042812470340, 162799842278229201,
  307565327134572689, 253573994274390677, 94615433616998448, 704146063188460817, 130696787470321874, 307635781496362225, 253402921500217973, 307618289168274705, 307669793506558581, 816507320657183812,
  379520700782919712, 546432080634118597, 235388368523052068, 291169852914603345, 82878370148328468, 253574063061091472, 542051726002275376, 379432856889360393, 816507269050017185, 77054948161012740,
  379797714397299921, 237161996608521252, 55222096623599625, 740245142779429040, 469765316491093202, 23174648208314885, 76571366732842209, 76588686022018273, 252211700761330897, 38774350854504673,
  852500916090390596, 291275697598005568, 38598665238004804, 290517881539724308, 54123498752640068, 834504109750142128, 199359072553862164, 577816523625796341, 77054947410266865, 22522673998857425,
  235388329502479409, 55243883972118017, 235388518880317733, 648598615206118913, 306474796081889857, 542719181297205521, 329942604916507700, 469747724793054276, 329942604962939365, 672744402560779552,
  58794425974833184, 453070263837787617, 672409690340075106, 253332518345953284, 379797997930044833, 59005738488480820, 199288992171332657, 4698402214413013, 253349474193343540, 5300935664341589,
  58917692112028724, 55226718226781233, 704339508645691685, 252236773321689809, 199341462462185697, 77358529702269653, 523790920472577489, 307669931968288241, 546520192830883024, 58600722798970080,
  59361740559455425, 324792884132090929, 505776521522397473, 216207976789820881, 112647169820033217, 510403266237371729, 201098015419073588, 378800809553498121, 668222918837195089, 469957668294330993,
  54079175745687604, 5265785601852608, 5318544980628689, 253573994275116225, 76879261840196880, 94788004128200097, 543054651328009553, 546520041416298505, 469575514702565380, 307670262932902373,
  76565902325417184, 216225593507005633, 4514013129294017, 379432676939172257, 217373453116213665, 469871003808765265, 325702253628428297, 378514780635497696, 5072494943834449, 4513772946965921,
  4514201336186193, 10856149827273921, 540442522465797188, 112594630525063649, 253402797197383121, 217509840486352321, 379520683653431328, 672744420039283141, 505586943008375860, 505741319761151569,
  739260594315183697, 40903292994339473, 235541814068823092, 708738015388848196, 235388523225777220, 546432080650912437, 379675731922436128, 217509840028926405, 510403231893951186, 76565602031191044,
  510403266708063425, 163414302925227076, 379797997929841872, 541650855427887140, 546432080441870865, 199477849131140432, 183048088473085362, 307428524842602505, 253419911686767221, 253573804079138273,
  469557440238764080, 669085985233965541, 816472119087992841, 199359088977578052, 28151966820537045, 546432283457045712, 540965580363646576, 75120508643922401, 379520817819599015, 94788004538451473,
  253573804179604817, 4810468951609348, 253349473577157969, 830581547589522005, 234346765117702583, 379797893542887633, 252237404764721188, 692660011675947233, 5072494960594948, 469522892645814340,
  5085775365427717, 379797946339721241, 489083097196971044, 76566143062577161, 578133471411868721, 379675731796431122, 199477807509145073, 76791214967702864, 469747724826608865, 234223109317661189,
  237126726269866193, 813587478573289481, 235542523270991881, 82561589731099872, 834504041060941856, 55243867298137092, 469575549146173733, 253573804357665253, 834504144126526512, 582548821978055716,
  252237319066846276, 469712471243931873, 469712471202679409, 5191345295599217, 577834115648242756, 234346764438293105, 667712525627261137, 54079017250348657, 306438964377587761, 41030837302464785,
  307410261941667265, 54079055570440821, 4804058594590769, 560065973551711268, 40537470362751605, 704146299981255953, 469870849189488226, 702932438710766193, 5155920519664241, 816472085296136217,
  816472084725153824, 55208682909254660, 577834115996959013, 54079158549005316, 668117145587204145, 5156057777218564, 55174272130224169, 379797894750491825, 55221906808784400, 708491298277098688,
  5195485660876804, 834504089332847809, 36843742456039024, 4751197013591088, 217510532575465508, 40537539015118852, 325632670464398545, 55222320179979298, 10944179594347604, 235405444004380704,
  217303824389378741, 217509840916873957, 780478438393988100, 217352563162547204, 76932090080477925, 36705033833055457, 94580197654840368, 704339899927090449, 55174289326871143, 55174010455692481,
  668309565960963265, 130816801129940016, 307669999971370257, 40537281451298820, 708491212848710772, 307498773478917236, 54078390337537473, 4804058562101297, 252228091970487633, 130644333815988464,
  469592658789537185, 582549110125498885, 94580476979744772, 469870801342252148, 379640478655154801, 217352562395432353, 10551242949969
]

private theorem sub_39 : (check 27 ⟨0, 0, subWords_39⟩ ⟨660075858693568390079080965, 46769842030156898078377649317291905954089466331210, 106166403683995414802626351376784815877671501760083⟩).isSome = true := by
  decide +kernel

private theorem ref_39 {m : Nat → Bool} (hV : Valid m) (ha : Agree m ⟨660075858693568390079080965, 46769842030156898078377649317291905954089466331210, 106166403683995414802626351376784815877671501760083⟩) : False :=
  refute_of_check sub_39 hV ha
private def subWords_40 : List Nat := [
  811054048224837937, 541562959912125137, 11086068268467697, 216987727466579184, 541562495064686785, 95375643182106097, 578133625963877697, 253420550596658737, 217509797969692033, 252963765107279088,
  975259340778848481, 650208829867298825, 780478472031788689, 379468595346837508, 271605770056517041, 4733621080571984, 746808691702351329, 345142748868215812, 235318222898860695, 433894420921717429,
  4733621080571984, 10856098438825441, 740351259895628804, 235318222898860041, 469958402312770229, 4733621080571984, 10839691680597489, 723550739470205956, 40537539015086089, 198920569579295953,
  361541655272309968, 5032895577150021, 94580421027778585, 253557367773660276, 163414247156491665, 379693376152798720, 4768839637174961, 361541638076159185, 198246404178969937, 307498290935727328,
  650120696920347285, 636627132391410401, 252466819725984772, 379064554690218209, 199478610565796177, 10328849276683332, 235352667446247504, 5265785635214005, 432716461200573476, 199323887408826753,
  217509978490094325, 22523140505636868, 361661333954053156, 199359060688651681, 10891368559084769, 22573421905184128, 199477884183856305, 253367668358369316, 631336468274516533, 28152635862356529,
  744520212451345584, 744520043954634832, 217338974468952100, 741406738075501285, 559943048012973264, 270462457309307938, 361541503649089777, 10627038742779217, 379433290749267972, 234911262231418289,
  76565850735329489, 360588429106845009, 546432114862592321, 77094818777468932, 307498308720723028, 654501082311497025, 774629651415057476, 830423011689566897, 271469937871037842, 270225910510634369,
  198247123182948593, 559995927865184433, 379781505024534146, 307565343970199985, 198168316170552641, 76598920910979249, 433893686801417425, 217509874879382548, 4733621622752276, 22523003083493396,
  780478506979263556, 253402797197051216, 10927636622230849, 834504058194019760, 95337778166039744, 235542192742651089, 5456018524012624, 361714110478697492, 253402955860005445, 307618138308281617,
  131080941611258433, 22976941855622337, 4716011614557393, 780478557931099345, 630733969877566468, 5315452935934513, 834504041262465049, 740139895515071824, 433893686936537138, 217509874845893652,
  130609497269882884, 834504109733860625, 22555623359235312, 216260779836970369, 379798260041142465, 77130054638784516, 510403266775221332, 378329861323048004, 744520026976289105, 744520026774765648,
  780725172013597780, 776467863041180740, 216420413152296969, 76583210777330960, 564552235066398017, 469957685439382596, 217509874845893652, 95338018667463904, 740262937755194689, 740262937868980233,
  486812484436869129, 541562443474747825, 163414150789793329, 816507235446506500, 812496832110756868, 163295585883923778, 40797637340021985, 253367217301951633, 654501030738335041, 162218167669015984,
  453052739964076177, 451560759428681748, 77002339491259698, 253486982017254500, 812565508053682577, 541805284114448464, 379728676943570577, 307618220448194049, 4962542694171985, 10469775978939953,
  541822859120623696, 271554104794288162, 221961732318333409, 253367268892280384, 40727199334503761, 235541865356936417, 253574376544325668, 41066021923164212, 546432283423774033, 740438039541810212,
  816472153431147712, 379675697562697872, 40554611509117413, 632176752873493729, 41153862345696898, 40691980960089313, 199477807977825505, 40744809326117924, 379675697885824225, 739031672952324581,
  235387868947825297, 776379970679231157, 379797860356465986, 235542523270959108, 76565833538781264, 654412901230548385, 546519955971408900, 41061777728046148, 198202073539658977, 4733621097283761,
  654500810587690433, 5265785635229700, 361643690228401172, 739066891289528753, 649315682475856529, 162926922719842881, 23139464017678481, 163414522303567025, 199478404457907268, 780478455573857300,
  235388329900786832, 41061777562208833, 40727199792481505, 235541865457501409, 654412884033409033, 811410118951325700, 10170999363359441, 216260967674332336, 219059361992115424, 510403452027807122,
  10470169857311748, 22528513879131140, 235335080462484801, 451925676994823489, 379797860357047872, 235542334510695460, 252395179621123188, 546520244420661473, 307428370374840356, 253455078244668849,
  253402267759591989, 307392889431414033, 740438228453053077, 28152636030206996, 38632682380477584, 46532792885347348, 469504883830210640, 780725171731310001, 780478438393988100, 486399172301734948,
  40554423890497969, 40903293636101188, 217338454676837569, 40537002126426853, 780478472031753425, 648994899509838852, 199477953401274945, 234808646406574914, 23245068575985873, 939494444691510545,
  163331049128005652, 216183573641102561, 469958436638970049, 199478576206201876, 90081925163893780, 812302956719391888, 541822858978543650, 852465680150203089, 469957813834679872, 776362223975187508,
  253367423661516082, 199477883467155089, 11085347787342884, 10857318209307700, 10891265328727092, 345283434367206960, 40903293027926025, 217509874929697844, 40537539015118852, 834504092554024145,
  90799062886073552, 5230669966017728, 744520212334400785, 199306481177872016, 541717306071532245, 22976585033662473, 162218326164128852, 199289288457785489, 253522248295044321, 162588087700357685,
  199289460206080145, 542085630639948993, 40536950536979460, 235525476331508913, 812021261756678153, 834504075555029001, 10363120632660048, 235318034138419204, 235525290579248545, 10012065
]

private theorem sub_40 : (check 27 ⟨0, 0, subWords_40⟩ ⟨660224613237039710225982085, 46872422671254566736936537098856732520485360763018, 53540926055569775669515027764723260470553926500435⟩).isSome = true := by
  decide +kernel

private theorem ref_40 {m : Nat → Bool} (hV : Valid m) (ha : Agree m ⟨660224613237039710225982085, 46872422671254566736936537098856732520485360763018, 53540926055569775669515027764723260470553926500435⟩) : False :=
  refute_of_check sub_40 hV ha
private def subWords_41 : List Nat := [
  216719772356034913, 361503003788935361, 37189891719349633, 921763119218623556, 40727199266972676, 76601000714720497, 40537053716960497, 744520044260967540, 82195831458169924, 91273450664199392,
  82230280821851457, 37190105928647216, 162218343562282052, 198692008632763632, 307463589073080626, 834715487690036609, 433894472646198340, 56929775688647748, 164734402680619017, 162217643083614914,
  271434309861295280, 77094904807903813, 361714110394860817, 361503004325646917, 77371606825996977, 812565560311481425, 487589668280534208, 468467855239712772, 271605851642401185, 37190402416084020,
  776309602086306820, 578115862260617225, 487589668280346289, 975716858849202913, 307407031870291977, 307669801392063825, 162165904917955668, 546432011716510960, 5037224954515460, 487885268705330244,
  217509798607390209, 37159353995986144, 95737780546846805, 5265785601688608, 469957917014676689, 36787099354039300, 708491263933943841, 36720683002122244, 58551868872200225, 37194572761781521,
  37189891014444369, 780478438393988100, 487589840247031008, 22573335921967159, 56753938456675396, 36122291062509588, 23245068673503265, 77037355941446772, 270226803762988113, 4539918274920689,
  780478506391491793, 780478520366695904, 235541968078275616, 22523071853252612, 780478472031687953, 487554986403713028, 432646022969215601, 37189972600557953, 22522620813688976, 94597587311854660,
  235387885980292417, 780478506424341173, 4927324429829156, 37159543158952993, 780478454881615957, 4733621080571984, 361435865233556500, 22523140505604677, 780478454851884241, 253573925488182672,
  76597512681997380, 90082079933924673, 271416665840816994, 632106009692078661, 10767810537001010, 379798169896845904, 271416665849233458, 578150226260415045, 36667872081203378, 361714109972135969,
  118224147288638021, 76566267381780484, 631930088037008484, 37190483738371649, 921182577330816068, 130679347295109129, 5456001327879377, 76583807994597396, 780478506408236305, 361503004141470788,
  487589504857674353, 201097722941477425, 76773605804048393, 433824480416006577, 90082526007772609, 198990903963272432, 307392670003839153, 708491246754075253, 433824480890356804, 487589436170290625,
  704181467253641953, 378567608709777586, 56718719821463889, 40554422345966596, 834504075390981313, 37211910238012484, 94611910822330453, 10188746420290769, 57123530253485124, 198194702285438985,
  41347342032457905, 852500916829619252, 94597772644221984, 235405512576570561, 307006960816935605, 76932090046890257, 36090010370638929, 41154103280177185, 546520024774804913, 37190071535093072,
  834504041786704900, 37194283692229700, 198194702251851861, 780478506424340657, 235388591643070468, 10487196382987825, 199477833025095072, 5318545013493764, 199359846146969636, 776502204810363637,
  22554316469470228, 361626098109432900, 37229485377000005, 37229485376999509, 37229485376999509, 252431600553443413, 487590356398981345, 564552015281521141, 564552286605690128, 510403231894193392,
  28924097887125536, 379468372226674708, 433894300780089797, 76597512434533444, 82230297748768065, 379728508547743824, 307669930769125889, 379503556599022660, 546520024191927809, 28152567277356100,
  37229877509981408, 703142622408295697, 578063102630761073, 77037746332551745, 76572019601507409, 795379359694226464, 650208657850568713, 37190419696652297, 577957480831894768, 76755996488515657,
  77094904626910625, 82212688332588369, 5138569019802692, 270463608462426185, 37189918091657457, 90082628431381572, 5265785601852608, 217373453833159796, 216402803416924901, 5002040283500737,
  379503522155106324, 577957412112180737, 76932090147651593, 468384997063328849, 10767741817524641, 217391114046439492, 217426315635774673, 487990010890081489, 37190677143045156, 217391837043967076,
  217509823720903889, 40762418641716260, 582513636867282305, 594485666504721476, 234223499119673873, 10820776442794193, 76571640453153860, 306255221449049297, 37190402500006161, 505952714891674832,
  650208657635550833, 650208657783459849, 37190140321402889, 704181535959631056, 10697510763958281, 10697510764102724, 36562507980358928, 433824480600735777, 577957260653348289, 577957412112180801,
  632245798880421441, 5191208122008644, 253574028667724820, 76583189100971088, 4716011564160273, 703691883867542129, 834504041019837153, 90319623690814532, 564552389685512273, 40744808625751312,
  4856886491288913, 433546235695416356, 469575652124660453, 306510014897684965, 433546266392168721, 217509874162648513, 775749989389324292, 217373453116607201, 40744808583561957, 77059634321888593,
  307669785758926161, 433824494411662672, 559611871586428593, 40744808632821473, 41101257637090737, 41008949814821972, 76773606043239505, 361488675576513009, 654500827784222033, 37247129690293316,
  36294037574533205, 505952443450015777, 5068011014727345, 5068011229745193, 546520024468439113, 379503380403356704, 505952443206472193, 577957260653414001, 271605833430733377, 433546524341863456,
  577957260653413825, 577957480831722500, 469575321360851972, 76914480529834469, 433546309312972113, 379503045783438785, 10028545
]

private theorem sub_41 : (check 26 ⟨0, 0, subWords_41⟩ ⟨660224613237057577289933445, 52627085373008950114187359973383305690640908550730, 53632269908594155659790142483782567983047217053843⟩).isSome = true := by
  decide +kernel

private theorem ref_41 {m : Nat → Bool} (hV : Valid m) (ha : Agree m ⟨660224613237057577289933445, 52627085373008950114187359973383305690640908550730, 53632269908594155659790142483782567983047217053843⟩) : False :=
  refute_of_check sub_41 hV ha
private def subWords_42 : List Nat := [
  487990062479689072, 76808824352490832, 271571762523705537, 163291809283555909, 361714041100468421, 221961749492934353, 163413851634353872, 40537401592975364, 253539758390871108, 4539918106985013,
  4513841632839137, 307670417400857668, 62383250148983844, 10662223030551584, 739229414118723588, 162165905585554065, 636380910551322769, 217374055711494244, 37194796318119137, 10716511749768337,
  58551228669592800, 76618373291787457, 4539918597702849, 40536805079500097, 253574544567243921, 76618524113536032, 546520244421203185, 345160151840523332, 163383065308046738, 90082045523887377,
  650015074869724304, 131243464342933815, 542086141974955153, 703952665822921764, 37194899497428498, 163413851633816721, 10715894666986532, 40542346593666084, 650278030329189521, 163330288750642896,
  252361163022095585, 76600780438638817, 636380944928462097, 216794247927533636, 636380910531412161, 4751230480072784, 76600780455448596, 112629594582537489, 636380944861287649, 36650262751891460,
  162218257545187361, 130679177695428816, 344825830411195665, 5037224638812169, 307392674785625361, 307393374830219925, 252413991792099989, 95737883410862305, 744484945350657056, 252928615161843748,
  36755867421413601, 307410516010221601, 307446117028614773, 10856149894074997, 469712553892267664, 253573977077736452, 307445462837789728, 708491246754075253, 307669999646966816, 379450779956744228,
  41224282629493221, 36562422047675729, 22522844219985953, 234345596789687332, 708491246754301152, 253367088957588516, 23051709312946773, 811282970120193297, 112626309130289873, 957914650481427729,
  350772145087942665, 708491295106237664, 546432025708741904, 90605617592435744, 58586382223098000, 469557474417448353, 546432063289430501, 217510309371367428, 112664999301776416, 41066021675259089,
  40832855887398113, 469958179108914209, 453334813014787108, 780478454881615881, 740438039541810212, 130714547790759632, 112664999301829665, 379555847421908001, 723392323661140453, 198194702050328585,
  113123701595260112, 253557384382240145, 36562422245397045, 921744221395767329, 22748019556433929, 76583425725142433, 546432029400843364, 469522892645765140, 130816801853096421, 813236700054783057,
  253416664473174025, 253573779729729809, 10820655784166432, 37190402416087044, 40542449521935476, 36241209581618657, 307669999664988193, 198692008666107938, 22888894668424400, 22522934548582436,
  76583188718568516, 546432114896639313, 546432214771011620, 546432029400843300, 37190402416280612, 541597731026863328, 378496627067883524, 235352685078942033, 469522476016222901, 23069284154495461,
  541598181932257316, 704216345550525041, 28835209144209433, 740437949413721472, 36505092857496800, 22598283965319201, 76720778264101956, 92379387845100577, 37229946296533001, 541090909284533457,
  37211910206458337, 852500847367585877, 632106010081936388, 163413907469307908, 504919294220666080, 487815050783953345, 271378200592351701, 271605949352936005, 76600835795502116, 528523403687695681,
  216420413357671460, 199477893458789856, 10786244535764208, 487590170775851012, 77077329801712085, 487990010889852337, 271536578168426546, 40727199217648197, 130679780081353844, 649157421407327441,
  506005594492146241, 94611910428444273, 10820896786121937, 235387886161281104, 270445999112705297, 469592676002710800, 546520041433125349, 77253079682043940, 235387886635336788, 524002177531368721,
  162606138986710577, 252413292265410705, 82474402666582241, 379728508480569424, 271364092411782721, 219059362274021957, 291169853179498505, 91273261685433348, 636380910573962561, 37229619560728208,
  253573976395318481, 361488672354714692, 235387925708850625, 10839418060997969, 361503004141536324, 253402272678677169, 76808824451908149, 379658102041364977, 37190484188270601, 82231154661721156,
  198168899111568452, 77249058683715761, 540442470791726113, 36122290978558433, 10170827447226401, 10469586563712020, 235349437899538624, 37189891299804433, 708737843425658064, 708491332703995120,
  271382135637659684, 559647030811051345, 234280674616447537, 271605966734328017, 10820655784166432, 469575703613952004, 216706493256372709, 130679518187996400, 307669777197913121, 5037310605332484,
  307445962560852036, 77094904626910625, 702809173013202161, 654500824612885105, 4768839829062688, 4856886742492497, 22522882941898772, 40554391649207332, 361488658366797121, 10170999363359301,
  307459859917652160, 270252295895713297, 636627421340176625, 596130398044701968, 469627877859592769, 363174790868046309, 91273262135316489, 648959680077402433, 468621992033141313, 95737849001167265,
  23280184127947808, 37190174715335889, 46166811989983408, 112665278593208340, 486887200412849361, 37189972600574385, 780478455573857300, 91273124628366560, 217373484279108801, 217320862490116837,
  112664964909159633, 780478506408269009, 487990444531191828, 306272934011421764, 217493368627822865, 379798500358001381, 852500916073432096, 469958453835632660, 37190677142996004, 40555131201324052,
  163414522303583425, 22554316469470228, 469712488881358017, 486636390542623205, 379797795815575985, 37190625620165668, 307392669314924720, 708491281113813621, 307600546239562756, 40903292851767809,
  469957685489878049, 22748019589940256, 307498325950874724, 41294582738162293, 10716032106169777, 36122290962220464, 505829246540922913, 41154103112389173, 253573966208812481, 37177152541902160,
  22712800708165717, 834504110455866561, 217338286099841104, 58586382071956197, 780478454851884241, 469958402312963092, 90834178605614112, 523843830609527984, 217509798237735601, 5265785652006916,
  94598326729674772, 235405474974635201, 198246541802718673, 776256602055397553, 4716011539712034, 235335075784508500, 379117314135577269, 22554316834783569, 307582902580986948, 198194701857965473,
  131419334663770289, 834504076029084881, 91290716814607776, 235405474974520593, 487990444531159733, 834504126929863712, 37190694306107412, 198920569662670016, 234949366631125169, 708491263933944017,
  198850269604237316, 216261538889109681, 41294582670987457, 235370451699353025, 36663834157957813, 704181364241535009, 252361163021493506, 452896108110221537, 253402852965289993, 834504109750601153,
  5191276740887620, 378549999485730841, 744520195234632017, 271364058018513952, 271571714642969873, 237003323252740757, 235349437899538441, 76597511918716177, 816507303427361393, 40797636866031696,
  379728457381725665, 235388522990735845, 91273262201951505, 848367041387762289, 740437708660286674, 36399693303940116, 834504109766758433, 469958453835649044, 37190556967846996, 5318545063825412,
  307670537575911444, 90886937967100960, 672409707536909504, 76571126248211524, 37177135345669313, 378313056408126705, 217338285948698961, 668310351486407397, 37189972600606740, 217321468098285588,
  234346765033734885, 523632590726938833, 253402281297958385, 252290215968196033, 4513788648931553, 58551679960797204, 524037211076969588, 524037379066549745, 379797946340333041, 37190659946398772,
  577886892659491892, 37229946296753218, 37189891031303441, 306333411496641604, 77094818727104785, 307446117263951185, 523632590726939253, 834504109750666865, 37190174714807472, 217509874929697860,
  5265785668800516, 76566336034115620, 37190243501970625, 216261538889142324, 780478506441150657, 40555131201163284, 91255515246204097, 4539918597702849, 235002125976573121, 834504109763625169,
  469747724486639696, 77094904791110117, 37190174715385025, 217303875912273924, 37159611946063073, 4539918493237333, 94580786066427956, 58551228670121153, 217320677023499457, 504562742759932645,
  559819868263748033, 36258818296973825, 469522772587991073, 40780027315388901, 379503556514989124, 198779849337853425, 22554316616466609, 469712488881358017, 234399592560493029, 510403266253689041,
  23016438876934148, 577957412112668065, 37190105928066052, 23051709047833792, 708738015174301089, 217303115534402784, 217303090386601297, 37189891617359185, 560101601025656000, 704339900275626613,
  5068011014727474, 252431600553443401, 469870800901538017, 704146299980621425, 559608576592920585, 577623009764426357, 4539917880445489, 11032828860482977, 253574290846289924, 37194813032187216,
  199288717024700113, 505200494319243989, 80503236017066433, 577957223134250608, 37189891819587762, 672744402543887536, 40542363673134196, 252396382295967201, 95737780765163745, 217320707720857200,
  780478640625997009, 5318544979952672, 37190243501970625, 307600597090239680, 10329483874701941, 36487740821537828, 235440662736207905, 307600597090686225, 703376487289492085, 834504041044148849,
  37190677143031812, 217338269511386116, 36276427872748261, 217303875912208417, 469589394963383013, 36487740070564465, 77376139135356961, 76565627179488529, 253016524486055105, 379640478679728353,
  379640478655169953, 130975285399635361, 10944007778878545, 505829311941871008, 4539917881017873, 307582885266998465, 629
]

private theorem sub_42 : (check 28 ⟨0, 0, subWords_42⟩ ⟨660224613237075169475977861, 46781078818230186746661422379797425007992070209610, 59478276463372919027316080077368448665696055394963⟩).isSome = true := by
  decide +kernel

private theorem ref_42 {m : Nat → Bool} (hV : Valid m) (ha : Agree m ⟨660224613237075169475977861, 46781078818230186746661422379797425007992070209610, 59478276463372919027316080077368448665696055394963⟩) : False :=
  refute_of_check sub_42 hV ha
private def subWords_43 : List Nat := [
  540838070582608177, 741001723264057825, 981469864832336916, 636380944928146752, 112612188350398512, 23139463820006625, 253403041675448388, 270428390087329041, 56771497503527153, 5297688849465353,
  487938010421170196, 40543187804767809, 57017994485040353, 361678977407303689, 253367320482157953, 234380849339667841, 253574393824923857, 834715182211335284, 433718893514916980, 577082218086699749,
  271452535990731265, 253539723691409989, 217509798673942961, 650261503128323172, 41326295817355319, 198316799787598964, 76600781287146704, 744520112560297233, 41294582738145316, 94615884623201364,
  654500828456174801, 361436067763275472, 4980152028775857, 162217591543843553, 22522655207031442, 40554680295669801, 654500844980999489, 40555045419500596, 830510955175236881, 741653184557109257,
  4980152221237257, 219147615563944770, 56542424366039049, 813147363425134290, 41171557610967044, 40543067545683521, 10927000933434593, 487938213269456112, 253574114650891314, 235541968078323760,
  5230669949052770, 780478438393988132, 235318222898892804, 62647339349742261, 636380962041021872, 234380780619662560, 307669896359938257, 40537590739275780, 744520010169713716, 307410967016362020,
  62682592441389717, 450369912718099492, 130763973503451537, 650278120474346737, 686342256366650484, 632246284246516852, 198920569776948276, 54770231688679601, 271571783056031824, 235440680123533697,
  131419334647009973, 162694186499556545, 776115830127216785, 199307014273246482, 199306532767814929, 90124779643767521, 744520212451345584, 77288264218775572, 813622594326725809, 253522165633132354,
  506021795225818385, 603114427399783540, 234808646322865392, 62541734626840785, 130852020012793904, 307375132393211201, 253331887523284289, 4514287302542609, 10944179376243937, 830546139812168708,
  23276300635717641, 199477849740346545, 361435864826576976, 5177945047962213, 23192343457535169, 54396483001451697, 235335278196343984, 22522620813591221, 253349474159789172, 23280184127918645,
  780478623446127825, 744520212451624384, 744520195171337904, 130608977477189680, 834504058194334913, 199306278832620548, 234346764932973301, 582513908738281681, 577887060548191552, 130799191740532770,
  253573856086066417, 271469511163532130, 76583442921341509, 77130054689181785, 578062762829399124, 486583562302802577, 649245382501585329, 685274213880287809, 54770231688680033, 505829332423475280,
  4514425311805449, 505829332813579332, 307618289167640289, 252431600411576833, 650120748178704609, 77125792896453265, 271605967773914353, 131331459632877593, 361436274122970353, 23188253563307441,
  630514774070412721, 654413035498181169, 54858140881241328, 361714144347619408, 95302662613979717, 559784550416450660, 578149612584503953, 130834411152360592, 10909649097540849, 487554501105123408,
  309043393941590517, 559943048012768962, 38827416215474455, 90125476216488215, 271416868970087600, 271451850389258901, 271417354335900229, 77288229808706197, 486583562986046641, 54770231688679857,
  235423053370294352, 271469645528634609, 113229065816658581, 307600494582547665, 744520027295367829, 54840565891843312, 816507252068515920, 307498290952488144, 361489346916799125, 22528669739795905,
  630663532397151300, 433511305577122353, 131080941595232689, 306438374665094465, 40560504389800209, 235352684428330369, 307410967016280757, 90337232767107733, 487536655098675376, 23069318796317173,
  433511842599732260, 433842344346244529, 198423623614794225, 22555673824936113, 564552355292042673, 433511584952091684, 780725068669375921, 433842344346174896, 90124959342452433, 59185956103931152,
  58557449378399553, 58557449293333777, 10909923925099793, 23276300992316436, 28152687754544305, 487867792968893680, 216367584676680417, 252430901731938497, 307670451760517345, 361542037626015764,
  23299959731651921, 654501013541688641, 487990062479689072, 40797636699440464, 163413902826357953, 22528789847393300, 163277487263515825, 22783238893945029, 163413867912905764, 40555079946961956,
  270432737163793633, 40691980535120113, 541805284639081697, 40537487760691845, 40587820414473361, 361541569289065617, 939194087902938673, 216261401584567332, 100210265233260752, 5230669982617604,
  22523003083509796, 58568790276015140, 654501030738318561, 163295327934711264, 253367217301799109, 654501030738335041, 40797636853384228, 812565508805330113, 253573855594038416, 649684487207404596,
  307427870657120913, 23139463853019797, 40691980502111553, 40537570623948001, 819252231199035449, 540908507882472484, 577798983114097121, 41325917634250289, 162140258120729793, 54071389003485329,
  744485062355125440, 217338974435509284, 235525325181928165, 253539724195218133, 163413826588001857, 130644677665981476, 198211367596463521, 744520246727037762, 40555045620827156, 649891675712537825,
  270349125961126545, 812302939720814833, 40744809053782025, 198316765428090081, 234826582304264369, 252840980813746385, 41206742231650529, 654747321342957089, 163414440582284324, 46955350117811236,
  649891843634545840, 54255607441214097, 654747321342575824, 112629595335001312, 41171798129710401, 649891675628930273, 433893720627824273, 740438035396969872, 130737503136269456, 162560304882435393,
  271469645528088721, 90502230747596097, 130696821421080752, 654412901230646513, 94598189307465748, 271589306912703604, 198388404956742213, 632141465569579185, 5456018524012855, 94633390876217396,
  636380962091504881, 361643758830552148, 739229500034863685, 198246500378133137, 939091301830444240, 361541486695907337, 23157159135023685, 22528462911358529, 22528789328873025, 22528789965243569,
  163413826553316497, 487554501105124576, 690529676359111105, 235387886312423472, 130834410546599249, 130614716763948369, 130614716763948369, 41030837303170257, 774629927618545073, 360962315674210993,
  54559331597701441, 22783238355469488, 23034134041941425, 23157073185936625, 847153282946417841, 542086244869362417, 631983049864791184, 130799191814317777, 23157073186018545, 198317968018621617,
  253367083807588529, 23157073186018545, 654413018251728113, 163414522303317472, 199478404457907268, 22528634138199156, 163278251648275665, 235335880078796097, 40537139699524929, 163413902116459665,
  654413069988958228, 654413069988958228, 221961749695448084, 740069337742395088, 361643690291871769, 162183069279741585, 22748019589988497, 654500844964222273, 361643724588139540, 23280184128492993,
  198317968136029329, 271606002166744272, 452649628392787988, 41171557594179090, 361435870867817921, 22561361436381204, 361643689528067281, 649047727251275801, 199477927632585281, 216261453073810548,
  636627421437726913, 307600580565812340, 163414522303403457, 90125427645992980, 834504161289749680, 852500865290011668, 40691981245137940, 632245704211219681, 216260795360805924, 435108981838532801,
  361541452285788169, 130609011870881201, 690529676326180161, 435408203737678932, 830299849140293641, 163414436319602530, 379556036585161952, 40832855462909345, 47079077907715505, 59045235879104548,
  582549110159512913, 11050797778781220, 76584079449310640, 307565310294377697, 834504075958076053, 780478623446091408, 22563973800050736, 852500881714369745, 506005388336972944, 41044167812469393,
  38320988249883841, 487726904650547399, 23241081677923985, 199477884100281521, 939654114777957412, 218918727780962313, 487221280148301394, 131239426383118769, 162140256946619585, 361678977138606225,
  234275193102748209, 690529845020479697, 271469459557024992, 271364577811272341, 361678976974427649, 816472068183442021, 631982998325216432, 217509839802517714, 235541865491334164, 5177945047977988,
  235335075067692593, 650278223687471829, 307530126103594160, 90231577226822293, 253455061064303824, 41153862345708085, 23315368500745425, 22730410799875217, 253367251695785137, 162182390862202305,
  40554611509117073, 41153862346265825, 690740951153071313, 541106506994697236, 198317968014770657, 776362413155012785, 235541830498043970, 253573855670489092, 5230670066536452, 253384675123942673,
  199478404692693557, 41347342033291312, 90124993736447169, 636380858961560768, 76566198611988484, 217373470291104961, 22730410123379429, 5125065293845969, 253539689671394497, 234346765117702709,
  636380962057359569, 253332067323035696, 199289288457720373, 234984516677014229, 54717747171446993, 217408637664149584, 5125065491354341, 199289288457913521, 198317968001828033, 780478437903077553,
  4513719862247472, 780478437677172273, 5297121331987460, 632245584553100481, 198246396851323940, 217303875912208561, 199289494565819109, 630663532242338549, 10857352669467185, 41449579580833840,
  235542488978506804, 307670228489487412, 379467872504120340, 307428335931150789, 59344131192820225, 816472101891867921, 739317615386379984, 54805381684155025, 834504076243944624, 235507716289938452,
  22730410729030325, 253367251695785137, 40691980535120437, 41206948125267169, 690740848073692385, 812267755184211088, 28152465222338596, 505776655558689968, 41149823974574116, 40554391378019521,
  235335725309596993, 830352302502265525, 90124779056597026, 74347328097682624, 218883440131450706, 218883440329625609, 814945369329673
]

private theorem sub_43 : (check 30 ⟨0, 0, subWords_43⟩ ⟨657655645870358691949208069, 46861004689626519238152147758973166160468848410698, 47614815180493520865771368803761255178120334934162⟩).isSome = true := by
  decide +kernel

private theorem ref_43 {m : Nat → Bool} (hV : Valid m) (ha : Agree m ⟨657655645870358691949208069, 46861004689626519238152147758973166160468848410698, 47614815180493520865771368803761255178120334934162⟩) : False :=
  refute_of_check sub_43 hV ha
private def subWords_44 : List Nat := [
  216719772473590129, 235402248582299841, 433507786925785813, 112626308937321169, 740351070433924305, 235541789369600721, 271416683902616656, 82196021342601797, 361488793687179312, 28152154741195365,
  5230670032949252, 361489260983963668, 433894335139877477, 252823044980032532, 36667872131518689, 801237557761298465, 40727199334088752, 744484910941148401, 23315334190632980, 41171471859535940,
  812566259854037060, 37264889915573440, 361450210067726421, 582513908771721829, 162182398610736352, 94615218638013680, 94615196728050788, 271434309578593521, 690741157576118853, 95737866180904208,
  76721877032141856, 361678857303213140, 271416665819321729, 216847334025269829, 5297498798391489, 91286477481215092, 198193646380520290, 82247873007404240, 112682973757804628, 271571783462929617,
  780478438272729669, 487938007111058704, 4733621080433714, 271346285797508337, 4514271196611905, 91286095211975889, 77513595365173090, 307669801442346305, 54078935429006420, 22522655206981776,
  654500897125368868, 271451850796156004, 23157159135040069, 271606384436547652, 162182398610900352, 780478506441117842, 5265785685577732, 235387886702380052, 162182398611150097, 40554611509215378,
  58586399709086772, 235405495379809553, 40555062548796085, 23205657872880849, 235317892369933348, 487550982487818933, 234380849298164289, 11085467693879505, 235318223134065668, 560118355790402229,
  91308051051054592, 91308085444564177, 162182398611248337, 40577498838385840, 780478540818306321, 41314856658601028, 235541986382779713, 22523154279727280, 252289592195253316, 271346286168066273,
  253331887490386241, 253331887490401521, 253331887490401521, 112837621328446705, 4698402773517393, 271346285999883505, 271605984969893185, 198317354538533924, 58568790423667744, 253573855594468577,
  744520043756267362, 795696019258180612, 830141467942981641, 361714278367862466, 307618068989577953, 252212405338867009, 95737814872998113, 834715436183487520, 40727199334088752, 307410279154861156,
  23315334224171669, 307446220007247908, 271605770912237121, 28152670289167396, 361714041251610768, 361714041075993313, 577258088290068193, 741001723264057857, 54770265883706400, 46167069704814672,
  94615798690172964, 672409725321839716, 216266276140713184, 780725017360994497, 216935208888550404, 307635661922418881, 58551968680083465, 780478437701746761, 738837970250056708, 37229485196266129,
  40568715646910549, 708491247342568516, 10328866372699204, 704163565782942960, 234380849331589124, 4513840189411537, 235317488963093777, 812566225527771829, 307635898466632896, 252359919228601665,
  744520043786698977, 46166553250578480, 10944179376243716, 76566215808552964, 361714295547434225, 271589271970481841, 648529034016523537, 830546088222003777, 361661265197285385, 217509798674663089,
  307618069198618800, 361714278366979393, 780478437677288113, 235541968078472416, 708491213033194500, 780478438393988100, 234380849338942496, 309307259501940945, 830546139811942409, 780478472031053074,
  780478438393988100, 10188746286040100
]

private theorem sub_44 : (check 25 ⟨0, 0, subWords_44⟩ ⟨159113981265271393225854312965, 99383719829525939004445055973624281987851663442954, 48448509028045397076096079934709119980988636340434⟩).isSome = true := by
  decide +kernel

private theorem ref_44 {m : Nat → Bool} (hV : Valid m) (ha : Agree m ⟨159113981265271393225854312965, 99383719829525939004445055973624281987851663442954, 48448509028045397076096079934709119980988636340434⟩) : False :=
  refute_of_check sub_44 hV ha
private def subWords_45 : List Nat := [
  163414333140125072, 234239992648664288, 76826433743063249, 433824532580811860, 981469813292470789, 270784838881231988, 235349437832364273, 686341556639679761, 37189972600672340, 58569010018697264,
  708491263934584081, 40555131201179684, 780478506441823441, 632053195271145056, 198211169912800881, 830405522367989008, 235541814415730050, 944826354998117428, 235388591877984308, 11085364883670529,
  435408410147996740, 830511213305729033, 975118465903067145, 848437599345591364, 361489566966956041, 216225568740984193, 271606384520417473, 307498408153743449, 95267478191526517, 654500879962227828,
  91290665224488176, 36459377742644433, 235405629743743009, 58748797787358529, 852500933959173204, 307670486053209140, 216209100543017008, 654501013608239297, 217426849550159908, 77230869803566401,
  199359141604610132, 361765809451733601, 235525476381131808, 433894489607705269, 54079514565854212, 834504161272972464, 76566387556945924, 632194104558343345, 576471062459172529, 54290826315055617,
  200886345220210864, 308692993447104791, 271417354335883273, 40568715142742677, 54735081512228113, 632106009574523056, 361418492773147922, 510403537894053201, 308587440465429572, 93046774323810313,
  54308435764936713, 94597617874551984, 235525308526298212, 199359846146970293, 36223599606731969, 90763878712053793, 22545490979783872, 112612725239173188, 77376139085714625, 198423624381826225,
  37247112208384177, 217373487500656725, 834504092587513105, 704181195546591300, 780478489216764593, 361608570699269392, 5261901883426241, 199359085769643185, 90125532723086657, 834504058193757360,
  22523192028499972, 76583188986774596, 253573925488546993, 76601516613682416, 307410292453757985, 307670417400697461, 235541967977612320, 5142760675905540, 76600780988417060, 780478506391491793,
  62682472132183156, 505882005919187120, 505882005710146273, 235317488796796593, 780478438272729781, 505165344240453264, 708491246767735233, 36720683183575076, 307410932656541729, 774884376144216693,
  708491298307343025, 76600966320832560, 217373487487751361, 23350518579499749, 830598284909301828, 41364917038646304, 94611911212188788, 199477883507954961, 307392669755393028, 5336120069984885,
  307670554739036180, 36861317378016576, 57105697482035233, 848560555417522663, 4698402500968503, 198973328957609153, 217303875912208561, 36522959029125861, 780478540835014689, 77214511005777968,
  40727199976965204, 76601451753980996, 361643758880834769, 361643758231193201, 198916685860406897, 217303875912208561, 834504041195291365, 360588429698991108, 217303270304039233, 77376139084960485,
  4698402174208177, 198973328957609153, 217303875912208561, 234346764932973285, 307446371304161489, 77513612562257329, 307445786365908401, 76861652474008065, 54078390035416305, 582513637081727152,
  433736451509060612, 5318751386866405, 76914481104667716, 40537345808892961, 90319623942227012, 22818456946444369, 54078390102574257, 433666150744966384, 582513688554160645, 564552015419933732,
  270252296411464772, 306919326404907249, 433546421162000657, 582513654079967749, 577662215047529556, 198832935348015717, 975118465903067313, 686342084735812676, 558997674137768802, 54682270775218673,
  361489101888881856, 487589436388394369, 217373492839811809, 235349437765190373, 576541021688038673, 776432712777011713, 76791214968438793, 77253079682635025, 234198006693643473, 271417574285197521,
  271589340966306453, 253402797197333825, 41484815543457009, 271605795308946548, 271417268520423497, 975699574978216517, 828952209098458132, 271605811913788129, 708491298310497284, 95214667290447908,
  578149808373126385, 654412915188699858, 46184145436574752, 487814900045071396, 487589964852302325, 307407031803118069, 91273210611443201, 36056289827734977, 708491281345789985, 433546309329503504,
  76571178039887297, 578149680568403217, 198882465211892880, 776010105161532688, 76601035107346114, 794921652545737761, 10223878883315721, 270445999604089924, 505829263536062705, 252395179824727537,
  307445480035289313, 41224282663064181, 672409673782232132, 54079514008060080, 112629583272232208, 708491315524474177, 77253320482554996, 564552183526708657, 199323901397026032, 90854382565262609,
  379728676943742128, 672409707554002353, 668205584433202212, 199478090974373570, 253402784229196868, 91237940256560561, 112626309537268913, 198955719658509649, 113136980775370929, 740438142520345681,
  54541636366058596, 271431011762635968, 487779714989671873, 307059720080860434, 776238975392223505, 37229722739943106, 36103574213969105, 235387925708867617, 36258818297496913, 90799028741148705,
  813110891420812512, 271417268436537364, 77200268764140181, 744485062389159153, 37190140321563872, 795432273906435108, 217509874202846930, 560066227590948562, 560066227755585545, 306936660677907159,
  776239061291569425, 379538255235786450, 813112144726901189, 40554731885585412, 510403231894410577, 361488658971559012, 271431011291906629, 271605787188184513, 76641497022235716, 704181467239973920,
  5138379758905009, 252431600553443401, 270269684145799393, 564552304000307441, 58568789969879216, 564552303785874753, 379728508988179524, 307410516010587569, 702589034477061505, 10767999884628593,
  744520112808460320, 795327871958991988, 559995927865184265, 560117870491608770, 10435019609818212, 685973245446784448, 37189891769256673, 708491247392932900, 596095076116579952, 36382083858844385,
  596077552998649889, 744520078121290385, 76597512195293360, 90124779509974401, 834715215966061904, 5125306210963524, 505533942977335316, 4514425865782769, 4514287134950849, 10944007762281745,
  37190140321563872, 560066348098700324, 198246396084292114, 487938010580795569, 41030837336052213, 602535105165395217, 560066348098700324, 379728508304771234, 487989942103299505, 650138340545348644,
  199306309210744642, 654500979181950273, 487885230586529088, 91237479622296053, 505586268244759729, 379503045331601009, 76914480788506097, 46167052642436129, 307669777198073072, 308867470721205424,
  780725137472294921, 23280425029157988, 10434727270602161, 22522690742273092, 4980152779064372, 37229946297078961, 199477807962359057, 307375868661220356, 253573959881823617, 37190346681337072,
  10786691465020452, 307392872234172464, 41224282713395829, 217426247504118977, 40568715545789157, 76600798285612225, 216225594139710657, 23280184211820737, 217409377505742884, 307670486053049061,
  361626111396201904, 216225594139008337, 23280184211820737, 834504144815604836, 36382084575740948, 217338285918980129, 10909716441010917, 217335090463032752, 37282245343150821, 235423067160630481,
  270978163633755473, 36522959230648561, 704357612569858081, 217510584098296407, 4514063578317828, 504413845772895505, 235525393683087809, 830598267746194101, 112626309016880164, 234398372806120721,
  23209884187119825, 76601451753836596, 112647204670489700, 235423087565919441, 76914480781738677, 37190645081916449, 10910094650115140, 780478455049551952, 76583188412186672, 76583188668171380,
  77323379640046929, 37229808723875025, 4716012275844305, 234949366598259921, 975840449905524945, 76606295369826352, 744484894265492801, 487867638350071024, 306281092914350705, 361765920026158353,
  564551963342038020, 22523020363993092, 654500811192468516, 23064988428256496, 10910146340652065, 54079514243170944, 40559889355048128, 217338286573896772, 36843742438642405, 90125427645943841,
  40536804560143552, 217373487470859537, 77376139034628837, 704181535973118561, 433560598229356553, 76861652407535041, 4716012173067345, 4514063763047745, 10944007762281793, 37176980575323360,
  560117621905081665, 795696380085568532, 217387781370134537, 361765724037498305, 37190677344322580, 40554391376429104, 510403231877633361, 23332943522975748, 560117870492358017, 795696311366091796,
  54079514243170313, 58586399672304832, 834715436149936201, 76583979743006756, 91238266993087681, 37189891684648209, 361436153745965104, 595954032611874225, 595954287121535573, 595954287121535573,
  307007201486066261, 22730410074079505, 76583528905119041, 433546252875285604, 361766337997984485, 76566350126941252, 505533663653106881, 560065938726602225, 10192401
]

private theorem sub_45 : (check 25 ⟨0, 0, subWords_45⟩ ⟨159113981265271463594598490629, 52615667391380902615402970633499739330624396198410, 95216561466190433465138165274833662638215903584978⟩).isSome = true := by
  decide +kernel

private theorem ref_45 {m : Nat → Bool} (hV : Valid m) (ha : Agree m ⟨159113981265271463594598490629, 52615667391380902615402970633499739330624396198410, 95216561466190433465138165274833662638215903584978⟩) : False :=
  refute_of_check sub_45 hV ha
private def subWords_46 : List Nat := [
  378778921494511985, 253332497239165265, 5226683151631633, 163413826586608865, 216226217212462116, 307463069012018384, 361454093774918261, 41206742164476517, 649311867962197201, 253573981323399745,
  722371736201364548, 163413867740823719, 5230635656433668, 76566301707948100, 307582953533359188, 5138636487657057, 740437528591746273, 10364513410057220, 163347880936178912, 54053145475974465,
  307445480165621840, 546520295926698613, 5195485724889092, 306508869131128868, 361573389511459089, 163295078895372705, 4514012038435013, 542085630941005073, 253332101716919952, 76808824825464129,
  37190092977112164, 22522553101860912, 5300935614080052, 451698141609215044, 22554317137068533, 163413902658602177, 636380859549844500, 40885683682952212, 54079513978618913, 271589306473268368,
  41171471909818949, 738807098409948305, 361661264727065233, 163260315528603121, 112626309163876549, 458332196862231697, 452790503504806980, 816472050466177751, 252995100870886404, 130640707774120161,
  76600785917723793, 22554316587025524, 360504729694049425, 307530228342751553, 163383068505458850, 221961715784990917, 22734757641094176, 360535601030775844, 40691980485820737, 216366347709860465,
  41314683349717714, 559872510578969201, 56982228774374065, 40537465983897609, 37190415468385489, 58586399201443888, 4945827735459025, 41294582818852889, 162165905555670209, 94615399223705745,
  56982809696916753, 776379747243402642, 10891282508501001, 54805381536433296, 94615950036484176, 95337778183214321, 94586263744087313, 40543068215641361, 163413851634324689, 216225568991544356,
  361506900199851248, 704321898650880689, 271382084064415753, 10820913680388677, 650278081919370672, 216389541601953488, 345089714326343873, 54079513782077922, 704304818751162512, 548877597464858633,
  131225854977003524, 10469638422447617, 667698383020574416, 217509839802354321, 744484860073329700, 306457187340977188, 36122291028922641, 237161962282242081, 234380780620176770, 22528824359224544,
  58587087570522148, 112647187356419156, 253437520418231521, 636380927714415157, 672409669972804880, 54664661211055136, 975276950178381904, 744484859400971268, 636380859583398948, 636380859549844500,
  163414591090001472, 217303721326972932, 307618069181825765, 162140257937312257, 37190123124900016, 4514013062119472, 307445445846107172, 206603737367614069, 10663392869368836, 10470100835730436,
  10663614882219012, 543020756772291588, 667870889913303049, 37194572761147025, 684759555889136833, 10786468076196449, 40554422346155232, 112629595271054436, 198211195630146801, 5162246000066768,
  271381464805180436, 744484859400950421, 41101292160962564, 36597692301841041, 46409527033249825, 40542517823423524, 41153862346265825, 650278081919538401, 112594596165011152, 164417704793560097,
  90125444775514164, 118276703499027680, 112595064400678916, 672409673160774881, 813236734414521348, 253363801780584457, 162182398611133953, 235541968163405970, 112647840958894132, 780478540801496337,
  577834081624523812, 41206948339683941, 811371017084077281, 361573406691328721, 216847127564882533, 819216668668498113, 198319066971145248, 113211456367051984, 253557384382354753, 40554993778987573,
  813587169137972449, 36241209678315529, 10927188383678497, 130644647282331684, 36685447090984161, 559819682624978977, 22522638010204789, 708737537997554724, 672409673782232100, 40693081187583008,
  54805381536924897, 813587169137591488, 40555058203496457, 834504076096128084, 648564097642857508, 252413991792099905, 307375163917308129, 37194572761666977, 58794425941841121, 582548753124688977,
  307670297292801028, 216218103884842020, 253573821218455745, 740403472277443282, 703934870557771858, 253367071879023249, 37190661994858097, 235541967977809120, 451543695990604852, 780478489245095425,
  740403472944546868, 253367805780463620, 780478540784748145, 253539720255259920, 217510563176031953, 112629608570127584, 744484928137876721, 41206948225385504, 253573805111891441, 253367771689160745,
  40691980485821013, 217509832966128865, 100245449419752672, 40797636866031792, 112630111468323924, 469941424193262993, 41259432642436705, 10927034642089585, 46184592517071908, 813622783204590628,
  9
]

private theorem sub_46 : (check 27 ⟨0, 0, subWords_46⟩ ⟨657655645870464519943381509, 93537713274747175636919118380038401305202825101834, 53552165588296664223572421116406443373262463828690⟩).isSome = true := by
  decide +kernel

private theorem ref_46 {m : Nat → Bool} (hV : Valid m) (ha : Agree m ⟨657655645870464519943381509, 93537713274747175636919118380038401305202825101834, 53552165588296664223572421116406443373262463828690⟩) : False :=
  refute_of_check sub_46 hV ha
private def subWords_47 : List Nat := [
  739119719798686081, 487867607779164817, 235472599945085621, 82350277088297653, 235472600637326420, 162346346156724917, 94611910654394513, 271571749103273169, 37229502708122181, 94611911078069457,
  93011607266215121, 37190505394638857, 90125393286349908, 95528011071440080, 307463292568851729, 654500827948565109, 654500879962227764, 235406063687648340, 632246280387106113, 10558319900296196,
  4733621080573072, 10716066281227489, 603114496119243780, 95333895147570180, 94611911027786833, 199477883507905857, 596958330515325956, 5160249682038793, 94597587496256596, 253573925488546993,
  379520663050061120, 235387851903123540, 77323379706696373, 36544933256250577, 452704741429956641, 90834178622443588, 40903022512160944, 235541831215170644, 379467872503874832, 510403249073820101,
  77077329902584900, 95091728412067025, 100279914339042641, 100262271213978708, 306438324175045952, 54053573697245457, 56771445816247504, 528523506766325010, 95091728412001348, 41224282679841105,
  487990223793751473, 10786691465069572, 94805613627868192, 54578746343376145, 708491298310702320, 22522882942059524, 379728526084129876, 505568650341303873, 506021649601644097, 253574393824887892,
  90711153562387488, 307463087686336848, 361714127184544373, 271381650204574277, 40555062548779589, 654500880096347220, 378655656138572884, 307459825257072048, 776045292717900405, 848489863367938084,
  40621547292330178, 378521980696446036, 91290255778825648, 307463069012579505, 90124779275339329, 216811857179231408, 654412918376580304, 5195485825486852, 649944503843767332, 95214667240056497,
  704163620544119889, 542086086155919089, 235541814415869072, 654412952803443936, 76571709407511620, 636381061966255329, 91290510454604976, 253573993184482577, 307375748284449908, 253331887304934721,
  307618068989019409, 216225800498718017, 235402231204267248, 235352684458181333, 291169990303405329, 91272698538299401, 41202072851563729, 216970152540983364, 307600508003353920, 76597511918586417,
  235541864898942401, 669366668712199172, 5142674726195209, 816507235446506564, 163413826469413956, 91237733896520928, 360298435348546737, 379728659727061313, 37211893291827209, 199341496805130325,
  379622955233514833, 235349437765189719, 506021683409536273, 10767810721514564, 4594430740825120, 4698402247983145, 10469844479919345, 199359055357232132, 199478576206058197, 37177032165262560,
  22783238797018353, 54079513861063764, 28152189134520512, 22522882941800452, 708491229558068497, 307393340470480900, 379728440180933237, 307407031937466821, 270444882229283425, 307669793305034993,
  40537453233246244, 112629578040935492, 5160576116970769, 271346285814285585, 271346285814285585, 252212267713889553, 22783238171820257, 649666912150832164, 654412849662397041, 235541814415967472,
  76583477314781232, 361506251191157844, 94598240947737189, 704339796864652561, 668011812423230468, 306281092930867825, 54840565941948689, 361435864843370688, 5002040582345285, 816507251870880977,
  540442522600145940, 76720778159735265, 361766320717644833, 198779849485091908, 234399031178039473, 813446431615493329, 163414560488820745, 253557312474907968, 235349438084268597, 199306309211313377,
  235507716189603025, 253573959881676305, 235349437432792384, 235405461016314549, 11085947539051189, 235349437466346816, 216225594139596049, 654412918376580304, 5142674742988804, 40537539015118868,
  654412867559441492, 253332497239327952, 94611910428166417, 252412771315602705, 631930087437863137, 253455095423999585, 95267478208270901, 36276428313216116, 597011296051810337, 603043989620270674,
  631930049918207296, 22554316390615202, 739212045090084289, 76914480647389841, 235542385848960033, 37190368056542212, 253384658124980272, 5160249682039349, 636380911257175092, 235318081533166768,
  235349437765190325, 234399050807723233, 5002040481681617, 780478438142461153, 216225594139165904, 5142760575436000, 361661264983049537, 672409655980791121, 252237897985754132, 216226182852530401,
  559942862155089216, 5002040266723957, 379781216608798017, 163414440347193797, 361765955644376272, 306508846480786464, 510403249090613521, 23016438809792532, 58586399709086772, 708491263934584081,
  704374212702310436, 36039312526099540, 23157073218916385, 361766337914130468, 306508846480786464, 77059634388570385, 379728508770141284, 314496902631202098, 307445480673264740, 379693255859225205,
  271605949352935877, 23174975058907156, 271416666407502916, 252858556054803013, 307407031803117793, 10909786302482769, 453299147391403040, 453299147391394820, 37229808723174930, 130643993827820817,
  37229946296948241, 704373546866509073, 36826133036077060, 23174974773678113, 252396382429824036, 23205863256031457, 37189972600639556, 94597807037677616, 112682371611182180, 780478540767761745,
  23280184211886100, 234398322323543249, 548948034978926801, 703917261208536084, 28834916871463940, 37229946296665408, 37190645351466193, 307480850361155632, 76601069500875381, 559682278504547428,
  708491315523916405, 112630248772833316, 219112344742647057, 94611910889504777, 667888464789259537, 235318150319580785, 234398338430042805, 831567415355707601, 40555028457476105, 654412867559441476,
  234826255869972500, 667694950721847505, 253573805111256689, 306509333121814548, 76583820963369233, 379781302508143700, 668011610091570673, 704339796864018033, 253573805111272452, 307669769230025748,
  505656623618130964, 636627252977926709, 94597587358270484, 704339796864603377, 25
]

private theorem sub_47 : (check 27 ⟨0, 0, subWords_47⟩ ⟨657655645870816363664269829, 46769839591012871545055530871287928060767012651530, 100320218026441700612614506456530986030489731073234⟩).isSome = true := by
  decide +kernel

private theorem ref_47 {m : Nat → Bool} (hV : Valid m) (ha : Agree m ⟨657655645870816363664269829, 46769839591012871545055530871287928060767012651530, 100320218026441700612614506456530986030489731073234⟩) : False :=
  refute_of_check sub_47 hV ha
private def subWords_48 : List Nat := [
  650278081919337872, 37282482101568656, 306255410729846225, 578080797895987473, 487519282339693157, 235317982615572949, 94876051143099061, 112626309016880244, 10786400967541937, 307670554739069028,
  852500933303632928, 4980152795857956, 217303270304765105, 740438314268496613, 667680670457414800, 686325075147408993, 91290905977300657, 217320707720926417, 10927361811465809, 435426036727088148,
  632245730093835986, 684575302693717028, 704198939180618337, 22554316834784103, 672409656602362964, 235541967977612320, 708491298932540500, 235406115176940580, 10716511648912053, 523773341673817696,
  253159668998325809, 523773344840974561, 54053505784841841, 523773345008910416, 22712800683362929, 234197405515859217, 307427853477972177, 830475925619561077, 523773344816171186, 487990584102585969,
  669595367029900340, 199477849131876361, 235405495379363008, 206112922279121589, 780478524293334068, 217338454676160560, 199342202438079205, 649333291728164049, 306492405447803457, 234380746243997969,
  94615235801352401, 235405512559498577, 41294582704575157, 36471248880587985, 4733621080473633, 379450263608837140, 5265785618436549, 523914117381309460, 130626384175743637, 235335106229785633,
  307670486053049013, 46166776791204900, 36527237641979312, 4733621080473633, 5002040250406225, 780478438393988132, 253573779997262884, 91273124628415760, 76597512685946033, 198246396851324081,
  76583979742957745, 834504226838910145, 487221280181882900, 199477849131876785, 834504075390227266, 76583979743006788, 23187622986957908, 36593397033780340, 852500950483488801, 37190694306156564,
  198246396868084820, 830546500656386225, 95337778232971273, 780478623446193329, 91273124628415760, 945477284068230321, 40727199233377312, 41347342066750657, 834504076163204164, 217303270304433584,
  506022435226653413, 54875715971089440, 94615179074125904, 217391079657018561, 852500933270049509, 198990903996600324, 217303875912208561, 576620336797860581, 632245665552945665, 40568714978952228,
  28152533991474401, 5086823354434596, 54079514008059929, 686131746869265584, 813112145405889201, 23280184144711705, 669613217367360705, 5298187469344777, 54079514243170329, 834504075390403760,
  94615196845409316, 10891316603638961, 217320707720742400, 23317757641344689, 818953732600022209, 36861317378393776, 22522586420264993, 834504058194334913, 199307086751879172, 36188380915795553,
  235541968163405857, 708491247392932900, 506005186088748068, 487762088476824177, 253573813689238977, 830158853823366752, 37190346681132898, 217338286099841072, 708491415348958481, 307393460645744660,
  37190694306091028, 577957480848622784, 199477807978875569, 780478472753726500, 780478640642245808, 235541830690865232, 23209884170358804, 235387869455467556, 217339008761500341, 506022104765486289,
  54735081561949216, 307582919152681040, 41224282794136181, 307463055813559380, 40727199217648245, 307582919626736833, 23346601683620469, 40727199217647657, 216183316176897217, 361714127184543937,
  270269277517907281, 94615468010153554, 130696787468289140, 41224282680431937, 704181329768076561, 542086086155871985, 91273262201898560, 162139570892801169, 704340003036188817, 217373484278359761,
  54176426672341733, 704357286021366976, 253455095412558545, 77253079813182037, 253573925488530625, 744520195187442720, 271469611134828592, 602657941902443841, 199324644611837988, 816472170645050641,
  199477833024947472, 816507269638718500, 198194702608188452, 40797636864819377, 690529607606654401, 5230635656450052, 235353321489286164, 690740916843500993, 307669983557764272, 36122291062525956,
  834504126946627617, 686342342182031380, 76597511997916228, 252893465150084369, 217387781806768353, 834504075403887333, 235352870382288944, 130643981899090193, 41347342033179857, 36329256528315508,
  216261401584406561, 235371033816780993, 686342325018890965, 76597511997916228, 76571314825397457, 648528467501450449, 36276427805573697, 90799063050522657, 582549110159230128, 199324575959565348,
  307375847538054417, 5420644049556817, 4539918413366545, 379728440050664721, 631002388736512453, 98641140656443953, 91272952661853360, 217303975618909377, 217338268768830181, 307059720030524133,
  577275697736782097, 36843742452322817, 22522603616911393, 76600781139297316, 217338285918999761, 163414594848576229, 91237716699858128, 270409527156430097, 307670417400697073, 307410864121614377,
  41189373568389749, 198203468565530049, 40568715125948593, 216260795277001921, 41224282844451009, 708491415348958481, 307670417400906772, 672744368348628004, 217338299906721216, 834504075390834193,
  672744093306094624, 253574411222975524, 307600679768196128, 22730410123379349, 307600511812781297, 744520229711811221, 307670417400906772, 812267600599320064, 216225594138961314, 669577947078742209,
  667681413672243209, 667680645427447393, 504430651124696673, 235525324963611073, 22528531765020241, 40568715533092081, 10364702673814721, 271364075215208496, 41329767026890241, 577851656747828417,
  162764623774712421, 307618069198618769, 4698402174372242, 253331887171585249, 5297120614959377, 253573779594380481, 198990903963305232, 217303875912208561, 834504041195291365, 162852670876615684,
  361661264727064721, 54079513782225106, 813252917569176752, 10927291463897097, 636380911257175044, 361661467449837264, 4698402400206857, 198973328957609153, 217303875912208561, 252431600553444069,
  37190556967768289, 4804058611367984, 690529591065117732, 708491213033194500, 560065973736195076, 4698402400207477, 703253427820025105, 36703348511019633, 40536984929746977, 5177944931145025,
  672744368184710321, 217510030080132272, 780478438393988100, 216225594139575904, 780478523604209857, 40537539015118852, 834504076146443348, 5265785601852608, 253573994275067089, 4716012307153924,
  252893465082975505, 216864668261552353, 361418561559969985, 307375731154883173, 650278240615666293, 253573994274505872, 453105478743115024, 379485478677652962, 379797893575393733, 58551903433314340,
  379485481870038433, 510403249090597317, 306438775466151940, 672744368180859153, 4513927313835012, 10663495847986449, 36471248880108768, 77358529702301729, 36329256044021009, 23315334173839393,
  37190659946369060, 291275595476042804, 4698402247983113, 308867114663756852, 816472101857797522, 307670520379265028, 505568830827824160, 543054651344901649, 5160576116346884, 469870800876751265,
  672744368183977362, 453070620754887856, 10575550939664393, 307669983557764272, 217387815481640448, 834504092583756517, 578150398008807444, 510403417735201824, 37190368056525924, 10820776258372660,
  58568992821952560, 524037361869968593, 58569581233492629, 37190174715385025, 82195831525377092, 4716012307153956, 234949366598259921, 253416612782424273, 217509798825362849, 543126206876451844,
  453070620986445833, 307669983557592546, 10663855651849236, 378355180724487360, 744731559185125713, 744731559185125380, 23016438792998916, 10591957366232529, 37176980575290560, 379432676822173185,
  469871089707656609, 234346765117702153, 95737814856204497, 41154102863889440, 91237716700222913, 10716272490120369, 578133144994514368, 816472084708360805, 252396382429824036, 235402248884584673,
  216225594139415889, 235352684450498753, 559595039778427573, 40568715361059445, 36843742405825729, 5191362606567457, 704269290697696276, 37190105928066052, 708737520360423472, 40536838737462496,
  708737520633201985, 36276428313445396, 669331484256014369, 217509874202846930, 708737980830869202, 23210125071418404, 361765921251497281, 130975285439923232, 22522843938543089, 130626384314172484,
  5195726112363857, 379781216143312209, 632245730093835681, 46955315707544612, 704181157969348176, 37194503974594257, 560065973736424897, 199477842337104932, 595813291935712816, 37194916694107761,
  578149646842922177, 217338299906901616, 780478640642774225, 4716011580326944, 235352667970552932, 217339060284297909, 37190553041556689, 217339060284379172, 217509823720903889, 361506267947286576,
  379781302071006545, 235353407271031237, 234949366795768501, 41220261664751825, 217338299906348065, 217338274725824961, 506021649248750017, 36843742372038144, 672744230993612833, 94597789840916528,
  41224282630116625, 708491230330422356, 306508864885392416, 41206742016626961, 41206742017234417, 708737705953580305, 91238146616034528, 576488244945290433, 542688515198030337, 216209100367547090,
  40555025018147009, 110411240786041972, 5314284389164036, 506022126140035092, 708491415315285504, 94615210061055600, 217373487487751361, 217509839827403493, 5160576415256596, 217391045935432740,
  10944076296770277, 37190553041372672, 130644767457529892, 54117997786928321, 672744010661499154, 41347342116392964, 36716662427763905, 41347342116360225, 54079514398442689, 183065955621078208,
  131261365683313858, 217338274876327441, 611857
]

private theorem sub_48 : (check 27 ⟨0, 0, subWords_48⟩ ⟨657655645871097838640980485, 46769660836602139247877033039913858647975557857290, 100320396780852432909793004287905055443281185867474⟩).isSome = true := by
  decide +kernel

private theorem ref_48 {m : Nat → Bool} (hV : Valid m) (ha : Agree m ⟨657655645871097838640980485, 46769660836602139247877033039913858647975557857290, 100320396780852432909793004287905055443281185867474⟩) : False :=
  refute_of_check sub_48 hV ha

theorem refutation (m : Nat → Bool) (hV : Valid m)
    (h0 : m 0 = true) (h1 : m 1 = true) (h7 : m 7 = true) : False := by
  have he := empty_agree m
  have ha0 : Agree m ⟨16389, 46769660836602139247877033039913858647975557857290, 0⟩ :=
    agree_setT (agree_setT (agree_setT he (by decide : 0 < 49) h0) (by decide : 1 < 49) h1) (by decide : 7 < 49) h7
  have ha0 : Agree m ⟨24581, 46769660836602139247877033039913858647975557857290, 46768074695344725742177940328388269491133115006977⟩ := agree_adj hV ha0 (by decide : 1 < 49) (by decide)
  have ha1 : Agree m ⟨657655645870358271040184325, 46769660836602139247877033039913858647975557857290, 46860846149265624734555780839164509509046151675905⟩ := agree_adj hV ha0 (by decide : 7 < 49) (by decide)
  cases hm2 : m 4 with
  | true =>
    have ha2 : Agree m ⟨657655645870358271040184581, 47500412003716900587598563357544925358774512779275, 46860846149265624734555780839164509509046151675905⟩ := agree_setT ha1 (by decide : 4 < 49) hm2
    have ha4 : Agree m ⟨657655645870358305399925125, 47500412003716900587598563357544925358774512779275, 52799648930511131263798125546137414521168987684931⟩ := agree_adj hV ha2 (by decide : 4 < 49) (by decide)
    cases hm5 : m 8 with
    | true =>
      have ha5 : Agree m ⟨657655645870358305399990661, 47500612710425016591281850262118914103026529599507, 52799648930511131263798125546137414521168987684931⟩ := agree_setT ha4 (by decide : 8 < 49) hm5
      have ha7 : Agree m ⟨159268723179309706026984499589, 47500612710425016591281850262118914103026529599507, 58657252260024019806889756024619247403968851083339⟩ := agree_adj hV ha5 (by decide : 8 < 49) (by decide)
      cases hm8 : m 11 with
      | true =>
        have ha8 : Agree m ⟨159268723179309706026988693893, 47591956568202716218923171398669299472341147844635, 58657252260024019806889756024619247403968851083339⟩ := agree_setT ha7 (by decide : 11 < 49) hm8
        exact ref_0 hV ha8
      | false =>
        have ha9 : Agree m ⟨159268723179309706026992888197, 47500612710425016591281850262118914103026529599507, 58748596117801719434531077161169632773283469328467⟩ := agree_setF ha7 (by decide : 11 < 49) hm8
        cases hm10 : m 19 with
        | true =>
          have ha10 : Agree m ⟨159268723179309706301870795141, 47591956563449396581556964981178221615519820152915, 58748596117801719434531077161169632773283469328467⟩ := agree_setT ha9 (by decide : 19 < 49) hm10
          exact ref_1 hV ha10
        | false =>
          have ha11 : Agree m ⟨159268723179309706576748702085, 47500612710425016591281850262118914103026529599507, 58839939970826099424806191880228940285776759881875⟩ := agree_setF ha9 (by decide : 19 < 49) hm10
          cases hm12 : m 23 with
          | true =>
            have ha12 : Agree m ⟨159268723179309776945492879749, 94268665148570052980323935602243456760253796844051, 58839939970826099424806191880228940285776759881875⟩ := agree_setT ha11 (by decide : 23 < 49) hm12
            exact ref_2 hV ha12
          | false =>
            have ha13 : Agree m ⟨159268723179309847314237057413, 47500612710425016591281850262118914103026529599507, 105607992408971135813848277220353482943004027126419⟩ := agree_setF ha11 (by decide : 23 < 49) hm12
            exact ref_3 hV ha13
    | false =>
      have ha6 : Agree m ⟨657655645870358305400056197, 47500412003716900587598563357544925358774512779275, 52799849637219247267481412450711403265421004505163⟩ := agree_setF ha4 (by decide : 8 < 49) hm5
      cases hm14 : m 10 with
      | true =>
        have ha14 : Agree m ⟨657655645870358305401104773, 47511829985939113046124328482675001906667303469075, 52799849637219247267481412450711403265421004505163⟩ := agree_setT ha6 (by decide : 10 < 49) hm14
        have ha16 : Agree m ⟨169017500988682075691690387845, 47511829985939113046124328482675001906667303469075, 58737400751707912714110930442423846632214768910419⟩ := agree_adj hV ha14 (by decide : 10 < 49) (by decide)
        cases hm17 : m 19 with
        | true =>
          have ha17 : Agree m ⟨169017500988682075966568294789, 47603173838963493036399443201734309419160594022483, 58737400751707912714110930442423846632214768910419⟩ := agree_setT ha16 (by decide : 19 < 49) hm17
          exact ref_4 hV ha17
        | false =>
          have ha18 : Agree m ⟨169017500988682076241446201733, 47511829985939113046124328482675001906667303469075, 58828744604732292704386045161483154144708059463827⟩ := agree_setF ha16 (by decide : 19 < 49) hm17
          cases hm19 : m 23 with
          | true =>
            have ha19 : Agree m ⟨169017500988682146610190379397, 94279882424084149435166413822799544563894570713619, 58828744604732292704386045161483154144708059463827⟩ := agree_setT ha18 (by decide : 23 < 49) hm19
            exact ref_5 hV ha19
          | false =>
            have ha20 : Agree m ⟨169017500988682216978934557061, 47511829985939113046124328482675001906667303469075, 105596797042877329093428130501607696801935326708371⟩ := agree_setF ha18 (by decide : 23 < 49) hm19
            cases hm21 : m 25 with
            | true =>
              have ha21 : Agree m ⟨169017500988683342878841399685, 47513260021224971423552311133658333841360133554707, 105596797042877329093428130501607696801935326708371⟩ := agree_setT ha20 (by decide : 25 < 49) hm21
              exact ref_6 hV ha21
            | false =>
              have ha22 : Agree m ⟨169017500988684468778748242309, 47511829985939113046124328482675001906667303469075, 105598227078163187470856113152591028736628156794003⟩ := agree_setF ha20 (by decide : 25 < 49) hm21
              exact ref_7 hV ha22
      | false =>
        have ha15 : Agree m ⟨657655645870358305402153349, 47500412003716900587598563357544925358774512779275, 52811267619441459726007177575841479813313795194963⟩ := agree_setF ha6 (by decide : 10 < 49) hm14
        cases hm23 : m 19 with
        | true =>
          have ha23 : Agree m ⟨657655645870358580280060293, 47591755856741280577873678076604232871267803332683, 52811267619441459726007177575841479813313795194963⟩ := agree_setT ha15 (by decide : 19 < 49) hm23
          exact ref_8 hV ha23
        | false =>
          have ha24 : Agree m ⟨657655645870358855157967237, 47500412003716900587598563357544925358774512779275, 52902611472465839716282292294900787325807085748371⟩ := agree_setF ha15 (by decide : 19 < 49) hm23
          cases hm25 : m 22 with
          | true =>
            have ha25 : Agree m ⟨657655645870376447344011653, 53346418558495663955124500951130806041423351120395, 52902611472465839716282292294900787325807085748371⟩ := agree_setT ha24 (by decide : 22 < 49) hm25
            have ha27 : Agree m ⟨159113981265271322745440987525, 53346418558495663955124500951130806041423351120395, 53644961466993335936331888706789344616182096601235⟩ := agree_adj hV ha25 (by decide : 22 < 49) (by decide)
            cases hm28 : m 23 with
            | true =>
              have ha28 : Agree m ⟨159113981265271393114185165189, 100114470996640700344166586291255348698650618364939, 53644961466993335936331888706789344616182096601235⟩ := agree_setT ha27 (by decide : 23 < 49) hm28
              exact ref_9 hV ha28
            | false =>
              have ha29 : Agree m ⟨159113981265271463482929342853, 53346418558495663955124500951130806041423351120395, 100413013905138372325373974046913887273409363845779⟩ := agree_setF ha27 (by decide : 23 < 49) hm28
              exact ref_10 hV ha29
          | false =>
            have ha26 : Agree m ⟨657655645870394039530056069, 47500412003716900587598563357544925358774512779275, 58748618027244603083808229888486668008455924089491⟩ := agree_setF ha24 (by decide : 22 < 49) hm25
            cases hm30 : m 23 with
            | true =>
              have ha30 : Agree m ⟨657655645870464408274233733, 94268464441861936976640648697669468016001780023819, 58748618027244603083808229888486668008455924089491⟩ := agree_setT ha26 (by decide : 23 < 49) hm30
              exact ref_11 hV ha30
            | false =>
              have ha31 : Agree m ⟨657655645870534777018411397, 47500412003716900587598563357544925358774512779275, 105516670465389639472850315228611210665683191334035⟩ := agree_setF ha26 (by decide : 23 < 49) hm30
              cases hm32 : m 24 with
              | true =>
                have ha32 : Agree m ⟨657655645870816251995122053, 47500590758127632884777061188918994771565967573515, 105516670465389639472850315228611210665683191334035⟩ := agree_setT ha31 (by decide : 24 < 49) hm32
                exact ref_12 hV ha32
              | false =>
                have ha33 : Agree m ⟨657655645871097726971832709, 47500412003716900587598563357544925358774512779275, 105516849219800371770028813059985280078474646128275⟩ := agree_setF ha31 (by decide : 24 < 49) hm32
                cases hm34 : m 25 with
                | true =>
                  have ha34 : Agree m ⟨657655645872223626878675333, 47501842039002758965026546008528257293467342864907, 105516849219800371770028813059985280078474646128275⟩ := agree_setT ha33 (by decide : 25 < 49) hm34
                  exact ref_13 hV ha34
                | false =>
                  have ha35 : Agree m ⟨657655645873349526785517957, 47500412003716900587598563357544925358774512779275, 105518279255086230147456795710968612013167476213907⟩ := agree_setF ha33 (by decide : 25 < 49) hm34
                  exact ref_14 hV ha35
  | false =>
    have ha3 : Agree m ⟨657655645870358271040184837, 46769660836602139247877033039913858647975557857290, 47591597316380386074277311156795576219845106597890⟩ := agree_setF ha1 (by decide : 4 < 49) hm2
    cases hm36 : m 8 with
    | true =>
      have ha36 : Agree m ⟨657655645870358271040250373, 46769861543310255251560319944487847392227574677522, 47591597316380386074277311156795576219845106597890⟩ := agree_setT ha3 (by decide : 8 < 49) hm36
      have ha38 : Agree m ⟨159268723179309705992624759301, 46769861543310255251560319944487847392227574677522, 53449200645893274617368941635277409102644969996298⟩ := agree_adj hV ha36 (by decide : 8 < 49) (by decide)
      cases hm39 : m 11 with
      | true =>
        have ha39 : Agree m ⟨159268723179309705992628953605, 46861205401087954879201641081038232761542192922650, 53449200645893274617368941635277409102644969996298⟩ := agree_setT ha38 (by decide : 11 < 49) hm39
        have ha41 : Agree m ⟨201358684515012635339201274373, 46861205401087954879201641081038232761542192922650, 100959424629058686474058681404575839731346419744786⟩ := agree_adj hV ha39 (by decide : 11 < 49) (by decide)
        cases hm42 : m 16 with
        | true =>
          have ha42 : Agree m ⟨201358684515012635343496241669, 46861386594642713709702257358416280067656101396570, 100959424629058686474058681404575839731346419744786⟩ := agree_setT ha41 (by decide : 16 < 49) hm42
          exact ref_15 hV ha42
        | false =>
          have ha43 : Agree m ⟨201358684515012635347791208965, 46861205401087954879201641081038232761542192922650, 100959605822613445304559297681953887037460328218706⟩ := agree_setF ha41 (by decide : 16 < 49) hm42
          cases hm44 : m 18 with
          | true =>
            have ha44 : Agree m ⟨201358684515012635416510685701, 46872623382716002377986030420921799121558705274970, 100959605822613445304559297681953887037460328218706⟩ := agree_setT ha43 (by decide : 18 < 49) hm44
            exact ref_16 hV ha44
          | false =>
            have ha45 : Agree m ⟨201358684515012635485230162437, 46861205401087954879201641081038232761542192922650, 100971023804241492803343687021837453397476840571026⟩ := agree_setF ha43 (by decide : 18 < 49) hm44
            exact ref_17 hV ha45
      | false =>
        have ha40 : Agree m ⟨159268723179309705992633147909, 46769861543310255251560319944487847392227574677522, 53540544503670974245010262771827794471959588241426⟩ := agree_setF ha38 (by decide : 11 < 49) hm39
        cases hm46 : m 16 with
        | true =>
          have ha46 : Agree m ⟨159268723179309705996928115205, 46770042736865014082060936221865894698341483151442, 53540544503670974245010262771827794471959588241426⟩ := agree_setT ha40 (by decide : 16 < 49) hm46
          have ha48 : Agree m ⟨159271143392132176690100136453, 46770042736865014082060936221865894698341483151442, 59398150581996762467128615477969168572480324960275⟩ := agree_adj hV ha46 (by decide : 16 < 49) (by decide)
          cases hm49 : m 19 with
          | true =>
            have ha49 : Agree m ⟨159271143392132176964978043397, 46861386589889394072336050940925202210834773704850, 59398150581996762467128615477969168572480324960275⟩ := agree_setT ha48 (by decide : 19 < 49) hm49
            exact ref_18 hV ha49
          | false =>
            have ha50 : Agree m ⟨159271143392132177239855950341, 46770042736865014082060936221865894698341483151442, 59489494435021142457403730197028476084973615513683⟩ := agree_setF ha48 (by decide : 19 < 49) hm49
            cases hm51 : m 23 with
            | true =>
              have ha51 : Agree m ⟨159271143392132247608600128005, 93538095175010050471103021561990437355568750395986, 59489494435021142457403730197028476084973615513683⟩ := agree_setT ha50 (by decide : 23 < 49) hm51
              exact ref_19 hV ha51
            | false =>
              have ha52 : Agree m ⟨159271143392132317977344305669, 46770042736865014082060936221865894698341483151442, 106257546873166178846445815537153018742200882758227⟩ := agree_setF ha50 (by decide : 23 < 49) hm51
              exact ref_20 hV ha52
        | false =>
          have ha47 : Agree m ⟨159268723179309706001223082501, 46769861543310255251560319944487847392227574677522, 53540725697225733075510879049205841778073496715346⟩ := agree_setF ha40 (by decide : 16 < 49) hm46
          cases hm53 : m 18 with
          | true =>
            have ha53 : Agree m ⟨159268723179309706069942559237, 46781279524938302750344709284371413752244087029842, 53540725697225733075510879049205841778073496715346⟩ := agree_setT ha47 (by decide : 18 < 49) hm53
            have ha55 : Agree m ⟨159271292146676387156938809989, 46781279524938302750344709284371413752244087029842, 59478254553930035378038927350051413430523600633939⟩ := agree_adj hV ha53 (by decide : 18 < 49) (by decide)
            cases hm56 : m 19 with
            | true =>
              have ha56 : Agree m ⟨159271292146676387431816716933, 46872623377962682740619824003430721264737377583250, 59478254553930035378038927350051413430523600633939⟩ := agree_setT ha55 (by decide : 19 < 49) hm56
              exact ref_21 hV ha56
            | false =>
              have ha57 : Agree m ⟨159271292146676387706694623877, 46781279524938302750344709284371413752244087029842, 59569598406954415368314042069110720943016891187347⟩ := agree_setF ha55 (by decide : 19 < 49) hm56
              exact ref_22 hV ha57
          | false =>
            have ha54 : Agree m ⟨159268723179309706138662035973, 46769861543310255251560319944487847392227574677522, 53552143678853780574295268389089408138090009067666⟩ := agree_setF ha47 (by decide : 18 < 49) hm53
            cases hm58 : m 19 with
            | true =>
              have ha58 : Agree m ⟨159268723179309706413539942917, 46861205396334635241835434663547154904720865230930, 53552143678853780574295268389089408138090009067666⟩ := agree_setT ha54 (by decide : 19 < 49) hm58
              exact ref_23 hV ha58
            | false =>
              have ha59 : Agree m ⟨159268723179309706688417849861, 46769861543310255251560319944487847392227574677522, 53643487531878160564570383108148715650583299621074⟩ := agree_setF ha54 (by decide : 19 < 49) hm58
              cases hm60 : m 23 with
              | true =>
                have ha60 : Agree m ⟨159268723179309777057162027525, 93537913981455291640602405284612390049454841922066, 53643487531878160564570383108148715650583299621074⟩ := agree_setT ha59 (by decide : 23 < 49) hm60
                exact ref_24 hV ha60
              | false =>
                have ha61 : Agree m ⟨159268723179309847425906205189, 46769861543310255251560319944487847392227574677522, 100411539970023196953612468448273258307810566865618⟩ := agree_setF ha59 (by decide : 23 < 49) hm60
                exact ref_25 hV ha61
    | false =>
      have ha37 : Agree m ⟨657655645870358271040315909, 46769660836602139247877033039913858647975557857290, 47591798023088502077960598061369564964097123418122⟩ := agree_setF ha3 (by decide : 8 < 49) hm36
      cases hm62 : m 10 with
      | true =>
        have ha62 : Agree m ⟨657655645870358271041364485, 46781078818824351706402798165043935195868348547090, 47591798023088502077960598061369564964097123418122⟩ := agree_setT ha37 (by decide : 10 < 49) hm62
        have ha64 : Agree m ⟨169017500988682075657330647557, 46781078818824351706402798165043935195868348547090, 53529349137577167524590116053082008330890887823378⟩ := agree_adj hV ha62 (by decide : 10 < 49) (by decide)
        cases hm65 : m 16 with
        | true =>
          have ha65 : Agree m ⟨169017500988682075661625614853, 46781260012379110536903414442421982501982257021010, 53529349137577167524590116053082008330890887823378⟩ := agree_setT ha64 (by decide : 16 < 49) hm65
          have ha67 : Agree m ⟨169019921201504546354797636101, 46781260012379110536903414442421982501982257021010, 59386955215902955746708468759223382431411624542227⟩ := agree_adj hV ha65 (by decide : 16 < 49) (by decide)
          cases hm68 : m 19 with
          | true =>
            have ha68 : Agree m ⟨169019921201504546629675543045, 46872603865403490527178529161481290014475547574418, 59386955215902955746708468759223382431411624542227⟩ := agree_setT ha67 (by decide : 19 < 49) hm68
            exact ref_26 hV ha68
          | false =>
            have ha69 : Agree m ⟨169019921201504546904553449989, 46781260012379110536903414442421982501982257021010, 59478299068927335736983583478282689943904915095635⟩ := agree_setF ha67 (by decide : 19 < 49) hm68
            cases hm70 : m 23 with
            | true =>
              have ha70 : Agree m ⟨169019921201504617273297627653, 93549312450524146925945499782546525159209524265554, 59478299068927335736983583478282689943904915095635⟩ := agree_setT ha69 (by decide : 23 < 49) hm70
              exact ref_27 hV ha70
            | false =>
              have ha71 : Agree m ⟨169019921201504687642041805317, 46781260012379110536903414442421982501982257021010, 106246351507072372126025668818407232601132182340179⟩ := agree_setF ha69 (by decide : 23 < 49) hm70
              cases hm72 : m 25 with
              | true =>
                have ha72 : Agree m ⟨169019921201505813541948647941, 46782690047664968914331397093405314436675087106642, 106246351507072372126025668818407232601132182340179⟩ := agree_setT ha71 (by decide : 25 < 49) hm72
                exact ref_28 hV ha72
              | false =>
                have ha73 : Agree m ⟨169019921201506939441855490565, 46781260012379110536903414442421982501982257021010, 106247781542358230503453651469390564535825012425811⟩ := agree_setF ha71 (by decide : 25 < 49) hm72
                exact ref_29 hV ha73
        | false =>
          have ha66 : Agree m ⟨169017500988682075665920582149, 46781078818824351706402798165043935195868348547090, 53529530331131926355090732330460055637004796297298⟩ := agree_setF ha64 (by decide : 16 < 49) hm65
          cases hm74 : m 18 with
          | true =>
            have ha74 : Agree m ⟨169017500988682075734640058885, 46792496800452399205187187504927501555884860899410, 53529530331131926355090732330460055637004796297298⟩ := agree_setT ha66 (by decide : 18 < 49) hm74
            have ha76 : Agree m ⟨169020069956048756821636309637, 46792496800452399205187187504927501555884860899410, 59467059187836228657618780631305627289454900215891⟩ := agree_adj hV ha74 (by decide : 18 < 49) (by decide)
            cases hm77 : m 19 with
            | true =>
              have ha77 : Agree m ⟨169020069956048757096514216581, 46883840653476779195462302223986809068378151452818, 59467059187836228657618780631305627289454900215891⟩ := agree_setT ha76 (by decide : 19 < 49) hm77
              exact ref_30 hV ha77
            | false =>
              have ha78 : Agree m ⟨169020069956048757371392123525, 46792496800452399205187187504927501555884860899410, 59558403040860608647893895350364934801948190769299⟩ := agree_setF ha76 (by decide : 19 < 49) hm77
              exact ref_31 hV ha78
          | false =>
            have ha75 : Agree m ⟨169017500988682075803359535621, 46781078818824351706402798165043935195868348547090, 53540948312759973853875121670343621997021308649618⟩ := agree_setF ha66 (by decide : 18 < 49) hm74
            cases hm79 : m 19 with
            | true =>
              have ha79 : Agree m ⟨169017500988682076078237442565, 46872422671848731696677912884103242708361639100498, 53540948312759973853875121670343621997021308649618⟩ := agree_setT ha75 (by decide : 19 < 49) hm79
              exact ref_32 hV ha79
            | false =>
              have ha80 : Agree m ⟨169017500988682076353115349509, 46781078818824351706402798165043935195868348547090, 53632292165784353844150236389402929509514599203026⟩ := agree_setF ha75 (by decide : 19 < 49) hm79
              cases hm81 : m 23 with
              | true =>
                have ha81 : Agree m ⟨169017500988682146721859527173, 93549131256969388095444883505168477853095615791634, 53632292165784353844150236389402929509514599203026⟩ := agree_setT ha80 (by decide : 23 < 49) hm81
                exact ref_33 hV ha81
              | false =>
                have ha82 : Agree m ⟨169017500988682217090603704837, 46781078818824351706402798165043935195868348547090, 100400344603929390233192321729527472166741866447570⟩ := agree_setF ha80 (by decide : 23 < 49) hm81
                exact ref_34 hV ha82
      | false =>
        have ha63 : Agree m ⟨657655645870358271042413061, 46769660836602139247877033039913858647975557857290, 47603216005310714536486363186499641511989914107922⟩ := agree_setF ha37 (by decide : 10 < 49) hm62
        cases hm83 : m 16 with
        | true =>
          have ha83 : Agree m ⟨657655645870358275337380357, 46769842030156898078377649317291905954089466331210, 47603216005310714536486363186499641511989914107922⟩ := agree_setT ha63 (by decide : 16 < 49) hm83
          have ha85 : Agree m ⟨660075858692828968509401605, 46769842030156898078377649317291905954089466331210, 53460822083636502758604715892641015612510650826771⟩ := agree_adj hV ha83 (by decide : 16 < 49) (by decide)
          cases hm86 : m 19 with
          | true =>
            have ha86 : Agree m ⟨660075858692829243387308549, 46861185883181278068652764036351213466582756884618, 53460822083636502758604715892641015612510650826771⟩ := agree_setT ha85 (by decide : 19 < 49) hm86
            exact ref_35 hV ha86
          | false =>
            have ha87 : Agree m ⟨660075858692829518265215493, 46769842030156898078377649317291905954089466331210, 53552165936660882748879830611700323125003941380179⟩ := agree_setF ha85 (by decide : 19 < 49) hm86
            cases hm88 : m 22 with
            | true =>
              have ha88 : Agree m ⟨660075858692847110451259909, 52615848584935661445903586910877786636738304672330, 53552165936660882748879830611700323125003941380179⟩ := agree_setT ha87 (by decide : 22 < 49) hm88
              exact ref_36 hV ha88
            | false =>
              have ha89 : Agree m ⟨660075858692864702637304325, 46769842030156898078377649317291905954089466331210, 59398172491439646116405768205286203807652779721299⟩ := agree_setF ha87 (by decide : 22 < 49) hm88
              cases hm90 : m 23 with
              | true =>
                have ha90 : Agree m ⟨660075858692935071381481989, 93537894468301934467419734657416448611316733575754, 59398172491439646116405768205286203807652779721299⟩ := agree_setT ha89 (by decide : 23 < 49) hm90
                exact ref_37 hV ha90
              | false =>
                have ha91 : Agree m ⟨660075858693005440125659653, 46769842030156898078377649317291905954089466331210, 106166224929584682505447853545410746464880046965843⟩ := agree_setF ha89 (by decide : 23 < 49) hm90
                cases hm92 : m 24 with
                | true =>
                  have ha92 : Agree m ⟨660075858693286915102370309, 46770020784567630375556147148665975366880921125450, 106166224929584682505447853545410746464880046965843⟩ := agree_setT ha91 (by decide : 24 < 49) hm92
                  exact ref_38 hV ha92
                | false =>
                  have ha93 : Agree m ⟨660075858693568390079080965, 46769842030156898078377649317291905954089466331210, 106166403683995414802626351376784815877671501760083⟩ := agree_setF ha91 (by decide : 24 < 49) hm92
                  exact ref_39 hV ha93
        | false =>
          have ha84 : Agree m ⟨657655645870358279632347653, 46769660836602139247877033039913858647975557857290, 47603397198865473366986979463877688818103822581842⟩ := agree_setF ha63 (by decide : 16 < 49) hm83
          cases hm94 : m 18 with
          | true =>
            have ha94 : Agree m ⟨657655645870358348351824389, 46781078818230186746661422379797425007992070209610, 47603397198865473366986979463877688818103822581842⟩ := agree_setT ha84 (by decide : 18 < 49) hm94
            have ha96 : Agree m ⟨660224613237039435348075141, 46781078818230186746661422379797425007992070209610, 53540926055569775669515027764723260470553926500435⟩ := agree_adj hV ha94 (by decide : 18 < 49) (by decide)
            cases hm97 : m 19 with
            | true =>
              have ha97 : Agree m ⟨660224613237039710225982085, 46872422671254566736936537098856732520485360763018, 53540926055569775669515027764723260470553926500435⟩ := agree_setT ha96 (by decide : 19 < 49) hm97
              exact ref_40 hV ha97
            | false =>
              have ha98 : Agree m ⟨660224613237039985103889029, 46781078818230186746661422379797425007992070209610, 53632269908594155659790142483782567983047217053843⟩ := agree_setF ha96 (by decide : 19 < 49) hm97
              cases hm99 : m 22 with
              | true =>
                have ha99 : Agree m ⟨660224613237057577289933445, 52627085373008950114187359973383305690640908550730, 53632269908594155659790142483782567983047217053843⟩ := agree_setT ha98 (by decide : 22 < 49) hm99
                exact ref_41 hV ha99
              | false =>
                have ha100 : Agree m ⟨660224613237075169475977861, 46781078818230186746661422379797425007992070209610, 59478276463372919027316080077368448665696055394963⟩ := agree_setF ha98 (by decide : 22 < 49) hm99
                exact ref_42 hV ha100
          | false =>
            have ha95 : Agree m ⟨657655645870358417071301125, 46769660836602139247877033039913858647975557857290, 47614815180493520865771368803761255178120334934162⟩ := agree_setF ha84 (by decide : 18 < 49) hm94
            cases hm101 : m 19 with
            | true =>
              have ha101 : Agree m ⟨657655645870358691949208069, 46861004689626519238152147758973166160468848410698, 47614815180493520865771368803761255178120334934162⟩ := agree_setT ha95 (by decide : 19 < 49) hm101
              exact ref_43 hV ha101
            | false =>
              have ha102 : Agree m ⟨657655645870358966827115013, 46769660836602139247877033039913858647975557857290, 47706159033517900856046483522820562690613625487570⟩ := agree_setF ha95 (by decide : 19 < 49) hm101
              cases hm103 : m 22 with
              | true =>
                have ha103 : Agree m ⟨657655645870376559013159429, 52615667391380902615402970633499739330624396198410, 47706159033517900856046483522820562690613625487570⟩ := agree_setT ha102 (by decide : 22 < 49) hm103
                have ha105 : Agree m ⟨159113981265271322857110135301, 52615667391380902615402970633499739330624396198410, 48448509028045397076096079934709119980988636340434⟩ := agree_adj hV ha103 (by decide : 22 < 49) (by decide)
                cases hm106 : m 23 with
                | true =>
                  have ha106 : Agree m ⟨159113981265271393225854312965, 99383719829525939004445055973624281987851663442954, 48448509028045397076096079934709119980988636340434⟩ := agree_setT ha105 (by decide : 23 < 49) hm106
                  exact ref_44 hV ha106
                | false =>
                  have ha107 : Agree m ⟨159113981265271463594598490629, 52615667391380902615402970633499739330624396198410, 95216561466190433465138165274833662638215903584978⟩ := agree_setF ha105 (by decide : 23 < 49) hm106
                  exact ref_45 hV ha107
              | false =>
                have ha104 : Agree m ⟨657655645870394151199203845, 46769660836602139247877033039913858647975557857290, 53552165588296664223572421116406443373262463828690⟩ := agree_setF ha102 (by decide : 22 < 49) hm103
                cases hm108 : m 23 with
                | true =>
                  have ha108 : Agree m ⟨657655645870464519943381509, 93537713274747175636919118380038401305202825101834, 53552165588296664223572421116406443373262463828690⟩ := agree_setT ha104 (by decide : 23 < 49) hm108
                  exact ref_46 hV ha108
                | false =>
                  have ha109 : Agree m ⟨657655645870534888687559173, 46769660836602139247877033039913858647975557857290, 100320218026441700612614506456530986030489731073234⟩ := agree_setF ha104 (by decide : 23 < 49) hm108
                  cases hm110 : m 24 with
                  | true =>
                    have ha110 : Agree m ⟨657655645870816363664269829, 46769839591012871545055530871287928060767012651530, 100320218026441700612614506456530986030489731073234⟩ := agree_setT ha109 (by decide : 24 < 49) hm110
                    exact ref_47 hV ha110
                  | false =>
                    have ha111 : Agree m ⟨657655645871097838640980485, 46769660836602139247877033039913858647975557857290, 100320396780852432909793004287905055443281185867474⟩ := agree_setF ha109 (by decide : 24 < 49) hm110
                    exact ref_48 hV ha111

end GridCert

set_option maxRecDepth 8192
set_option maxHeartbeats 0

/-- A Boolean variable for each point x + 7y. The two forbidden cores,
three anchors, 69 forbidden pairs, 56 line bounds and total size are the hypotheses.
Six-bit sums are exact since there are at most 49 points. -/
theorem grid_unsat (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 b32 b33 b34 b35 b36 b37 b38 b39 b40 b41 b42 b43 b44 b45 b46 b47 b48 : Bool)
    (_h0 : (!(b2 && (b3 && (b9 && (b11 && (b13 && (b14 && (b16 && (b21 && (b23 && (b25 && (b27 && (b36 && (b38 && (b39 && (b41 && (b46 && b48))))))))))))))))))
    (_h1 : (!(b2 && (b3 && (b12 && (b14 && (b15 && (b16 && (b17 && (b21 && (b26 && (b29 && (b31 && (b33 && (b34 && (b43 && (b45 && (b47 && b48))))))))))))))))))
    (_h2 : b0)
    (_h3 : b1)
    (_h4 : b7)
    (_h5 : (!(b1 && b6)))
    (_h6 : (!(b2 && b5)))
    (_h7 : (!(b3 && b4)))
    (_h8 : (!(b7 && b42)))
    (_h9 : (!(b8 && b48)))
    (_h10 : (!(b9 && b47)))
    (_h11 : (!(b10 && b46)))
    (_h12 : (!(b11 && b45)))
    (_h13 : (!(b12 && b44)))
    (_h14 : (!(b13 && b43)))
    (_h15 : (!(b14 && b35)))
    (_h16 : (!(b15 && b41)))
    (_h17 : (!(b16 && b40)))
    (_h18 : (!(b17 && b39)))
    (_h19 : (!(b18 && b38)))
    (_h20 : (!(b19 && b37)))
    (_h21 : (!(b20 && b36)))
    (_h22 : (!(b21 && b28)))
    (_h23 : (!(b22 && b34)))
    (_h24 : (!(b23 && b33)))
    (_h25 : (!(b24 && b32)))
    (_h26 : (!(b25 && b31)))
    (_h27 : (!(b26 && b30)))
    (_h28 : (!(b27 && b29)))
    (_h29 : (!(b3 && b6)))
    (_h30 : (!(b4 && b5)))
    (_h31 : (!(b7 && b44)))
    (_h32 : (!(b8 && b43)))
    (_h33 : (!(b9 && b42)))
    (_h34 : (!(b10 && b48)))
    (_h35 : (!(b11 && b47)))
    (_h36 : (!(b12 && b46)))
    (_h37 : (!(b13 && b45)))
    (_h38 : (!(b14 && b37)))
    (_h39 : (!(b15 && b36)))
    (_h40 : (!(b16 && b35)))
    (_h41 : (!(b17 && b41)))
    (_h42 : (!(b18 && b40)))
    (_h43 : (!(b19 && b39)))
    (_h44 : (!(b20 && b38)))
    (_h45 : (!(b21 && b30)))
    (_h46 : (!(b22 && b29)))
    (_h47 : (!(b23 && b28)))
    (_h48 : (!(b24 && b34)))
    (_h49 : (!(b25 && b33)))
    (_h50 : (!(b26 && b32)))
    (_h51 : (!(b27 && b31)))
    (_h52 : (!(b2 && b19)))
    (_h53 : (!(b3 && b18)))
    (_h54 : (!(b4 && b17)))
    (_h55 : (!(b5 && b16)))
    (_h56 : (!(b6 && b15)))
    (_h57 : (!(b8 && b13)))
    (_h58 : (!(b9 && b12)))
    (_h59 : (!(b10 && b11)))
    (_h60 : (!(b21 && b42)))
    (_h61 : (!(b22 && b48)))
    (_h62 : (!(b23 && b47)))
    (_h63 : (!(b24 && b46)))
    (_h64 : (!(b25 && b45)))
    (_h65 : (!(b26 && b44)))
    (_h66 : (!(b27 && b43)))
    (_h67 : (!(b28 && b35)))
    (_h68 : (!(b29 && b41)))
    (_h69 : (!(b30 && b40)))
    (_h70 : (!(b31 && b39)))
    (_h71 : (!(b32 && b38)))
    (_h72 : (!(b33 && b37)))
    (_h73 : (!(b34 && b36)))
    (_h74 : (((BitVec.ofBool b0 |>.zeroExtend 6) + ((BitVec.ofBool b1 |>.zeroExtend 6) + ((BitVec.ofBool b2 |>.zeroExtend 6) + ((BitVec.ofBool b3 |>.zeroExtend 6) + ((BitVec.ofBool b4 |>.zeroExtend 6) + ((BitVec.ofBool b5 |>.zeroExtend 6) + (BitVec.ofBool b6 |>.zeroExtend 6))))))) ≤ 4))
    (_h75 : (((BitVec.ofBool b7 |>.zeroExtend 6) + ((BitVec.ofBool b8 |>.zeroExtend 6) + ((BitVec.ofBool b9 |>.zeroExtend 6) + ((BitVec.ofBool b10 |>.zeroExtend 6) + ((BitVec.ofBool b11 |>.zeroExtend 6) + ((BitVec.ofBool b12 |>.zeroExtend 6) + (BitVec.ofBool b13 |>.zeroExtend 6))))))) ≤ 4))
    (_h76 : (((BitVec.ofBool b14 |>.zeroExtend 6) + ((BitVec.ofBool b15 |>.zeroExtend 6) + ((BitVec.ofBool b16 |>.zeroExtend 6) + ((BitVec.ofBool b17 |>.zeroExtend 6) + ((BitVec.ofBool b18 |>.zeroExtend 6) + ((BitVec.ofBool b19 |>.zeroExtend 6) + (BitVec.ofBool b20 |>.zeroExtend 6))))))) ≤ 4))
    (_h77 : (((BitVec.ofBool b21 |>.zeroExtend 6) + ((BitVec.ofBool b22 |>.zeroExtend 6) + ((BitVec.ofBool b23 |>.zeroExtend 6) + ((BitVec.ofBool b24 |>.zeroExtend 6) + ((BitVec.ofBool b25 |>.zeroExtend 6) + ((BitVec.ofBool b26 |>.zeroExtend 6) + (BitVec.ofBool b27 |>.zeroExtend 6))))))) ≤ 4))
    (_h78 : (((BitVec.ofBool b28 |>.zeroExtend 6) + ((BitVec.ofBool b29 |>.zeroExtend 6) + ((BitVec.ofBool b30 |>.zeroExtend 6) + ((BitVec.ofBool b31 |>.zeroExtend 6) + ((BitVec.ofBool b32 |>.zeroExtend 6) + ((BitVec.ofBool b33 |>.zeroExtend 6) + (BitVec.ofBool b34 |>.zeroExtend 6))))))) ≤ 4))
    (_h79 : (((BitVec.ofBool b35 |>.zeroExtend 6) + ((BitVec.ofBool b36 |>.zeroExtend 6) + ((BitVec.ofBool b37 |>.zeroExtend 6) + ((BitVec.ofBool b38 |>.zeroExtend 6) + ((BitVec.ofBool b39 |>.zeroExtend 6) + ((BitVec.ofBool b40 |>.zeroExtend 6) + (BitVec.ofBool b41 |>.zeroExtend 6))))))) ≤ 4))
    (_h80 : (((BitVec.ofBool b42 |>.zeroExtend 6) + ((BitVec.ofBool b43 |>.zeroExtend 6) + ((BitVec.ofBool b44 |>.zeroExtend 6) + ((BitVec.ofBool b45 |>.zeroExtend 6) + ((BitVec.ofBool b46 |>.zeroExtend 6) + ((BitVec.ofBool b47 |>.zeroExtend 6) + (BitVec.ofBool b48 |>.zeroExtend 6))))))) ≤ 4))
    (_h81 : (((BitVec.ofBool b0 |>.zeroExtend 6) + ((BitVec.ofBool b7 |>.zeroExtend 6) + ((BitVec.ofBool b14 |>.zeroExtend 6) + ((BitVec.ofBool b21 |>.zeroExtend 6) + ((BitVec.ofBool b28 |>.zeroExtend 6) + ((BitVec.ofBool b35 |>.zeroExtend 6) + (BitVec.ofBool b42 |>.zeroExtend 6))))))) ≤ 4))
    (_h82 : (((BitVec.ofBool b1 |>.zeroExtend 6) + ((BitVec.ofBool b8 |>.zeroExtend 6) + ((BitVec.ofBool b15 |>.zeroExtend 6) + ((BitVec.ofBool b22 |>.zeroExtend 6) + ((BitVec.ofBool b29 |>.zeroExtend 6) + ((BitVec.ofBool b36 |>.zeroExtend 6) + (BitVec.ofBool b43 |>.zeroExtend 6))))))) ≤ 4))
    (_h83 : (((BitVec.ofBool b2 |>.zeroExtend 6) + ((BitVec.ofBool b9 |>.zeroExtend 6) + ((BitVec.ofBool b16 |>.zeroExtend 6) + ((BitVec.ofBool b23 |>.zeroExtend 6) + ((BitVec.ofBool b30 |>.zeroExtend 6) + ((BitVec.ofBool b37 |>.zeroExtend 6) + (BitVec.ofBool b44 |>.zeroExtend 6))))))) ≤ 4))
    (_h84 : (((BitVec.ofBool b3 |>.zeroExtend 6) + ((BitVec.ofBool b10 |>.zeroExtend 6) + ((BitVec.ofBool b17 |>.zeroExtend 6) + ((BitVec.ofBool b24 |>.zeroExtend 6) + ((BitVec.ofBool b31 |>.zeroExtend 6) + ((BitVec.ofBool b38 |>.zeroExtend 6) + (BitVec.ofBool b45 |>.zeroExtend 6))))))) ≤ 4))
    (_h85 : (((BitVec.ofBool b4 |>.zeroExtend 6) + ((BitVec.ofBool b11 |>.zeroExtend 6) + ((BitVec.ofBool b18 |>.zeroExtend 6) + ((BitVec.ofBool b25 |>.zeroExtend 6) + ((BitVec.ofBool b32 |>.zeroExtend 6) + ((BitVec.ofBool b39 |>.zeroExtend 6) + (BitVec.ofBool b46 |>.zeroExtend 6))))))) ≤ 4))
    (_h86 : (((BitVec.ofBool b5 |>.zeroExtend 6) + ((BitVec.ofBool b12 |>.zeroExtend 6) + ((BitVec.ofBool b19 |>.zeroExtend 6) + ((BitVec.ofBool b26 |>.zeroExtend 6) + ((BitVec.ofBool b33 |>.zeroExtend 6) + ((BitVec.ofBool b40 |>.zeroExtend 6) + (BitVec.ofBool b47 |>.zeroExtend 6))))))) ≤ 4))
    (_h87 : (((BitVec.ofBool b6 |>.zeroExtend 6) + ((BitVec.ofBool b13 |>.zeroExtend 6) + ((BitVec.ofBool b20 |>.zeroExtend 6) + ((BitVec.ofBool b27 |>.zeroExtend 6) + ((BitVec.ofBool b34 |>.zeroExtend 6) + ((BitVec.ofBool b41 |>.zeroExtend 6) + (BitVec.ofBool b48 |>.zeroExtend 6))))))) ≤ 4))
    (_h88 : (((BitVec.ofBool b0 |>.zeroExtend 6) + ((BitVec.ofBool b13 |>.zeroExtend 6) + ((BitVec.ofBool b19 |>.zeroExtend 6) + ((BitVec.ofBool b25 |>.zeroExtend 6) + ((BitVec.ofBool b31 |>.zeroExtend 6) + ((BitVec.ofBool b37 |>.zeroExtend 6) + (BitVec.ofBool b43 |>.zeroExtend 6))))))) ≤ 4))
    (_h89 : (((BitVec.ofBool b1 |>.zeroExtend 6) + ((BitVec.ofBool b7 |>.zeroExtend 6) + ((BitVec.ofBool b20 |>.zeroExtend 6) + ((BitVec.ofBool b26 |>.zeroExtend 6) + ((BitVec.ofBool b32 |>.zeroExtend 6) + ((BitVec.ofBool b38 |>.zeroExtend 6) + (BitVec.ofBool b44 |>.zeroExtend 6))))))) ≤ 4))
    (_h90 : (((BitVec.ofBool b2 |>.zeroExtend 6) + ((BitVec.ofBool b8 |>.zeroExtend 6) + ((BitVec.ofBool b14 |>.zeroExtend 6) + ((BitVec.ofBool b27 |>.zeroExtend 6) + ((BitVec.ofBool b33 |>.zeroExtend 6) + ((BitVec.ofBool b39 |>.zeroExtend 6) + (BitVec.ofBool b45 |>.zeroExtend 6))))))) ≤ 4))
    (_h91 : (((BitVec.ofBool b3 |>.zeroExtend 6) + ((BitVec.ofBool b9 |>.zeroExtend 6) + ((BitVec.ofBool b15 |>.zeroExtend 6) + ((BitVec.ofBool b21 |>.zeroExtend 6) + ((BitVec.ofBool b34 |>.zeroExtend 6) + ((BitVec.ofBool b40 |>.zeroExtend 6) + (BitVec.ofBool b46 |>.zeroExtend 6))))))) ≤ 4))
    (_h92 : (((BitVec.ofBool b4 |>.zeroExtend 6) + ((BitVec.ofBool b10 |>.zeroExtend 6) + ((BitVec.ofBool b16 |>.zeroExtend 6) + ((BitVec.ofBool b22 |>.zeroExtend 6) + ((BitVec.ofBool b28 |>.zeroExtend 6) + ((BitVec.ofBool b41 |>.zeroExtend 6) + (BitVec.ofBool b47 |>.zeroExtend 6))))))) ≤ 4))
    (_h93 : (((BitVec.ofBool b5 |>.zeroExtend 6) + ((BitVec.ofBool b11 |>.zeroExtend 6) + ((BitVec.ofBool b17 |>.zeroExtend 6) + ((BitVec.ofBool b23 |>.zeroExtend 6) + ((BitVec.ofBool b29 |>.zeroExtend 6) + ((BitVec.ofBool b35 |>.zeroExtend 6) + (BitVec.ofBool b48 |>.zeroExtend 6))))))) ≤ 4))
    (_h94 : (((BitVec.ofBool b6 |>.zeroExtend 6) + ((BitVec.ofBool b12 |>.zeroExtend 6) + ((BitVec.ofBool b18 |>.zeroExtend 6) + ((BitVec.ofBool b24 |>.zeroExtend 6) + ((BitVec.ofBool b30 |>.zeroExtend 6) + ((BitVec.ofBool b36 |>.zeroExtend 6) + (BitVec.ofBool b42 |>.zeroExtend 6))))))) ≤ 4))
    (_h95 : (((BitVec.ofBool b0 |>.zeroExtend 6) + ((BitVec.ofBool b12 |>.zeroExtend 6) + ((BitVec.ofBool b17 |>.zeroExtend 6) + ((BitVec.ofBool b22 |>.zeroExtend 6) + ((BitVec.ofBool b34 |>.zeroExtend 6) + ((BitVec.ofBool b39 |>.zeroExtend 6) + (BitVec.ofBool b44 |>.zeroExtend 6))))))) ≤ 4))
    (_h96 : (((BitVec.ofBool b1 |>.zeroExtend 6) + ((BitVec.ofBool b13 |>.zeroExtend 6) + ((BitVec.ofBool b18 |>.zeroExtend 6) + ((BitVec.ofBool b23 |>.zeroExtend 6) + ((BitVec.ofBool b28 |>.zeroExtend 6) + ((BitVec.ofBool b40 |>.zeroExtend 6) + (BitVec.ofBool b45 |>.zeroExtend 6))))))) ≤ 4))
    (_h97 : (((BitVec.ofBool b2 |>.zeroExtend 6) + ((BitVec.ofBool b7 |>.zeroExtend 6) + ((BitVec.ofBool b19 |>.zeroExtend 6) + ((BitVec.ofBool b24 |>.zeroExtend 6) + ((BitVec.ofBool b29 |>.zeroExtend 6) + ((BitVec.ofBool b41 |>.zeroExtend 6) + (BitVec.ofBool b46 |>.zeroExtend 6))))))) ≤ 4))
    (_h98 : (((BitVec.ofBool b3 |>.zeroExtend 6) + ((BitVec.ofBool b8 |>.zeroExtend 6) + ((BitVec.ofBool b20 |>.zeroExtend 6) + ((BitVec.ofBool b25 |>.zeroExtend 6) + ((BitVec.ofBool b30 |>.zeroExtend 6) + ((BitVec.ofBool b35 |>.zeroExtend 6) + (BitVec.ofBool b47 |>.zeroExtend 6))))))) ≤ 4))
    (_h99 : (((BitVec.ofBool b4 |>.zeroExtend 6) + ((BitVec.ofBool b9 |>.zeroExtend 6) + ((BitVec.ofBool b14 |>.zeroExtend 6) + ((BitVec.ofBool b26 |>.zeroExtend 6) + ((BitVec.ofBool b31 |>.zeroExtend 6) + ((BitVec.ofBool b36 |>.zeroExtend 6) + (BitVec.ofBool b48 |>.zeroExtend 6))))))) ≤ 4))
    (_h100 : (((BitVec.ofBool b5 |>.zeroExtend 6) + ((BitVec.ofBool b10 |>.zeroExtend 6) + ((BitVec.ofBool b15 |>.zeroExtend 6) + ((BitVec.ofBool b27 |>.zeroExtend 6) + ((BitVec.ofBool b32 |>.zeroExtend 6) + ((BitVec.ofBool b37 |>.zeroExtend 6) + (BitVec.ofBool b42 |>.zeroExtend 6))))))) ≤ 4))
    (_h101 : (((BitVec.ofBool b6 |>.zeroExtend 6) + ((BitVec.ofBool b11 |>.zeroExtend 6) + ((BitVec.ofBool b16 |>.zeroExtend 6) + ((BitVec.ofBool b21 |>.zeroExtend 6) + ((BitVec.ofBool b33 |>.zeroExtend 6) + ((BitVec.ofBool b38 |>.zeroExtend 6) + (BitVec.ofBool b43 |>.zeroExtend 6))))))) ≤ 4))
    (_h102 : (((BitVec.ofBool b0 |>.zeroExtend 6) + ((BitVec.ofBool b11 |>.zeroExtend 6) + ((BitVec.ofBool b15 |>.zeroExtend 6) + ((BitVec.ofBool b26 |>.zeroExtend 6) + ((BitVec.ofBool b30 |>.zeroExtend 6) + ((BitVec.ofBool b41 |>.zeroExtend 6) + (BitVec.ofBool b45 |>.zeroExtend 6))))))) ≤ 4))
    (_h103 : (((BitVec.ofBool b1 |>.zeroExtend 6) + ((BitVec.ofBool b12 |>.zeroExtend 6) + ((BitVec.ofBool b16 |>.zeroExtend 6) + ((BitVec.ofBool b27 |>.zeroExtend 6) + ((BitVec.ofBool b31 |>.zeroExtend 6) + ((BitVec.ofBool b35 |>.zeroExtend 6) + (BitVec.ofBool b46 |>.zeroExtend 6))))))) ≤ 4))
    (_h104 : (((BitVec.ofBool b2 |>.zeroExtend 6) + ((BitVec.ofBool b13 |>.zeroExtend 6) + ((BitVec.ofBool b17 |>.zeroExtend 6) + ((BitVec.ofBool b21 |>.zeroExtend 6) + ((BitVec.ofBool b32 |>.zeroExtend 6) + ((BitVec.ofBool b36 |>.zeroExtend 6) + (BitVec.ofBool b47 |>.zeroExtend 6))))))) ≤ 4))
    (_h105 : (((BitVec.ofBool b3 |>.zeroExtend 6) + ((BitVec.ofBool b7 |>.zeroExtend 6) + ((BitVec.ofBool b18 |>.zeroExtend 6) + ((BitVec.ofBool b22 |>.zeroExtend 6) + ((BitVec.ofBool b33 |>.zeroExtend 6) + ((BitVec.ofBool b37 |>.zeroExtend 6) + (BitVec.ofBool b48 |>.zeroExtend 6))))))) ≤ 4))
    (_h106 : (((BitVec.ofBool b4 |>.zeroExtend 6) + ((BitVec.ofBool b8 |>.zeroExtend 6) + ((BitVec.ofBool b19 |>.zeroExtend 6) + ((BitVec.ofBool b23 |>.zeroExtend 6) + ((BitVec.ofBool b34 |>.zeroExtend 6) + ((BitVec.ofBool b38 |>.zeroExtend 6) + (BitVec.ofBool b42 |>.zeroExtend 6))))))) ≤ 4))
    (_h107 : (((BitVec.ofBool b5 |>.zeroExtend 6) + ((BitVec.ofBool b9 |>.zeroExtend 6) + ((BitVec.ofBool b20 |>.zeroExtend 6) + ((BitVec.ofBool b24 |>.zeroExtend 6) + ((BitVec.ofBool b28 |>.zeroExtend 6) + ((BitVec.ofBool b39 |>.zeroExtend 6) + (BitVec.ofBool b43 |>.zeroExtend 6))))))) ≤ 4))
    (_h108 : (((BitVec.ofBool b6 |>.zeroExtend 6) + ((BitVec.ofBool b10 |>.zeroExtend 6) + ((BitVec.ofBool b14 |>.zeroExtend 6) + ((BitVec.ofBool b25 |>.zeroExtend 6) + ((BitVec.ofBool b29 |>.zeroExtend 6) + ((BitVec.ofBool b40 |>.zeroExtend 6) + (BitVec.ofBool b44 |>.zeroExtend 6))))))) ≤ 4))
    (_h109 : (((BitVec.ofBool b0 |>.zeroExtend 6) + ((BitVec.ofBool b10 |>.zeroExtend 6) + ((BitVec.ofBool b20 |>.zeroExtend 6) + ((BitVec.ofBool b23 |>.zeroExtend 6) + ((BitVec.ofBool b33 |>.zeroExtend 6) + ((BitVec.ofBool b36 |>.zeroExtend 6) + (BitVec.ofBool b46 |>.zeroExtend 6))))))) ≤ 4))
    (_h110 : (((BitVec.ofBool b1 |>.zeroExtend 6) + ((BitVec.ofBool b11 |>.zeroExtend 6) + ((BitVec.ofBool b14 |>.zeroExtend 6) + ((BitVec.ofBool b24 |>.zeroExtend 6) + ((BitVec.ofBool b34 |>.zeroExtend 6) + ((BitVec.ofBool b37 |>.zeroExtend 6) + (BitVec.ofBool b47 |>.zeroExtend 6))))))) ≤ 4))
    (_h111 : (((BitVec.ofBool b2 |>.zeroExtend 6) + ((BitVec.ofBool b12 |>.zeroExtend 6) + ((BitVec.ofBool b15 |>.zeroExtend 6) + ((BitVec.ofBool b25 |>.zeroExtend 6) + ((BitVec.ofBool b28 |>.zeroExtend 6) + ((BitVec.ofBool b38 |>.zeroExtend 6) + (BitVec.ofBool b48 |>.zeroExtend 6))))))) ≤ 4))
    (_h112 : (((BitVec.ofBool b3 |>.zeroExtend 6) + ((BitVec.ofBool b13 |>.zeroExtend 6) + ((BitVec.ofBool b16 |>.zeroExtend 6) + ((BitVec.ofBool b26 |>.zeroExtend 6) + ((BitVec.ofBool b29 |>.zeroExtend 6) + ((BitVec.ofBool b39 |>.zeroExtend 6) + (BitVec.ofBool b42 |>.zeroExtend 6))))))) ≤ 4))
    (_h113 : (((BitVec.ofBool b4 |>.zeroExtend 6) + ((BitVec.ofBool b7 |>.zeroExtend 6) + ((BitVec.ofBool b17 |>.zeroExtend 6) + ((BitVec.ofBool b27 |>.zeroExtend 6) + ((BitVec.ofBool b30 |>.zeroExtend 6) + ((BitVec.ofBool b40 |>.zeroExtend 6) + (BitVec.ofBool b43 |>.zeroExtend 6))))))) ≤ 4))
    (_h114 : (((BitVec.ofBool b5 |>.zeroExtend 6) + ((BitVec.ofBool b8 |>.zeroExtend 6) + ((BitVec.ofBool b18 |>.zeroExtend 6) + ((BitVec.ofBool b21 |>.zeroExtend 6) + ((BitVec.ofBool b31 |>.zeroExtend 6) + ((BitVec.ofBool b41 |>.zeroExtend 6) + (BitVec.ofBool b44 |>.zeroExtend 6))))))) ≤ 4))
    (_h115 : (((BitVec.ofBool b6 |>.zeroExtend 6) + ((BitVec.ofBool b9 |>.zeroExtend 6) + ((BitVec.ofBool b19 |>.zeroExtend 6) + ((BitVec.ofBool b22 |>.zeroExtend 6) + ((BitVec.ofBool b32 |>.zeroExtend 6) + ((BitVec.ofBool b35 |>.zeroExtend 6) + (BitVec.ofBool b45 |>.zeroExtend 6))))))) ≤ 4))
    (_h116 : (((BitVec.ofBool b0 |>.zeroExtend 6) + ((BitVec.ofBool b9 |>.zeroExtend 6) + ((BitVec.ofBool b18 |>.zeroExtend 6) + ((BitVec.ofBool b27 |>.zeroExtend 6) + ((BitVec.ofBool b29 |>.zeroExtend 6) + ((BitVec.ofBool b38 |>.zeroExtend 6) + (BitVec.ofBool b47 |>.zeroExtend 6))))))) ≤ 4))
    (_h117 : (((BitVec.ofBool b1 |>.zeroExtend 6) + ((BitVec.ofBool b10 |>.zeroExtend 6) + ((BitVec.ofBool b19 |>.zeroExtend 6) + ((BitVec.ofBool b21 |>.zeroExtend 6) + ((BitVec.ofBool b30 |>.zeroExtend 6) + ((BitVec.ofBool b39 |>.zeroExtend 6) + (BitVec.ofBool b48 |>.zeroExtend 6))))))) ≤ 4))
    (_h118 : (((BitVec.ofBool b2 |>.zeroExtend 6) + ((BitVec.ofBool b11 |>.zeroExtend 6) + ((BitVec.ofBool b20 |>.zeroExtend 6) + ((BitVec.ofBool b22 |>.zeroExtend 6) + ((BitVec.ofBool b31 |>.zeroExtend 6) + ((BitVec.ofBool b40 |>.zeroExtend 6) + (BitVec.ofBool b42 |>.zeroExtend 6))))))) ≤ 4))
    (_h119 : (((BitVec.ofBool b3 |>.zeroExtend 6) + ((BitVec.ofBool b12 |>.zeroExtend 6) + ((BitVec.ofBool b14 |>.zeroExtend 6) + ((BitVec.ofBool b23 |>.zeroExtend 6) + ((BitVec.ofBool b32 |>.zeroExtend 6) + ((BitVec.ofBool b41 |>.zeroExtend 6) + (BitVec.ofBool b43 |>.zeroExtend 6))))))) ≤ 4))
    (_h120 : (((BitVec.ofBool b4 |>.zeroExtend 6) + ((BitVec.ofBool b13 |>.zeroExtend 6) + ((BitVec.ofBool b15 |>.zeroExtend 6) + ((BitVec.ofBool b24 |>.zeroExtend 6) + ((BitVec.ofBool b33 |>.zeroExtend 6) + ((BitVec.ofBool b35 |>.zeroExtend 6) + (BitVec.ofBool b44 |>.zeroExtend 6))))))) ≤ 4))
    (_h121 : (((BitVec.ofBool b5 |>.zeroExtend 6) + ((BitVec.ofBool b7 |>.zeroExtend 6) + ((BitVec.ofBool b16 |>.zeroExtend 6) + ((BitVec.ofBool b25 |>.zeroExtend 6) + ((BitVec.ofBool b34 |>.zeroExtend 6) + ((BitVec.ofBool b36 |>.zeroExtend 6) + (BitVec.ofBool b45 |>.zeroExtend 6))))))) ≤ 4))
    (_h122 : (((BitVec.ofBool b6 |>.zeroExtend 6) + ((BitVec.ofBool b8 |>.zeroExtend 6) + ((BitVec.ofBool b17 |>.zeroExtend 6) + ((BitVec.ofBool b26 |>.zeroExtend 6) + ((BitVec.ofBool b28 |>.zeroExtend 6) + ((BitVec.ofBool b37 |>.zeroExtend 6) + (BitVec.ofBool b46 |>.zeroExtend 6))))))) ≤ 4))
    (_h123 : (((BitVec.ofBool b0 |>.zeroExtend 6) + ((BitVec.ofBool b8 |>.zeroExtend 6) + ((BitVec.ofBool b16 |>.zeroExtend 6) + ((BitVec.ofBool b24 |>.zeroExtend 6) + ((BitVec.ofBool b32 |>.zeroExtend 6) + ((BitVec.ofBool b40 |>.zeroExtend 6) + (BitVec.ofBool b48 |>.zeroExtend 6))))))) ≤ 4))
    (_h124 : (((BitVec.ofBool b1 |>.zeroExtend 6) + ((BitVec.ofBool b9 |>.zeroExtend 6) + ((BitVec.ofBool b17 |>.zeroExtend 6) + ((BitVec.ofBool b25 |>.zeroExtend 6) + ((BitVec.ofBool b33 |>.zeroExtend 6) + ((BitVec.ofBool b41 |>.zeroExtend 6) + (BitVec.ofBool b42 |>.zeroExtend 6))))))) ≤ 4))
    (_h125 : (((BitVec.ofBool b2 |>.zeroExtend 6) + ((BitVec.ofBool b10 |>.zeroExtend 6) + ((BitVec.ofBool b18 |>.zeroExtend 6) + ((BitVec.ofBool b26 |>.zeroExtend 6) + ((BitVec.ofBool b34 |>.zeroExtend 6) + ((BitVec.ofBool b35 |>.zeroExtend 6) + (BitVec.ofBool b43 |>.zeroExtend 6))))))) ≤ 4))
    (_h126 : (((BitVec.ofBool b3 |>.zeroExtend 6) + ((BitVec.ofBool b11 |>.zeroExtend 6) + ((BitVec.ofBool b19 |>.zeroExtend 6) + ((BitVec.ofBool b27 |>.zeroExtend 6) + ((BitVec.ofBool b28 |>.zeroExtend 6) + ((BitVec.ofBool b36 |>.zeroExtend 6) + (BitVec.ofBool b44 |>.zeroExtend 6))))))) ≤ 4))
    (_h127 : (((BitVec.ofBool b4 |>.zeroExtend 6) + ((BitVec.ofBool b12 |>.zeroExtend 6) + ((BitVec.ofBool b20 |>.zeroExtend 6) + ((BitVec.ofBool b21 |>.zeroExtend 6) + ((BitVec.ofBool b29 |>.zeroExtend 6) + ((BitVec.ofBool b37 |>.zeroExtend 6) + (BitVec.ofBool b45 |>.zeroExtend 6))))))) ≤ 4))
    (_h128 : (((BitVec.ofBool b5 |>.zeroExtend 6) + ((BitVec.ofBool b13 |>.zeroExtend 6) + ((BitVec.ofBool b14 |>.zeroExtend 6) + ((BitVec.ofBool b22 |>.zeroExtend 6) + ((BitVec.ofBool b30 |>.zeroExtend 6) + ((BitVec.ofBool b38 |>.zeroExtend 6) + (BitVec.ofBool b46 |>.zeroExtend 6))))))) ≤ 4))
    (_h129 : (((BitVec.ofBool b6 |>.zeroExtend 6) + ((BitVec.ofBool b7 |>.zeroExtend 6) + ((BitVec.ofBool b15 |>.zeroExtend 6) + ((BitVec.ofBool b23 |>.zeroExtend 6) + ((BitVec.ofBool b31 |>.zeroExtend 6) + ((BitVec.ofBool b39 |>.zeroExtend 6) + (BitVec.ofBool b47 |>.zeroExtend 6))))))) ≤ 4))
    (_h130 : (20 ≤ (((BitVec.ofBool b0 |>.zeroExtend 6) + ((BitVec.ofBool b7 |>.zeroExtend 6) + ((BitVec.ofBool b14 |>.zeroExtend 6) + ((BitVec.ofBool b21 |>.zeroExtend 6) + ((BitVec.ofBool b28 |>.zeroExtend 6) + ((BitVec.ofBool b35 |>.zeroExtend 6) + (BitVec.ofBool b42 |>.zeroExtend 6))))))) + (((BitVec.ofBool b1 |>.zeroExtend 6) + ((BitVec.ofBool b8 |>.zeroExtend 6) + ((BitVec.ofBool b15 |>.zeroExtend 6) + ((BitVec.ofBool b22 |>.zeroExtend 6) + ((BitVec.ofBool b29 |>.zeroExtend 6) + ((BitVec.ofBool b36 |>.zeroExtend 6) + (BitVec.ofBool b43 |>.zeroExtend 6))))))) + (((BitVec.ofBool b2 |>.zeroExtend 6) + ((BitVec.ofBool b9 |>.zeroExtend 6) + ((BitVec.ofBool b16 |>.zeroExtend 6) + ((BitVec.ofBool b23 |>.zeroExtend 6) + ((BitVec.ofBool b30 |>.zeroExtend 6) + ((BitVec.ofBool b37 |>.zeroExtend 6) + (BitVec.ofBool b44 |>.zeroExtend 6))))))) + (((BitVec.ofBool b3 |>.zeroExtend 6) + ((BitVec.ofBool b10 |>.zeroExtend 6) + ((BitVec.ofBool b17 |>.zeroExtend 6) + ((BitVec.ofBool b24 |>.zeroExtend 6) + ((BitVec.ofBool b31 |>.zeroExtend 6) + ((BitVec.ofBool b38 |>.zeroExtend 6) + (BitVec.ofBool b45 |>.zeroExtend 6))))))) + (((BitVec.ofBool b4 |>.zeroExtend 6) + ((BitVec.ofBool b11 |>.zeroExtend 6) + ((BitVec.ofBool b18 |>.zeroExtend 6) + ((BitVec.ofBool b25 |>.zeroExtend 6) + ((BitVec.ofBool b32 |>.zeroExtend 6) + ((BitVec.ofBool b39 |>.zeroExtend 6) + (BitVec.ofBool b46 |>.zeroExtend 6))))))) + (((BitVec.ofBool b5 |>.zeroExtend 6) + ((BitVec.ofBool b12 |>.zeroExtend 6) + ((BitVec.ofBool b19 |>.zeroExtend 6) + ((BitVec.ofBool b26 |>.zeroExtend 6) + ((BitVec.ofBool b33 |>.zeroExtend 6) + ((BitVec.ofBool b40 |>.zeroExtend 6) + (BitVec.ofBool b47 |>.zeroExtend 6))))))) + ((BitVec.ofBool b6 |>.zeroExtend 6) + ((BitVec.ofBool b13 |>.zeroExtend 6) + ((BitVec.ofBool b20 |>.zeroExtend 6) + ((BitVec.ofBool b27 |>.zeroExtend 6) + ((BitVec.ofBool b34 |>.zeroExtend 6) + ((BitVec.ofBool b41 |>.zeroExtend 6) + (BitVec.ofBool b48 |>.zeroExtend 6))))))))))))))) : False := by
  let f : Nat → Bool := fun | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 | 5 => b5 | 6 => b6 | 7 => b7 | 8 => b8 | 9 => b9 | 10 => b10 | 11 => b11 | 12 => b12 | 13 => b13 | 14 => b14 | 15 => b15 | 16 => b16 | 17 => b17 | 18 => b18 | 19 => b19 | 20 => b20 | 21 => b21 | 22 => b22 | 23 => b23 | 24 => b24 | 25 => b25 | 26 => b26 | 27 => b27 | 28 => b28 | 29 => b29 | 30 => b30 | 31 => b31 | 32 => b32 | 33 => b33 | 34 => b34 | 35 => b35 | 36 => b36 | 37 => b37 | 38 => b38 | 39 => b39 | 40 => b40 | 41 => b41 | 42 => b42 | 43 => b43 | 44 => b44 | 45 => b45 | 46 => b46 | 47 => b47 | 48 => b48 | _ => false
  have hpairs : GridCert.allPairs.all (fun p => !(f p.1 && f p.2)) = true := by
    have hp0 : (!(f 1 && f 6)) = true := _h5
    have hp1 : (!(f 2 && f 5)) = true := _h6
    have hp2 : (!(f 3 && f 4)) = true := _h7
    have hp3 : (!(f 7 && f 42)) = true := _h8
    have hp4 : (!(f 8 && f 48)) = true := _h9
    have hp5 : (!(f 9 && f 47)) = true := _h10
    have hp6 : (!(f 10 && f 46)) = true := _h11
    have hp7 : (!(f 11 && f 45)) = true := _h12
    have hp8 : (!(f 12 && f 44)) = true := _h13
    have hp9 : (!(f 13 && f 43)) = true := _h14
    have hp10 : (!(f 14 && f 35)) = true := _h15
    have hp11 : (!(f 15 && f 41)) = true := _h16
    have hp12 : (!(f 16 && f 40)) = true := _h17
    have hp13 : (!(f 17 && f 39)) = true := _h18
    have hp14 : (!(f 18 && f 38)) = true := _h19
    have hp15 : (!(f 19 && f 37)) = true := _h20
    have hp16 : (!(f 20 && f 36)) = true := _h21
    have hp17 : (!(f 21 && f 28)) = true := _h22
    have hp18 : (!(f 22 && f 34)) = true := _h23
    have hp19 : (!(f 23 && f 33)) = true := _h24
    have hp20 : (!(f 24 && f 32)) = true := _h25
    have hp21 : (!(f 25 && f 31)) = true := _h26
    have hp22 : (!(f 26 && f 30)) = true := _h27
    have hp23 : (!(f 27 && f 29)) = true := _h28
    have hp24 : (!(f 3 && f 6)) = true := _h29
    have hp25 : (!(f 4 && f 5)) = true := _h30
    have hp26 : (!(f 7 && f 44)) = true := _h31
    have hp27 : (!(f 8 && f 43)) = true := _h32
    have hp28 : (!(f 9 && f 42)) = true := _h33
    have hp29 : (!(f 10 && f 48)) = true := _h34
    have hp30 : (!(f 11 && f 47)) = true := _h35
    have hp31 : (!(f 12 && f 46)) = true := _h36
    have hp32 : (!(f 13 && f 45)) = true := _h37
    have hp33 : (!(f 14 && f 37)) = true := _h38
    have hp34 : (!(f 15 && f 36)) = true := _h39
    have hp35 : (!(f 16 && f 35)) = true := _h40
    have hp36 : (!(f 17 && f 41)) = true := _h41
    have hp37 : (!(f 18 && f 40)) = true := _h42
    have hp38 : (!(f 19 && f 39)) = true := _h43
    have hp39 : (!(f 20 && f 38)) = true := _h44
    have hp40 : (!(f 21 && f 30)) = true := _h45
    have hp41 : (!(f 22 && f 29)) = true := _h46
    have hp42 : (!(f 23 && f 28)) = true := _h47
    have hp43 : (!(f 24 && f 34)) = true := _h48
    have hp44 : (!(f 25 && f 33)) = true := _h49
    have hp45 : (!(f 26 && f 32)) = true := _h50
    have hp46 : (!(f 27 && f 31)) = true := _h51
    have hp47 : (!(f 2 && f 19)) = true := _h52
    have hp48 : (!(f 3 && f 18)) = true := _h53
    have hp49 : (!(f 4 && f 17)) = true := _h54
    have hp50 : (!(f 5 && f 16)) = true := _h55
    have hp51 : (!(f 6 && f 15)) = true := _h56
    have hp52 : (!(f 8 && f 13)) = true := _h57
    have hp53 : (!(f 9 && f 12)) = true := _h58
    have hp54 : (!(f 10 && f 11)) = true := _h59
    have hp55 : (!(f 21 && f 42)) = true := _h60
    have hp56 : (!(f 22 && f 48)) = true := _h61
    have hp57 : (!(f 23 && f 47)) = true := _h62
    have hp58 : (!(f 24 && f 46)) = true := _h63
    have hp59 : (!(f 25 && f 45)) = true := _h64
    have hp60 : (!(f 26 && f 44)) = true := _h65
    have hp61 : (!(f 27 && f 43)) = true := _h66
    have hp62 : (!(f 28 && f 35)) = true := _h67
    have hp63 : (!(f 29 && f 41)) = true := _h68
    have hp64 : (!(f 30 && f 40)) = true := _h69
    have hp65 : (!(f 31 && f 39)) = true := _h70
    have hp66 : (!(f 32 && f 38)) = true := _h71
    have hp67 : (!(f 33 && f 37)) = true := _h72
    have hp68 : (!(f 34 && f 36)) = true := _h73
    simp only [GridCert.allPairs, List.all_cons, List.all_nil, Bool.and_true]
    simp only [hp0, hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8, hp9, hp10, hp11, hp12, hp13, hp14, hp15, hp16, hp17, hp18, hp19, hp20, hp21, hp22, hp23, hp24, hp25, hp26, hp27, hp28, hp29, hp30, hp31, hp32, hp33, hp34, hp35, hp36, hp37, hp38, hp39, hp40, hp41, hp42, hp43, hp44, hp45, hp46, hp47, hp48, hp49, hp50, hp51, hp52, hp53, hp54, hp55, hp56, hp57, hp58, hp59, hp60, hp61, hp62, hp63, hp64, hp65, hp66, hp67, hp68, Bool.and_true]
  have hV : GridCert.Valid f := {
    adj_ok := fun v hv u hu hfv => by
      have hmem := GridCert.pairEdge_mem (GridCert.adjList_pairEdge v hv u hu)
      rcases hmem with h1 | h2
      · have hok := List.all_eq_true.mp hpairs (v, u) h1
        simp only [hfv, Bool.true_and, Bool.not_eq_true'] at hok
        exact hok
      · have hok := List.all_eq_true.mp hpairs (u, v) h2
        simp only [hfv, Bool.and_true, Bool.not_eq_true'] at hok
        exact hok
    core_ok := fun c hc => by
      match c, hc with
      | 0, _ => simpa only [GridCert.corePts, ↓reduceIte, GridCert.popList, Nat.add_zero, f] using GridCert.core17_lt _h0
      | 1, _ => simpa only [GridCert.corePts, Nat.one_ne_zero, ↓reduceIte, GridCert.popList, Nat.add_zero, f] using GridCert.core17_lt _h1
      | _ + 2, hc => omega
    line_ok := fun L hL =>
      match L, hL with
  | 0, _ => by
      unfold GridCert.popLine
      rw [GridCert.linePts_0]
      simpa only [GridCert.popList, Nat.add_zero, f] using GridCert.bv7_le _h74
  | 1, _ => by
      unfold GridCert.popLine
      rw [GridCert.linePts_1]
      simpa only [GridCert.popList, Nat.add_zero, f] using GridCert.bv7_le _h75
  | 2, _ => by
      unfold GridCert.popLine
      rw [GridCert.linePts_2]
      simpa only [GridCert.popList, Nat.add_zero, f] using GridCert.bv7_le _h76
  | 3, _ => by
      unfold GridCert.popLine
      rw [GridCert.linePts_3]
      simpa only [GridCert.popList, Nat.add_zero, f] using GridCert.bv7_le _h77
  | 4, _ => by
      unfold GridCert.popLine
      rw [GridCert.linePts_4]
      simpa only [GridCert.popList, Nat.add_zero, f] using GridCert.bv7_le _h78
  | 5, _ => by
      unfold GridCert.popLine
      rw [GridCert.linePts_5]
      simpa only [GridCert.popList, Nat.add_zero, f] using GridCert.bv7_le _h79
  | 6, _ => by
      unfold GridCert.popLine
      rw [GridCert.linePts_6]
      simpa only [GridCert.popList, Nat.add_zero, f] using GridCert.bv7_le _h80
  | 7, _ => by
      unfold GridCert.popLine
      rw [GridCert.linePts_7]
      simpa only [GridCert.popList, Nat.add_zero, f] using GridCert.bv7_le _h81
  | 8, _ => by
      unfold GridCert.popLine
      rw [GridCert.linePts_8]
      simpa only [GridCert.popList, Nat.add_zero, f] using GridCert.bv7_le _h82
  | 9, _ => by
      unfold GridCert.popLine
      rw [GridCert.linePts_9]
      simpa only [GridCert.popList, Nat.add_zero, f] using GridCert.bv7_le _h83
  | 10, _ => by
      unfold GridCert.popLine
      rw [GridCert.linePts_10]
      simpa only [GridCert.popList, Nat.add_zero, f] using GridCert.bv7_le _h84
  | 11, _ => by
      unfold GridCert.popLine
      rw [GridCert.linePts_11]
      simpa only [GridCert.popList, Nat.add_zero, f] using GridCert.bv7_le _h85
  | 12, _ => by
      unfold GridCert.popLine
      rw [GridCert.linePts_12]
      simpa only [GridCert.popList, Nat.add_zero, f] using GridCert.bv7_le _h86
  | 13, _ => by
      unfold GridCert.popLine
      rw [GridCert.linePts_13]
      simpa only [GridCert.popList, Nat.add_zero, f] using GridCert.bv7_le _h87
  | 14, _ => by
      unfold GridCert.popLine
      rw [GridCert.linePts_14]
      simpa only [GridCert.popList, Nat.add_zero, f] using GridCert.bv7_le _h88
  | 15, _ => by
      unfold GridCert.popLine
      rw [GridCert.linePts_15]
      simpa only [GridCert.popList, Nat.add_zero, f] using GridCert.bv7_le _h89
  | 16, _ => by
      unfold GridCert.popLine
      rw [GridCert.linePts_16]
      simpa only [GridCert.popList, Nat.add_zero, f] using GridCert.bv7_le _h90
  | 17, _ => by
      unfold GridCert.popLine
      rw [GridCert.linePts_17]
      simpa only [GridCert.popList, Nat.add_zero, f] using GridCert.bv7_le _h91
  | 18, _ => by
      unfold GridCert.popLine
      rw [GridCert.linePts_18]
      simpa only [GridCert.popList, Nat.add_zero, f] using GridCert.bv7_le _h92
  | 19, _ => by
      unfold GridCert.popLine
      rw [GridCert.linePts_19]
      simpa only [GridCert.popList, Nat.add_zero, f] using GridCert.bv7_le _h93
  | 20, _ => by
      unfold GridCert.popLine
      rw [GridCert.linePts_20]
      simpa only [GridCert.popList, Nat.add_zero, f] using GridCert.bv7_le _h94
  | 21, _ => by
      unfold GridCert.popLine
      rw [GridCert.linePts_21]
      simpa only [GridCert.popList, Nat.add_zero, f] using GridCert.bv7_le _h95
  | 22, _ => by
      unfold GridCert.popLine
      rw [GridCert.linePts_22]
      simpa only [GridCert.popList, Nat.add_zero, f] using GridCert.bv7_le _h96
  | 23, _ => by
      unfold GridCert.popLine
      rw [GridCert.linePts_23]
      simpa only [GridCert.popList, Nat.add_zero, f] using GridCert.bv7_le _h97
  | 24, _ => by
      unfold GridCert.popLine
      rw [GridCert.linePts_24]
      simpa only [GridCert.popList, Nat.add_zero, f] using GridCert.bv7_le _h98
  | 25, _ => by
      unfold GridCert.popLine
      rw [GridCert.linePts_25]
      simpa only [GridCert.popList, Nat.add_zero, f] using GridCert.bv7_le _h99
  | 26, _ => by
      unfold GridCert.popLine
      rw [GridCert.linePts_26]
      simpa only [GridCert.popList, Nat.add_zero, f] using GridCert.bv7_le _h100
  | 27, _ => by
      unfold GridCert.popLine
      rw [GridCert.linePts_27]
      simpa only [GridCert.popList, Nat.add_zero, f] using GridCert.bv7_le _h101
  | 28, _ => by
      unfold GridCert.popLine
      rw [GridCert.linePts_28]
      simpa only [GridCert.popList, Nat.add_zero, f] using GridCert.bv7_le _h102
  | 29, _ => by
      unfold GridCert.popLine
      rw [GridCert.linePts_29]
      simpa only [GridCert.popList, Nat.add_zero, f] using GridCert.bv7_le _h103
  | 30, _ => by
      unfold GridCert.popLine
      rw [GridCert.linePts_30]
      simpa only [GridCert.popList, Nat.add_zero, f] using GridCert.bv7_le _h104
  | 31, _ => by
      unfold GridCert.popLine
      rw [GridCert.linePts_31]
      simpa only [GridCert.popList, Nat.add_zero, f] using GridCert.bv7_le _h105
  | 32, _ => by
      unfold GridCert.popLine
      rw [GridCert.linePts_32]
      simpa only [GridCert.popList, Nat.add_zero, f] using GridCert.bv7_le _h106
  | 33, _ => by
      unfold GridCert.popLine
      rw [GridCert.linePts_33]
      simpa only [GridCert.popList, Nat.add_zero, f] using GridCert.bv7_le _h107
  | 34, _ => by
      unfold GridCert.popLine
      rw [GridCert.linePts_34]
      simpa only [GridCert.popList, Nat.add_zero, f] using GridCert.bv7_le _h108
  | 35, _ => by
      unfold GridCert.popLine
      rw [GridCert.linePts_35]
      simpa only [GridCert.popList, Nat.add_zero, f] using GridCert.bv7_le _h109
  | 36, _ => by
      unfold GridCert.popLine
      rw [GridCert.linePts_36]
      simpa only [GridCert.popList, Nat.add_zero, f] using GridCert.bv7_le _h110
  | 37, _ => by
      unfold GridCert.popLine
      rw [GridCert.linePts_37]
      simpa only [GridCert.popList, Nat.add_zero, f] using GridCert.bv7_le _h111
  | 38, _ => by
      unfold GridCert.popLine
      rw [GridCert.linePts_38]
      simpa only [GridCert.popList, Nat.add_zero, f] using GridCert.bv7_le _h112
  | 39, _ => by
      unfold GridCert.popLine
      rw [GridCert.linePts_39]
      simpa only [GridCert.popList, Nat.add_zero, f] using GridCert.bv7_le _h113
  | 40, _ => by
      unfold GridCert.popLine
      rw [GridCert.linePts_40]
      simpa only [GridCert.popList, Nat.add_zero, f] using GridCert.bv7_le _h114
  | 41, _ => by
      unfold GridCert.popLine
      rw [GridCert.linePts_41]
      simpa only [GridCert.popList, Nat.add_zero, f] using GridCert.bv7_le _h115
  | 42, _ => by
      unfold GridCert.popLine
      rw [GridCert.linePts_42]
      simpa only [GridCert.popList, Nat.add_zero, f] using GridCert.bv7_le _h116
  | 43, _ => by
      unfold GridCert.popLine
      rw [GridCert.linePts_43]
      simpa only [GridCert.popList, Nat.add_zero, f] using GridCert.bv7_le _h117
  | 44, _ => by
      unfold GridCert.popLine
      rw [GridCert.linePts_44]
      simpa only [GridCert.popList, Nat.add_zero, f] using GridCert.bv7_le _h118
  | 45, _ => by
      unfold GridCert.popLine
      rw [GridCert.linePts_45]
      simpa only [GridCert.popList, Nat.add_zero, f] using GridCert.bv7_le _h119
  | 46, _ => by
      unfold GridCert.popLine
      rw [GridCert.linePts_46]
      simpa only [GridCert.popList, Nat.add_zero, f] using GridCert.bv7_le _h120
  | 47, _ => by
      unfold GridCert.popLine
      rw [GridCert.linePts_47]
      simpa only [GridCert.popList, Nat.add_zero, f] using GridCert.bv7_le _h121
  | 48, _ => by
      unfold GridCert.popLine
      rw [GridCert.linePts_48]
      simpa only [GridCert.popList, Nat.add_zero, f] using GridCert.bv7_le _h122
  | 49, _ => by
      unfold GridCert.popLine
      rw [GridCert.linePts_49]
      simpa only [GridCert.popList, Nat.add_zero, f] using GridCert.bv7_le _h123
  | 50, _ => by
      unfold GridCert.popLine
      rw [GridCert.linePts_50]
      simpa only [GridCert.popList, Nat.add_zero, f] using GridCert.bv7_le _h124
  | 51, _ => by
      unfold GridCert.popLine
      rw [GridCert.linePts_51]
      simpa only [GridCert.popList, Nat.add_zero, f] using GridCert.bv7_le _h125
  | 52, _ => by
      unfold GridCert.popLine
      rw [GridCert.linePts_52]
      simpa only [GridCert.popList, Nat.add_zero, f] using GridCert.bv7_le _h126
  | 53, _ => by
      unfold GridCert.popLine
      rw [GridCert.linePts_53]
      simpa only [GridCert.popList, Nat.add_zero, f] using GridCert.bv7_le _h127
  | 54, _ => by
      unfold GridCert.popLine
      rw [GridCert.linePts_54]
      simpa only [GridCert.popList, Nat.add_zero, f] using GridCert.bv7_le _h128
  | 55, _ => by
      unfold GridCert.popLine
      rw [GridCert.linePts_55]
      simpa only [GridCert.popList, Nat.add_zero, f] using GridCert.bv7_le _h129
  | _ + 56, hL => by omega
    cls_ok := fun cls hcls => by
      rw [GridCert.popCls_eq_col f cls hcls]
      have htot := GridCert.bv7sum_ge
        (by rw [GridCert.bv7_toNat]; have := GridCert.b2n_le_one b0; have := GridCert.b2n_le_one b7; have := GridCert.b2n_le_one b14; have := GridCert.b2n_le_one b21; have := GridCert.b2n_le_one b28; have := GridCert.b2n_le_one b35; have := GridCert.b2n_le_one b42; omega)
        (by rw [GridCert.bv7_toNat]; have := GridCert.b2n_le_one b1; have := GridCert.b2n_le_one b8; have := GridCert.b2n_le_one b15; have := GridCert.b2n_le_one b22; have := GridCert.b2n_le_one b29; have := GridCert.b2n_le_one b36; have := GridCert.b2n_le_one b43; omega)
        (by rw [GridCert.bv7_toNat]; have := GridCert.b2n_le_one b2; have := GridCert.b2n_le_one b9; have := GridCert.b2n_le_one b16; have := GridCert.b2n_le_one b23; have := GridCert.b2n_le_one b30; have := GridCert.b2n_le_one b37; have := GridCert.b2n_le_one b44; omega)
        (by rw [GridCert.bv7_toNat]; have := GridCert.b2n_le_one b3; have := GridCert.b2n_le_one b10; have := GridCert.b2n_le_one b17; have := GridCert.b2n_le_one b24; have := GridCert.b2n_le_one b31; have := GridCert.b2n_le_one b38; have := GridCert.b2n_le_one b45; omega)
        (by rw [GridCert.bv7_toNat]; have := GridCert.b2n_le_one b4; have := GridCert.b2n_le_one b11; have := GridCert.b2n_le_one b18; have := GridCert.b2n_le_one b25; have := GridCert.b2n_le_one b32; have := GridCert.b2n_le_one b39; have := GridCert.b2n_le_one b46; omega)
        (by rw [GridCert.bv7_toNat]; have := GridCert.b2n_le_one b5; have := GridCert.b2n_le_one b12; have := GridCert.b2n_le_one b19; have := GridCert.b2n_le_one b26; have := GridCert.b2n_le_one b33; have := GridCert.b2n_le_one b40; have := GridCert.b2n_le_one b47; omega)
        (by rw [GridCert.bv7_toNat]; have := GridCert.b2n_le_one b6; have := GridCert.b2n_le_one b13; have := GridCert.b2n_le_one b20; have := GridCert.b2n_le_one b27; have := GridCert.b2n_le_one b34; have := GridCert.b2n_le_one b41; have := GridCert.b2n_le_one b48; omega)
        _h130
      simp only [GridCert.bv7_toNat] at htot
      change GridCert.popLine f 7 + GridCert.popLine f 8 + GridCert.popLine f 9 +
        GridCert.popLine f 10 + GridCert.popLine f 11 + GridCert.popLine f 12 + GridCert.popLine f 13 ≥ 20
      unfold GridCert.popLine
      simp only [GridCert.linePts_7, GridCert.linePts_8, GridCert.linePts_9, GridCert.linePts_10,
        GridCert.linePts_11, GridCert.linePts_12, GridCert.linePts_13, GridCert.popList, Nat.add_zero, f]
      omega
  }
  exact GridCert.refutation f hV _h2 _h3 _h4

end R7

#print axioms R7.grid_unsat
