module
public import Radix
@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 12000000
namespace Radix

def G10 : List Nat := [1,2,3,4,5,6,7,8,9]
theorem alphabet10 : Base 10 11 G10 := baseSound (by decide) (by decide +kernel)
theorem exponents10 : 11^109 < 9^119 ∧ 9^12 < 11^11 := by decide +kernel

private theorem row10_9 (n u : Nat) (lo : 9 ≤ n) (hi : u ≤ 10) :
    Small 10 119 109 12 11 n u :=
  block (l := 9) (h := 10) (A := [0,1,2,3,4,5,6,7,8])
    (by decide) (by decide +kernel) (by decide) (by decide) lo hi

private theorem row10_10 (n u : Nat) (lo : 10 ≤ n) (hi : u ≤ 11) :
    Small 10 119 109 12 11 n u :=
  block (l := 10) (h := 11) (A := [1,2,3,4,5,6,7,8,9])
    (by decide) (by decide +kernel) (by decide) (by decide) lo hi

private theorem row10_11 (n u : Nat) (lo : 11 ≤ n) (hi : u ≤ 12) :
    Small 10 119 109 12 11 n u :=
  block (l := 11) (h := 12) (A := [0,2,3,4,5,6,7,8,9,10])
    (by decide) (by decide +kernel) (by decide) (by decide) lo hi

private theorem row10_12 (n u : Nat) (lo : 12 ≤ n) (hi : u ≤ 13) :
    Small 10 119 109 12 11 n u :=
  block (l := 12) (h := 13) (A := [0,1,3,4,5,6,7,8,9,10,11])
    (by decide) (by decide +kernel) (by decide) (by decide) lo hi

private theorem row10_13 (n u : Nat) (lo : 13 ≤ n) (hi : u ≤ 14) :
    Small 10 119 109 12 11 n u :=
  block (l := 13) (h := 14) (A := [0,1,2,4,5,6,7,8,9,10,11,12])
    (by decide) (by decide +kernel) (by decide) (by decide) lo hi

private theorem row10_14 (n u : Nat) (lo : 14 ≤ n) (hi : u ≤ 15) :
    Small 10 119 109 12 11 n u :=
  block (l := 14) (h := 15) (A := [0,1,2,3,5,6,7,8,9,10,11,12,13])
    (by decide) (by decide +kernel) (by decide) (by decide) lo hi

private theorem row10_15 (n u : Nat) (lo : 15 ≤ n) (hi : u ≤ 16) :
    Small 10 119 109 12 11 n u :=
  block (l := 15) (h := 16) (A := [0,1,2,3,4,6,7,8,9,10,11,12,13,14])
    (by decide) (by decide +kernel) (by decide) (by decide) lo hi

private theorem row10_16 (n u : Nat) (lo : 16 ≤ n) (hi : u ≤ 17) :
    Small 10 119 109 12 11 n u :=
  block (l := 16) (h := 17) (A := [0,1,2,3,4,5,7,8,9,10,11,12,13,14,15])
    (by decide) (by decide +kernel) (by decide) (by decide) lo hi

private theorem row10_17 (n u : Nat) (lo : 17 ≤ n) (hi : u ≤ 19) :
    Small 10 119 109 12 11 n u :=
  block (l := 17) (h := 19) (A := [0,1,2,3,4,5,6,8,9,10,11,12,13,14,15,16])
    (by decide) (by decide +kernel) (by decide) (by decide) lo hi

private theorem row10_19 (n u : Nat) (lo : 19 ≤ n) (hi : u ≤ 21) :
    Small 10 119 109 12 11 n u :=
  block (l := 19) (h := 21) (A := [1,2,3,4,5,6,7,8,10,11,12,13,14,15,16,17,18])
    (by decide) (by decide +kernel) (by decide) (by decide) lo hi

private theorem row10_21 (n u : Nat) (lo : 21 ≤ n) (hi : u ≤ 23) :
    Small 10 119 109 12 11 n u :=
  block (l := 21) (h := 23) (A := [0,1,3,4,5,6,7,8,9,10,12,13,14,15,16,17,18,19,20])
    (by decide) (by decide +kernel) (by decide) (by decide) lo hi

private theorem row10_23 (n u : Nat) (lo : 23 ≤ n) (hi : u ≤ 25) :
    Small 10 119 109 12 11 n u :=
  block (l := 23) (h := 25) (A := [0,1,2,3,5,6,7,8,9,10,11,12,14,15,16,17,18,19,20,21,22])
    (by decide) (by decide +kernel) (by decide) (by decide) lo hi

private theorem row10_25 (n u : Nat) (lo : 25 ≤ n) (hi : u ≤ 26) :
    Small 10 119 109 12 11 n u :=
  block (l := 25) (h := 26) (A := [0,1,2,3,4,6,7,8,9,10,11,12,13,15,16,17,18,19,20,21,22,23])
    (by decide) (by decide +kernel) (by decide) (by decide) lo hi

private theorem row10_26 (n u : Nat) (lo : 26 ≤ n) (hi : u ≤ 28) :
    Small 10 119 109 12 11 n u :=
  block (l := 26) (h := 28) (A := [0,2,3,4,5,6,7,8,9,10,12,13,14,15,17,18,19,20,21,22,23,24,25])
    (by decide) (by decide +kernel) (by decide) (by decide) lo hi

private theorem row10_28 (n u : Nat) (lo : 28 ≤ n) (hi : u ≤ 30) :
    Small 10 119 109 12 11 n u :=
  block (l := 28) (h := 30) (A := [0,1,2,3,4,5,6,7,8,10,11,12,13,15,16,17,18,19,20,21,22,23,25,26,27])
    (by decide) (by decide +kernel) (by decide) (by decide) lo hi

private theorem row10_30 (n u : Nat) (lo : 30 ≤ n) (hi : u ≤ 32) :
    Small 10 119 109 12 11 n u :=
  block (l := 30) (h := 32) (A := [0,2,3,4,5,6,7,8,9,10,12,13,14,15,16,17,19,21,22,23,24,25,26,27,28,29])
    (by decide) (by decide +kernel) (by decide) (by decide) lo hi

private theorem row10_32 (n u : Nat) (lo : 32 ≤ n) (hi : u ≤ 34) :
    Small 10 119 109 12 11 n u :=
  block (l := 32) (h := 34) (A := [1,2,4,5,6,7,8,9,10,11,12,14,15,16,17,18,19,21,23,24,25,26,27,28,29,30,31])
    (by decide) (by decide +kernel) (by decide) (by decide) lo hi

private theorem row10_34 (n u : Nat) (lo : 34 ≤ n) (hi : u ≤ 36) :
    Small 10 119 109 12 11 n u :=
  block (l := 34) (h := 36) (A := [0,1,3,4,6,7,8,9,10,11,12,13,14,16,17,18,19,20,21,23,25,26,27,28,29,30,31,32,33])
    (by decide) (by decide +kernel) (by decide) (by decide) lo hi

private theorem row10_36 (n u : Nat) (lo : 36 ≤ n) (hi : u ≤ 39) :
    Small 10 119 109 12 11 n u :=
  block (l := 36) (h := 39) (A := [0,1,2,3,4,5,6,7,9,10,11,12,13,14,15,17,18,20,21,22,23,24,25,26,28,29,30,31,32,33,34,35])
    (by decide) (by decide +kernel) (by decide) (by decide) lo hi

private theorem row10_39 (n u : Nat) (lo : 39 ≤ n) (hi : u ≤ 42) :
    Small 10 119 109 12 11 n u :=
  block (l := 39) (h := 42) (A := [3,4,5,6,7,8,9,10,12,13,14,15,16,17,18,20,21,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38])
    (by decide) (by decide +kernel) (by decide) (by decide) lo hi

private theorem row10_42 (n u : Nat) (lo : 42 ≤ n) (hi : u ≤ 45) :
    Small 10 119 109 12 11 n u :=
  block (l := 42) (h := 45) (A := [0,1,2,6,7,8,9,10,11,12,13,15,16,17,18,19,20,21,23,24,26,27,28,29,30,31,32,34,35,36,37,38,39,40,41])
    (by decide) (by decide +kernel) (by decide) (by decide) lo hi

private theorem row10_45 (n u : Nat) (lo : 45 ≤ n) (hi : u ≤ 50) :
    Small 10 119 109 12 11 n u :=
  block (l := 45) (h := 50) (A := [0,1,2,3,4,5,6,7,9,10,11,12,13,14,15,16,18,19,20,21,23,24,25,26,28,29,30,31,32,33,34,35,36,38,39,40,41,43,44])
    (by decide) (by decide +kernel) (by decide) (by decide) lo hi

private theorem row10_50 (n u : Nat) (lo : 50 ≤ n) (hi : u ≤ 56) :
    Small 10 119 109 12 11 n u :=
  block (l := 50) (h := 56) (A := [1,2,5,6,7,8,9,10,12,13,14,15,16,17,18,19,20,23,24,25,26,27,28,29,30,31,33,34,35,36,37,38,39,40,42,43,44,45,46,47,48,49])
    (by decide) (by decide +kernel) (by decide) (by decide) lo hi

private theorem row10_56 (n u : Nat) (lo : 56 ≤ n) (hi : u ≤ 62) :
    Small 10 119 109 12 11 n u :=
  block (l := 56) (h := 62) (A := [0,2,3,4,5,7,8,11,12,13,14,15,16,18,19,20,21,22,23,24,25,26,29,30,31,32,33,34,35,36,37,39,40,41,42,43,44,45,46,48,49,50,51,52,53,54,55])
    (by decide) (by decide +kernel) (by decide) (by decide) lo hi

private theorem row10_62 (n u : Nat) (lo : 62 ≤ n) (hi : u ≤ 68) :
    Small 10 119 109 12 11 n u :=
  block (l := 62) (h := 68) (A := [0,1,4,5,6,7,8,9,10,11,12,14,18,19,20,21,22,23,25,26,27,28,29,30,31,32,33,35,36,38,39,40,41,42,43,44,45,46,48,49,50,51,52,53,55,56,57,58,59,60,61])
    (by decide) (by decide +kernel) (by decide) (by decide) lo hi

private theorem row10_68 (n u : Nat) (lo : 68 ≤ n) (hi : u ≤ 75) :
    Small 10 119 109 12 11 n u :=
  block (l := 68) (h := 75) (A := [0,1,2,3,5,6,7,8,9,10,11,12,14,15,16,17,18,19,20,23,24,25,26,27,28,31,32,33,34,36,37,38,39,40,41,42,43,45,46,47,48,49,50,51,53,54,56,57,58,59,61,62,64,65,66,67])
    (by decide) (by decide +kernel) (by decide) (by decide) lo hi

private theorem row10_75 (n u : Nat) (lo : 75 ≤ n) (hi : u ≤ 81) :
    Small 10 119 109 12 11 n u :=
  block (l := 75) (h := 81) (A := [1,2,3,4,5,8,9,10,11,13,14,15,16,17,19,20,21,22,23,24,26,27,28,30,31,32,34,35,36,37,39,40,41,42,43,44,45,46,48,49,50,53,54,55,56,57,59,60,61,62,63,64,65,66,67,69,70,72,74])
    (by decide) (by decide +kernel) (by decide) (by decide) lo hi

private theorem row10_81 (n u : Nat) (lo : 81 ≤ n) (hi : u ≤ 89) :
    Small 10 119 109 12 11 n u :=
  block (l := 81) (h := 89) (A := [1,2,3,5,6,7,9,10,11,12,14,15,16,18,19,20,21,23,24,25,26,27,28,29,32,33,34,36,37,38,39,40,41,42,45,46,47,48,49,50,51,52,53,55,56,58,59,60,61,62,64,65,66,67,68,69,70,71,72,75,76,77,78,79,80])
    (by decide) (by decide +kernel) (by decide) (by decide) lo hi

private theorem row10_89 (n u : Nat) (lo : 89 ≤ n) (hi : u ≤ 100) :
    Small 10 119 109 12 11 n u :=
  block (l := 89) (h := 100) (A := [0,1,3,4,5,6,8,9,10,11,14,15,16,18,19,20,21,22,23,24,25,26,28,29,30,31,33,34,35,36,37,38,43,44,45,46,48,49,50,51,52,53,54,55,56,58,59,60,61,64,65,66,68,69,70,71,73,74,75,76,77,78,79,80,81,83,84,85,86,88])
    (by decide) (by decide +kernel) (by decide) (by decide) lo hi

private theorem heads10 (n : Nat) (lo : 9 ≤ n) (hi : n < 99) :
    Small 10 119 109 12 11 n (n+1) := by
  by_cases h9 : n < 10
  · exact row10_9 n _ (by omega) (by omega)
  by_cases h10 : n < 11
  · exact row10_10 n _ (by omega) (by omega)
  by_cases h11 : n < 12
  · exact row10_11 n _ (by omega) (by omega)
  by_cases h12 : n < 13
  · exact row10_12 n _ (by omega) (by omega)
  by_cases h13 : n < 14
  · exact row10_13 n _ (by omega) (by omega)
  by_cases h14 : n < 15
  · exact row10_14 n _ (by omega) (by omega)
  by_cases h15 : n < 16
  · exact row10_15 n _ (by omega) (by omega)
  by_cases h16 : n < 17
  · exact row10_16 n _ (by omega) (by omega)
  by_cases h17 : n < 19
  · exact row10_17 n _ (by omega) (by omega)
  by_cases h19 : n < 21
  · exact row10_19 n _ (by omega) (by omega)
  by_cases h21 : n < 23
  · exact row10_21 n _ (by omega) (by omega)
  by_cases h23 : n < 25
  · exact row10_23 n _ (by omega) (by omega)
  by_cases h25 : n < 26
  · exact row10_25 n _ (by omega) (by omega)
  by_cases h26 : n < 28
  · exact row10_26 n _ (by omega) (by omega)
  by_cases h28 : n < 30
  · exact row10_28 n _ (by omega) (by omega)
  by_cases h30 : n < 32
  · exact row10_30 n _ (by omega) (by omega)
  by_cases h32 : n < 34
  · exact row10_32 n _ (by omega) (by omega)
  by_cases h34 : n < 36
  · exact row10_34 n _ (by omega) (by omega)
  by_cases h36 : n < 39
  · exact row10_36 n _ (by omega) (by omega)
  by_cases h39 : n < 42
  · exact row10_39 n _ (by omega) (by omega)
  by_cases h42 : n < 45
  · exact row10_42 n _ (by omega) (by omega)
  by_cases h45 : n < 50
  · exact row10_45 n _ (by omega) (by omega)
  by_cases h50 : n < 56
  · exact row10_50 n _ (by omega) (by omega)
  by_cases h56 : n < 62
  · exact row10_56 n _ (by omega) (by omega)
  by_cases h62 : n < 68
  · exact row10_62 n _ (by omega) (by omega)
  by_cases h68 : n < 75
  · exact row10_68 n _ (by omega) (by omega)
  by_cases h75 : n < 81
  · exact row10_75 n _ (by omega) (by omega)
  by_cases h81 : n < 89
  · exact row10_81 n _ (by omega) (by omega)
  exact row10_89 n _ (by omega) (by omega)

theorem factor10 (n : Nat) (lo : 9 ≤ n) :
    Factored 10 11 9 119 109 12 11 n n := by
  obtain ⟨A,l,m,t,ha,h4,hl,hlen,hm,hr⟩ :=
    lift (g := 9) (by decide) alphabet10 rfl
      (Nat.le_of_lt exponents10.2) (by decide) heads10 n (by omega)
  exact ⟨A,l,m,t,ha.restrict (Nat.le_refl _) (by omega),h4,hl,hlen,hm,hr⟩

theorem uniform10 (n : Nat) :
    ∃ A : List Nat, Maximal 10 n A ∧ A.length^12 ≤ 9^1*n^11 :=
  all_lengths (k := 10) (r := 12) (s := 11) (by decide) (by decide) (factor10 n)

#print axioms exponents10
#print axioms factor10
#print axioms uniform10

def G12 : List Nat := [1,2,3,4,5,6,7,8,9,10,11]
theorem alphabet12 : Base 12 13 G12 := baseSound (by decide) (by decide +kernel)
theorem exponents12 : 13^43 < 11^46 ∧ 11^77 < 13^72 := by decide +kernel

private theorem row12_11 (n u : Nat) (lo : 11 ≤ n) (hi : u ≤ 12) :
    Small 12 46 43 77 72 n u :=
  block (l := 11) (h := 12) (A := [0,1,2,3,4,5,6,7,8,9,10])
    (by decide) (by decide +kernel) (by decide) (by decide) lo hi

private theorem row12_12 (n u : Nat) (lo : 12 ≤ n) (hi : u ≤ 13) :
    Small 12 46 43 77 72 n u :=
  block (l := 12) (h := 13) (A := [1,2,3,4,5,6,7,8,9,10,11])
    (by decide) (by decide +kernel) (by decide) (by decide) lo hi

private theorem row12_13 (n u : Nat) (lo : 13 ≤ n) (hi : u ≤ 14) :
    Small 12 46 43 77 72 n u :=
  block (l := 13) (h := 14) (A := [0,2,3,4,5,6,7,8,9,10,11,12])
    (by decide) (by decide +kernel) (by decide) (by decide) lo hi

private theorem row12_14 (n u : Nat) (lo : 14 ≤ n) (hi : u ≤ 15) :
    Small 12 46 43 77 72 n u :=
  block (l := 14) (h := 15) (A := [0,1,3,4,5,6,7,8,9,10,11,12,13])
    (by decide) (by decide +kernel) (by decide) (by decide) lo hi

private theorem row12_15 (n u : Nat) (lo : 15 ≤ n) (hi : u ≤ 16) :
    Small 12 46 43 77 72 n u :=
  block (l := 15) (h := 16) (A := [0,1,2,4,5,6,7,8,9,10,11,12,13,14])
    (by decide) (by decide +kernel) (by decide) (by decide) lo hi

private theorem row12_16 (n u : Nat) (lo : 16 ≤ n) (hi : u ≤ 17) :
    Small 12 46 43 77 72 n u :=
  block (l := 16) (h := 17) (A := [0,1,2,3,5,6,7,8,9,10,11,12,13,14,15])
    (by decide) (by decide +kernel) (by decide) (by decide) lo hi

private theorem row12_17 (n u : Nat) (lo : 17 ≤ n) (hi : u ≤ 18) :
    Small 12 46 43 77 72 n u :=
  block (l := 17) (h := 18) (A := [0,1,2,3,4,6,7,8,9,10,11,12,13,14,15,16])
    (by decide) (by decide +kernel) (by decide) (by decide) lo hi

private theorem row12_18 (n u : Nat) (lo : 18 ≤ n) (hi : u ≤ 19) :
    Small 12 46 43 77 72 n u :=
  block (l := 18) (h := 19) (A := [0,1,2,3,4,5,7,8,9,10,11,12,13,14,15,16,17])
    (by decide) (by decide +kernel) (by decide) (by decide) lo hi

private theorem row12_19 (n u : Nat) (lo : 19 ≤ n) (hi : u ≤ 20) :
    Small 12 46 43 77 72 n u :=
  block (l := 19) (h := 20) (A := [0,1,2,3,4,5,6,8,9,10,11,12,13,14,15,16,17,18])
    (by decide) (by decide +kernel) (by decide) (by decide) lo hi

private theorem row12_20 (n u : Nat) (lo : 20 ≤ n) (hi : u ≤ 21) :
    Small 12 46 43 77 72 n u :=
  block (l := 20) (h := 21) (A := [0,1,2,3,4,5,6,7,9,10,11,12,13,14,15,16,17,18,19])
    (by decide) (by decide +kernel) (by decide) (by decide) lo hi

private theorem row12_21 (n u : Nat) (lo : 21 ≤ n) (hi : u ≤ 23) :
    Small 12 46 43 77 72 n u :=
  block (l := 21) (h := 23) (A := [0,1,2,3,4,5,6,7,8,10,11,12,13,14,15,16,17,18,19,20])
    (by decide) (by decide +kernel) (by decide) (by decide) lo hi

private theorem row12_23 (n u : Nat) (lo : 23 ≤ n) (hi : u ≤ 25) :
    Small 12 46 43 77 72 n u :=
  block (l := 23) (h := 25) (A := [1,2,3,4,5,6,7,8,9,10,12,13,14,15,16,17,18,19,20,21,22])
    (by decide) (by decide +kernel) (by decide) (by decide) lo hi

private theorem row12_25 (n u : Nat) (lo : 25 ≤ n) (hi : u ≤ 27) :
    Small 12 46 43 77 72 n u :=
  block (l := 25) (h := 27) (A := [0,1,3,4,5,6,7,8,9,10,11,12,14,15,16,17,18,19,20,21,22,23,24])
    (by decide) (by decide +kernel) (by decide) (by decide) lo hi

private theorem row12_27 (n u : Nat) (lo : 27 ≤ n) (hi : u ≤ 29) :
    Small 12 46 43 77 72 n u :=
  block (l := 27) (h := 29) (A := [0,1,2,3,5,6,7,8,9,10,11,12,13,14,16,17,18,19,20,21,22,23,24,25,26])
    (by decide) (by decide +kernel) (by decide) (by decide) lo hi

private theorem row12_29 (n u : Nat) (lo : 29 ≤ n) (hi : u ≤ 31) :
    Small 12 46 43 77 72 n u :=
  block (l := 29) (h := 31) (A := [0,1,2,3,4,5,7,8,9,10,11,12,13,14,15,16,18,19,20,21,22,23,24,25,26,27,28])
    (by decide) (by decide +kernel) (by decide) (by decide) lo hi

private theorem row12_31 (n u : Nat) (lo : 31 ≤ n) (hi : u ≤ 32) :
    Small 12 46 43 77 72 n u :=
  block (l := 31) (h := 32) (A := [0,1,2,3,4,5,6,8,9,10,11,12,13,14,15,16,17,19,20,21,22,23,24,25,26,27,28,29])
    (by decide) (by decide +kernel) (by decide) (by decide) lo hi

private theorem row12_32 (n u : Nat) (lo : 32 ≤ n) (hi : u ≤ 35) :
    Small 12 46 43 77 72 n u :=
  block (l := 32) (h := 35) (A := [0,1,2,3,4,5,6,7,9,10,11,12,13,14,15,16,18,19,20,21,22,23,24,25,26,27,28,30,31])
    (by decide) (by decide +kernel) (by decide) (by decide) lo hi

private theorem row12_35 (n u : Nat) (lo : 35 ≤ n) (hi : u ≤ 38) :
    Small 12 46 43 77 72 n u :=
  block (l := 35) (h := 38) (A := [0,2,3,4,5,6,7,8,9,10,11,13,14,15,16,17,18,19,20,21,22,24,25,26,27,28,29,30,31,32,33,34])
    (by decide) (by decide +kernel) (by decide) (by decide) lo hi

private theorem row12_38 (n u : Nat) (lo : 38 ≤ n) (hi : u ≤ 41) :
    Small 12 46 43 77 72 n u :=
  block (l := 38) (h := 41) (A := [0,1,2,3,5,6,7,8,9,10,11,12,13,14,16,17,18,19,20,21,22,23,24,25,27,28,29,30,31,32,33,34,35,36,37])
    (by decide) (by decide +kernel) (by decide) (by decide) lo hi

private theorem row12_41 (n u : Nat) (lo : 41 ≤ n) (hi : u ≤ 45) :
    Small 12 46 43 77 72 n u :=
  block (l := 41) (h := 45) (A := [0,1,2,3,4,6,8,9,10,11,12,13,14,15,16,17,19,20,21,22,23,24,25,26,28,29,30,31,32,33,34,35,36,37,38,40])
    (by decide) (by decide +kernel) (by decide) (by decide) lo hi

private theorem row12_45 (n u : Nat) (lo : 45 ≤ n) (hi : u ≤ 49) :
    Small 12 46 43 77 72 n u :=
  block (l := 45) (h := 49) (A := [1,2,3,4,5,6,7,8,9,10,12,13,14,15,16,17,18,19,20,21,23,24,25,26,27,28,29,30,31,32,34,35,36,37,38,39,40,41,42,43,44])
    (by decide) (by decide +kernel) (by decide) (by decide) lo hi

private theorem row12_49 (n u : Nat) (lo : 49 ≤ n) (hi : u ≤ 53) :
    Small 12 46 43 77 72 n u :=
  block (l := 49) (h := 53) (A := [0,1,2,3,5,6,7,8,9,10,11,12,14,16,17,18,19,20,21,22,23,24,25,27,28,29,30,31,32,33,34,36,37,38,39,40,41,42,43,44,45,46,48])
    (by decide) (by decide +kernel) (by decide) (by decide) lo hi

private theorem row12_53 (n u : Nat) (lo : 53 ≤ n) (hi : u ≤ 58) :
    Small 12 46 43 77 72 n u :=
  block (l := 53) (h := 58) (A := [0,1,2,3,4,5,6,7,9,10,11,12,13,14,15,16,17,20,21,22,23,24,25,27,28,29,30,31,32,33,34,35,36,37,39,40,42,43,44,45,46,47,48,49,50,51,52])
    (by decide) (by decide +kernel) (by decide) (by decide) lo hi

private theorem row12_58 (n u : Nat) (lo : 58 ≤ n) (hi : u ≤ 63) :
    Small 12 46 43 77 72 n u :=
  block (l := 58) (h := 63) (A := [0,3,4,5,6,7,8,9,11,12,14,15,16,17,18,19,20,21,22,25,26,27,29,30,31,32,33,34,35,36,37,38,39,41,42,44,45,46,47,48,49,50,51,52,53,54,56,57])
    (by decide) (by decide +kernel) (by decide) (by decide) lo hi

private theorem row12_63 (n u : Nat) (lo : 63 ≤ n) (hi : u ≤ 69) :
    Small 12 46 43 77 72 n u :=
  block (l := 63) (h := 69) (A := [0,1,2,3,4,7,8,9,11,12,13,14,15,16,17,18,19,20,21,23,24,25,26,27,30,31,32,33,34,35,36,37,38,40,41,43,44,45,46,47,48,49,50,51,52,53,55,56,57,58,59,60,61,62])
    (by decide) (by decide +kernel) (by decide) (by decide) lo hi

private theorem row12_69 (n u : Nat) (lo : 69 ≤ n) (hi : u ≤ 75) :
    Small 12 46 43 77 72 n u :=
  block (l := 69) (h := 75) (A := [0,1,3,4,5,6,8,9,10,11,12,14,15,16,17,18,19,20,22,23,25,26,27,28,29,32,33,34,36,37,38,40,41,42,43,44,45,46,47,48,49,50,52,53,55,56,57,58,59,60,61,62,63,64,65,68])
    (by decide) (by decide +kernel) (by decide) (by decide) lo hi

private theorem row12_75 (n u : Nat) (lo : 75 ≤ n) (hi : u ≤ 82) :
    Small 12 46 43 77 72 n u :=
  block (l := 75) (h := 82) (A := [0,1,2,3,4,5,7,9,11,12,14,16,17,18,19,20,21,22,23,24,25,26,28,29,30,31,32,33,35,36,37,38,39,40,42,43,44,45,46,47,48,49,50,51,53,54,55,56,58,59,60,61,62,63,64,65,66,67,68,70,71,72,74])
    (by decide) (by decide +kernel) (by decide) (by decide) lo hi

private theorem row12_82 (n u : Nat) (lo : 82 ≤ n) (hi : u ≤ 90) :
    Small 12 46 43 77 72 n u :=
  block (l := 82) (h := 90) (A := [0,1,4,5,6,7,8,9,10,11,12,14,16,17,18,19,20,21,23,24,25,26,27,28,29,30,31,32,33,37,38,39,40,41,43,44,45,47,48,49,50,51,52,54,55,56,57,58,59,60,61,63,64,65,66,67,68,69,70,71,72,73,75,76,79,80,81])
    (by decide) (by decide +kernel) (by decide) (by decide) lo hi

private theorem row12_90 (n u : Nat) (lo : 90 ≤ n) (hi : u ≤ 98) :
    Small 12 46 43 77 72 n u :=
  block (l := 90) (h := 98) (A := [2,3,4,5,6,7,8,9,10,12,13,14,15,16,17,18,19,21,24,25,26,28,29,30,31,32,33,34,35,37,38,39,40,41,42,43,44,46,47,48,49,50,51,52,53,56,57,58,60,61,62,64,65,66,67,68,69,70,71,72,73,74,76,77,79,80,81,82,83,85,86,88,89])
    (by decide) (by decide +kernel) (by decide) (by decide) lo hi

private theorem row12_98 (n u : Nat) (lo : 98 ≤ n) (hi : u ≤ 106) :
    Small 12 46 43 77 72 n u :=
  block (l := 98) (h := 106) (A := [0,1,4,6,9,10,11,12,13,14,15,16,19,20,21,22,23,24,25,27,28,29,30,31,32,33,34,35,36,37,39,40,42,44,45,46,47,48,51,53,55,56,57,58,59,60,61,62,63,64,65,67,68,69,70,71,72,74,76,77,78,79,80,81,82,83,84,85,87,88,89,90,91,92,93,94,95,96,97])
    (by decide) (by decide +kernel) (by decide) (by decide) lo hi

private theorem row12_106 (n u : Nat) (lo : 106 ≤ n) (hi : u ≤ 116) :
    Small 12 46 43 77 72 n u :=
  block (l := 106) (h := 116) (A := [2,3,4,5,7,8,9,10,12,13,14,15,16,18,19,20,21,22,23,24,25,26,27,28,32,33,34,35,36,37,38,41,42,43,44,45,46,49,51,52,53,54,55,57,58,59,60,61,62,63,64,65,66,67,69,70,72,73,74,75,78,79,80,81,82,83,85,87,88,89,90,91,92,93,94,95,96,97,99,100,102,104,105])
    (by decide) (by decide +kernel) (by decide) (by decide) lo hi

private theorem row12_116 (n u : Nat) (lo : 116 ≤ n) (hi : u ≤ 123) :
    Small 12 46 43 77 72 n u :=
  block (l := 116) (h := 123) (A := [0,1,2,3,4,5,6,7,8,9,11,12,14,15,17,18,19,20,21,22,23,25,26,27,28,29,30,31,32,33,34,36,37,40,41,42,43,44,45,46,47,48,49,50,53,54,55,56,58,59,60,61,62,63,64,65,66,67,69,70,71,72,73,74,75,76,77,78,80,81,82,83,84,85,87,88,89,91,92,93,94,95,96,97,98,99,100,102,103,104,105,106,107,108,109,110,111,112])
    (by decide) (by decide +kernel) (by decide) (by decide) lo hi

private theorem row12_123 (n u : Nat) (lo : 123 ≤ n) (hi : u ≤ 133) :
    Small 12 46 43 77 72 n u :=
  block (l := 123) (h := 133) (A := [0,1,2,3,4,5,7,9,10,11,12,13,14,16,17,18,20,21,23,24,26,27,28,29,31,32,33,34,36,37,38,39,40,41,42,43,46,47,48,49,50,51,52,53,54,55,56,58,59,60,62,63,64,65,66,67,69,70,71,72,73,74,75,76,79,80,81,82,84,85,86,87,89,91,93,94,95,96,97,98,99,100,101,102,103,105,106,108,109,110,112,113,114,115,116,117,118,119,120,121,122])
    (by decide) (by decide +kernel) (by decide) (by decide) lo hi

private theorem row12_133 (n u : Nat) (lo : 133 ≤ n) (hi : u ≤ 134) :
    Small 12 46 43 77 72 n u :=
  block (l := 133) (h := 134) (A := [0,1,2,3,4,5,6,7,8,9,10,12,13,14,15,16,17,18,19,20,21,23,24,25,26,27,28,29,30,31,32,34,35,36,37,38,39,40,41,42,43,45,46,47,48,49,50,51,52,53,54,56,57,58,59,60,61,62,63,64,65,67,68,69,70,71,72,73,74,75,76,78,79,80,81,82,83,84,85,86,87,89,90,91,92,93,94,95,96,97,98,100,101,102,103,104,105,106,107,108,109,111,112,113,114,115,116,117,118,119,120,121])
    (by decide) (by decide +kernel) (by decide) (by decide) lo hi

private theorem row12_134 (n u : Nat) (lo : 134 ≤ n) (hi : u ≤ 137) :
    Small 12 46 43 77 72 n u :=
  block (l := 134) (h := 137) (A := [0,1,2,4,5,6,7,9,11,12,13,14,15,16,20,21,23,24,25,26,27,28,29,30,31,32,33,35,36,37,38,39,40,41,42,44,45,46,47,48,49,50,52,54,55,57,58,59,60,61,62,63,64,65,66,68,69,71,72,73,74,75,76,77,80,81,82,83,85,86,87,88,90,91,92,93,94,95,96,97,98,99,100,102,103,105,106,107,108,109,110,111,112,113,114,116,117,118,119,121,122,124,125,128,129,131,132])
    (by decide) (by decide +kernel) (by decide) (by decide) lo hi

private theorem row12_137 (n u : Nat) (lo : 137 ≤ n) (hi : u ≤ 145) :
    Small 12 46 43 77 72 n u :=
  block (l := 137) (h := 145) (A := [0,1,2,6,7,8,9,11,12,13,14,16,18,21,22,23,24,25,26,27,29,30,31,32,33,34,36,37,38,39,40,41,42,43,44,45,49,50,51,52,53,54,55,56,58,59,60,62,63,64,65,66,67,68,69,70,71,73,75,76,77,78,79,80,82,83,84,85,86,87,89,90,91,92,93,94,96,97,98,99,100,102,103,104,105,106,107,108,109,110,111,113,114,115,116,118,119,120,121,125,126,127,128,129,130,131,134,135,136])
    (by decide) (by decide +kernel) (by decide) (by decide) lo hi

private theorem heads12 (n : Nat) (lo : 11 ≤ n) (hi : n < 143) :
    Small 12 46 43 77 72 n (n+1) := by
  by_cases h11 : n < 12
  · exact row12_11 n _ (by omega) (by omega)
  by_cases h12 : n < 13
  · exact row12_12 n _ (by omega) (by omega)
  by_cases h13 : n < 14
  · exact row12_13 n _ (by omega) (by omega)
  by_cases h14 : n < 15
  · exact row12_14 n _ (by omega) (by omega)
  by_cases h15 : n < 16
  · exact row12_15 n _ (by omega) (by omega)
  by_cases h16 : n < 17
  · exact row12_16 n _ (by omega) (by omega)
  by_cases h17 : n < 18
  · exact row12_17 n _ (by omega) (by omega)
  by_cases h18 : n < 19
  · exact row12_18 n _ (by omega) (by omega)
  by_cases h19 : n < 20
  · exact row12_19 n _ (by omega) (by omega)
  by_cases h20 : n < 21
  · exact row12_20 n _ (by omega) (by omega)
  by_cases h21 : n < 23
  · exact row12_21 n _ (by omega) (by omega)
  by_cases h23 : n < 25
  · exact row12_23 n _ (by omega) (by omega)
  by_cases h25 : n < 27
  · exact row12_25 n _ (by omega) (by omega)
  by_cases h27 : n < 29
  · exact row12_27 n _ (by omega) (by omega)
  by_cases h29 : n < 31
  · exact row12_29 n _ (by omega) (by omega)
  by_cases h31 : n < 32
  · exact row12_31 n _ (by omega) (by omega)
  by_cases h32 : n < 35
  · exact row12_32 n _ (by omega) (by omega)
  by_cases h35 : n < 38
  · exact row12_35 n _ (by omega) (by omega)
  by_cases h38 : n < 41
  · exact row12_38 n _ (by omega) (by omega)
  by_cases h41 : n < 45
  · exact row12_41 n _ (by omega) (by omega)
  by_cases h45 : n < 49
  · exact row12_45 n _ (by omega) (by omega)
  by_cases h49 : n < 53
  · exact row12_49 n _ (by omega) (by omega)
  by_cases h53 : n < 58
  · exact row12_53 n _ (by omega) (by omega)
  by_cases h58 : n < 63
  · exact row12_58 n _ (by omega) (by omega)
  by_cases h63 : n < 69
  · exact row12_63 n _ (by omega) (by omega)
  by_cases h69 : n < 75
  · exact row12_69 n _ (by omega) (by omega)
  by_cases h75 : n < 82
  · exact row12_75 n _ (by omega) (by omega)
  by_cases h82 : n < 90
  · exact row12_82 n _ (by omega) (by omega)
  by_cases h90 : n < 98
  · exact row12_90 n _ (by omega) (by omega)
  by_cases h98 : n < 106
  · exact row12_98 n _ (by omega) (by omega)
  by_cases h106 : n < 116
  · exact row12_106 n _ (by omega) (by omega)
  by_cases h116 : n < 123
  · exact row12_116 n _ (by omega) (by omega)
  by_cases h123 : n < 133
  · exact row12_123 n _ (by omega) (by omega)
  by_cases h133 : n < 134
  · exact row12_133 n _ (by omega) (by omega)
  by_cases h134 : n < 137
  · exact row12_134 n _ (by omega) (by omega)
  exact row12_137 n _ (by omega) (by omega)

theorem factor12 (n : Nat) (lo : 11 ≤ n) :
    Factored 12 13 11 46 43 77 72 n n := by
  obtain ⟨A,l,m,t,ha,h4,hl,hlen,hm,hr⟩ :=
    lift (g := 11) (by decide) alphabet12 rfl
      (Nat.le_of_lt exponents12.2) (by decide) heads12 n (by omega)
  exact ⟨A,l,m,t,ha.restrict (Nat.le_refl _) (by omega),h4,hl,hlen,hm,hr⟩

theorem uniform12 (n : Nat) :
    ∃ A : List Nat, Maximal 12 n A ∧ A.length^77 ≤ 11^5*n^72 :=
  all_lengths (k := 12) (r := 77) (s := 72) (by decide) (by decide) (factor12 n)

#print axioms exponents12
#print axioms factor12
#print axioms uniform12

end Radix
