import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

open scoped BigOperators
namespace SparseDirectionBarrier
abbrev F := ZMod 3

def Canonical {k : Nat} (v : Fin k → F) : Prop :=
  ∃ i : Fin k, v i = 1 ∧ (∀ j : Fin k, j < i → v j = 0)

/-- Different canonical projective columns cannot be scalar multiples. -/
theorem canonical_scalar_eq {k : Nat} {v w : Fin k → F} (hv : Canonical v) (hw : Canonical w)
    (a b : F) (ha : a≠0) (hb : b≠0) (h : ∀ i, a*v i=b*w i) : v=w := by
  obtain ⟨i,hi,hip⟩ := hv
  obtain ⟨j,hj,hjp⟩ := hw
  have hidx : i=j := by
    apply le_antisymm
    · by_contra! hlt
      have he := h j
      rw [hip j hlt,hj,mul_zero,mul_one] at he
      exact hb he.symm
    · by_contra! hlt
      have he := h i
      rw [hi,hjp i hlt,mul_one,mul_zero] at he
      exact ha he
  subst j
  have hab : a=b := by simpa [hi,hj] using h i
  funext l
  exact mul_left_cancel₀ ha (by simpa only [←hab] using h l)

/-- A normalized nonzero column detects every nonzero scalar on it. -/
theorem one_column_detect {k : Nat} (v : Fin k → F) (hv : Canonical v) (a : F) (ha : a≠0) :
    ¬ (∀ i, a*v i=0) := by
  obtain ⟨i,hi,_⟩ := hv
  intro h
  exact ha (by simpa [hi] using h i)

/-- Two distinct projective columns detect any two nonzero coefficients. -/
theorem two_column_detect {k : Nat} (v w : Fin k → F) (hv : Canonical v) (hw : Canonical w)
    (hne : v≠w) (a b : F) (ha : a≠0) (hb : b≠0) :
    ¬ (∀ i, a*v i+b*w i=0) := by
  intro h
  apply hne
  apply canonical_scalar_eq hv hw a (-b) ha (neg_ne_zero.mpr hb)
  intro i
  calc
    a*v i = -(b*w i) := eq_neg_of_add_eq_zero_left (h i)
    _ = (-b)*w i := (neg_mul _ _).symm

/-- A systematic linear code with k unconstrained check coordinates and n free coordinates. -/
def encode {k n : Nat} (H : Fin n → Fin k → F) (u : Fin n → F) : (Fin k → F) × (Fin n → F) :=
  (fun r => -(∑ i,u i*H i r),u)

theorem encode_injective {k n : Nat} (H : Fin n → Fin k → F) : Function.Injective (encode H) := by
  intro u v h
  exact congrArg Prod.snd h

theorem check_zero {k n : Nat} (H : Fin n → Fin k → F) (u : Fin n → F) (r : Fin k) :
    (encode H u).1 r + (∑ i, (encode H u).2 i*H i r)=0 := by simp [encode]

theorem systematic_card {k n : Nat} (H : Fin n → Fin k → F) :
    (Finset.univ.image (encode H)).card = 3^n := by
  classical
  rw [Finset.card_image_of_injective _ (encode_injective H), Finset.card_univ, Fintype.card_pi]
  simp [F]

#print axioms canonical_scalar_eq
#print axioms one_column_detect
#print axioms two_column_detect
#print axioms encode_injective
#print axioms check_zero
#print axioms systematic_card
/-- Check equation for an arbitrary finite coordinate set. -/
def rowCheck {I : Type*} [Fintype I] {k : Nat} (H : I → Fin k → F) (v : I → F) (r : Fin k) : F :=
  ∑ i,v i*H i r

theorem row_single {I : Type*} [Fintype I] [DecidableEq I] {k : Nat}
    (H : I → Fin k → F) (i : I) (a : F) (r : Fin k) :
    rowCheck H (Pi.single i a) r = a*H i r := by
  unfold rowCheck
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · simp

theorem row_add {I : Type*} [Fintype I] {k : Nat}
    (H : I → Fin k → F) (v w : I → F) (r : Fin k) :
    rowCheck H (v+w) r = rowCheck H v r + rowCheck H w r := by
  simp [rowCheck,add_mul,Finset.sum_add_distrib]

theorem one_sparse_not_kernel {I : Type*} [Fintype I] [DecidableEq I] {k : Nat}
    (H : I → Fin k → F) (hc : ∀ i, Canonical (H i)) (i : I) (a : F) (ha : a≠0) :
    ¬ (∀ r, rowCheck H (Pi.single i a) r=0) := by
  intro h
  exact one_column_detect (H i) (hc i) a ha (fun r => by simpa [row_single] using h r)

theorem two_sparse_not_kernel {I : Type*} [Fintype I] [DecidableEq I] {k : Nat}
    (H : I → Fin k → F) (hc : ∀ i, Canonical (H i)) (hi : Function.Injective H)
    (i j : I) (hne : i≠j) (a b : F) (ha : a≠0) (hb : b≠0) :
    ¬ (∀ r, rowCheck H (Pi.single i a+Pi.single j b) r=0) := by
  intro h
  exact two_column_detect (H i) (H j) (hc i) (hc j) (fun hh => hne (hi hh)) a b ha hb
    (fun r => by simpa only [row_add,row_single] using h r)

#print axioms row_single
#print axioms row_add
#print axioms one_sparse_not_kernel
#print axioms two_sparse_not_kernel
def hammingCodes : Array Nat := #[1, 3, 9, 27, 81, 4, 7, 10, 12, 13, 16, 19, 21, 22, 25, 28, 30, 31, 34, 36, 37, 39, 40, 43, 46, 48, 49, 52, 55, 57, 58, 61, 63, 64, 66, 67, 70, 73, 75, 76, 79, 82, 84, 85, 88, 90, 91, 93, 94, 97, 100, 102, 103, 106, 108, 109, 111, 112, 115, 117, 118, 120, 121, 124, 127, 129, 130, 133, 136, 138, 139, 142, 144, 145, 147, 148, 151, 154, 156, 157, 160, 163, 165, 166, 169, 171, 172, 174, 175, 178, 181, 183, 184, 187, 189, 190, 192, 193, 196, 198, 199, 201, 202, 205, 208, 210, 211, 214, 217, 219, 220, 223, 225, 226, 228, 229, 232, 235, 237, 238, 241]

def hammingCol (i : Fin 121) (r : Fin 5) : F :=
  ((hammingCodes.getD i.val 0 / 3^r.val % 3 : Nat) : F)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hamming_canonical : ∀ i : Fin 121, Canonical (hammingCol i) := by
  unfold Canonical
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hamming_injective : Function.Injective hammingCol := by
  unfold Function.Injective
  decide +kernel

/-- This concrete kernel rejects every 1- or 2-coordinate nonzero direction. -/
theorem hamming_no_pair_direction (i j : Fin 121) (hne : i≠j) (a b : F) (ha : a≠0) (hb : b≠0) :
    ¬ (∀ r, rowCheck hammingCol (Pi.single i a+Pi.single j b) r=0) :=
  two_sparse_not_kernel hammingCol hamming_canonical hamming_injective i j hne a b ha hb

/-- But a three-coordinate direction lies in the kernel. -/
theorem hamming_nonlocal : ∀ r, rowCheck hammingCol
    (Pi.single (0:Fin 121) (2:F)+Pi.single 1 2+Pi.single 5 1) r=0 := by
  rw [show (∀ r, rowCheck hammingCol (Pi.single (0:Fin 121) (2:F)+Pi.single 1 2+Pi.single 5 1) r=0) ↔
    (∀ r, 2*hammingCol 0 r+2*hammingCol 1 r+hammingCol 5 r=0) by simp [row_add,row_single]]
  decide +kernel

#print axioms hamming_canonical
#print axioms hamming_injective
#print axioms hamming_no_pair_direction
#print axioms hamming_nonlocal

def hammingExtra (i : Fin 116) : Fin 5 → F := hammingCol (Fin.natAdd 5 i)

def hammingWord (u : Fin 116 → F) (i : Fin 121) : F :=
  Fin.addCases (motive:=fun _ => F) (encode hammingExtra u).1 (encode hammingExtra u).2 i

theorem hamming_basis : ∀ i r : Fin 5,
    hammingCol (Fin.castAdd 116 i) r = if i=r then 1 else 0 := by decide +kernel

theorem hamming_word_check (u : Fin 116 → F) (r : Fin 5) : rowCheck hammingCol (hammingWord u) r=0 := by
  unfold rowCheck hammingWord
  rw [Fin.sum_univ_add (a:=5) (b:=116)]
  simp only [Fin.addCases_left,Fin.addCases_right,hamming_basis]
  have hleft : (∑ i : Fin 5, (encode hammingExtra u).1 i * (if i=r then 1 else 0)) =
      (encode hammingExtra u).1 r := by simp [mul_ite]
  rw [hleft]
  exact check_zero hammingExtra u r

theorem hamming_word_injective : Function.Injective hammingWord := by
  intro u v h
  funext i
  simpa only [hammingWord,Fin.addCases_right,encode] using congrFun h (Fin.natAdd 5 i)

theorem hamming_card : (Finset.univ.image hammingWord).card=3^116 := by
  classical
  rw [Finset.card_image_of_injective _ hamming_word_injective,Finset.card_univ,Fintype.card_pi]
  simp [F]

theorem row_sub {I : Type*} [Fintype I] {k : Nat}
    (H : I → Fin k → F) (v w : I → F) (r : Fin k) :
    rowCheck H (v-w) r = rowCheck H v r-rowCheck H w r := by
  simp [rowCheck,sub_mul,Finset.sum_sub_distrib]

theorem hamming_no_local_pair (u v : Fin 116 → F) (i j : Fin 121) (hh : i≠j)
    (a b : F) (ha : a≠0) (hb : b≠0) :
    hammingWord v-hammingWord u ≠ Pi.single i a+Pi.single j b := by
  intro h
  apply hamming_no_pair_direction i j hh a b ha hb
  intro r
  rw [←h,row_sub,hamming_word_check,hamming_word_check,sub_self]

theorem hamming_no_one_pair (u v : Fin 116 → F) (i : Fin 121) (a : F) (ha : a≠0) :
    hammingWord v-hammingWord u ≠ Pi.single i a := by
  intro h
  apply one_sparse_not_kernel hammingCol hamming_canonical i a ha
  intro r
  rw [←h,row_sub,hamming_word_check,hamming_word_check,sub_self]

#print axioms hamming_basis
#print axioms hamming_word_check
#print axioms hamming_word_injective
#print axioms hamming_card
#print axioms row_sub
#print axioms hamming_no_local_pair
#print axioms hamming_no_one_pair
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hamming_concrete_three_direction : hammingWord (Pi.single (0:Fin 116) (1:F)) =
    Pi.single (0:Fin 121) (2:F)+Pi.single 1 2+Pi.single 5 1 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hamming_concrete_line :
    let x := hammingWord (0 : Fin 116 → F)
    let y := hammingWord (Pi.single (0:Fin 116) (1:F))
    let z := hammingWord (Pi.single (0:Fin 116) (2:F))
    x≠y ∧ y≠z ∧ x≠z ∧ x+y+z=0 := by decide +kernel

#print axioms hamming_concrete_three_direction
#print axioms hamming_concrete_line
end SparseDirectionBarrier





