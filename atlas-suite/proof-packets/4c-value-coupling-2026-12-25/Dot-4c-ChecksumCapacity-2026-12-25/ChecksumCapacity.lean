import Std
set_option autoImplicit false
set_option warningAsError true
namespace FourC.ChecksumCapacity

def subsetSums : List Nat → List Nat
  | [] => [0]
  | w::ws => let s := subsetSums ws; s ++ s.map (fun a => w+a)

theorem subsetSums_length (ws : List Nat) : (subsetSums ws).length = 2^ws.length := by
  induction ws with
  | nil => decide
  | cons w ws ih =>
    simp [subsetSums, ih, Nat.pow_succ]
    omega

def residues (q : Nat) (ws : List Nat) : List Nat := (subsetSums ws).map (fun a => a%q)

theorem residue_capacity (q : Nat) (hq : 0<q) (ws : List Nat)
    (h : (residues q ws).Nodup) : 2^ws.length ≤ q := by
  have hs : residues q ws ⊆ List.range q := by
    intro x hx
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    exact List.mem_range.mpr (Nat.mod_lt a hq)
  have hc := List.Nodup.length_le_of_subset h hs
  simpa [residues, subsetSums_length] using hc

def binaryWeights : Nat → List Nat
  | 0 => []
  | k+1 => (2^k)::binaryWeights k

theorem binaryWeights_length (k : Nat) : (binaryWeights k).length = k := by
  induction k with
  | zero => decide
  | succ k ih => simp [binaryWeights, ih]

theorem binaryWeights_sums (k : Nat) : subsetSums (binaryWeights k) = List.range (2^k) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [binaryWeights, subsetSums, ih]
    rw [←List.range'_eq_map_range]
    rw [List.range_eq_range']
    have h := List.range'_append (s := 0) (m := 2^k) (n := 2^k) (step := 1)
    simpa [Nat.pow_succ, Nat.mul_two, List.range_eq_range'] using h

theorem binary_residues_sharp (k : Nat) : (residues (2^k) (binaryWeights k)).Nodup := by
  rw [residues, binaryWeights_sums]
  have h : (List.range (2^k)).map (fun a => a%(2^k)) = (List.range (2^k)).map id :=
    List.map_congr_left (fun a ha => Nat.mod_eq_of_lt (List.mem_range.mp ha))
  rw [h, List.map_id]
  exact List.nodup_range

def score (B prev : Int) : List (Int × Int) → Int
  | [] => 0
  | (w,c)::rest => w*(B*c-prev) + score B c rest

def reweighted (B : Int) : List (Int × Int) → Int
  | [] => 0
  | [(w,c)] => B*w*c
  | (w,c)::(v,d)::rest => (B*w-v)*c + reweighted B ((v,d)::rest)

theorem checksum_telescopes (B prev w c : Int) (tail : List (Int × Int)) :
    score B prev ((w,c)::tail) = reweighted B ((w,c)::tail) - w*prev := by
  induction tail generalizing prev w c with
  | nil =>
    simp only [score, reweighted, Int.add_zero, Int.mul_sub]
    grind
  | cons a tail ih =>
    obtain ⟨v,d⟩ := a
    change w*(B*c-prev) + score B c ((v,d)::tail) = (B*w-v)*c + reweighted B ((v,d)::tail) - w*prev
    rw [ih c v d]
    simp only [Int.mul_sub, Int.sub_mul]
    grind

#print axioms subsetSums_length
#print axioms residue_capacity
#print axioms binaryWeights_length
#print axioms binaryWeights_sums
#print axioms binary_residues_sharp
#print axioms checksum_telescopes
end FourC.ChecksumCapacity
