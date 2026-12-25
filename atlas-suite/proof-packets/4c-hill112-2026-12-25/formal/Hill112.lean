import Std
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace FourC.Hill112

def capIds : List Int := [13,14,16,17,22,23,25,26,31,32,34,35,58,59,61,62,91,92,100,101,111,114,117,126,138,141,144,153,172,173,181,182,192,195,198,207,219,222,225,234,255,258,264,267,271,272,279,288,298,299,306,315,325,326,327,330,364,368,374,376,392,394,400,404,406,407,408,411,446,448,454,458,472,476,482,484,498,501,507,510,514,515,522,531,541,542,549,558,568,569,570,573,608,610,616,620,634,638,644,646,649,650,651,654,688,692,698,700,716,718,724,728]
def enc (B : Int) : List Int → Int
  | [] => 0
  | a::xs => a+B*enc B xs
def score (f : Int → Int) : List Int → Int
  | [] => 0
  | a::xs => f a + score f xs
def tag (w : List Int) : Int := enc 3 (w.map (fun a => a%3))
def valid (B : Int) (w : List Int) : Prop :=
  w.length = 6 ∧ ∀ a ∈ w, 0 ≤ a ∧ a < B
def Good (B : Int) (x y z : List Int) : Prop :=
  valid B x ∧ valid B y ∧ valid B z ∧
  tag x ∈ capIds ∧ tag y ∈ capIds ∧ tag z ∈ capIds ∧
  enc B x + enc B z = 2 * enc B y ∧ enc B x < enc B y ∧
  ∀ f : Int → Int, score f x = score f y ∧ score f y = score f z

theorem residue0 (t : Int) (ht : 1 ≤ t) : Good (6*t+0) [1,2,3*t+1,1,1,2] [3*t+1,1,1,2,1,2] [1,1,3*t+1,2,1,2] := by
  have hm : (3*t+1) % 3 = 1 := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [valid]; omega
  · simp [valid]; omega
  · simp [valid]; omega
  · simp [tag, enc, hm, capIds]
  · simp [tag, enc, hm, capIds]
  · simp [tag, enc, hm, capIds]
  · simp [enc]; grind
  · have hd : enc (6*t+0) [3*t+1,1,1,2,1,2] - enc (6*t+0) [1,2,3*t+1,1,1,2] = (6*t+0-1)*(6*t+0+1)*(3*t) := by simp [enc]; grind
    have hp : 0 < (6*t+0-1)*(6*t+0+1)*(3*t) := Int.mul_pos (Int.mul_pos (by omega) (by omega)) (by omega)
    omega
  · intro f; simp [score]; omega

theorem residue1 (t : Int) (ht : 1 ≤ t) : Good (6*t+1) [2,3*t+2,1,0,0,0] [3*t+2,1,2,0,0,0] [1,3*t+2,2,0,0,0] := by
  have hm : (3*t+2) % 3 = 2 := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [valid]; omega
  · simp [valid]; omega
  · simp [valid]; omega
  · simp [tag, enc, hm, capIds]
  · simp [tag, enc, hm, capIds]
  · simp [tag, enc, hm, capIds]
  · simp [enc]; grind
  · have hd : enc (6*t+1) [3*t+2,1,2,0,0,0] - enc (6*t+1) [2,3*t+2,1,0,0,0] = (3*t)*(6*t+1+1) := by simp [enc]; grind
    have hp : 0 < (3*t)*(6*t+1+1) := Int.mul_pos (by omega) (by omega)
    omega
  · intro f; simp [score]; omega

theorem residue2 (t : Int) (ht : 1 ≤ t) : Good (6*t+2) [0,1,3*t+1,0,0,1] [3*t+1,0,0,1,0,1] [0,0,3*t+1,1,0,1] := by
  have hm : (3*t+1) % 3 = 1 := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [valid]; omega
  · simp [valid]; omega
  · simp [valid]; omega
  · simp [tag, enc, hm, capIds]
  · simp [tag, enc, hm, capIds]
  · simp [tag, enc, hm, capIds]
  · simp [enc]; grind
  · have hd : enc (6*t+2) [3*t+1,0,0,1,0,1] - enc (6*t+2) [0,1,3*t+1,0,0,1] = (6*t+2-1)*(6*t+2+1)*(3*t+1) := by simp [enc]; grind
    have hp : 0 < (6*t+2-1)*(6*t+2+1)*(3*t+1) := Int.mul_pos (Int.mul_pos (by omega) (by omega)) (by omega)
    omega
  · intro f; simp [score]; omega

theorem residue3 (t : Int) (ht : 1 ≤ t) : Good (6*t+3) [0,2,3*t+3,1,1,0] [0,3*t+3,1,2,1,0] [0,1,3*t+3,2,1,0] := by
  have hm : (3*t+3) % 3 = 0 := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [valid]; omega
  · simp [valid]; omega
  · simp [valid]; omega
  · simp [tag, enc, hm, capIds]
  · simp [tag, enc, hm, capIds]
  · simp [tag, enc, hm, capIds]
  · simp [enc]; grind
  · have hd : enc (6*t+3) [0,3*t+3,1,2,1,0] - enc (6*t+3) [0,2,3*t+3,1,1,0] = (3*t+1)*(6*t+3+1)*(6*t+3) := by simp [enc]; grind
    have hp : 0 < (3*t+1)*(6*t+3+1)*(6*t+3) := Int.mul_pos (Int.mul_pos (by omega) (by omega)) (by omega)
    omega
  · intro f; simp [score]; omega

theorem residue4 (t : Int) (ht : 0 ≤ t) : Good (6*t+4) [0,1,3*t+2,0,0,1] [3*t+2,0,0,1,0,1] [0,0,3*t+2,1,0,1] := by
  have hm : (3*t+2) % 3 = 2 := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [valid]; omega
  · simp [valid]; omega
  · simp [valid]; omega
  · simp [tag, enc, hm, capIds]
  · simp [tag, enc, hm, capIds]
  · simp [tag, enc, hm, capIds]
  · simp [enc]; grind
  · have hd : enc (6*t+4) [3*t+2,0,0,1,0,1] - enc (6*t+4) [0,1,3*t+2,0,0,1] = (6*t+4-1)*(6*t+4+1)*(3*t+2) := by simp [enc]; grind
    have hp : 0 < (6*t+4-1)*(6*t+4+1)*(3*t+2) := Int.mul_pos (Int.mul_pos (by omega) (by omega)) (by omega)
    omega
  · intro f; simp [score]; omega

theorem residue5 (t : Int) (ht : 0 ≤ t) : Good (6*t+5) [1,3*t+3,0,1,0,1] [3*t+3,0,1,1,0,1] [0,3*t+3,1,1,0,1] := by
  have hm : (3*t+3) % 3 = 0 := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [valid]; omega
  · simp [valid]; omega
  · simp [valid]; omega
  · simp [tag, enc, hm, capIds]
  · simp [tag, enc, hm, capIds]
  · simp [tag, enc, hm, capIds]
  · simp [enc]; grind
  · have hd : enc (6*t+5) [3*t+3,0,1,1,0,1] - enc (6*t+5) [1,3*t+3,0,1,0,1] = (3*t+2)*(6*t+5+1) := by simp [enc]; grind
    have hp : 0 < (3*t+2)*(6*t+5+1) := Int.mul_pos (by omega) (by omega)
    omega
  · intro f; simp [score]; omega

theorem base3 : Good 3 [2,0,0,2,0,1] [2,0,0,0,2,1] [2,0,0,1,0,2] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [valid]
  · simp [valid]
  · simp [valid]
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro f; simp [score]; omega

theorem all_bases (B : Int) (hB : 3 ≤ B) : ∃ x y z : List Int, Good B x y z := by
  let t := B / 6
  have hdiv : B = 6*t + B%6 := by dsimp [t]; omega
  have hmod : 0 ≤ B%6 ∧ B%6 < 6 := by omega
  by_cases h0 : B%6 = 0
  case pos =>
    have he : B = 6*t+0 := by omega
    have ht : 1 ≤ t := by omega
    rw [he]
    exact ⟨_,_,_,residue0 t ht⟩
  by_cases h1 : B%6 = 1
  case pos =>
    have he : B = 6*t+1 := by omega
    have ht : 1 ≤ t := by omega
    rw [he]
    exact ⟨_,_,_,residue1 t ht⟩
  by_cases h2 : B%6 = 2
  case pos =>
    have he : B = 6*t+2 := by omega
    have ht : 1 ≤ t := by omega
    rw [he]
    exact ⟨_,_,_,residue2 t ht⟩
  by_cases h3 : B%6 = 3
  case pos =>
    by_cases hB3 : B=3
    · subst B; exact ⟨_,_,_,base3⟩
    · have he : B = 6*t+3 := by omega
      have ht : 1 ≤ t := by omega
      rw [he]
      exact ⟨_,_,_,residue3 t ht⟩
  by_cases h4 : B%6 = 4
  case pos =>
    have he : B = 6*t+4 := by omega
    have ht : 0 ≤ t := by omega
    rw [he]
    exact ⟨_,_,_,residue4 t ht⟩
  have he : B = 6*t+5 := by omega
  have ht : 0 ≤ t := by omega
  rw [he]
  exact ⟨_,_,_,residue5 t ht⟩

theorem source_size : capIds.length = 112 := by decide
theorem source_distinct : capIds.Nodup := by decide
theorem threshold_92 (K : Nat) : 729 < 8*K ↔ 92 ≤ K := by omega
theorem proper_order (B : Int) (x y z : List Int) (h : Good B x y z) :
    enc B x < enc B y ∧ enc B y < enc B z := by
  obtain ⟨_,_,_,_,_,_,he,hl,_⟩ := h
  exact ⟨hl, by omega⟩

#print axioms residue0
#print axioms residue1
#print axioms residue2
#print axioms residue3
#print axioms residue4
#print axioms residue5
#print axioms base3
#print axioms all_bases
#print axioms source_size
#print axioms source_distinct
#print axioms threshold_92
#print axioms proper_order
end FourC.Hill112
