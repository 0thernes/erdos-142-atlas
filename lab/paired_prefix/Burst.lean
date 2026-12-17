import Uniform
set_option autoImplicit false
namespace Burst
open Uniform

def keep (m x : Nat) : Bool := decide (x < m ∨ 4*m ≤ x)
def mask (m : Nat) (B : List Nat) := B.filter (keep m)
def add (m : Nat) (S B : List Nat) := joinBlock S (mask m B) m

theorem good {S B : List Nat} {m : Nat} (hs : Good S m) (hb : Good B (9*m)) :
    Good (add m S B) (11*m) := by
  have hm : ∀ x ∈ mask m B, x ∈ B ∧ (x < m ∨ 4*m ≤ x) := by simp [mask, keep]
  have spec : ∀ x ∈ add m S B,
      (x ∈ S ∧ x < m) ∨ (∃ a ∈ B, x = 2*m+a ∧ a < 9*m ∧ (a < m ∨ 4*m ≤ a)) := by
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact .inl ⟨h, hs.2.1 x h⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
    exact .inr ⟨a,(hm a ha).1,rfl,hb.2.1 _ (hm a ha).1,(hm a ha).2⟩
  refine ⟨?_, ?_, ?_⟩
  · have nd : (mask m B).Nodup := hb.1.sublist (List.filter_sublist ..)
    rw [add, joinBlock, List.Nodup, List.pairwise_append, List.pairwise_map]
    refine ⟨hs.1, nd.imp ?_, ?_⟩
    · intro x y h
      omega
    · intro x hx y hy
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hy
      have := hs.2.1 x hx
      omega
  · intro x hx
    rcases spec x hx with ⟨_,_⟩ | ⟨a,_,_,_,_⟩ <;> omega
  · intro x hx y hy z hz xy yz eq
    rcases spec x hx with ⟨sx,xn⟩ | ⟨u,tu,eu,un,gu⟩ <;>
      rcases spec y hy with ⟨sy,yn⟩ | ⟨v,tv,ev,vn,gv⟩ <;>
      rcases spec z hz with ⟨sz,zn⟩ | ⟨w,tw,ew,wn,gw⟩ <;> try omega
    · exact hs.2.2 x sx y sy z sz xy yz eq
    · exact hb.2.2 u tu v tv w tw (by omega) (by omega) (by omega)

def pre (S : List Nat) (n : Nat) := (S.filter (fun x => decide (x < n))).length

theorem trunc {B : List Nat} {t u : Nat} (hb : Good B t) (hu : u ≤ t) :
    B.length ≤ pre B u + r (t-u) :=
  (cut u (t-u) B (by rwa [Nat.add_sub_of_le hu])).2

theorem loss {m : Nat} {B : List Nat} (hb : Good B (9*m)) :
    B.length ≤ (mask m B).length + r (3*m) := by
  let T := B.filter (fun x => decide (x < 4*m))
  have ht : Good T (m+3*m) := by
    refine ⟨hb.1.sublist (List.filter_sublist ..), ?_, ?_⟩
    · intro x hx
      have := of_decide_eq_true (List.mem_filter.mp hx).2
      omega
    · intro x hx y hy z hz
      exact hb.2.2 x (List.mem_filter.mp hx).1 y (List.mem_filter.mp hy).1 z (List.mem_filter.mp hz).1
  have le := (cut m (3*m) T ht).2
  have eq : B.length + pre T m = (mask m B).length + T.length := by
    unfold T pre mask keep
    clear ht le hb T
    induction B with
    | nil => simp
    | cons a B ih =>
      by_cases h : a < m
      · have h' : a < 4*m := by omega
        simp at ih
        simp [h,h'] <;> omega
      · by_cases h' : a < 4*m
        · have h'' : ¬ 4*m ≤ a := by omega
          simp at ih
          simp [h,h',h''] <;> omega
        · have h'' : 4*m ≤ a := by omega
          simp at ih
          simp [h,h',h''] <;> omega
  unfold pre at eq
  omega

theorem mul_le (a m : Nat) : r (a*m) ≤ a*r m := by
  induction a with
  | zero => simpa using r_le 0
  | succ a ih =>
    rw [Nat.succ_mul, Nat.succ_mul]
    have := subadd (a*m) m
    omega

/-- The reserve e covers every way to split the old interval. -/
def Rich (m s e : Nat) : Prop := ∀ x ≤ m, r m + r x + r (m-x) + e ≤ 4*s

theorem half {m s e : Nat} (h : Rich m s e) : 2*r m + e ≤ 4*s := by
  have := h 0 (by omega)
  rw [Nat.sub_zero] at this
  omega

theorem grow {m s e : Nat} (h : Rich m s e) (k : Nat) :
    ∀ x ≤ (k+1)*m, r x + r ((k+1)*m-x) + r m + e ≤ 4*s + k*r m := by
  induction k with
  | zero =>
    intro x hx
    simp only [Nat.zero_add,Nat.one_mul,Nat.zero_mul] at *
    have := h x hx
    omega
  | succ k ih =>
    intro x hx
    rw [Nat.succ_mul] at hx ⊢
    rw [Nat.succ_mul k (r m)]
    by_cases lo : x ≤ m
    · have a := h x lo
      have b := subadd ((k+1)*m) (m-x)
      rw [show (k+1)*m+(m-x) = (k+1)*m+m-x by omega] at b
      have := mul_le (k+1) m
      rw [Nat.succ_mul k (r m)] at this
      omega
    · have a := ih (x-m) (by omega)
      have b := subadd m (x-m)
      rw [show m+(x-m)=x by omega] at b
      rw [show (k+1)*m-(x-m) = (k+1)*m+m-x by omega] at a
      omega

theorem pureRich {m s e : Nat} (h : Rich m s e) :
    Rich (3*m) (s+r m) (e+(3*r m-r (3*m))) := by
  intro x hx
  have g := grow h 2 x hx
  rw [show 2+1=3 by decide] at g
  have := scale m
  omega

theorem burstRich {m s b : Nat} (h : Rich m s 0) (hb : 100*b ≥ 599*r m) :
    Rich (11*m) (s+b) (r (11*m)/4) := by
  intro x hx
  have g := grow h 10 x hx
  rw [show 10+1=11 by decide] at g
  have := mul_le 11 m
  omega

#print axioms good
#print axioms burstRich
end Burst
