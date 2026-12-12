-- SPDX-License-Identifier: Apache-2.0
-- Alexander Stephen Donahue. AI-assisted research, Erdős 142.
import Windows
import Fusion
set_option autoImplicit false
namespace PowerFusion
open AdjacentWindows

/-- Integer part of the target log-defect scale. -/
structure Scale where
  L : Nat → Nat
  grow : ∀ a, ∃ B, ∀ n ≥ B, a ≤ L n
  control : ∀ H ≥ 2, ∃ C, 0 < C ∧ ∃ B, ∀ n ≥ B, ∀ y ≤ n^H, L y ≤ L n*C

def High (f : Scale) (k A : Nat) : Region := fun n => 2^(f.L n/A) * r k n ≤ n
def Low (f : Scale) (k A : Nat) : Region := fun n => n < 2^(f.L n/A) * r k n
def Lower (S : Region) (f : Scale) (k : Nat) := ∃ A > 0, Tail S (High f k A)
def Vanish (S : Region) (f : Scale) (k : Nat) := ∀ A > 0, Tail S (Low f k A)
def Settled (f : Scale) (k : Nat) (S : Region) := Lower S f k ∨ Vanish S f k

theorem low_back {k n y v w : Nat} (hn : 0 < n) (hy : n ≤ y)
    (low : y < 2^v * r k y) (budget : v+1 ≤ w) : n < 2^w * r k n := by
  apply Nat.lt_of_mul_lt_mul_right (a := y)
  calc
    n*y < n*(2^v * r k y) := Nat.mul_lt_mul_of_pos_left low hn
    _ = 2^v*(r k y*n) := by ac_rfl
    _ ≤ 2^v*(2*r k n*y) := Nat.mul_le_mul_left _ (density _ _ _ hn hy)
    _ = 2^(v+1)*r k n*y := by rw [Nat.pow_succ]; ac_rfl
    _ ≤ 2^w*r k n*y := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide) budget))

/-- If no subregion supports a uniform lower defect, any small
coefficient can be imposed on a smaller region of power windows. -/
theorem low_refine (S : Region) (ws : Wide S) (f : Scale) (k : Nat)
    (no : ¬ ∃ A > 0, Wide (fun n => S n ∧ High f k A n))
    (D : Nat) (hd : 0 < D) : Wide (fun n => S n ∧ Low f k D n) := by
  intro H hH b
  obtain ⟨C,hC,M,hM⟩ := f.control H hH
  obtain ⟨N,hN⟩ := f.grow D
  let A := D*2*C
  have hA : 0 < A := Nat.mul_pos (by omega) hC
  have miss : ∃ J ≥ 2, ∃ B : Nat, ¬ ∃ z ≥ B,
      ∀ n : Nat, n ≤ z → z ≤ n^J → S n ∧ High f k A n := by
    apply Classical.byContradiction
    intro hm
    apply no
    refine ⟨A,hA,?_⟩
    intro J hJ B
    exact Classical.byContradiction (fun h => hm ⟨J,hJ,B,h⟩)
  obtain ⟨J,hJ,B,hB⟩ := miss
  let T := b+M+N+1
  obtain ⟨z,hz,win⟩ := ws (H*J) (by
    have := Nat.mul_le_mul hH hJ
    omega) (B+T^(H*J)+1)
  have excl : ∃ y ≤ z, z ≤ y^J ∧ Low f k A y := by
    apply Classical.byContradiction
    intro he
    apply hB
    refine ⟨z,by omega,?_⟩
    intro y l u
    have yp : 0 < y := by
      by_cases h : y = 0
      · rw [h, Nat.zero_pow (by omega : 0 < J)] at u; omega
      · omega
    have le : J ≤ H*J := by simpa using Nat.mul_le_mul_right J (show 1 ≤ H by omega)
    exact ⟨win y l (Nat.le_trans u (Nat.pow_le_pow_right yp le)),
      Nat.le_of_not_gt (fun h => he ⟨y,l,u,h⟩)⟩
  obtain ⟨y,l,u,low⟩ := excl
  have big (n : Nat) (yn : y ≤ n^H) : z ≤ n^(H*J) ∧ T < n := by
    have h : z ≤ n^(H*J) := by
      rw [Nat.pow_mul]
      exact Nat.le_trans u (Nat.pow_le_pow_left yn J)
    refine ⟨h, Nat.lt_of_not_le ?_⟩
    intro le
    have := Nat.pow_le_pow_left le (H*J)
    omega
  have yp : 0 < y := by
    by_cases h : y = 0
    · rw [h, Nat.zero_pow (by omega : 0 < J)] at u; omega
    · omega
  have ty := (big y (by simpa using Nat.pow_le_pow_right yp (show 1 ≤ H by omega))).2
  refine ⟨y,by unfold T at ty; omega,?_⟩
  intro n ny yn
  obtain ⟨zn,tn⟩ := big n yn
  unfold T at tn
  refine ⟨win n (Nat.le_trans ny l) zn, low_back (by omega) ny low ?_⟩
  have hv : f.L y/A ≤ f.L n/(D*2) := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < D*2)).mpr
    apply Nat.le_of_mul_le_mul_right _ hC
    rw [Nat.mul_assoc]
    exact Nat.le_trans (Nat.div_mul_le_self (f.L y) A) (hM n (by omega) y yn)
  have hu : 1 ≤ f.L n / D := (Nat.le_div_iff_mul_le hd).mpr (by
    rw [Nat.one_mul]; exact hN n (by omega))
  rw [← Nat.div_div_eq_div_mul (f.L n) D 2] at hv
  omega

theorem settled_refinable (f : Scale) (k : Nat) : Refinable (Settled f k) := by
  constructor
  · intro S ws
    by_cases h : ∃ A > 0, Wide (fun n => S n ∧ High f k A n)
    · obtain ⟨A,hA,w⟩ := h
      exact ⟨_,w,fun _ hn => hn.1,Or.inl ⟨A,hA,0,fun _ _ hn => hn.2⟩⟩
    · let T : Nat → Region := fun i n => S n ∧ Low f k (i+1) n
      have sub : ∀ i j, i ≤ j → Below (T j) (T i) := by
        intro i j hij n hn
        refine ⟨hn.1, Nat.lt_of_lt_of_le hn.2 ?_⟩
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
          (Nat.div_le_div_left (by omega : i+1 ≤ j+1) (by omega)))
      obtain ⟨U,wu,h0,tail⟩ := diagonal T
        (fun i => low_refine S ws f k h (i+1) (by omega)) sub
      refine ⟨U,wu,fun n hn => (h0 n hn).1,Or.inr ?_⟩
      intro A hA
      obtain ⟨b,hb⟩ := tail (A-1)
      refine ⟨b,?_⟩
      intro n hn hu
      have temp := (hb n hn hu).2
      rwa [Nat.sub_add_cancel hA] at temp
  · intro S T _ h st
    rcases st with ⟨A,ha,ub⟩ | vb
    · exact Or.inl ⟨A,ha,tail_trans h ub⟩
    · exact Or.inr (fun A ha => tail_trans h (vb A ha))

/-- The unconditional selection principle for the actual progression extrema.
The sequence of scales is chosen before the region. -/
theorem joint_profile (L : Nat → Scale) (S : Region) (ws : Wide S) :
    ∃ E, Wide E ∧ Below E S ∧ ∀ i k, Settled (L i) k E :=
  (fusion (fun i T => ∀ k, Settled (L i) k T) (fun i =>
    fusion (Settled (L i)) (settled_refinable (L i)))).1 S ws

theorem exclusive {E : Region} {f : Scale} {k : Nat} (we : Wide E)
    (h : Lower E f k) (v : Vanish E f k) : False := by
  obtain ⟨A,ha,b,hb⟩ := h
  obtain ⟨c,hc⟩ := v A ha
  obtain ⟨n,hn,he⟩ := unbounded we (b+c)
  exact Nat.not_le_of_lt (hc n (by omega) he) (hb n (by omega) he)

def Decay (E : Region) (f : Scale) (j : Nat) :=
  ∃ D > 0, Tail E (fun n => 2^(f.L n/D) * r j n ≤ r (j+1) n)

theorem jump {E : Region} {f : Scale} {j : Nat} (a : Lower E f j)
    (b : Vanish E f (j+1)) : Decay E f j := by
  obtain ⟨A,ha,M,hm⟩ := a
  obtain ⟨N,hn⟩ := b (A*4) (by omega)
  obtain ⟨B,hb⟩ := f.grow A
  refine ⟨A*4,by omega,M+N+B+1,?_⟩
  intro n ng he
  apply transfer (by omega) (Nat.le_refl _) (hm n (by omega) he) (hn n (by omega) he)
  have hu : 1 ≤ f.L n/A := (Nat.le_div_iff_mul_le ha).mpr (by
    rw [Nat.one_mul]; exact hb n (by omega))
  rw [← Nat.div_div_eq_div_mul (f.L n) A 4]
  omega

theorem cut (P : Nat → Prop) (l u : Nat) (le : l ≤ u) (start : P l) (stop : ¬P u) :
    ∃ j, l ≤ j ∧ j < u ∧ P j ∧ ¬ P (j+1) := by
  induction u with
  | zero =>
    have h : l = 0 := by omega
    exact False.elim (stop (h ▸ start))
  | succ u ih =>
    have h : l ≤ u := by
      have hn : l ≠ u+1 := fun he => stop (he ▸ start)
      omega
    by_cases hp : P u
    · exact ⟨u,h,by omega,hp,stop⟩
    · obtain ⟨j,a,b,c,d⟩ := ih h hp
      exact ⟨j,a,by omega,c,d⟩

/-- One region handles every prescribed band. All endpoint assumptions
are size inequalities, without any adjacent ratio or real limit hypotheses. -/
theorem common_windows (L : Nat → Scale) (lo hi : Nat → Nat)
    (range : ∀ i, 3 ≤ lo i ∧ lo i < hi i)
    (left : ∀ i, Lower (fun _ => True) (L i) (lo i))
    (right : ∀ i, Vanish (fun _ => True) (L i) (hi i))
    (S : Region) (ws : Wide S) :
    ∃ E, Wide E ∧ Below E S ∧ ∀ i, ∃ j, lo i ≤ j ∧ j < hi i ∧ Decay E (L i) j := by
  obtain ⟨E,we,sub,all⟩ := joint_profile L S ws
  refine ⟨E,we,sub,?_⟩
  intro i
  have trivialTail : Tail E (fun _ => True) := ⟨0,fun _ _ _ => trivial⟩
  have base : Lower E (L i) (lo i) := by
    obtain ⟨A,ha,hA⟩ := left i
    exact ⟨A,ha,tail_trans trivialTail hA⟩
  have top : Vanish E (L i) (hi i) :=
    fun A ha => tail_trans trivialTail (right i A ha)
  obtain ⟨j,hj,hk,low,h⟩ := cut (Lower E (L i)) _ _ (Nat.le_of_lt (range i).2)
    base (fun lower => exclusive we lower top)
  exact ⟨j,hj,hk,jump low ((all i (j+1)).resolve_left h)⟩

#print axioms low_refine
#print axioms joint_profile
#print axioms exclusive
#print axioms jump
#print axioms common_windows
end PowerFusion
