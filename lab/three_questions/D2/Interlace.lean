/-
Two interlaced columns and a finite obstruction to slow variation.
All site counts are on [0,n), and the two translations are 0 and 2m+1.
-/
import Std
set_option autoImplicit false
namespace Interlace

abbrev Word := Nat → Prop

def Free (k D : Nat) (A : Word) : Prop :=
  ∀ x d : Nat, 0 < d → d ≤ D → (∀ i < k, A (x + i*d)) → False

def lift (m : Nat) (A : Word) : Word :=
  fun x => ∃ a, A a ∧ (x = 2*a ∨ x = 2*a + (2*m+1))

def Track (k r d : Nat) (A : Word) (p : Nat) : Prop :=
  ∀ j, 2*j+r < k → A (p+j*d)

def Aligned (m a b d : Nat) : Prop :=
  2*b + (2*m+1) = 2*a + d ∨ 2*b = 2*a + (2*m+1) + d

def Pair (k D m : Nat) (A : Word) : Prop :=
  ∃ a b d, 0 < d ∧ d ≤ 2*D ∧ d%2 = 1 ∧ Aligned m a b d ∧
    Track k 0 d A a ∧ Track k 1 d A b

variable {k D m a b x y d : Nat} {A W : Word}

theorem even_site : lift m A (2*a) ↔ A a := by
  constructor
  · rintro ⟨u,h,e⟩
    exact (show u = a by omega) ▸ h
  · exact fun h => ⟨a,h,.inl rfl⟩

theorem odd_site : lift m A (2*a+(2*m+1)) ↔ A a := by
  constructor
  · rintro ⟨u,h,e⟩
    exact (show u = a by omega) ▸ h
  · exact fun h => ⟨a,h,.inr rfl⟩

private theorem track_of_term {p r : Nat}
    (start : x + r*d = 2*p ∨ x + r*d = 2*p+(2*m+1))
    (hall : ∀ i < k, lift m A (x+i*d)) :
    Track k r d A p := by
  intro j hj
  have h := hall (2*j+r) hj
  rw [Nat.add_mul, Nat.mul_assoc] at h
  rcases start with he|he
  · rw [show x + (2*(j*d)+r*d) = 2*(p+j*d) by omega] at h
    exact even_site.mp h
  · rw [show x + (2*(j*d)+r*d) = 2*(p+j*d)+(2*m+1) by omega] at h
    exact odd_site.mp h

theorem no_pair (h : Free k (2*D) (lift m A)) : ¬ Pair k D m A := by
  rintro ⟨p,q,s,hs,hb,_,hal,t,u⟩
  have start : ∃ z, (z=2*p ∨ z=2*p+(2*m+1)) ∧
      (z+s=2*q ∨ z+s=2*q+(2*m+1)) := by
    rcases hal with hl|hr
    · exact ⟨2*p, .inl rfl, .inr hl.symm⟩
    · exact ⟨2*p+(2*m+1), .inr rfl, .inl hr.symm⟩
  obtain ⟨z,hz,hz'⟩ := start
  apply h z s hs hb
  intro i hi
  rcases (show ∃ j, i = 2*j ∨ i = 2*j+1 from ⟨i/2,by omega⟩) with ⟨j,hj|hj⟩
  · subst i
    rw [Nat.mul_assoc]
    exact ⟨p+j*s,t j (by omega),by omega⟩
  · subst i
    rw [Nat.add_mul,Nat.mul_assoc, Nat.one_mul]
    exact ⟨q+j*s,u j hi,by omega⟩

theorem characterize (hk : 2 ≤ k) :
    Free k (2*D) (lift m A) ↔ Free k D A ∧ ¬ Pair k D m A := by
  constructor
  · intro h
    refine ⟨?_,no_pair h⟩
    intro p s hs hb all
    apply h (2*p) (2*s) (by omega) (by omega)
    intro i hi
    rw [Nat.mul_left_comm i 2]
    exact ⟨p+i*s,all i hi,.inl (by omega)⟩
  · rintro ⟨hD,hp⟩ z s hs hb all
    have hz := all 0 (by omega)
    simp only [Nat.zero_mul,Nat.add_zero] at hz
    obtain ⟨p,_,start⟩ := hz
    by_cases h : s%2=0
    · have he : s=2*(s/2) := by omega
      apply hD p (s/2) (by omega) (by omega)
      intro i hi
      have cur := all i hi
      rw [he,Nat.mul_left_comm i 2] at cur
      rcases start with hz|hz
      · rw [show z + 2*(i*(s/2)) = 2*(p+i*(s/2)) by omega] at cur
        exact even_site.mp cur
      · rw [show z + 2*(i*(s/2)) = 2*(p+i*(s/2))+(2*m+1) by omega] at cur
        exact odd_site.mp cur
    · have hn := all 1 (by omega)
      simp only [Nat.one_mul] at hn
      obtain ⟨q,_,next⟩ := hn
      apply hp
      refine ⟨p,q,s,hs,hb,by omega,?_,track_of_term (x:=z) (m:=m) ?_ all,
        track_of_term (x:=z) (m:=m) ?_ all⟩
      · unfold Aligned
        omega
      · simpa only [Nat.zero_mul,Nat.add_zero] using start
      · simpa only [Nat.one_mul] using next

def Dec (W : Word) : Word := fun x => W (2*x)
def Period (q : Nat) (W : Word) : Prop := ∀ x, W (x+q) ↔ W x

theorem reverse_interlace (hk : 2 ≤ k) (hw : Free k (2*D) W)
    (hper : Period (2*m+1) W) : Free k D (Dec W) ∧ ¬ Pair k D m (Dec W) := by
  apply (characterize hk).mp
  intro z s hs hb all
  apply hw z s hs hb
  intro i hi
  obtain ⟨p,ha,hz|hz⟩ := all i hi
  · rw [hz]; exact ha
  · rw [hz]; exact (hper (2*p)).mpr ha

#print axioms characterize
#print axioms reverse_interlace
end Interlace
