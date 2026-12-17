import Transfer
/-! Exact balancing for arithmetic progressions of digit blocks. -/
namespace Sharp
open Geometry Prefix
set_option maxHeartbeats 1000000
variable {q L U H V : Nat}

def Ach (q L U H V : Nat) (w : Nat → Nat) : Prop :=
  ∃ (d : Nat) (f : Nat → Nat), Affine f ∧
    (∀ i ≤ 4, f i < q^d) ∧ (∀ i ≤ 4, Word q L U H V d (f i)) ∧
    ∀ i ≤ 4, weight q (f i) d = w i

variable {w v : Nat → Nat}

theorem reflect {f : Nat → Nat} (h : Affine f) : Affine (fun i => f (4-i)) := by
  intro i hi
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
  · exact (Nat.add_comm _ _).trans (h 2 (by decide))
  · exact (Nat.add_comm _ _).trans (h 1 (by decide))
  · exact (Nat.add_comm _ _).trans (h 0 (by decide))

theorem Ach.rev (h : Ach q L U H V w) : Ach q L U H V (fun i => w (4-i)) := by
  obtain ⟨d,f,a,x,y,z⟩ := h
  exact ⟨d,fun i => f (4-i),reflect a,fun i _ => x _ (by omega),
    fun i _ => y _ (by omega),fun i _ => z _ (by omega)⟩

theorem bottom {x y d j : Nat} (hj : j < d) :
    digit q (x + y*q^d) j = digit q x j := by
  obtain ⟨k,hk⟩ := Nat.pow_dvd_pow q (show j+1 ≤ d by omega)
  unfold digit
  by_cases hq : 0 < q
  · rw [hk, Nat.pow_succ, show y * (q^j*q*k) = q^j * (q*(y*k)) by grind,
      Nat.add_mul_div_left _ _ (Nat.pow_pos hq), Nat.add_mul_mod_self_left]
  · have := Nat.eq_zero_of_not_pos hq
    subst q
    rw [Nat.zero_pow (by omega : 0 < d), Nat.mul_zero, Nat.add_zero]

theorem base_weight {x y d : Nat} : weight q (x+y*q^d) d = weight q x d := by
  have h (k : Nat) (hk : k ≤ d) : weight q (x+y*q^d) k = weight q x k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [weight, weight, bottom (by omega : k<d), ih (by omega)]
  exact h d (by omega)

theorem topDigit (hq : 0 < q) {x d : Nat} (hx : x < q^d) (y j : Nat) :
    digit q (x+y*q^d) (d+j) = digit q y j := by
  unfold digit
  rw [Nat.pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (Nat.pow_pos hq),
      Nat.div_eq_of_lt hx, Nat.zero_add]

theorem Ach.cut (a : Ach q L U H V w) (b : Ach q L U H V v) (hq : 0 < q) :
    ∃ (d k : Nat) (f : Nat → Nat), Affine f ∧
      (∀ i ≤ 4, f i < q^d) ∧ (∀ i ≤ 4, Word q L U H V d (f i)) ∧
      (∀ i ≤ 4, weight q (f i) d = w i + v i) ∧ k ≤ d ∧
      (∀ i ≤ 4, weight q (f i) k = w i) := by
  obtain ⟨d,f,hf,xf,yf,zf⟩ := a
  obtain ⟨e,g,hg,xg,yg,zg⟩ := b
  refine ⟨d+e,d,fun i => f i + g i*q^d, ?_, ?_, ?_, ?_, by omega, ?_⟩
  · intro i hi
    have a := hf i hi
    have b := congrArg (· * q^d) (hg i hi)
    dsimp at b ⊢
    grind
  · intro i hi
    have h := Nat.mul_le_mul_right (q^d) (show g i + 1 ≤ q^e from xg i hi)
    rw [Nat.add_mul, Nat.one_mul] at h
    rw [Nat.pow_add, Nat.mul_comm (q^d)]
    dsimp only; have := xf i hi
    omega
  · intro i hi j hj
    by_cases k : j < d
    · rw [bottom k]
      exact yf i hi j k
    · obtain ⟨r,rfl⟩ : ∃ r, j=d+r := ⟨j-d, by omega⟩
      rw [topDigit hq (xf i hi)]
      exact yg i hi r (by omega)
  · intro i hi
    have add (k : Nat) : weight q (f i+g i*q^d) (d+k) =
        weight q (f i) d + weight q (g i) k := by
      induction k with
      | zero => simp [weight,base_weight]
      | succ k ih =>
        rw [← Nat.add_assoc,weight,topDigit hq (xf i hi),ih,weight]
        omega
    rw [add,zf i hi,zg i hi]

  · intro i hi
    rw [base_weight,zf i hi]

theorem Ach.sum (a : Ach q L U H V w) (b : Ach q L U H V v) (hq : 0 < q) :
    Ach q L U H V (fun i => w i + v i) := by
  obtain ⟨d,_,f,a,s,w,z,_⟩ := a.cut b hq
  exact ⟨d,f,a,s,w,z⟩

theorem Ach.scale (h : Ach q L U H V w) (hq : 0 < q) (n : Nat) :
    Ach q L U H V (fun i => n*w i) := by
  induction n with
  | zero =>
    refine ⟨0,fun _ => 0,by simp [Affine],by simp,?_,by simp [weight]⟩
    intro i _ j hj; omega
  | succ n ih => simpa only [Nat.succ_mul] using ih.sum h hq

theorem doubledLine {f : Nat → Nat} (a : Affine f) {d : Nat} (hd : 0 < d)
    (space : ∀ i ≤ 4, f i < q^d) (words : ∀ i ≤ 4, Word q L U H V d (f i))
    (eq : ∀ i ≤ 4, weight q (f i) d = weight q (f 0) d)
    (pass : Pass q L U H V) : ∀ j < d, Affine (fun i => digit q (2*f i) j) := by
  have go (g : Nat → Nat) (ag : Affine g) (sg : ∀ i ≤ 4, g i < q^d)
      (wg : ∀ i ≤ 4, Word q L U H V d (g i))
      (eg : ∀ i ≤ 4, weight q (g i) d = weight q (g 0) d) (mono : g 0 ≤ g 1) :
      ∀ j < d, Affine (fun i => digit q (2*g i) j) := by
    let b := g 1 - g 0
    have r (i : Nat) (hi : i ≤ 4) : g 0 + i*b = g i := by
      have u := ag 0 (by decide)
      have v := ag 1 (by decide)
      have w := ag 2 (by decide)
      simp only [Nat.reduceAdd] at u v w
      unfold b
      rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 by omega) with rfl|rfl|rfl|rfl|rfl <;> omega
    by_cases z : 0 < b
    · have t := pass d (g 0) b hd z (fun i hi => by rw [r i hi]; exact sg i hi)
        (fun i hi => by rw [r i hi]; exact wg i hi) (fun i hi => by rw [r i hi]; exact eg i hi)
      intro j hj i hi
      have e := t j hj i hi
      dsimp only at e ⊢
      rwa [r i (by omega),r (i+2) (by omega),r (i+1) (by omega)] at e
    · have same (i : Nat) (hi : i ≤ 4) : g i = g 0 := by
        have := r i hi
        rw [show b=0 by omega, Nat.mul_zero,Nat.add_zero] at this
        exact this.symm
      intro j _ i hi
      simp only [same i (by omega),same (i+2) (by omega),same (i+1) (by omega),Nat.two_mul]
  by_cases h : f 0 ≤ f 1
  · exact go f a space words eq h
  · have u := a 0 (by decide)
    have v := a 1 (by decide)
    have w := a 2 (by decide)
    simp only [Nat.reduceAdd] at u v w
    have inv := go (fun i => f (4-i)) (reflect a) (fun i _ => space _ (by omega))
      (fun i _ => words _ (by omega)) (fun i _ => (eq _ (by omega)).trans (eq 4 (by decide)).symm)
      (show f 4 ≤ f 3 by omega)
    intro j hj i hi
    have t := reflect (inv j hj) i hi
    dsimp only at t
    rwa [show 4-(4-i)=i by omega,show 4-(4-(i+2))=i+2 by omega,
      show 4-(4-(i+1))=i+1 by omega] at t

end Sharp
