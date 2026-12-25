import Std
set_option autoImplicit false
namespace FourC.CyclicProduct

def Safe (M : Int) (A : Int → Prop) : Prop :=
  ∀ x y z : Int, A x → A y → A z → M ∣ x+z-2*y → x=y ∧ y=z

def Lift (M : Int) (A : Int → Prop) : Nat → Int → Prop
  | 0, x => x=0
  | n+1,x => ∃ a q : Int, A a ∧ Lift M A n q ∧ x=a+M*q

theorem product_safe (M : Int) (A : Int → Prop) (hM : M ≠ 0)
    (hA : Safe M A) (n : Nat) : Safe (M^n) (Lift M A n) := by
  induction n with
  | zero =>
    intro x y z hx hy hz _
    simp [Lift] at hx hy hz
    omega
  | succ n ih =>
    intro x y z hx hy hz h
    obtain ⟨a,q,ha,hq,rfl⟩ := hx
    obtain ⟨b,r,hb,hr,rfl⟩ := hy
    obtain ⟨c,s,hc,hs,rfl⟩ := hz
    obtain ⟨t,ht⟩ := h
    rw [Int.pow_succ] at ht
    have hlow : M ∣ a+c-2*b := by
      refine ⟨M^n*t-(q+s-2*r), ?_⟩
      grind
    obtain ⟨hab,hbc⟩ := hA a b c ha hb hc hlow
    have hhigh : M^n ∣ q+s-2*r := by
      refine ⟨t, ?_⟩
      have he : M * (q+s-2*r) = M * (M^n*t) := by grind
      exact Int.eq_of_mul_eq_mul_left hM he
    obtain ⟨hqr,hrs⟩ := ih q r s hq hr hs hhigh
    simp [hab,hbc,hqr,hrs]

theorem product_integer_safe (M : Int) (A : Int → Prop) (hM : M ≠ 0)
    (hA : Safe M A) (n : Nat) (x y z : Int)
    (hx : Lift M A n x) (hy : Lift M A n y) (hz : Lift M A n z)
    (he : x+z=2*y) : x=y ∧ y=z := by
  apply product_safe M A hM hA n x y z hx hy hz
  exact ⟨0, by omega⟩

theorem lift_bounds (M : Int) (A : Int → Prop) (hM : 0 < M)
    (hA : ∀ a, A a → 0≤a ∧ a<M) (n : Nat) (x : Int)
    (hx : Lift M A n x) : 0 ≤ x ∧ x < M^n := by
  induction n generalizing x with
  | zero => simp [Lift] at hx; simp [hx]
  | succ n ih =>
    obtain ⟨a,q,ha,hq,rfl⟩ := hx
    obtain ⟨ha0,ha1⟩ := hA a ha
    obtain ⟨hq0,hq1⟩ := ih q hq
    have hnon : 0 ≤ M*q := Int.mul_nonneg (by omega) hq0
    have hlt : M*q ≤ M*(M^n-1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    rw [Int.pow_succ]
    constructor
    · omega
    · grind

theorem unique_low_high (M a b q r : Int) (hM : 0 < M)
    (ha : 0 ≤ a ∧ a < M) (hb : 0 ≤ b ∧ b < M)
    (h : a+M*q=b+M*r) : a=b ∧ q=r := by
  have hm := congrArg (fun t : Int => t % M) h
  simp only [Int.add_mul_emod_self_left] at hm
  rw [Int.emod_eq_of_lt ha.1 ha.2, Int.emod_eq_of_lt hb.1 hb.2] at hm
  have hmul : M*q=M*r := by omega
  exact ⟨hm,Int.eq_of_mul_eq_mul_left (by omega) hmul⟩

def enc4 (M a b c d : Int) : Int := a+M*b+M*M*c+M*M*M*d

theorem four_block_cancellation (M a b c d e f : Int)
    (h1 : a+c=2*b) (h2 : d+f=2*e) :
    enc4 M a c d f + enc4 M c a f d = 2*enc4 M b b e e := by
  unfold enc4
  grind

theorem four_block_equal_histogram_score (g : Int → Int) (a b c d e f : Int)
    (H L : Int) (ha : g a=H) (hb : g b=H) (hc : g c=L)
    (hd : g d=H) (he : g e=L) (hf : g f=L) :
    g a+g c+g d+g f = g b+g b+g e+g e ∧
    g b+g b+g e+g e = g c+g a+g f+g d := by omega

theorem b15_mixed_APs :
    (5171:Int)+3433331=2*1719251 ∧ (5171:Int)+5331687=2*2668429 := by decide

theorem b15_concatenation_AP :
    let M : Int := 15^6
    let x := enc4 M 5171 3433331 5171 5331687
    let y := enc4 M 1719251 1719251 2668429 2668429
    let z := enc4 M 3433331 5171 5331687 5171
    x+z=2*y ∧ x≠y := by decide

def sqscore (B : Int) : Nat → Int → Int
  | 0, _ => 0
  | n+1, x => (x%B)*(x%B) + sqscore B n (x/B)

theorem b15_exact_scores :
    sqscore 15 6 5171 = 367 ∧ sqscore 15 6 1719251 = 367 ∧
    sqscore 15 6 3433331 = 355 ∧ sqscore 15 6 2668429 = 355 ∧
    sqscore 15 6 5331687 = 355 := by decide

theorem b15_arbitrary_block_score_equal (f : Int → Int) :
    let g := fun x => f (sqscore 15 6 x)
    g 5171+g 3433331+g 5171+g 5331687 = g 1719251+g 1719251+g 2668429+g 2668429 ∧
    g 1719251+g 1719251+g 2668429+g 2668429 = g 3433331+g 5171+g 5331687+g 5171 := by
  dsimp
  obtain ⟨ha,hb,hc,hd,he⟩ := b15_exact_scores
  rw [ha,hb,hc,hd,he]
  omega

#print axioms product_safe
#print axioms product_integer_safe
#print axioms lift_bounds
#print axioms unique_low_high
#print axioms four_block_cancellation
#print axioms four_block_equal_histogram_score
#print axioms b15_mixed_APs
#print axioms b15_concatenation_AP
#print axioms b15_exact_scores
#print axioms b15_arbitrary_block_score_equal
end FourC.CyclicProduct
