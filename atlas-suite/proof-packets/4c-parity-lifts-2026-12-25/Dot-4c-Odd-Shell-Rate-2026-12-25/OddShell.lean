import Lean

theorem odd_base_zero_residual (B a b c k : Int)
    (hB : 1 < B) (hBo : B % 2 = 1)
    (ha : 0 ≤ a ∧ a < B) (hb : 0 ≤ b ∧ b < B) (hc : 0 ≤ c ∧ c < B)
    (hpab : a % 2 = b % 2) (hpcb : c % 2 = b % 2)
    (h : a + c - 2*b = B*k) : a + c = 2*b := by
  have hklo : -2 < k := by
    by_cases hn : k ≤ -2
    · have hm := Int.mul_le_mul_of_nonneg_left hn (show 0 ≤ B by omega)
      rw [Int.mul_comm B (-2)] at hm
      omega
    · omega
  have hkhi : k < 2 := by
    by_cases hn : 2 ≤ k
    · have hm := Int.mul_le_mul_of_nonneg_left hn (show 0 ≤ B by omega)
      rw [Int.mul_comm B 2] at hm
      omega
    · omega
  have hev : (a+c-2*b)%2=0 := by omega
  rw [h, Int.mul_emod, hBo] at hev
  simp at hev
  have hk : k=0 := by omega
  rw [hk, Int.mul_zero] at h
  omega

def encode (B : Int) : List Int → Int
  | [] => 0
  | a::as => a+B*encode B as

def SqScore : List Int → Int
  | [] => 0
  | a::as => a*a+SqScore as

-- Actual local midpoint relation from any integer cyclic midpoint relation.
theorem peel_odd (B a b c X Y Z t : Int) (n : Nat)
    (hB : 1 < B) (hBo : B%2=1)
    (ha : 0≤a ∧ a<B) (hb : 0≤b ∧ b<B) (hc : 0≤c ∧ c<B)
    (hpab : a%2=b%2) (hpcb : c%2=b%2)
    (h : (a+B*X)+(c+B*Z)-2*(b+B*Y)=B^(n+1)*t) :
    a+c=2*b ∧ X+Z-2*Y=B^n*t := by
  rw [Int.pow_succ] at h
  have hres : a+c-2*b=B*(B^n*t-(X+Z-2*Y)) := by
    simp only [Int.mul_sub, Int.mul_add, Int.mul_left_comm, Int.mul_comm] at h ⊢
    have hm : B*(Y*2)=2*(B*Y) := by rw [← Int.mul_assoc, Int.mul_comm (B*Y) 2]
    omega
  have h0 := odd_base_zero_residual B a b c _ hB hBo ha hb hc hpab hpcb hres
  constructor
  · exact h0
  · have hz : B*(B^n*t-(X+Z-2*Y))=0 := by omega
    have hbne : B≠0 := by omega
    have hz' := Int.mul_eq_zero.mp hz
    exact by rcases hz' with hbad|ht; contradiction; omega

def boundedParity (B p : Int) (a : List Int) : Prop :=
  ∀ x ∈ a, 0≤x ∧ x<B ∧ x%2=p

def Midpoint : List Int → List Int → List Int → Prop
  | [],[],[] => True
  | a::as,b::bs,c::cs => a+c=2*b ∧ Midpoint as bs cs
  | _,_,_ => False

theorem cyclic_odd_coordinatewise (B p : Int)
    (hB : 1<B) (hBo : B%2=1)
    (xs ys zs : List Int) (t : Int)
    (hl1 : xs.length=ys.length) (hl2 : zs.length=ys.length)
    (hx : boundedParity B p xs) (hy : boundedParity B p ys)
    (hz : boundedParity B p zs)
    (h : encode B xs + encode B zs - 2*encode B ys = B^ys.length*t) :
    Midpoint xs ys zs := by
  induction ys generalizing xs zs with
  | nil =>
      cases xs with
      | nil => cases zs <;> simp_all [Midpoint]
      | cons => simp at hl1
  | cons b bs ih =>
      cases xs with
      | nil => simp at hl1
      | cons a as =>
        cases zs with
        | nil => simp at hl2
        | cons c cs =>
          have ha := hx a (by simp)
          have hb := hy b (by simp)
          have hc := hz c (by simp)
          simp only [encode, List.length_cons] at h
          have peeled := peel_odd B a b c (encode B as) (encode B bs) (encode B cs) t bs.length hB hBo ⟨ha.1,ha.2.1⟩ ⟨hb.1,hb.2.1⟩ ⟨hc.1,hc.2.1⟩ (ha.2.2.trans hb.2.2.symm) (hc.2.2.trans hb.2.2.symm) h
          exact ⟨peeled.1, ih as cs (by simpa using hl1) (by simpa using hl2)
            (fun x hx' => hx x (List.mem_cons_of_mem a hx'))
            (fun x hx' => hy x (List.mem_cons_of_mem b hx'))
            (fun x hx' => hz x (List.mem_cons_of_mem c hx')) peeled.2⟩

theorem midpoint_eq_iff_scalar (a b c : Int) (h : a+c=2*b) :
    2*(a*a)+2*(c*c)-4*(b*b)=(a-c)*(a-c) := by
  have hsq := congrArg (fun x : Int => x*x) h
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub] at hsq ⊢
  have hm : (2*b)*(2*b)=4*(b*b) := by
    rw [Int.mul_assoc, ← Int.mul_assoc b 2 b, Int.mul_comm b 2, Int.mul_assoc, ← Int.mul_assoc]
    rfl
  rw [hm] at hsq
  rw [Int.mul_comm c a] at hsq
  rw [Int.mul_comm c a]
  omega

theorem square_nonnegative (x : Int) : 0 ≤ x*x := by
  by_cases h : 0≤x
  · exact Int.mul_nonneg h h
  · have hn : 0≤ -x := by omega
    have hm := Int.mul_nonneg hn hn
    simpa [Int.mul_neg, Int.neg_mul] using hm

theorem midpoint_energy_nonnegative (xs ys zs : List Int)
    (h : Midpoint xs ys zs) :
    0 ≤ 2*SqScore xs + 2*SqScore zs - 4*SqScore ys := by
  induction xs generalizing ys zs with
  | nil => cases ys <;> cases zs <;> simp_all [Midpoint, SqScore]
  | cons a as ih =>
    cases ys with
    | nil => cases zs <;> simp_all [Midpoint]
    | cons b bs =>
      cases zs with
      | nil => simp_all [Midpoint]
      | cons c cs =>
        obtain ⟨h0, ht⟩ := h
        have hn := ih bs cs ht
        have hh := midpoint_eq_iff_scalar a b c h0
        have hs := square_nonnegative (a-c)
        simp only [SqScore]
        omega

theorem midpoint_equal_score_endpoints (xs ys zs : List Int)
    (h : Midpoint xs ys zs)
    (hs1 : SqScore xs = SqScore ys) (hs2 : SqScore zs = SqScore ys) :
    xs = zs := by
  induction xs generalizing ys zs with
  | nil => cases ys <;> cases zs <;> simp_all [Midpoint]
  | cons a as ih =>
    cases ys with
    | nil => cases zs <;> simp_all [Midpoint]
    | cons b bs =>
      cases zs with
      | nil => simp_all [Midpoint]
      | cons c cs =>
        obtain ⟨h0, ht⟩ := h
        have hn := midpoint_energy_nonnegative as bs cs ht
        have hh := midpoint_eq_iff_scalar a b c h0
        have hs := square_nonnegative (a-c)
        simp only [SqScore] at hs1 hs2
        have hzero : (a-c)*(a-c)=0 := by omega
        have heq : a=c := by
          rcases Int.mul_eq_zero.mp hzero with hm|hm <;> omega
        have hab : a=b := by omega
        have hbc : b=c := by omega
        subst b
        subst c
        have htail : as=cs := ih bs cs ht (by omega) (by omega)
        simp [htail]

theorem cyclic_equal_score_endpoints (B p : Int)
    (hB : 1<B) (hBo : B%2=1) (xs ys zs : List Int) (t : Int)
    (hl1 : xs.length=ys.length) (hl2 : zs.length=ys.length)
    (hx : boundedParity B p xs) (hy : boundedParity B p ys)
    (hz : boundedParity B p zs)
    (h : encode B xs + encode B zs - 2*encode B ys = B^ys.length*t)
    (hs1 : SqScore xs = SqScore ys) (hs2 : SqScore zs = SqScore ys) :
    xs=zs :=
  midpoint_equal_score_endpoints xs ys zs
    (cyclic_odd_coordinatewise B p hB hBo xs ys zs t hl1 hl2 hx hy hz h)
    hs1 hs2

#print axioms odd_base_zero_residual
#print axioms peel_odd
#print axioms cyclic_odd_coordinatewise
#print axioms midpoint_eq_iff_scalar
#print axioms midpoint_energy_nonnegative
#print axioms midpoint_equal_score_endpoints
#print axioms cyclic_equal_score_endpoints

theorem coordinatewise_encode_midpoint (B : Int) (xs ys zs : List Int)
    (h : Midpoint xs ys zs) :
    encode B xs + encode B zs = 2*encode B ys := by
  induction xs generalizing ys zs with
  | nil => cases ys <;> cases zs <;> simp_all [Midpoint, encode]
  | cons a as ih =>
    cases ys with
    | nil => cases zs <;> simp_all [Midpoint]
    | cons b bs =>
      cases zs with
      | nil => simp_all [Midpoint]
      | cons c cs =>
        obtain ⟨h0, ht⟩ := h
        have hh := congrArg (fun w => B*w) (ih bs cs ht)
        simp only [Int.mul_add, ← Int.mul_assoc] at hh
        rw [Int.mul_comm B 2, Int.mul_assoc] at hh
        simp only [encode]
        omega

theorem cyclic_terminal_carry_zero (B p : Int)
    (hB : 1<B) (hBo : B%2=1) (xs ys zs : List Int) (t : Int)
    (hl1 : xs.length=ys.length) (hl2 : zs.length=ys.length)
    (hx : boundedParity B p xs) (hy : boundedParity B p ys)
    (hz : boundedParity B p zs)
    (h : encode B xs + encode B zs - 2*encode B ys = B^ys.length*t) :
    t=0 := by
  have hm := coordinatewise_encode_midpoint B xs ys zs
    (cyclic_odd_coordinatewise B p hB hBo xs ys zs t hl1 hl2 hx hy hz h)
  have hzero : B^ys.length*t=0 := by omega
  have hn := Int.pow_ne_zero (show B≠0 by omega) (m := ys.length)
  rcases Int.mul_eq_zero.mp hzero with hbad|ht
  · contradiction
  · exact ht

#print axioms coordinatewise_encode_midpoint
#print axioms cyclic_terminal_carry_zero
