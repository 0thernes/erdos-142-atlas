-- SPDX-License-Identifier: Apache-2.0
-- Alexander Stephen Donahue, 2026. Lean 4.35.0.
import UniformVariation

/-!
Interval doubling by counting terms on either side of a gap.
We use the actual interval maximum in UniformVariation, with its prime lift.
The three-prime representation is an explicit argument, never an axiom.
-/
set_option autoImplicit false
namespace PrimeBlocks
open IntervalGrowth

/-- A crossing progression has step at least g+1. Rule it out either by
its total span or by separate capacity bounds on the two blocks. -/
theorem join {k a b g : Nat} (hk : 3 ≤ k)
    (guard : a + g + b ≤ (k-1)*(g+1) ∨
      ∃ i j : Nat, i+j < k ∧ a ≤ i*(g+1) ∧ b ≤ j*(g+1)) :
    r k a + r k b ≤ r k (a+g+b) := by
  obtain ⟨S, si, sf, hs⟩ := maximizer k a
  obtain ⟨T, ti, tf, ht⟩ := maximizer k b
  let z := a+g
  let U := fun y => S y ∨ (z ≤ y ∧ T (y-z))
  have uf : Free k U := by
    intro h2 x d hd h
    by_cases hx : z ≤ x
    · apply tf h2 (x-z) d hd
      intro i hi
      rcases h i hi with left | right
      · have := si _ left
        unfold z at hx
        omega
      · rw [show x-z+i*d = x+i*d-z by omega]
        exact right.2
    by_cases small : d ≤ g
    · apply sf h2 x d hd
      intro i hi
      induction i with
      | zero =>
        have h0 := h 0 (by omega)
        simp only [Nat.zero_mul, Nat.add_zero] at h0 ⊢
        exact h0.resolve_right (fun e => hx e.1)
      | succ i ih =>
        have ht' := si _ (ih (by omega))
        rcases h (i+1) hi with left | right
        · exact left
        · have hh := right.1
          rw [Nat.succ_mul i d] at hh
          unfold z at hh
          omega
    have big : g+1 ≤ d := by omega
    have bound : ∀ i < k, x+i*d < z+b := by
      intro i hi
      rcases h i hi with left | right
      · have := si _ left
        unfold z
        omega
      · have := ti _ right.2
        omega
    rcases guard with span | ⟨i,j,ij,ai,bj⟩
    · have hb := bound (k-1) (by omega)
      have := Nat.mul_le_mul_left (k-1) big
      unfold z at hb
      omega
    · have hz : z ≤ x+i*d := by
        rcases h i (by omega) with left | right
        · have := si _ left
          have := Nat.mul_le_mul_left i big
          omega
        · exact right.1
      have hb := bound (i+j) ij
      rw [Nat.add_mul] at hb
      have := Nat.mul_le_mul_left j big
      omega
  have ha : count S a ≤ count U z := by
    have hu : count S a ≤ count U a := count_mono (fun _ _ hy => Or.inl hy)
    exact Nat.le_trans hu (count_interval (by unfold z; omega))
  have hb : count T b ≤ count (fun y => U (z+y)) b := by
    apply count_mono
    intro y _ hy
    exact Or.inr ⟨by omega, by simpa using hy⟩
  have hu := upper (n := z+b) uf
  rw [count_add] at hu
  change r k a + r k b ≤ r k (z+b)
  omega

theorem capacity {k a b W : Nat} (i j : Nat) (hk : i+j < k) (h3 : 3 ≤ k)
    (hw : a+b ≤ W) (ha : a ≤ i*(W-(a+b)+1)) (hb : b ≤ j*(W-(a+b)+1)) :
    r k a + r k b ≤ r k W := by
  have h := join (a:=a) (b:=b) (g:=W-(a+b)) h3 (Or.inr ⟨i,j,hk,ha,hb⟩)
  rwa [show a+(W-(a+b))+b = W by omega] at h

private theorem split (k a b c : Nat) (h : a ≤ b+c) :
    r k a ≤ r k b + r k c := Nat.le_trans (mono h) (sub k b c)

/-- Squared form of the golden ratio, valid also at zero. -/
theorem golden {k : Nat} (hk : 6 ≤ k) (N : Nat) :
    r k N * r k N ≤ (r k (2*N) - r k N) * r k (2*N) := by
  induction N using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n
      have z : r k 0 = 0 := by
        obtain ⟨S, _, _, h⟩ := maximizer k 0
        simpa [count] using h.symm
      simp [z]
    let q := n/3
    let b := n-q
    have small := ih q (by unfold q; omega)
    have glueN : r k n + r k b ≤ r k (2*n) :=
      capacity 3 2 (by omega) (by omega) (by unfold b q; omega)
        (by unfold b q; omega) (by unfold b q; omega)
    have subN := split k n b q (by unfold b; omega)
    have ge : r k (2*q) ≤ r k b := mono (by unfold b q; omega)
    have gy : r k q ≤ r k b := mono (by unfold b q; omega)
    have step : r k q * r k q ≤ (r k b - r k q) * r k b :=
      Nat.le_trans small (Nat.mul_le_mul (by omega) ge)
    have cover : r k q * r k n ≤ r k b * r k b := by
      have h := Nat.mul_le_mul_left (r k q) subN
      rw [Nat.mul_add] at h
      have eq : (r k b - r k q) * r k b + r k q * r k b = r k b * r k b := by
        rw [← Nat.add_mul, Nat.sub_add_cancel gy]
      omega
    have h := Nat.mul_le_mul_right (r k n) subN
    rw [Nat.add_mul] at h
    have hh : r k b * (r k n + r k b) ≤ (r k (2*n) - r k n) * r k (2*n) :=
      Nat.mul_le_mul (by omega) glueN
    rw [Nat.mul_add] at hh
    omega

#print axioms join
#print axioms golden


/-- If the gap can be packed m times, it costs at most 2/(m+1) in the ratio. -/
theorem amplify {k n m : Nat} (hk : 3 ≤ k)
    (pack : ∀ g : Nat, (k-1)*g ≤ 2*n → m*r k g ≤ r k (2*n)) :
    2*m*r k n ≤ (m+1)*r k (2*n) := by
  let g := (2*n)/(k-1)
  have lo : (k-1)*g ≤ 2*n := Nat.mul_div_le _ _
  have hi : 2*n ≤ (k-1)*(g+1) := by
    have h := Nat.div_add_mod (2*n) (k-1)
    have rlt := Nat.mod_lt (2*n) (show 0 < k-1 by omega)
    rw [Nat.mul_add, Nat.mul_one]
    unfold g
    omega
  have gn : g ≤ n := by
    have : 2*g ≤ (k-1)*g := Nat.mul_le_mul_right g (by omega)
    omega
  have eq : n+g+(n-g) = 2*n := by omega
  have h := join (a:=n) (b:=n-g) (g:=g) hk (Or.inl (by omega))
  rw [eq] at h
  have s := split k n (n-g) g (by omega)
  have e : r k n + r k n ≤ r k (2*n) + r k g := by omega
  have u := Nat.mul_le_mul_left m e
  rw [Nat.mul_add, Nat.mul_add] at u
  have v := pack g lo
  rw [Nat.mul_assoc, Nat.two_mul, Nat.add_mul, Nat.one_mul]
  omega

/-- One prime, with the last strip removed when needed. -/
theorem strip {k p c : Nat} (hp : IsPrime p) (hpk : p ≤ k)
    (hc : c+1 = p ∨ c+2 = p) (g : Nat) :
    c*r k g ≤ r k ((c+1)*g) := by
  have lift := primeLift (fullCycle hp) hpk g
  rcases hc with he | he
  · rw [show c = p-1 by omega, show p-1+1=p by omega]
    exact lift
  · have u := sub k ((c+1)*g) g
    rw [show (c+1)*g+g = p*g by rw [← Nat.succ_mul]; exact congrArg (· * g) he] at u
    rw [show p-1=c+1 by omega, Nat.succ_mul] at lift
    omega

theorem onePrime {p k c : Nat} (hp : IsPrime p) (hpk : p ≤ k)
    (hc : c+1 = p ∨ c+2 = p) (h : c+2 ≤ k) (hk : 3 ≤ k) (n : Nat) :
    2*c*r k n ≤ (c+1)*r k (2*n) := by
  apply amplify hk
  intro g hg
  have w : (c+1)*g ≤ (k-1)*g := Nat.mul_le_mul_right g (by omega)
  exact Nat.le_trans (strip hp hpk hc g) (mono (by omega))

/-- Each prime supplies a block, two internal gaps cost two units,
and an optional one-unit trim makes the construction work for odd k. -/
theorem threePrimes {k p q t : Nat} (hk : 9 ≤ k)
    (hp : IsPrime p) (hq : IsPrime q) (ht : IsPrime t)
    (sum : p+q+t = k-3 ∨ p+q+t = k-2) (n : Nat) :
    2*(k-6)*r k n ≤ (k-5)*r k (2*n) := by
  have hp2 := hp.1
  have hq2 := hq.1
  have ht2 := ht.1
  rw [show k-5 = k-6+1 by omega]
  apply amplify (by omega)
  intro g hg
  let c := k-4-p-q
  have hc : c+1=t ∨ c+2=t := by unfold c; omega
  have e : p+1+q+1+(c+1) = k-1 := by unfold c; omega
  have mass : (p-1)+(q-1)+c = k-6 := by unfold c; omega
  have width : p*g+g+q*g+g+(c+1)*g = (k-1)*g := by
    have eq := congrArg (fun x => x*g) e
    simpa only [Nat.add_mul, Nat.one_mul] using eq
  have lim : (k-1)*g ≤ (k-1)*(g+1) := Nat.mul_le_mul_left _ (by omega)
  have A := primeLift (k:=k) (fullCycle hp) (by omega) g
  have B := primeLift (k:=k) (fullCycle hq) (by omega) g
  have C := strip (k:=k) ht (by omega) hc g
  have AB := join (k:=k) (a:=p*g) (b:=q*g) (g:=g) (by omega) (Or.inl (by omega))
  have ABC := join (k:=k) (a:=p*g+g+q*g) (b:=(c+1)*g) (g:=g)
    (by omega) (Or.inl (by omega))
  rw [width] at ABC
  have target : r k ((k-1)*g) ≤ r k (2*n) := mono hg
  rw [← mass, Nat.add_mul, Nat.add_mul]
  omega

/-- Exact external input used in the paper. -/
def Ternary : Prop := ∀ u : Nat, 5 < u → u % 2 = 1 →
  ∃ p q t : Nat, IsPrime p ∧ IsPrime q ∧ IsPrime t ∧ p+q+t = u

theorem uniform (h : Ternary) {k : Nat} (hk : 9 ≤ k) (n : Nat) :
    2*(k-6)*r k n ≤ (k-5)*r k (2*n) := by
  let u := if k%2 = 0 then k-3 else k-2
  have hu : 5 < u ∧ u%2 = 1 ∧ (u=k-3 ∨ u=k-2) := by
    unfold u
    split <;> omega
  obtain ⟨p,q,t,hp,hq,ht,hs⟩ := h u hu.1 hu.2.1
  exact threePrimes hk hp hq ht (by rw [hs]; exact hu.2.2) n

#print axioms amplify
#print axioms onePrime
#print axioms threePrimes
#print axioms uniform


private theorem prime7 : IsPrime 7 := by
  refine ⟨by decide, ?_⟩
  intro a b h
  have table : ∀ i : Fin 7, ∀ j : Fin 7,
      (i.val*j.val)%7 = 0 → i.val = 0 ∨ j.val = 0 := by decide
  have he := Nat.mod_eq_zero_of_dvd h
  rw [Nat.mul_mod] at he
  rcases table ⟨a%7, by omega⟩ ⟨b%7, by omega⟩ he with e | e
  · exact Or.inl (Nat.dvd_of_mod_eq_zero e)
  · exact Or.inr (Nat.dvd_of_mod_eq_zero e)

theorem seven {k : Nat} (hk : 7 ≤ k) (n : Nat) :
    5*r k n ≤ 3*r k (2*n) := by
  have h := onePrime (c:=5) prime7 hk (by decide) hk (by omega) n
  omega

theorem eight {k : Nat} (hk : 8 ≤ k) (n : Nat) :
    12*r k n ≤ 7*r k (2*n) :=
  onePrime (c:=6) prime7 (by omega) (by decide) hk (by omega) n

#print axioms seven
#print axioms eight

end PrimeBlocks
