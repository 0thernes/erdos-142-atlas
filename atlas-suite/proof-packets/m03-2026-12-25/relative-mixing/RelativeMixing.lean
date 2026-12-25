import Wave8Apex.Core
namespace M03.RelativeMixing
open Wave8Apex
set_option autoImplicit false
set_option maxHeartbeats 2000000

theorem one_hot {β : Type} [DecidableEq β] (keys : List β) (z : β)
    (hn : keys.Nodup) (hz : z ∈ keys) :
    sumInt keys (fun t => if t=z then 1 else 0) = 1 := by
  induction keys with
  | nil => simp at hz
  | cons k ks ih =>
    have hnd := List.nodup_cons.mp hn
    by_cases he : k=z
    · subst k
      have hzero : sumInt ks (fun t => if t=z then 1 else 0) = 0 := by
        calc
          _ = sumInt ks (fun _ => 0) := sumInt_congr ks (fun t ht => by
            have hne : t ≠ z := fun he => hnd.1 (he ▸ ht)
            simp [hne])
          _ = 0 := by rw [sumInt_const]; simp
      simp [sumInt, hzero]
    · have hz' : z ∈ ks := by
        rcases List.mem_cons.mp hz with h | h
        · exact False.elim (he h.symm)
        · exact h
      simp [sumInt, he, ih hnd.2 hz']

def bucket {α β : Type} [DecidableEq β] (labels : List α)
    (key : α → α → β) (f : α → Int) (t : β) : Int :=
  sumInt labels (fun a => sumInt labels (fun b => if key a b=t then f a*f b else 0))

theorem bucket_mass {α β : Type} [DecidableEq β]
    (labels : List α) (keys : List β) (key : α → α → β) (f : α → Int)
    (hn : keys.Nodup) (hc : ∀ a b, key a b ∈ keys) :
    sumInt keys (bucket labels key f) = (sumInt labels f)^2 := by
  have hw : ∀ a b, sumInt keys (fun t => if key a b=t then f a*f b else 0) = f a*f b := by
    intro a b
    calc
      _ = sumInt keys (fun t => (if t=key a b then 1 else 0) * (f a*f b)) := by
        apply sumInt_congr
        intro t _
        by_cases he : t=key a b
        · subst t; simp
        · have he' : key a b ≠ t := Ne.symm he
          simp [he, he']
      _ = f a*f b := by rw [sumInt_mul_right, one_hot keys (key a b) hn (hc a b), Int.one_mul]
  calc
    sumInt keys (bucket labels key f) =
        sumInt labels (fun a => sumInt labels (fun b => sumInt keys (fun t => if key a b=t then f a*f b else 0))) := by
      unfold bucket
      rw [sumInt_swap]
      apply sumInt_congr
      intro a _
      rw [sumInt_swap]
    _ = sumInt labels (fun a => sumInt labels (fun b => f a*f b)) := by
      exact sumInt_congr labels (fun a _ => sumInt_congr labels (fun b _ => hw a b))
    _ = (sumInt labels f)^2 := by
      have hinner : ∀ a, sumInt labels (fun b => f a*f b) = f a * sumInt labels f :=
        fun a => sumInt_mul_left labels (f a) f
      rw [sumInt_congr labels (fun a _ => hinner a), sumInt_mul_right]
      grind

-- Any exact weighted pair-key collision law has fourth-moment positivity.
-- In the quadratic label model the key is (a - 3b), and equality of
-- two keys is the single compatible third-difference relation.
theorem bucket_fourth_moment {α β : Type} [DecidableEq β]
    (labels : List α) (keys : List β) (key : α → α → β) (f : α → Int)
    (hn : keys.Nodup) (hc : ∀ a b, key a b ∈ keys) :
    (sumInt labels f)^4 ≤ (keys.length : Int) *
      sumInt keys (fun t => (bucket labels key f t)^2) := by
  have h := cauchy_schwarz_const_int keys (bucket labels key f)
  rw [bucket_mass labels keys key f hn hc] at h
  have he : ((sumInt labels f)^2)^2 = (sumInt labels f)^4 := by grind
  rw [he] at h
  exact h

theorem fin_label_fourth_moment (n : Nat) (key : Fin n → Fin n → Fin n)
    (f : Fin n → Int) :
    (sumInt (List.finRange n) f)^4 ≤ (n : Int) *
      sumInt (List.finRange n) (fun t => (bucket (List.finRange n) key f t)^2) := by
  simpa only [List.length_finRange] using
    bucket_fourth_moment (List.finRange n) (List.finRange n) key f
      (List.nodup_finRange n) (fun a b => List.mem_finRange (key a b))

def pairList {α : Type} (labels : List α) : List (α × α) :=
  labels.flatMap (fun a => labels.map (fun b => (a,b)))

theorem bucket_pair_list {α β : Type} [DecidableEq β]
    (labels : List α) (key : α → α → β) (f : α → Int) (t : β) :
    bucket labels key f t =
      sumInt (pairList labels) (fun u => if key u.1 u.2=t then f u.1 * f u.2 else 0) := by
  unfold bucket pairList
  rw [sumInt_flatMap]
  apply sumInt_congr
  intro a _
  rw [sumInt_map]

def hist {γ β : Type} [DecidableEq β] (xs : List γ)
    (key : γ → β) (g : γ → Int) (t : β) : Int :=
  sumInt xs (fun u => if key u=t then g u else 0)

theorem hist_collision {γ β : Type} [DecidableEq β]
    (xs : List γ) (keys : List β) (key : γ → β) (g : γ → Int)
    (hn : keys.Nodup) (hc : ∀ u, key u ∈ keys) :
    sumInt keys (fun t => (hist xs key g t)^2) =
      sumInt xs (fun u => sumInt xs (fun v => if key u=key v then g u*g v else 0)) := by
  let h := fun t u => if key u=t then g u else 0
  have hexp : ∀ t, (hist xs key g t)^2 =
      sumInt xs (fun u => sumInt xs (fun v => h t u*h t v)) := by
    intro t
    have hi : ∀ u, sumInt xs (fun v => h t u*h t v) = h t u * sumInt xs (h t) :=
      fun u => sumInt_mul_left xs (h t u) (h t)
    rw [sumInt_congr xs (fun u _ => hi u), sumInt_mul_right]
    unfold hist
    change (sumInt xs (h t))^2 = sumInt xs (h t) * sumInt xs (h t)
    grind
  have hp : ∀ u v, sumInt keys (fun t => h t u*h t v) = if key u=key v then g u*g v else 0 := by
    intro u v
    by_cases he : key u=key v
    · rw [ite_eq_left he]
      calc
        _ = sumInt keys (fun t => (if t=key u then 1 else 0)*(g u*g v)) := by
          apply sumInt_congr
          intro t _
          by_cases ht : t=key u
          · subst t; simp [h,he]
          · have ht' : key u ≠ t := Ne.symm ht
            have hv' : key v ≠ t := fun hh => ht' (he.trans hh)
            simp [h,ht,ht',hv']
        _ = g u*g v := by rw [sumInt_mul_right, one_hot keys (key u) hn (hc u), Int.one_mul]
    · rw [ite_eq_right he]
      calc
        _ = sumInt keys (fun _ => 0) := by
          apply sumInt_congr
          intro t _
          by_cases ht : key u=t
          · have ht' : key v ≠ t := fun hv => he (ht.trans hv.symm)
            simp [h,ht,ht']
          · simp [h,ht]
        _ = 0 := by rw [sumInt_const]; simp
  calc
    _ = sumInt keys (fun t => sumInt xs (fun u => sumInt xs (fun v => h t u*h t v))) :=
      sumInt_congr keys (fun t _ => hexp t)
    _ = sumInt xs (fun u => sumInt xs (fun v => sumInt keys (fun t => h t u*h t v))) := by
      rw [sumInt_swap]
      apply sumInt_congr
      intro u _
      rw [sumInt_swap]
    _ = _ := sumInt_congr xs (fun u _ => sumInt_congr xs (fun v _ => hp u v))

theorem direct_fourth_moment (n : Nat) (key : Fin n → Fin n → Fin n)
    (f : Fin n → Int) :
    (sumInt (List.finRange n) f)^4 ≤ (n : Int) *
      sumInt (pairList (List.finRange n)) (fun u =>
      sumInt (pairList (List.finRange n)) (fun v =>
        if key u.1 u.2=key v.1 v.2 then (f u.1*f u.2)*(f v.1*f v.2) else 0)) := by
  have h := fin_label_fourth_moment n key f
  have he : sumInt (List.finRange n) (fun t => (bucket (List.finRange n) key f t)^2) =
      sumInt (List.finRange n) (fun t => (hist (pairList (List.finRange n))
        (fun u => key u.1 u.2) (fun u => f u.1*f u.2) t)^2) := by
    apply sumInt_congr
    intro t _
    unfold hist
    rw [bucket_pair_list]
  rw [he] at h
  have hc := hist_collision (pairList (List.finRange n)) (List.finRange n)
    (fun u => key u.1 u.2) (fun u => f u.1*f u.2)
    (List.nodup_finRange n) (fun u => List.mem_finRange (key u.1 u.2))
  rw [hc] at h
  exact h

def zkey (a b : Fin 5) : Fin 5 := ⟨(a.val+2*b.val)%5, Nat.mod_lt _ (by decide)⟩
theorem key_is_third_difference :
    ∀ a b c d : Fin 5,
    zkey a b = zkey d c ↔ (a.val+2*b.val+3*c.val+4*d.val)%5=0 := by decide

theorem vandermonde_nonzero :
    ∀ a b c : Fin 5,
      (a.val+b.val+c.val)%5=0 →
      (b.val+2*c.val)%5=0 →
      (b.val+4*c.val)%5=0 →
      a.val=0 ∧ b.val=0 ∧ c.val=0 := by decide

theorem rank_budget (m R : Nat) (h : 6*m+4 ≤ R) :
    25 * 25 * 5^(6*m) ≤ 5^R := by
  have h0 : 5^(6*m+4) ≤ 5^R := Nat.pow_le_pow_right (by decide) h
  rw [Nat.pow_add] at h0
  simpa [Nat.mul_comm, Nat.mul_assoc] using h0

theorem relative_factor_two_thirds : 2*13^5 ≤ 3*12^5 := by decide
theorem remaining_half (target model actual loss : Int)
    (hmodel : 2*target ≤ 3*model) (hloss : 6*loss ≤ target)
    (hactual : model-loss ≤ actual) : target ≤ 2*actual := by omega

-- Symmetric 2-by-2 coefficient blocks over F5. The Vandermonde
-- transform on the three character coefficients is a bijection.
def symRank (i : Nat) : Nat :=
  let a := i%5
  let b := (i/5)%5
  let c := (i/25)%5
  if a=0 ∧ b=0 ∧ c=0 then 0 else if (a*c)%5=(b*b)%5 then 1 else 2

theorem spectrum_rank0 : ((List.range 125).filter (fun i => symRank i == 0)).length = 1 := by decide
theorem spectrum_rank1 : ((List.range 125).filter (fun i => symRank i == 1)).length = 24 := by decide
theorem spectrum_rank2 : ((List.range 125).filter (fun i => symRank i == 2)).length = 100 := by decide

def spectrumBudget (m t : Nat) : Prop :=
  25*(5^(2*t)+24*5^t+100)^m ≤ 26*5^(2*t*m)

instance (m t : Nat) : Decidable (spectrumBudget m t) :=
  inferInstanceAs (Decidable (25*(5^(2*t)+24*5^t+100)^m ≤ 26*5^(2*t*m)))

set_option exponentiation.threshold 10000
theorem split_rank_1 : spectrumBudget 1 4 ∧ ¬spectrumBudget 1 3 := by decide
theorem split_rank_2 : spectrumBudget 2 5 ∧ ¬spectrumBudget 2 4 := by decide
theorem split_rank_4 : spectrumBudget 4 5 ∧ ¬spectrumBudget 4 4 := by decide
theorem split_rank_8 : spectrumBudget 8 6 ∧ ¬spectrumBudget 8 5 := by decide
theorem split_rank_16 : spectrumBudget 16 6 ∧ ¬spectrumBudget 16 5 := by decide
theorem split_rank_32 : spectrumBudget 32 7 ∧ ¬spectrumBudget 32 6 := by decide
theorem split_rank_64 : spectrumBudget 64 7 ∧ ¬spectrumBudget 64 6 := by decide

#print axioms spectrum_rank0
#print axioms spectrum_rank1
#print axioms spectrum_rank2
#print axioms split_rank_1
#print axioms split_rank_2
#print axioms split_rank_4
#print axioms split_rank_8
#print axioms split_rank_16
#print axioms split_rank_32
#print axioms split_rank_64
#print axioms one_hot
#print axioms bucket_mass
#print axioms bucket_fourth_moment
#print axioms fin_label_fourth_moment
#print axioms bucket_pair_list
#print axioms hist_collision
#print axioms direct_fourth_moment
#print axioms key_is_third_difference
#print axioms vandermonde_nonzero
#print axioms rank_budget
#print axioms relative_factor_two_thirds
#print axioms remaining_half
end M03.RelativeMixing
