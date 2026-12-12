import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
Dyadic defects and shell oscillation of the actual progression-free maximum.
All counts are over [0,n). No external theorem about r_k is assumed.
-/
namespace Shell
noncomputable section
open Real

def count (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => count f n + f n

def Free (k : ℕ) (f : ℕ → ℕ) : Prop :=
  (∀ i, f i ≤ 1) ∧ ∀ a d : ℕ, 0 < d → ∃ j < k, f (a + j*d) = 0

theorem count_bound {k : ℕ} {f : ℕ → ℕ} (hf : Free k f) (n : ℕ) : count f n ≤ n := by
  induction n with
  | zero => simp [count]
  | succ n ih => rw [count]; exact Nat.add_le_add ih (hf.1 n)

theorem count_add (f : ℕ → ℕ) (a b : ℕ) :
    count f (a+b) = count f a + count (fun i => f (a+i)) b := by
  induction b with
  | zero => simp [count]
  | succ b ih => rw [← Nat.add_assoc, count, ih, count, Nat.add_assoc]

theorem freeAP {k : ℕ} {f : ℕ → ℕ} (hf : Free k f) (a d : ℕ) (hd : 0 < d) :
    Free k (fun i => f (a+i*d)) := by
  refine ⟨fun _ => hf.1 _, ?_⟩
  intro x t ht
  obtain ⟨j,hj,h⟩ := hf.2 (a+x*d) (t*d) (Nat.mul_pos ht hd)
  refine ⟨j,hj,?_⟩
  dsimp
  rwa [show a+(x+j*t)*d=a+x*d+j*(t*d) by ring]

theorem freeShift {k : ℕ} {f : ℕ → ℕ} (hf : Free k f) (a : ℕ) :
    Free k (fun i => f (a+i)) := by simpa using freeAP hf a 1 (by decide)

theorem max_exists (s : ℕ → Prop) (h : s 0) (b : ℕ) :
    ∃ y, s y ∧ y ≤ b ∧ ∀ x ≤ b, s x → x ≤ y := by
  induction b with
  | zero => exact ⟨0,h,le_rfl,fun _ hx _ => hx⟩
  | succ n ih =>
    by_cases hn : s (n+1)
    · exact ⟨n+1,hn,le_rfl,fun _ hx _ => hx⟩
    obtain ⟨y,hy,hyn,hmax⟩ := ih
    refine ⟨y,hy,by omega,?_⟩
    intro x hx h'
    have : x ≠ n+1 := fun he => hn (he ▸ h')
    exact hmax x (by omega) h'

variable {k : ℕ} (hk : 3 ≤ k)
include hk

theorem extremum (n : ℕ) :
    ∃ y, (∃ f, Free k f ∧ count f n = y) ∧ ∀ f, Free k f → count f n ≤ y := by
  have hz : count (fun _ => 0) n = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => simp [count,ih]
  obtain ⟨y,h,_,hm⟩ := max_exists (fun y => ∃ f, Free k f ∧ count f n = y)
    ⟨fun _ => 0, ⟨fun _ => Nat.zero_le _, fun _ _ _ => ⟨0,by omega,rfl⟩⟩, hz⟩ n
  exact ⟨y,h,fun f hf => hm _ (count_bound hf n) ⟨f,hf,rfl⟩⟩

def r (n : ℕ) : ℕ := Classical.choose (extremum hk n)

theorem attains (n : ℕ) : ∃ f, Free k f ∧ count f n = r hk n :=
  (extremum hk n).choose_spec.1

theorem maximal (n : ℕ) {f : ℕ → ℕ} (hf : Free k f) : count f n ≤ r hk n :=
  (extremum hk n).choose_spec.2 _ hf

theorem r_zero : r hk 0 = 0 := by
  obtain ⟨f,_,h⟩ := attains hk 0
  exact h.symm

theorem mono {m n : ℕ} (h : m ≤ n) : r hk m ≤ r hk n := by
  obtain ⟨f,hf,he⟩ := attains hk m
  have hu := maximal hk (m+(n-m)) hf
  rw [count_add, he, Nat.add_sub_of_le h] at hu
  omega

theorem r_pos {n : ℕ} (h : 0 < n) : 0 < r hk n := by
  let f := fun i : ℕ => if i=0 then 1 else 0
  have hf : Free k f := by
    refine ⟨fun i => by unfold f; split <;> omega, fun a d hd => ⟨1,by omega,?_⟩⟩
    simp [f, hd.ne']
  have hu := maximal hk 1 hf
  have h1 : count f 1 = 1 := by simp [count,f]
  have hm := mono hk (show 1 ≤ n by omega)
  omega

theorem subadd (a b : ℕ) : r hk (a+b) ≤ r hk a + r hk b := by
  obtain ⟨f,hf,he⟩ := attains hk (a+b)
  rw [← he, count_add]
  exact Nat.add_le_add (maximal hk a hf) (maximal hk b (freeShift hf a))

def lift (f : ℕ → ℕ) (i : ℕ) := if i % 3 = 2 then 0 else f (i / 3)

theorem free_lift {f : ℕ → ℕ} (hf : Free k f) : Free k (lift f) := by
  refine ⟨fun i => ?_, ?_⟩
  · unfold lift
    split
    · decide
    · exact hf.1 _
  intro a d hd
  by_cases hm : d % 3 = 0
  · have he : d = 3*(d/3) := by omega
    obtain ⟨j,hj,h⟩ := hf.2 (a/3) (d/3) (by omega)
    refine ⟨j,hj,?_⟩
    have hi : a+j*d = a+3*(j*(d/3)) := by
      calc
        _ = a+j*(3*(d/3)) := by rw [← he]
        _ = _ := by ring
    have he' : (a+j*d)/3 = a/3 + j*(d/3) := by omega
    simp [lift, he', h]
  have h : a%3=2 ∨ (a+d)%3=2 ∨ (a+2*d)%3=2 := by
    have ha : a%3=0 ∨ a%3=1 ∨ a%3=2 := by omega
    have ht : d%3=1 ∨ d%3=2 := by omega
    rcases ha with ha|ha|ha <;> rcases ht with ht|ht <;> omega
  rcases h with h|h|h
  · exact ⟨0,by omega,by simp [lift,h]⟩
  · exact ⟨1,by omega,by simp [lift,h]⟩
  · exact ⟨2,by omega,by simp [lift,h]⟩

omit hk in
theorem count_lift (f : ℕ → ℕ) (n : ℕ) : count (lift f) (3*n) = 2*count f n := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    rw [show 3*(n+1)=3*n+1+1+1 by omega, count, count, count, ih, count]
    have h0 : 3*n%3 ≠ 2 := by omega
    have h1 : (3*n+1)%3 ≠ 2 := by omega
    have h2 : (3*n+1+1)%3 = 2 := by omega
    simp only [lift, ite_eq_right h0, ite_eq_right h1, ite_eq_left h2, show 3*n/3=n by omega,
      show (3*n+1)/3=n by omega]
    omega

theorem growth (n : ℕ) : 2*r hk n ≤ r hk (4*n) := by
  obtain ⟨f,hf,he⟩ := attains hk n
  have h := maximal hk (3*n) (free_lift hk hf)
  rw [count_lift, he] at h
  exact h.trans (mono hk (by omega))
