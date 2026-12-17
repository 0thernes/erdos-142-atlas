import Std
/-!
Integer certificates for the two signs on a grid with spacing one half.
The discovery script is external. All constructive witnesses and case splits
are checked by Lean on arbitrary inputs, independently of the script.
-/
namespace Sharp
set_option maxHeartbeats 4000000
structure Dense (q L U H V : Nat) : Prop where
  size : 6 ≤ q
  low : L ≤ U
  left : 2*U ≤ q
  right : q ≤ 2*H
  high : H ≤ V
  top : V ≤ q
  big : 3*q+5 < 5*((U-L)+(V-H))

structure Grid (q L U H V : Nat) where
  a : Nat
  b : Nat
  h : Nat → Nat
  hit : ∀ i ≤ 4, h i ≤ 5 ∧
    2*(q*(h i/2) + (if h i%2=0 then L else H)) ≤ a+i*b ∧
    a+i*b < 2*(q*(h i/2) + (if h i%2=0 then U else V))

def Up (q L U H V : Nat) : Prop :=
  ∃ r : Grid q L U H V, 2*(r.h 2%2) < r.h 0%2+r.h 4%2
def Down (q L U H V : Nat) : Prop :=
  ∃ r : Grid q L U H V, r.h 0%2+r.h 4%2 < 2*(r.h 2%2)

variable {q L U H V w v g : Nat}

private theorem chooseMax (a b c d e : Nat) :
    ∃ m : Nat, a ≤ m ∧ b ≤ m ∧ c ≤ m ∧ d ≤ m ∧ e ≤ m ∧
    (m=a ∨ m=b ∨ m=c ∨ m=d ∨ m=e) := by
  by_cases u : a ≤ b
  · by_cases r : b ≤ c
    · by_cases t : c ≤ d
      · by_cases z : d ≤ e
        · exact ⟨e,by omega⟩
        · exact ⟨d,by omega⟩
      · by_cases z : c ≤ e
        · exact ⟨e,by omega⟩
        · exact ⟨c,by omega⟩
    · by_cases t : b ≤ d
      · by_cases z : d ≤ e
        · exact ⟨e,by omega⟩
        · exact ⟨d,by omega⟩
      · by_cases z : b ≤ e
        · exact ⟨e,by omega⟩
        · exact ⟨b,by omega⟩
  · by_cases r : a ≤ c
    · by_cases t : c ≤ d
      · by_cases z : d ≤ e
        · exact ⟨e,by omega⟩
        · exact ⟨d,by omega⟩
      · by_cases z : c ≤ e
        · exact ⟨e,by omega⟩
        · exact ⟨c,by omega⟩
    · by_cases t : a ≤ d
      · by_cases z : d ≤ e
        · exact ⟨e,by omega⟩
        · exact ⟨d,by omega⟩
      · by_cases z : a ≤ e
        · exact ⟨e,by omega⟩
        · exact ⟨a,by omega⟩

private theorem start (b x y z r t : Nat) :
    ∃ a : Nat, x ≤ a ∧ y ≤ a+b ∧ z ≤ a+2*b ∧ r ≤ a+3*b ∧ t ≤ a+4*b ∧
      (a=x ∨ a+b=y ∨ a+2*b=z ∨ a+3*b=r ∨ a+4*b=t) := by
  obtain ⟨a,h0,h1,h2,h3,h4,ha⟩ := chooseMax x (y-b) (z-2*b) (r-3*b) (t-4*b)
  refine ⟨a,h0,by omega,by omega,by omega,by omega,?_⟩
  rcases ha with k|k|k|k|k <;> omega

private theorem h00011 (D : Dense q L U H V)
    (W : L+w=U) (T : H+v=V) (G : L+g=H)
    (h0 : 3*w ≥ 2*g + 2)
    (h1 : w + v ≥ g + 1)
    : Up q L U H V := by
  rcases D with ⟨hq,hL,hU,hH,hV,ht,hs⟩
  obtain ⟨z0,k0,s0⟩ : ∃ z : Nat, 1*z+(2*w) ≤ 2*g + 1 ∧ 2*g + 1 < 1*z+(2*w)+1 := ⟨((2*g + 1 - (2*w)) / 1),by omega⟩
  obtain ⟨b,b0,b1,b2,b3,b4,best⟩ := chooseMax z0 0 0 0 0
  obtain ⟨a,a0,a1,a2,a3,a4,top⟩ := start b (2*(0*q + L)) (2*(0*q + L)) (2*(0*q + L)) (2*(0*q + H)) (2*(0*q + H))
  let f : Nat → Nat := fun i => if i = 0 then 0 else if i = 1 then 0 else if i = 2 then 0 else if i = 3 then 1 else 1
  have hit : ∀ i ≤ 4, f i ≤ 5 ∧
      2*(q*(f i/2) + (if f i%2=0 then L else H)) ≤ a+i*b ∧
      a+i*b < 2*(q*(f i/2) + (if f i%2=0 then U else V)) := by
    intro i hi
    have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl <;> simp [f] <;> omega
  exact ⟨⟨a,b,f,hit⟩, by change 2*(0%2) < 0%2+1%2; decide⟩

private theorem h01233 (D : Dense q L U H V)
    (W : L+w=U) (T : H+v=V) (G : L+g=H)
    (h0 : w + v + g ≥ q + 2)
    (h1 : w + 3*v ≥ q + g + 2)
    : Up q L U H V := by
  rcases D with ⟨hq,hL,hU,hH,hV,ht,hs⟩
  obtain ⟨z0,k0,s0⟩ : ∃ z : Nat, 2*z+(2*w) ≤ 2*q + 2 ∧ 2*q + 2 < 2*z+(2*w)+2 := ⟨((2*q + 2 - (2*w)) / 2),by omega⟩
  obtain ⟨z1,k1,s1⟩ : ∃ z : Nat, 3*z+(2*w) ≤ 2*q + 2*g + 3 ∧ 2*q + 2*g + 3 < 3*z+(2*w)+3 := ⟨((2*q + 2*g + 3 - (2*w)) / 3),by omega⟩
  obtain ⟨z2,k2,s2⟩ : ∃ z : Nat, 1*z+(2*v + 2*g) ≤ 2*q + 1 ∧ 2*q + 1 < 1*z+(2*v + 2*g)+1 := ⟨((2*q + 1 - (2*v + 2*g)) / 1),by omega⟩
  obtain ⟨z3,k3,s3⟩ : ∃ z : Nat, 2*z+(2*v) ≤ 2*q + 2 ∧ 2*q + 2 < 2*z+(2*v)+2 := ⟨((2*q + 2 - (2*v)) / 2),by omega⟩
  obtain ⟨b,b0,b1,b2,b3,b4,best⟩ := chooseMax z0 z1 z2 z3 0
  obtain ⟨a,a0,a1,a2,a3,a4,top⟩ := start b (2*(0*q + L)) (2*(0*q + H)) (2*(1*q + L)) (2*(1*q + H)) (2*(1*q + H))
  let f : Nat → Nat := fun i => if i = 0 then 0 else if i = 1 then 1 else if i = 2 then 2 else if i = 3 then 3 else 3
  have hit : ∀ i ≤ 4, f i ≤ 5 ∧
      2*(q*(f i/2) + (if f i%2=0 then L else H)) ≤ a+i*b ∧
      a+i*b < 2*(q*(f i/2) + (if f i%2=0 then U else V)) := by
    intro i hi
    have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl <;> simp [f] <;> omega
  exact ⟨⟨a,b,f,hit⟩, by change 2*(2%2) < 0%2+3%2; decide⟩

private theorem h12234 (D : Dense q L U H V)
    (W : L+w=U) (T : H+v=V) (G : L+g=H)
    (h0 : 3*v + 3*g ≥ 2*q + 3)
    (h1 : q + 3*w ≥ 3*g + 2)
    (h2 : 3*w ≥ q + 2)
    : Up q L U H V := by
  rcases D with ⟨hq,hL,hU,hH,hV,ht,hs⟩
  obtain ⟨z0,k0,s0⟩ : ∃ z : Nat, 3*z+(2*v) ≤ 2*q + 3 ∧ 2*q + 3 < 3*z+(2*v)+3 := ⟨((2*q + 3 - (2*v)) / 3),by omega⟩
  obtain ⟨z1,k1,s1⟩ : ∃ z : Nat, 4*z+(2*v + 2*g) ≤ 4*q + 4 ∧ 4*q + 4 < 4*z+(2*v + 2*g)+4 := ⟨((4*q + 4 - (2*v + 2*g)) / 4),by omega⟩
  obtain ⟨z2,k2,s2⟩ : ∃ z : Nat, 1*z+(2*w) ≤ 2*g + 1 ∧ 2*g + 1 < 1*z+(2*w)+1 := ⟨((2*g + 1 - (2*w)) / 1),by omega⟩
  obtain ⟨z3,k3,s3⟩ : ∃ z : Nat, 2*z+(2*w) ≤ 2*q + 2 ∧ 2*q + 2 < 2*z+(2*w)+2 := ⟨((2*q + 2 - (2*w)) / 2),by omega⟩
  obtain ⟨z4,k4,s4⟩ : ∃ z : Nat, 1*z+(2*v + 2*g) ≤ 2*q + 1 ∧ 2*q + 1 < 1*z+(2*v + 2*g)+1 := ⟨((2*q + 1 - (2*v + 2*g)) / 1),by omega⟩
  obtain ⟨b,b0,b1,b2,b3,b4,best⟩ := chooseMax z0 z1 z2 z3 z4
  obtain ⟨a,a0,a1,a2,a3,a4,top⟩ := start b (2*(0*q + H)) (2*(1*q + L)) (2*(1*q + L)) (2*(1*q + H)) (2*(2*q + L))
  let f : Nat → Nat := fun i => if i = 0 then 1 else if i = 1 then 2 else if i = 2 then 2 else if i = 3 then 3 else 4
  have hit : ∀ i ≤ 4, f i ≤ 5 ∧
      2*(q*(f i/2) + (if f i%2=0 then L else H)) ≤ a+i*b ∧
      a+i*b < 2*(q*(f i/2) + (if f i%2=0 then U else V)) := by
    intro i hi
    have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl <;> simp [f] <;> omega
  exact ⟨⟨a,b,f,hit⟩, by change 2*(2%2) < 1%2+4%2; decide⟩

private theorem h12233 (D : Dense q L U H V)
    (W : L+w=U) (T : H+v=V) (G : L+g=H)
    (h0 : w + v + g ≥ q + 1)
    (h1 : 4*v + 4*g ≥ 3*q + 2)
    (h2 : 2*v + g ≥ q + 2)
    (h3 : 4*v ≥ q + 2)
    (h4 : 2*w ≥ g + 1)
    (h5 : w + v ≥ g + 1)
    : Up q L U H V := by
  rcases D with ⟨hq,hL,hU,hH,hV,ht,hs⟩
  obtain ⟨z0,k0,s0⟩ : ∃ z : Nat, 1*z+(2*v + 2*g) ≤ 2*q + 1 ∧ 2*q + 1 < 1*z+(2*v + 2*g)+1 := ⟨((2*q + 1 - (2*v + 2*g)) / 1),by omega⟩
  obtain ⟨z1,k1,s1⟩ : ∃ z : Nat, 3*z+(2*v) ≤ 2*q + 3 ∧ 2*q + 3 < 3*z+(2*v)+3 := ⟨((2*q + 3 - (2*v)) / 3),by omega⟩
  obtain ⟨z2,k2,s2⟩ : ∃ z : Nat, 1*z+(2*w) ≤ 2*g + 1 ∧ 2*g + 1 < 1*z+(2*w)+1 := ⟨((2*g + 1 - (2*w)) / 1),by omega⟩
  obtain ⟨b,b0,b1,b2,b3,b4,best⟩ := chooseMax z0 z1 z2 0 0
  obtain ⟨a,a0,a1,a2,a3,a4,top⟩ := start b (2*(0*q + H)) (2*(1*q + L)) (2*(1*q + L)) (2*(1*q + H)) (2*(1*q + H))
  let f : Nat → Nat := fun i => if i = 0 then 1 else if i = 1 then 2 else if i = 2 then 2 else if i = 3 then 3 else 3
  have hit : ∀ i ≤ 4, f i ≤ 5 ∧
      2*(q*(f i/2) + (if f i%2=0 then L else H)) ≤ a+i*b ∧
      a+i*b < 2*(q*(f i/2) + (if f i%2=0 then U else V)) := by
    intro i hi
    have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl <;> simp [f] <;> omega
  exact ⟨⟨a,b,f,hit⟩, by change 2*(2%2) < 1%2+3%2; decide⟩

private theorem h11222 (D : Dense q L U H V)
    (W : L+w=U) (T : H+v=V) (G : L+g=H)
    (h0 : 2*v + g ≥ q + 1)
    (h1 : w + 2*v + 2*g ≥ 2*q + 2)
    : Up q L U H V := by
  rcases D with ⟨hq,hL,hU,hH,hV,ht,hs⟩
  obtain ⟨z0,k0,s0⟩ : ∃ z : Nat, 1*z+(2*v + 2*g) ≤ 2*q + 1 ∧ 2*q + 1 < 1*z+(2*v + 2*g)+1 := ⟨((2*q + 1 - (2*v + 2*g)) / 1),by omega⟩
  obtain ⟨b,b0,b1,b2,b3,b4,best⟩ := chooseMax z0 0 0 0 0
  obtain ⟨a,a0,a1,a2,a3,a4,top⟩ := start b (2*(0*q + H)) (2*(0*q + H)) (2*(1*q + L)) (2*(1*q + L)) (2*(1*q + L))
  let f : Nat → Nat := fun i => if i = 0 then 1 else if i = 1 then 1 else if i = 2 then 2 else if i = 3 then 2 else 2
  have hit : ∀ i ≤ 4, f i ≤ 5 ∧
      2*(q*(f i/2) + (if f i%2=0 then L else H)) ≤ a+i*b ∧
      a+i*b < 2*(q*(f i/2) + (if f i%2=0 then U else V)) := by
    intro i hi
    have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl <;> simp [f] <;> omega
  exact ⟨⟨a,b,f,hit⟩, by change 2*(2%2) < 1%2+2%2; decide⟩

private theorem h11223 (D : Dense q L U H V)
    (W : L+w=U) (T : H+v=V) (G : L+g=H)
    (h0 : 2*v + g ≥ q + 1)
    (h1 : w + v + g ≥ q + 1)
    (h2 : 4*v ≥ q + 2)
    (h3 : w + v ≥ g + 2)
    (h4 : q + 4*w ≥ 4*g + 2)
    (h5 : 2*w ≥ g + 1)
    : Up q L U H V := by
  rcases D with ⟨hq,hL,hU,hH,hV,ht,hs⟩
  obtain ⟨z0,k0,s0⟩ : ∃ z : Nat, 1*z+(2*v + 2*g) ≤ 2*q + 1 ∧ 2*q + 1 < 1*z+(2*v + 2*g)+1 := ⟨((2*q + 1 - (2*v + 2*g)) / 1),by omega⟩
  obtain ⟨z1,k1,s1⟩ : ∃ z : Nat, 3*z+(2*v) ≤ 2*q + 3 ∧ 2*q + 3 < 3*z+(2*v)+3 := ⟨((2*q + 3 - (2*v)) / 3),by omega⟩
  obtain ⟨z2,k2,s2⟩ : ∃ z : Nat, 1*z+(2*w) ≤ 2*g + 1 ∧ 2*g + 1 < 1*z+(2*w)+1 := ⟨((2*g + 1 - (2*w)) / 1),by omega⟩
  obtain ⟨b,b0,b1,b2,b3,b4,best⟩ := chooseMax z0 z1 z2 0 0
  obtain ⟨a,a0,a1,a2,a3,a4,top⟩ := start b (2*(0*q + H)) (2*(0*q + H)) (2*(1*q + L)) (2*(1*q + L)) (2*(1*q + H))
  let f : Nat → Nat := fun i => if i = 0 then 1 else if i = 1 then 1 else if i = 2 then 2 else if i = 3 then 2 else 3
  have hit : ∀ i ≤ 4, f i ≤ 5 ∧
      2*(q*(f i/2) + (if f i%2=0 then L else H)) ≤ a+i*b ∧
      a+i*b < 2*(q*(f i/2) + (if f i%2=0 then U else V)) := by
    intro i hi
    have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl <;> simp [f] <;> omega
  exact ⟨⟨a,b,f,hit⟩, by change 2*(2%2) < 1%2+3%2; decide⟩

private theorem h11234 (D : Dense q L U H V)
    (W : L+w=U) (T : H+v=V) (G : L+g=H)
    (h0 : 4*v + g ≥ 2*q + 2)
    (h1 : 2*w ≥ g + 2)
    : Up q L U H V := by
  rcases D with ⟨hq,hL,hU,hH,hV,ht,hs⟩
  obtain ⟨z0,k0,s0⟩ : ∃ z : Nat, 2*z+(2*v) ≤ 2*q + 2 ∧ 2*q + 2 < 2*z+(2*v)+2 := ⟨((2*q + 2 - (2*v)) / 2),by omega⟩
  obtain ⟨z1,k1,s1⟩ : ∃ z : Nat, 3*z+(2*v + 2*g) ≤ 4*q + 3 ∧ 4*q + 3 < 3*z+(2*v + 2*g)+3 := ⟨((4*q + 3 - (2*v + 2*g)) / 3),by omega⟩
  obtain ⟨z2,k2,s2⟩ : ∃ z : Nat, 1*z+(2*w) ≤ 2*g + 1 ∧ 2*g + 1 < 1*z+(2*w)+1 := ⟨((2*g + 1 - (2*w)) / 1),by omega⟩
  obtain ⟨z3,k3,s3⟩ : ∃ z : Nat, 2*z+(2*w) ≤ 2*q + 2 ∧ 2*q + 2 < 2*z+(2*w)+2 := ⟨((2*q + 2 - (2*w)) / 2),by omega⟩
  obtain ⟨b,b0,b1,b2,b3,b4,best⟩ := chooseMax z0 z1 z2 z3 0
  obtain ⟨a,a0,a1,a2,a3,a4,top⟩ := start b (2*(0*q + H)) (2*(0*q + H)) (2*(1*q + L)) (2*(1*q + H)) (2*(2*q + L))
  let f : Nat → Nat := fun i => if i = 0 then 1 else if i = 1 then 1 else if i = 2 then 2 else if i = 3 then 3 else 4
  have hit : ∀ i ≤ 4, f i ≤ 5 ∧
      2*(q*(f i/2) + (if f i%2=0 then L else H)) ≤ a+i*b ∧
      a+i*b < 2*(q*(f i/2) + (if f i%2=0 then U else V)) := by
    intro i hi
    have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl <;> simp [f] <;> omega
  exact ⟨⟨a,b,f,hit⟩, by change 2*(2%2) < 1%2+4%2; decide⟩

private theorem h11233 (D : Dense q L U H V)
    (W : L+w=U) (T : H+v=V) (G : L+g=H)
    (h0 : 3*v + 3*g ≥ 2*q + 2)
    (h1 : 3*v ≥ q + 3)
    (h2 : q + 3*w ≥ 3*g + 2)
    : Up q L U H V := by
  rcases D with ⟨hq,hL,hU,hH,hV,ht,hs⟩
  obtain ⟨z0,k0,s0⟩ : ∃ z : Nat, 1*z+(2*v + 2*g) ≤ 2*q + 1 ∧ 2*q + 1 < 1*z+(2*v + 2*g)+1 := ⟨((2*q + 1 - (2*v + 2*g)) / 1),by omega⟩
  obtain ⟨z1,k1,s1⟩ : ∃ z : Nat, 2*z+(2*v) ≤ 2*q + 2 ∧ 2*q + 2 < 2*z+(2*v)+2 := ⟨((2*q + 2 - (2*v)) / 2),by omega⟩
  obtain ⟨z2,k2,s2⟩ : ∃ z : Nat, 1*z+(2*w) ≤ 2*g + 1 ∧ 2*g + 1 < 1*z+(2*w)+1 := ⟨((2*g + 1 - (2*w)) / 1),by omega⟩
  obtain ⟨b,b0,b1,b2,b3,b4,best⟩ := chooseMax z0 z1 z2 0 0
  obtain ⟨a,a0,a1,a2,a3,a4,top⟩ := start b (2*(0*q + H)) (2*(0*q + H)) (2*(1*q + L)) (2*(1*q + H)) (2*(1*q + H))
  let f : Nat → Nat := fun i => if i = 0 then 1 else if i = 1 then 1 else if i = 2 then 2 else if i = 3 then 3 else 3
  have hit : ∀ i ≤ 4, f i ≤ 5 ∧
      2*(q*(f i/2) + (if f i%2=0 then L else H)) ≤ a+i*b ∧
      a+i*b < 2*(q*(f i/2) + (if f i%2=0 then U else V)) := by
    intro i hi
    have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl <;> simp [f] <;> omega
  exact ⟨⟨a,b,f,hit⟩, by change 2*(2%2) < 1%2+3%2; decide⟩

theorem gridUp (D : Dense q L U H V) : Up q L U H V := by
  have ⟨hq,hL,hU,hH,hV,ht,hs⟩ := D
  obtain ⟨w,W⟩ : ∃ w : Nat, L+w=U := ⟨U-L,by omega⟩
  obtain ⟨v,T⟩ : ∃ v : Nat, H+v=V := ⟨V-H,by omega⟩
  obtain ⟨g,G⟩ : ∃ g : Nat, L+g=H := ⟨H-L,by omega⟩
  by_cases c1 : w + v ≥ g + 1
  · by_cases c2 : 3*w ≥ 2*g + 2
    · exact h00011 D W T G (by omega) (by omega)
    · by_cases c3 : w + 2*v + 2*g ≥ 2*q + 2
      · exact h11222 D W T G (by omega) (by omega)
      · by_cases c4 : q + 3*w ≥ 3*g + 2
        · by_cases c5 : w + v + g ≥ q + 2
          · by_cases c6 : w + 3*v ≥ q + g + 2
            · exact h01233 D W T G (by omega) (by omega)
            · by_cases c7 : 3*w ≥ q + 2
              · exact h12234 D W T G (by omega) (by omega) (by omega)
              · by_cases c8 : 2*w ≥ g + 1
                · by_cases c9 : 4*v + 4*g ≥ 3*q + 2
                  · exact h12233 D W T G (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                  · exact h11223 D W T G (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                · exact h11233 D W T G (by omega) (by omega) (by omega)
          · by_cases c6 : 3*v + 3*g ≥ 2*q + 2
            · exact h11233 D W T G (by omega) (by omega) (by omega)
            · exact h11234 D W T G (by omega) (by omega)
        · exact h01233 D W T G (by omega) (by omega)
  · by_cases c2 : q + 3*w ≥ 3*g + 2
    · by_cases c3 : 3*w ≥ q + 2
      · exact h12234 D W T G (by omega) (by omega) (by omega)
      · exact h11222 D W T G (by omega) (by omega)
    · exact h11222 D W T G (by omega) (by omega)

#print axioms gridUp
private theorem h00122 (D : Dense q L U H V)
    (W : L+w=U) (T : H+v=V) (G : L+g=H)
    (h0 : q + 3*w ≥ 3*g + 2)
    (h1 : 3*w ≥ q + 3)
    (h2 : 3*v + 3*g ≥ 2*q + 2)
    : Down q L U H V := by
  rcases D with ⟨hq,hL,hU,hH,hV,ht,hs⟩
  obtain ⟨z0,k0,s0⟩ : ∃ z : Nat, 1*z+(2*w) ≤ 2*g + 1 ∧ 2*g + 1 < 1*z+(2*w)+1 := ⟨((2*g + 1 - (2*w)) / 1),by omega⟩
  obtain ⟨z1,k1,s1⟩ : ∃ z : Nat, 2*z+(2*w) ≤ 2*q + 2 ∧ 2*q + 2 < 2*z+(2*w)+2 := ⟨((2*q + 2 - (2*w)) / 2),by omega⟩
  obtain ⟨z2,k2,s2⟩ : ∃ z : Nat, 1*z+(2*v + 2*g) ≤ 2*q + 1 ∧ 2*q + 1 < 1*z+(2*v + 2*g)+1 := ⟨((2*q + 1 - (2*v + 2*g)) / 1),by omega⟩
  obtain ⟨b,b0,b1,b2,b3,b4,best⟩ := chooseMax z0 z1 z2 0 0
  obtain ⟨a,a0,a1,a2,a3,a4,top⟩ := start b (2*(0*q + L)) (2*(0*q + L)) (2*(0*q + H)) (2*(1*q + L)) (2*(1*q + L))
  let f : Nat → Nat := fun i => if i = 0 then 0 else if i = 1 then 0 else if i = 2 then 1 else if i = 3 then 2 else 2
  have hit : ∀ i ≤ 4, f i ≤ 5 ∧
      2*(q*(f i/2) + (if f i%2=0 then L else H)) ≤ a+i*b ∧
      a+i*b < 2*(q*(f i/2) + (if f i%2=0 then U else V)) := by
    intro i hi
    have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl <;> simp [f] <;> omega
  exact ⟨⟨a,b,f,hit⟩, by change 0%2+2%2 < 2*(1%2); decide⟩

private theorem h00123 (D : Dense q L U H V)
    (W : L+w=U) (T : H+v=V) (G : L+g=H)
    (h0 : 4*w ≥ q + g + 2)
    (h1 : 2*v + g ≥ q + 2)
    : Down q L U H V := by
  rcases D with ⟨hq,hL,hU,hH,hV,ht,hs⟩
  obtain ⟨z0,k0,s0⟩ : ∃ z : Nat, 2*z+(2*w) ≤ 2*q + 2 ∧ 2*q + 2 < 2*z+(2*w)+2 := ⟨((2*q + 2 - (2*w)) / 2),by omega⟩
  obtain ⟨z1,k1,s1⟩ : ∃ z : Nat, 3*z+(2*w) ≤ 2*q + 2*g + 3 ∧ 2*q + 2*g + 3 < 3*z+(2*w)+3 := ⟨((2*q + 2*g + 3 - (2*w)) / 3),by omega⟩
  obtain ⟨z2,k2,s2⟩ : ∃ z : Nat, 1*z+(2*v + 2*g) ≤ 2*q + 1 ∧ 2*q + 1 < 1*z+(2*v + 2*g)+1 := ⟨((2*q + 1 - (2*v + 2*g)) / 1),by omega⟩
  obtain ⟨z3,k3,s3⟩ : ∃ z : Nat, 2*z+(2*v) ≤ 2*q + 2 ∧ 2*q + 2 < 2*z+(2*v)+2 := ⟨((2*q + 2 - (2*v)) / 2),by omega⟩
  obtain ⟨b,b0,b1,b2,b3,b4,best⟩ := chooseMax z0 z1 z2 z3 0
  obtain ⟨a,a0,a1,a2,a3,a4,top⟩ := start b (2*(0*q + L)) (2*(0*q + L)) (2*(0*q + H)) (2*(1*q + L)) (2*(1*q + H))
  let f : Nat → Nat := fun i => if i = 0 then 0 else if i = 1 then 0 else if i = 2 then 1 else if i = 3 then 2 else 3
  have hit : ∀ i ≤ 4, f i ≤ 5 ∧
      2*(q*(f i/2) + (if f i%2=0 then L else H)) ≤ a+i*b ∧
      a+i*b < 2*(q*(f i/2) + (if f i%2=0 then U else V)) := by
    intro i hi
    have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl <;> simp [f] <;> omega
  exact ⟨⟨a,b,f,hit⟩, by change 0%2+3%2 < 2*(1%2); decide⟩

private theorem h00112 (D : Dense q L U H V)
    (W : L+w=U) (T : H+v=V) (G : L+g=H)
    (h0 : 2*w ≥ g + 1)
    (h1 : w + v ≥ g + 1)
    (h2 : 4*w ≥ q + 2)
    (h3 : w + v + g ≥ q + 2)
    (h4 : 4*v + 4*g ≥ 3*q + 2)
    (h5 : 2*v + g ≥ q + 1)
    : Down q L U H V := by
  rcases D with ⟨hq,hL,hU,hH,hV,ht,hs⟩
  obtain ⟨z0,k0,s0⟩ : ∃ z : Nat, 1*z+(2*w) ≤ 2*g + 1 ∧ 2*g + 1 < 1*z+(2*w)+1 := ⟨((2*g + 1 - (2*w)) / 1),by omega⟩
  obtain ⟨z1,k1,s1⟩ : ∃ z : Nat, 3*z+(2*w) ≤ 2*q + 3 ∧ 2*q + 3 < 3*z+(2*w)+3 := ⟨((2*q + 3 - (2*w)) / 3),by omega⟩
  obtain ⟨z2,k2,s2⟩ : ∃ z : Nat, 1*z+(2*v + 2*g) ≤ 2*q + 1 ∧ 2*q + 1 < 1*z+(2*v + 2*g)+1 := ⟨((2*q + 1 - (2*v + 2*g)) / 1),by omega⟩
  obtain ⟨b,b0,b1,b2,b3,b4,best⟩ := chooseMax z0 z1 z2 0 0
  obtain ⟨a,a0,a1,a2,a3,a4,top⟩ := start b (2*(0*q + L)) (2*(0*q + L)) (2*(0*q + H)) (2*(0*q + H)) (2*(1*q + L))
  let f : Nat → Nat := fun i => if i = 0 then 0 else if i = 1 then 0 else if i = 2 then 1 else if i = 3 then 1 else 2
  have hit : ∀ i ≤ 4, f i ≤ 5 ∧
      2*(q*(f i/2) + (if f i%2=0 then L else H)) ≤ a+i*b ∧
      a+i*b < 2*(q*(f i/2) + (if f i%2=0 then U else V)) := by
    intro i hi
    have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl <;> simp [f] <;> omega
  exact ⟨⟨a,b,f,hit⟩, by change 0%2+2%2 < 2*(1%2); decide⟩

private theorem h00111 (D : Dense q L U H V)
    (W : L+w=U) (T : H+v=V) (G : L+g=H)
    (h0 : 2*w ≥ g + 1)
    (h1 : 2*w + v ≥ 2*g + 2)
    : Down q L U H V := by
  rcases D with ⟨hq,hL,hU,hH,hV,ht,hs⟩
  obtain ⟨z0,k0,s0⟩ : ∃ z : Nat, 1*z+(2*w) ≤ 2*g + 1 ∧ 2*g + 1 < 1*z+(2*w)+1 := ⟨((2*g + 1 - (2*w)) / 1),by omega⟩
  obtain ⟨b,b0,b1,b2,b3,b4,best⟩ := chooseMax z0 0 0 0 0
  obtain ⟨a,a0,a1,a2,a3,a4,top⟩ := start b (2*(0*q + L)) (2*(0*q + L)) (2*(0*q + H)) (2*(0*q + H)) (2*(0*q + H))
  let f : Nat → Nat := fun i => if i = 0 then 0 else if i = 1 then 0 else if i = 2 then 1 else if i = 3 then 1 else 1
  have hit : ∀ i ≤ 4, f i ≤ 5 ∧
      2*(q*(f i/2) + (if f i%2=0 then L else H)) ≤ a+i*b ∧
      a+i*b < 2*(q*(f i/2) + (if f i%2=0 then U else V)) := by
    intro i hi
    have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl <;> simp [f] <;> omega
  exact ⟨⟨a,b,f,hit⟩, by change 0%2+1%2 < 2*(1%2); decide⟩

private theorem h01122 (D : Dense q L U H V)
    (W : L+w=U) (T : H+v=V) (G : L+g=H)
    (h0 : w + v ≥ g + 1)
    (h1 : q + 4*w ≥ 4*g + 2)
    (h2 : 2*w ≥ g + 2)
    (h3 : 4*w ≥ q + 2)
    (h4 : 2*v + g ≥ q + 1)
    (h5 : w + v + g ≥ q + 1)
    : Down q L U H V := by
  rcases D with ⟨hq,hL,hU,hH,hV,ht,hs⟩
  obtain ⟨z0,k0,s0⟩ : ∃ z : Nat, 1*z+(2*w) ≤ 2*g + 1 ∧ 2*g + 1 < 1*z+(2*w)+1 := ⟨((2*g + 1 - (2*w)) / 1),by omega⟩
  obtain ⟨z1,k1,s1⟩ : ∃ z : Nat, 3*z+(2*w) ≤ 2*q + 3 ∧ 2*q + 3 < 3*z+(2*w)+3 := ⟨((2*q + 3 - (2*w)) / 3),by omega⟩
  obtain ⟨z2,k2,s2⟩ : ∃ z : Nat, 1*z+(2*v + 2*g) ≤ 2*q + 1 ∧ 2*q + 1 < 1*z+(2*v + 2*g)+1 := ⟨((2*q + 1 - (2*v + 2*g)) / 1),by omega⟩
  obtain ⟨b,b0,b1,b2,b3,b4,best⟩ := chooseMax z0 z1 z2 0 0
  obtain ⟨a,a0,a1,a2,a3,a4,top⟩ := start b (2*(0*q + L)) (2*(0*q + H)) (2*(0*q + H)) (2*(1*q + L)) (2*(1*q + L))
  let f : Nat → Nat := fun i => if i = 0 then 0 else if i = 1 then 1 else if i = 2 then 1 else if i = 3 then 2 else 2
  have hit : ∀ i ≤ 4, f i ≤ 5 ∧
      2*(q*(f i/2) + (if f i%2=0 then L else H)) ≤ a+i*b ∧
      a+i*b < 2*(q*(f i/2) + (if f i%2=0 then U else V)) := by
    intro i hi
    have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl <;> simp [f] <;> omega
  exact ⟨⟨a,b,f,hit⟩, by change 0%2+2%2 < 2*(1%2); decide⟩

private theorem h12344 (D : Dense q L U H V)
    (W : L+w=U) (T : H+v=V) (G : L+g=H)
    (h0 : w + v ≥ g + 2)
    (h1 : 3*w + v + g ≥ 2*q + 2)
    : Down q L U H V := by
  rcases D with ⟨hq,hL,hU,hH,hV,ht,hs⟩
  obtain ⟨z0,k0,s0⟩ : ∃ z : Nat, 2*z+(2*v) ≤ 2*q + 2 ∧ 2*q + 2 < 2*z+(2*v)+2 := ⟨((2*q + 2 - (2*v)) / 2),by omega⟩
  obtain ⟨z1,k1,s1⟩ : ∃ z : Nat, 3*z+(2*v + 2*g) ≤ 4*q + 3 ∧ 4*q + 3 < 3*z+(2*v + 2*g)+3 := ⟨((4*q + 3 - (2*v + 2*g)) / 3),by omega⟩
  obtain ⟨z2,k2,s2⟩ : ∃ z : Nat, 1*z+(2*w) ≤ 2*g + 1 ∧ 2*g + 1 < 1*z+(2*w)+1 := ⟨((2*g + 1 - (2*w)) / 1),by omega⟩
  obtain ⟨z3,k3,s3⟩ : ∃ z : Nat, 2*z+(2*w) ≤ 2*q + 2 ∧ 2*q + 2 < 2*z+(2*w)+2 := ⟨((2*q + 2 - (2*w)) / 2),by omega⟩
  obtain ⟨b,b0,b1,b2,b3,b4,best⟩ := chooseMax z0 z1 z2 z3 0
  obtain ⟨a,a0,a1,a2,a3,a4,top⟩ := start b (2*(0*q + H)) (2*(1*q + L)) (2*(1*q + H)) (2*(2*q + L)) (2*(2*q + L))
  let f : Nat → Nat := fun i => if i = 0 then 1 else if i = 1 then 2 else if i = 2 then 3 else if i = 3 then 4 else 4
  have hit : ∀ i ≤ 4, f i ≤ 5 ∧
      2*(q*(f i/2) + (if f i%2=0 then L else H)) ≤ a+i*b ∧
      a+i*b < 2*(q*(f i/2) + (if f i%2=0 then U else V)) := by
    intro i hi
    have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl <;> simp [f] <;> omega
  exact ⟨⟨a,b,f,hit⟩, by change 1%2+4%2 < 2*(3%2); decide⟩

private theorem h12334 (D : Dense q L U H V)
    (W : L+w=U) (T : H+v=V) (G : L+g=H)
    (h0 : 3*v ≥ q + 2)
    (h1 : 3*v + 3*g ≥ 2*q + 3)
    (h2 : q + 3*w ≥ 3*g + 2)
    : Down q L U H V := by
  rcases D with ⟨hq,hL,hU,hH,hV,ht,hs⟩
  obtain ⟨z0,k0,s0⟩ : ∃ z : Nat, 2*z+(2*v) ≤ 2*q + 2 ∧ 2*q + 2 < 2*z+(2*v)+2 := ⟨((2*q + 2 - (2*v)) / 2),by omega⟩
  obtain ⟨z1,k1,s1⟩ : ∃ z : Nat, 4*z+(2*v + 2*g) ≤ 4*q + 4 ∧ 4*q + 4 < 4*z+(2*v + 2*g)+4 := ⟨((4*q + 4 - (2*v + 2*g)) / 4),by omega⟩
  obtain ⟨z2,k2,s2⟩ : ∃ z : Nat, 1*z+(2*w) ≤ 2*g + 1 ∧ 2*g + 1 < 1*z+(2*w)+1 := ⟨((2*g + 1 - (2*w)) / 1),by omega⟩
  obtain ⟨z3,k3,s3⟩ : ∃ z : Nat, 3*z+(2*w) ≤ 2*q + 3 ∧ 2*q + 3 < 3*z+(2*w)+3 := ⟨((2*q + 3 - (2*w)) / 3),by omega⟩
  obtain ⟨z4,k4,s4⟩ : ∃ z : Nat, 1*z+(2*v + 2*g) ≤ 2*q + 1 ∧ 2*q + 1 < 1*z+(2*v + 2*g)+1 := ⟨((2*q + 1 - (2*v + 2*g)) / 1),by omega⟩
  obtain ⟨b,b0,b1,b2,b3,b4,best⟩ := chooseMax z0 z1 z2 z3 z4
  obtain ⟨a,a0,a1,a2,a3,a4,top⟩ := start b (2*(0*q + H)) (2*(1*q + L)) (2*(1*q + H)) (2*(1*q + H)) (2*(2*q + L))
  let f : Nat → Nat := fun i => if i = 0 then 1 else if i = 1 then 2 else if i = 2 then 3 else if i = 3 then 3 else 4
  have hit : ∀ i ≤ 4, f i ≤ 5 ∧
      2*(q*(f i/2) + (if f i%2=0 then L else H)) ≤ a+i*b ∧
      a+i*b < 2*(q*(f i/2) + (if f i%2=0 then U else V)) := by
    intro i hi
    have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl <;> simp [f] <;> omega
  exact ⟨⟨a,b,f,hit⟩, by change 1%2+4%2 < 2*(3%2); decide⟩

private theorem h11122 (D : Dense q L U H V)
    (W : L+w=U) (T : H+v=V) (G : L+g=H)
    (h0 : 3*v + 2*g ≥ 2*q + 2)
    (h1 : w + v + g ≥ q + 1)
    : Down q L U H V := by
  rcases D with ⟨hq,hL,hU,hH,hV,ht,hs⟩
  obtain ⟨z0,k0,s0⟩ : ∃ z : Nat, 1*z+(2*v + 2*g) ≤ 2*q + 1 ∧ 2*q + 1 < 1*z+(2*v + 2*g)+1 := ⟨((2*q + 1 - (2*v + 2*g)) / 1),by omega⟩
  obtain ⟨b,b0,b1,b2,b3,b4,best⟩ := chooseMax z0 0 0 0 0
  obtain ⟨a,a0,a1,a2,a3,a4,top⟩ := start b (2*(0*q + H)) (2*(0*q + H)) (2*(0*q + H)) (2*(1*q + L)) (2*(1*q + L))
  let f : Nat → Nat := fun i => if i = 0 then 1 else if i = 1 then 1 else if i = 2 then 1 else if i = 3 then 2 else 2
  have hit : ∀ i ≤ 4, f i ≤ 5 ∧
      2*(q*(f i/2) + (if f i%2=0 then L else H)) ≤ a+i*b ∧
      a+i*b < 2*(q*(f i/2) + (if f i%2=0 then U else V)) := by
    intro i hi
    have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl <;> simp [f] <;> omega
  exact ⟨⟨a,b,f,hit⟩, by change 1%2+2%2 < 2*(1%2); decide⟩

theorem gridDown (D : Dense q L U H V) : Down q L U H V := by
  have ⟨hq,hL,hU,hH,hV,ht,hs⟩ := D
  obtain ⟨w,W⟩ : ∃ w : Nat, L+w=U := ⟨U-L,by omega⟩
  obtain ⟨v,T⟩ : ∃ v : Nat, H+v=V := ⟨V-H,by omega⟩
  obtain ⟨g,G⟩ : ∃ g : Nat, L+g=H := ⟨H-L,by omega⟩
  by_cases c1 : q + 3*w ≥ 3*g + 2
  · by_cases c2 : 2*w ≥ g + 1
    · by_cases c3 : 2*w + v ≥ 2*g + 2
      · exact h00111 D W T G (by omega) (by omega)
      · by_cases c4 : 3*v + 2*g ≥ 2*q + 2
        · exact h11122 D W T G (by omega) (by omega)
        · by_cases c5 : 3*w ≥ q + 3
          · by_cases c6 : 3*v + 3*g ≥ 2*q + 2
            · exact h00122 D W T G (by omega) (by omega) (by omega)
            · exact h12344 D W T G (by omega) (by omega)
          · by_cases c6 : 4*w ≥ q + 2
            · by_cases c7 : 4*v + 4*g ≥ 3*q + 2
              · exact h00112 D W T G (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              · exact h01122 D W T G (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            · exact h12334 D W T G (by omega) (by omega) (by omega)
    · by_cases c3 : 3*v ≥ q + 2
      · exact h12334 D W T G (by omega) (by omega) (by omega)
      · exact h11122 D W T G (by omega) (by omega)
  · by_cases c2 : 4*w ≥ q + g + 2
    · exact h00123 D W T G (by omega) (by omega)
    · exact h11122 D W T G (by omega) (by omega)

#print axioms gridDown
end Sharp
