import Smooth
import Select
set_option autoImplicit false
namespace Strict
open Uniform Burst
variable {m a v h : Nat} {S B : List Nat} {rev : Bool}

theorem cnt_mono (A : Nat → Prop) {b c : Nat} (bc : b ≤ c) :
    count A b ≤ count A c := by
  classical
  unfold count
  apply (List.nodup_range.sublist (List.filter_sublist ..)).length_le_of_subset
  intro i hi
  obtain ⟨hi,hA⟩ := List.mem_filter.mp hi
  exact List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.lt_of_lt_of_le (List.mem_range.mp hi) bc),hA⟩

theorem achieve (vs : Valid m S) (vb : Good B (18*m)) (opt : B.length = r (18*m))
    (small : 10000*gamma m S.length ≤ r m)
    (tight : 10000*(18*r m-r (18*m)) ≤ r m)
    (_hv : v<m) (ha : a+9*m≤18*m) (eq : (if rev then 18*m-a else a)%m=v)
    (sel : 17*(r m-(P m B rev (a+m)-P m B rev a)) ≤
        (18*r m-r (18*m))+gamma m S.length/2)
    (prot : ∀ (u x : Nat), (if rev then 18*m-u else u)%m=v → u+x≤18*m →
        100*r x ≤ 400*(P m B rev (u+x)-P m B rev u)+gamma m S.length)
    (test : 400*(18*r m-r (18*m))+200*gamma m S.length ≤
      17*(98*gamma m S.length + 100*(6*r m-r (6*m)))) :
    Can m S := by
  have hp := vs.plus
  have r6 := mul_le 6 m
  have price : 400*(r m-(P m B rev (a+m)-P m B rev a)) ≤
      98*gamma m S.length + 100*(6*r m-r (6*m)) := by omega
  apply bigPair vs (combined_good vs.good vb rev a) _ (combined_subset m S B rev a)
  · intro A sub n lo hi
    by_cases low : n ≤ 2*m
    · have le := prefix_bound (n:=n) vs.good
        (fun x hx => sub x (combined_subset m S B rev a hx))
      have := r_le (m-n)
      have := mono low
      have := twice m
      unfold gamma at *
      omega
    by_cases early : n ≤ 3*m
    · obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le (show 2*m ≤ n by omega)
      have c := first_count vs.good vb sub (show x ≤ m by omega)
      have pr := prot a x eq (by omega)
      have := subadd (2*m) x
      have := twice m
      unfold gamma at *
      omega
    by_cases gap : n ≤ 6*m
    · have c := first_count vs.good vb sub (Nat.le_refl m)
      have := cnt_mono A (show 2*m+m≤n by omega)
      have := mono gap
      unfold gamma at *
      omega
    obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le (show 6*m ≤ n by omega)
    have c := second_count vs.good vb sub (show x ≤ 5*m by omega)
    have ueq : (if rev then 18*m-(a+4*m) else a+4*m)%m=v := by
      cases rev
      · change (a+4*m)%m=v
        rw [Nat.add_mul_mod_self_right]
        exact eq
      · change (18*m-(a+4*m))%m=v
        change (18*m-a)%m=v at eq
        rw [show 18*m-a=18*m-(a+4*m)+4*m by omega,Nat.add_mul_mod_self_right] at eq
        exact eq
    have pr := prot (a+4*m) x ueq (by omega)
    have := subadd (6*m) x
    unfold gamma at *
    omega
  · rw [combined_length]
    have tail := P_upper vb rev (a+9*m) (18*m)
    rw [P_end vb rev,opt,show 18*m-(a+9*m)=13*m-(a+4*m) by omega] at tail
    have hd := P_upper vb rev 0 (a+4*m)
    rw [P_zero,Nat.sub_zero] at hd
    have z := grow (rich vs) 12 (a+4*m) (by rw [show 12+1=13 by decide];omega)
    rw [show 12+1=13 by decide] at z
    unfold gamma at *
    omega

theorem makePair (vs : Valid m S)
    (small : 10000*gamma m S.length ≤ r m)
    (tight : 10000*(18*r m-r (18*m)) ≤ r m)
    (hh : 0<h) (hs : 10000*r h ≤ gamma m S.length) (hd : h*r m ≤ m*r h)
    (hslope : 100000*(m*r h) ≤ 100001*(h*r m))
    (test : 400*(18*r m-r (18*m))+200*gamma m S.length ≤
      17*(98*gamma m S.length + 100*(6*r m-r (6*m)))) :
    Can m S := by
  obtain ⟨B,vb,opt⟩ := attained (18*m)
  obtain ⟨v,hv,prot⟩ := offsets vs.pos hh hs (by omega) hd hslope tight
    (P m B) (P_zero m B) (fun rev => (P_end vb rev).trans opt) (P_upper vb)
  obtain ⟨rev,a,ha,e,sel⟩ := selection vs vb opt hv
  exact achieve vs vb opt small tight hv ha e sel (prot rev) test

#print axioms makePair
end Strict
