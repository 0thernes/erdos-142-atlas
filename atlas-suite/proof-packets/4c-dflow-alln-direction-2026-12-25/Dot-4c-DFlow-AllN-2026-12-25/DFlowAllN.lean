import Mathlib.Analysis.Subadditive
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic

open Filter Set
open scoped Topology
namespace DFlowAllN

abbrev Word := List Bool

def Good (k D : Nat) (w : Word) : Prop :=
  ∀ i d : Nat, 1 ≤ d → d ≤ D → ¬(∀ j : Nat, j < k → w[i+j*d]?=some true)

theorem goodPrefix {k D : Nat} {u v : Word} (h : Good k D (u++v)) :
    Good k D u := by
  intro i d hd hd' hall
  apply h i d hd hd'
  intro j hj
  have hh := hall j hj
  obtain ⟨hlt,_⟩ := List.getElem?_eq_some_iff.mp hh
  rw [List.getElem?_append_left hlt]
  exact hh

theorem goodSuffix {k D : Nat} {u v : Word} (h : Good k D (u++v)) :
    Good k D v := by
  intro i d hd hd' hall
  apply h (u.length+i) d hd hd'
  intro j hj
  rw [Nat.add_assoc, List.getElem?_append_right (by omega)]
  simpa using hall j hj

theorem goodFalse (k D n : Nat) (hk : 0 < k) : Good k D (List.replicate n false) := by
  intro i d hd hd' hall
  have hh := hall 0 hk
  simp [List.getElem?_replicate] at hh

theorem gapFalse (u v : Word) (D i : Nat)
    (hlo : u.length ≤ i) (hhi : i < u.length+D) :
    (u++(List.replicate D false++v))[i]?=some false := by
  rw [List.getElem?_append_right hlo, List.getElem?_append_left]
  · simp [show i-u.length < D by omega]
  · simp; omega

theorem paddedGood {k D : Nat} (hk : 0 < k) {u v : Word}
    (hu : Good k D u) (hv : Good k D v) :
    Good k D (u++(List.replicate D false++v)) := by
  intro i d hd hd' hall
  by_cases hi : i < u.length
  · have hh : ∀ j < k, i+j*d < u.length := by
      intro j
      induction j with
      | zero => intro _; simpa using hi
      | succ j ih =>
        intro hj
        have hprev := ih (by omega)
        by_cases hnext : i+(j+1)*d < u.length
        · exact hnext
        · have hgap := gapFalse u v D (i+(j+1)*d) (Nat.le_of_not_gt hnext) (by rw [Nat.add_mul]; omega)
          -- use the actual forbidden term
          have hc := hall (j+1) hj
          rw [hgap] at hc
          contradiction
    apply hu i d hd hd'
    intro j hj
    have h := hall j hj
    rw [List.getElem?_append_left (hh j hj)] at h
    exact h
  · have hi' : u.length+D ≤ i := by
      by_contra hbad
      have hgap := gapFalse u v D i (by omega) (by omega)
      have hh := hall 0 hk
      simp only [Nat.zero_mul, Nat.add_zero] at hh
      rw [hgap] at hh
      contradiction
    apply hv (i-(u.length+D)) d hd hd'
    intro j hj
    have h := hall j hj
    rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by simp; omega)] at h
    exact (by simpa only [List.length_replicate, show i+j*d-u.length-D=i-(u.length+D)+j*d by omega] using h)

def paddedRepeat (D : Nat) (u : Word) : Nat→Word
  | 0 => []
  | m+1 => u++(List.replicate D false++paddedRepeat D u m)

theorem repeatGood {k D : Nat} (hk : 0 < k) {u : Word} (hu : Good k D u)
    (m : Nat) : Good k D (paddedRepeat D u m) := by
  induction m with
  | zero => exact goodFalse k D 0 hk
  | succ m ih => exact paddedGood hk hu ih

theorem repeatLength (D : Nat) (u : Word) (m : Nat) :
    (paddedRepeat D u m).length = m*(u.length+D) := by
  induction m with
  | zero => simp [paddedRepeat]
  | succ m ih => simp [paddedRepeat, ih, Nat.succ_mul]; omega

theorem repeatCount (D : Nat) (u : Word) (m : Nat) :
    (paddedRepeat D u m).count true = m*u.count true := by
  induction m with
  | zero => simp [paddedRepeat]
  | succ m ih =>
    have helper : ∀ n : Nat, (List.replicate n false).count true=0 := by
      intro n
      induction n with
      | zero => rfl
      | succ n ihN => simp [List.replicate_succ,ihN]
    have hh := helper D
    simp [paddedRepeat, List.count_append, ih, Nat.succ_mul, hh]; omega

def words : Nat→Finset Word
  | 0 => {[]}
  | n+1 => (words n).image (true::·) ∪ (words n).image (false::·)

theorem memWords (w : Word) (n : Nat) : w∈words n ↔ w.length=n := by
  induction n generalizing w with
  | zero => simp [words]
  | succ n ih =>
    cases w with
    | nil => simp [words]
    | cons x xs =>
      cases x  <;> simp [words, ih]

noncomputable def optimum (k D n : Nat) : Nat := by
  classical
  exact ((words n).filter (Good k D)).sup (fun w => w.count true)

theorem optimumGe {k D n : Nat} {w : Word} (hw : Good k D w) (hn : w.length=n) :
    w.count true ≤ optimum k D n := by
  classical
  unfold optimum
  exact Finset.le_sup (Finset.mem_filter.mpr ⟨(memWords w n).mpr hn,hw⟩)

theorem optimumWitness (k D n : Nat) (hk : 0 < k) :
    ∃ w : Word, Good k D w ∧ w.length=n ∧ w.count true=optimum k D n := by
  classical
  let S := (words n).filter (Good k D)
  have hn : S.Nonempty := ⟨List.replicate n false, Finset.mem_filter.mpr
    ⟨(memWords _ _).mpr (List.length_replicate),goodFalse k D n hk⟩⟩
  obtain ⟨w,hm,he⟩ := Finset.exists_mem_eq_sup S hn (fun w => w.count true)
  have hh := Finset.mem_filter.mp hm
  exact ⟨w,hh.2,(memWords w n).mp hh.1,he.symm⟩

theorem optimumLeLength (k D n : Nat) : optimum k D n ≤ n := by
  classical
  unfold optimum
  apply Finset.sup_le
  intro w hw
  have hw' := (memWords w n).mp (Finset.mem_filter.mp hw).1
  exact List.count_le_length.trans_eq hw'

theorem optimumSubadditive (k D : Nat) (hk : 0 < k) (m n : Nat) :
    optimum k D (m+n) ≤ optimum k D m+optimum k D n := by
  obtain ⟨w,hw,hlen,hcount⟩ := optimumWitness k D (m+n) hk
  let u := w.take m
  let v := w.drop m
  have he : u++v=w := List.take_append_drop m w
  have hu : u.length=m := by simp [u,hlen]
  have hv : v.length=n := by simp [v,hlen]
  have hg : Good k D (u++v) := he.symm ▸ hw
  have h1 := optimumGe (goodPrefix hg) hu
  have h2 := optimumGe (goodSuffix hg) hv
  have h3 : w.count true=u.count true+v.count true := by rw [←he,List.count_append]
  omega

def cutoff (k n : Nat) : Nat := (n-1)/(k-1)

theorem finiteCutoff {k n : Nat} (hk : 2 ≤ k) (w : Word) (hlen : w.length=n)
    (h : Good k (cutoff k n) w) : Good k n w := by
  intro i d hd hd' hall
  have hlast := hall (k-1) (by omega)
  obtain ⟨hlt,_⟩ := List.getElem?_eq_some_iff.mp hlast
  have hmul : d*(k-1) ≤ n-1 := by rw [Nat.mul_comm]; omega
  have hcut : d ≤ cutoff k n := by
    unfold cutoff
    exact (Nat.le_div_iff_mul_le (by omega)).mpr hmul
  exact h i d hd hcut hall

theorem finiteCutoffEq (k n : Nat) (hk : 2 ≤ k) :
    optimum k (cutoff k n) n=optimum k n n := by
  apply le_antisymm
  · obtain ⟨w,hw,hn,hc⟩ := optimumWitness k (cutoff k n) n (by omega)
    rw [←hc]
    exact optimumGe (finiteCutoff hk w hn hw) hn
  · obtain ⟨w,hw,hn,hc⟩ := optimumWitness k n n (by omega)
    have hh : Good k (cutoff k n) w := by
      intro i d hd hd' hall
      apply hw i d hd _ hall
      unfold cutoff at hd'
      exact hd'.trans ((Nat.div_le_self _ _).trans (by omega))
    rw [←hc]
    exact optimumGe hh hn

noncomputable def seq (k D : Nat) (n : Nat) : Real := optimum k D n

theorem seqSub (k D : Nat) (hk : 0 < k) : Subadditive (seq k D) := by
  intro m n
  unfold seq
  exact_mod_cast optimumSubadditive k D hk m n

noncomputable def beta (k D : Nat) (hk : 0 < k) : Real := (seqSub k D hk).lim

theorem densityBdd (k D : Nat) : BddBelow (range (fun n => seq k D n / (n:Real))) := by
  refine ⟨0,?_⟩
  rintro _ ⟨n,rfl⟩
  unfold seq
  positivity

theorem betaTendsto (k D : Nat) (hk : 0 < k) :
    Tendsto (fun n => seq k D n / (n:Real)) atTop (nhds (beta k D hk)) :=
  (seqSub k D hk).tendsto_lim (densityBdd k D)

theorem betaUpper (k n : Nat) (hk : 2 ≤ k) (hn : 0 < n) :
    beta k (cutoff k n) (by omega) ≤ (optimum k n n:Real)/n := by
  calc
    _  ≤  seq k (cutoff k n) n / (n:Real) :=
      (seqSub k (cutoff k n) (by omega)).lim_le_div (densityBdd k (cutoff k n)) (by omega)
    _ = _ := by unfold seq; rw [finiteCutoffEq k n hk]



theorem unrestrictedGood (k D n : Nat) (hk : 2 ≤ k)
    (w : Word) (hn : w.length=n) (h : Good k n w) : Good k D w := by
  intro i d hd hd' hall
  by_cases hd0 : d ≤ n
  · exact h i d hd hd0 hall
  · have hh := hall 1 (by omega)
    obtain ⟨hlt,_⟩ := List.getElem?_eq_some_iff.mp hh
    simp only [Nat.one_mul] at hlt
    omega

theorem optimumPad (k D n m : Nat) (hk : 2 ≤ k) :
    m*optimum k n n ≤ optimum k D (m*(n+D)) := by
  obtain ⟨w,hw,hlen,hc⟩ := optimumWitness k n n (by omega)
  have hg := repeatGood (by omega : 0 < k) (unrestrictedGood k D n hk w hlen hw) m
  have hlength : (paddedRepeat D w m).length=m*(n+D) := by rw [repeatLength,hlen]
  have hcount := repeatCount D w m
  rw [hc] at hcount
  rw [←hcount]
  exact optimumGe hg hlength

theorem betaPad (k D n : Nat) (hk : 2 ≤ k) (hn : 0 < n) :
    (optimum k n n : Real)/(n+D) ≤ beta k D (by omega) := by
  have hmul : Tendsto (fun m : Nat => m*(n+D)) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop b] with m hm
    exact hm.trans (Nat.le_mul_of_pos_right m (by omega))
  have hlim := (betaTendsto k D (by omega)).comp hmul
  apply ge_of_tendsto hlim
  filter_upwards [eventually_ge_atTop 1] with m hm
  have h0 : (0 : Real) < (m : Real)*(n+D) := by positivity
  have hp : (m : Real)*(optimum k n n : Real) ≤ seq k D (m*(n+D)) := by
    unfold seq
    exact_mod_cast optimumPad k D n m hk
  have h1 := div_le_div_of_nonneg_right hp h0.le
  have hm0 : (m : Real) ≠ 0 := by positivity
  have he : (m : Real)*(optimum k n n : Real)/((m : Real)*(n+D)) =
      (optimum k n n : Real)/(n+D) := by field_simp
  rw [he] at h1
  simpa only [Function.comp_apply,Nat.cast_mul,Nat.cast_add] using h1

theorem betaPositive (k D : Nat) (hk : 2 ≤ k) :
    0 < beta k D (by omega) := by
  have h1 := betaPad k D 1 hk (by omega)
  have hopt : optimum k 1 1=1 := by
    have hgood : Good k 1 [true] := by
      intro i d hd hd' hall
      have h := hall 1 (by omega)
      obtain ⟨hlt,_⟩ := List.getElem?_eq_some_iff.mp h
      simp at hlt
      omega
    have h := optimumGe hgood (by rfl)
    exact le_antisymm (optimumLeLength k 1 1) (by simpa using h)
  rw [hopt] at h1
  exact lt_of_lt_of_le (by positivity) h1

theorem betaSandwich (k n : Nat) (hk : 2 ≤ k) (hn : 0 < n) :
    beta k (cutoff k n) (by omega) ≤ (optimum k n n : Real)/n ∧
    (optimum k n n : Real)/n ≤
      (1+(cutoff k n:Real)/n)*beta k (cutoff k n) (by omega) := by
  refine ⟨betaUpper k n hk hn,?_⟩
  have h := betaPad k (cutoff k n) n hk hn
  have hn' : (0:Real) < n := by positivity
  have hd : (0:Real) < (n:Real)+(cutoff k n:Real) := by positivity
  have hcard := (div_le_iff₀ hd).mp h
  apply (div_le_iff₀ hn').mpr
  calc
    _ ≤ beta k (cutoff k n) (by omega)*((n:Real)+(cutoff k n:Real)) := hcard
    _ = _ := by field_simp

theorem optimumMonotoneD (k D E n : Nat) (hk : 0 < k) (hDE : D ≤ E) :
    optimum k E n ≤ optimum k D n := by
  obtain ⟨w,hw,hn,hc⟩ := optimumWitness k E n hk
  have hg : Good k D w := by
    intro i d hd hd' hall
    exact hw i d hd (hd'.trans hDE) hall
  rw [←hc]
  exact optimumGe hg hn

theorem betaMonotoneD (k D E : Nat) (hk : 0 < k) (hDE : D ≤ E) :
    beta k E hk ≤ beta k D hk := by
  apply le_of_tendsto_of_tendsto (betaTendsto k E hk) (betaTendsto k D hk)
  exact Eventually.of_forall fun n => div_le_div_of_nonneg_right
    (by unfold seq; exact_mod_cast optimumMonotoneD k D E n hk hDE) (by positivity)

theorem normalizedGap (a b ell g p : Real)
    (ha : 0 < a) (hab : a ≤ b)
    (hg : 0 ≤ g) (hge : g ≤ ell) (he : ell ≤ 2*a*a)
    (hp : ell-g ≤ p) :
    0 ≤ ell/a-g/b ∧ ell/a-g/b ≤ (p+(b*b-a*a))/a := by
  have hb : 0 < b := ha.trans_le hab
  have hap : 0 ≤ b-a := by linarith
  have hf : 0 ≤ (b-a)/b := by positivity
  have hprod : g*((b-a)/b) ≤ (2*a*a)*((b-a)/b) :=
    mul_le_mul_of_nonneg_right (hge.trans he) hf
  have hs : 2*a*a ≤ b*(a+b) := by
    nlinarith [mul_nonneg (show 0 ≤ b-a by linarith) (show 0 ≤ b+2*a by positivity)]
  have hstep : (2*a*a)*((b-a)/b) ≤ b*b-a*a := by
    calc
      _ ≤ (b*(a+b))*((b-a)/b) := mul_le_mul_of_nonneg_right hs hf
      _ = _ := by field_simp; ring
  have hex : a*(ell/a-g/b)=ell-g+g*((b-a)/b) := by field_simp; ring
  constructor
  · have hz : 0 ≤ g*((b-a)/b) := mul_nonneg hg hf
    nlinarith
  · apply (le_div_iff₀ ha).mpr
    rw [mul_comm,hex]
    linarith

#print axioms paddedGood
#print axioms optimumSubadditive
#print axioms finiteCutoffEq
#print axioms betaTendsto
#print axioms betaPad
#print axioms betaPositive
#print axioms betaSandwich
#print axioms betaMonotoneD
#print axioms normalizedGap


theorem oneOptimum (k : Nat) (hk : 2 ≤ k) : optimum k 1 1=1 := by
  have hgood : Good k 1 [true] := by
    intro i d hd hd' hall
    have h := hall 1 (by omega)
    obtain ⟨hlt,_⟩ := List.getElem?_eq_some_iff.mp h
    simp at hlt
    omega
  have h := optimumGe hgood (by rfl)
  exact le_antisymm (optimumLeLength k 1 1) (by simpa using h)

theorem betaSingleton (k D : Nat) (hk : 2 ≤ k) :
    (1:Real)/(1+D) ≤ beta k D (by omega) := by
  have h := betaPad k D 1 hk (by omega)
  rw [oneOptimum k hk] at h
  simpa using h

noncomputable def lg (x : Real) : Real := Real.log x / Real.log 2

theorem lgMono {x y : Real} (hx : 0<x) (hxy : x≤y) :
    lg x≤lg y := div_le_div_of_nonneg_right (Real.log_le_log hx hxy) (Real.log_pos (by norm_num)).le

theorem lgMul {x y : Real} (hx : x≠0) (hy : y≠0) :
    lg (x*y)=lg x+lg y := by
  unfold lg; rw [Real.log_mul hx hy]; ring

theorem lgDiv {x y : Real} (hx : x≠0) (hy : y≠0) :
    lg (x/y)=lg x-lg y := by
  unfold lg; rw [Real.log_div hx hy]; ring

theorem fullLogGap (k n : Nat) (hk : 2 ≤ k) (hn : 0<n) (hD : 2≤cutoff k n) :
    let D := cutoff k n
    let betaD := beta k D (by omega)
    let deltaN := (optimum k n n : Real)/n
    0 ≤ lg (1/betaD)/Real.sqrt (lg D)-lg (1/deltaN)/Real.sqrt (lg n) ∧
    lg (1/betaD)/Real.sqrt (lg D)-lg (1/deltaN)/Real.sqrt (lg n) ≤
      lg (((n:Real)+D)/D)/Real.sqrt (lg D) := by
  dsimp
  let D := cutoff k n
  let betaD := beta k D (by omega)
  let deltaN := (optimum k n n : Real)/n
  change 0 ≤ lg (1/betaD)/Real.sqrt (lg D)-lg (1/deltaN)/Real.sqrt (lg n) ∧
    lg (1/betaD)/Real.sqrt (lg D)-lg (1/deltaN)/Real.sqrt (lg n) ≤
      lg (((n:Real)+D)/D)/Real.sqrt (lg D)
  by_cases hN : n≥D
  · have hb : 0<betaD := betaPositive k D hk
    have hbd := betaSandwich k n hk hn
    have hdelta : 0<deltaN := hb.trans_le hbd.1
    have hdel1 : deltaN≤1 := by
      apply (div_le_one (by positivity)).mpr
      exact_mod_cast optimumLeLength k n n
    have hbg : lg (1/deltaN)≤lg (1/betaD) := lgMono (by positivity)
      (one_div_le_one_div_of_le hb hbd.1)
    have hg0 : 0≤lg (1/deltaN) := by
      have h1 : (1:Real)≤1/deltaN := (le_div_iff₀ hdelta).mpr (by simpa using hdel1)
      have hh := lgMono (by norm_num : (0:Real)<1) h1
      simpa [lg] using hh
    have hs := betaSingleton k D hk
    have he1 : 1/betaD ≤ 1+D := by
      have hne : (0:Real)<1+D := by positivity
      have hh := one_div_le_one_div_of_le (by positivity : (0:Real)<1/(1+D)) hs
      simpa [one_div,inv_inv] using hh
    have hDD : (1:Real)+D≤(D:Real)*(D:Real) := by
      have hD' : (2:Real)≤D := by exact_mod_cast hD
      nlinarith
    have he2 := lgMono (by positivity : (0:Real)<1/betaD) (he1.trans hDD)
    rw [lgMul (by positivity) (by positivity)] at he2
    have hDpos : 0<lg D := by unfold lg; exact div_pos (Real.log_pos (by exact_mod_cast (show 1<D by omega))) (Real.log_pos (by norm_num))
    have hnpos : 0<lg n := hDpos.trans_le (lgMono (by positivity) (by exact_mod_cast hN))
    have hab : Real.sqrt (lg D)≤Real.sqrt (lg n) := Real.sqrt_le_sqrt (lgMono (by positivity) (by exact_mod_cast hN))
    have hpen : lg (1/betaD)-lg (1/deltaN)≤lg (1+(D:Real)/n) := by
      have hratio : deltaN/betaD ≤1+(D:Real)/n := (div_le_iff₀ hb).mpr hbd.2
      have hh := lgMono (by positivity : (0:Real)<deltaN/betaD) hratio
      rw [lgDiv hdelta.ne' hb.ne'] at hh
      rw [lgDiv (by norm_num) hb.ne',lgDiv (by norm_num) hdelta.ne']
      linarith
    have he3 : lg (1/betaD)≤2*Real.sqrt (lg D)*Real.sqrt (lg D) := by
      rw [mul_assoc,Real.mul_self_sqrt hDpos.le]
      linarith
    have hg := normalizedGap _ _ _ _ _ (Real.sqrt_pos.2 hDpos) hab hg0 hbg he3 hpen
    rw [Real.mul_self_sqrt hnpos.le,Real.mul_self_sqrt hDpos.le] at hg
    have hlog : lg (1+(D:Real)/n)+(lg n-lg D)=lg (((n:Real)+D)/D) := by
      have hN' : (n:Real)≠0 := by positivity
      have hD' : (D:Real)≠0 := by positivity
      have hratio : (1+(D:Real)/n)*((n:Real)/D)=((n:Real)+D)/D := by field_simp
      rw [←hratio,lgMul (by positivity) (by positivity),lgDiv hN' hD']
    rw [hlog] at hg
    exact hg
  · exfalso
    exact hN (Nat.div_le_self _ _ |>.trans (by omega))

#print axioms betaSingleton
#print axioms fullLogGap


theorem cutoffAtTop (k : Nat) (hk : 2≤k) :
    Tendsto (cutoff k) atTop atTop := by
  apply tendsto_atTop.mpr
  intro B
  filter_upwards [eventually_ge_atTop (B*(k-1)+1)] with n hn
  unfold cutoff
  exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)

theorem cutoffLenUpper (k n : Nat) (hk : 2≤k) (hn : 0<n) :
    n ≤ (k-1)*(cutoff k n+1) := by
  have hm := Nat.mod_add_div (n-1) (k-1)
  have hr := Nat.mod_lt (n-1) (by omega : 0<k-1)
  unfold cutoff
  rw [Nat.mul_add,Nat.mul_one]
  omega

theorem cutoffRatioBound (k n : Nat) (hk : 2≤k) (hn : 0<n)
    (hd : 2≤cutoff k n) :
    ((n:Real)+(cutoff k n:Real))/(cutoff k n:Real) ≤ (3*(k:Real)-1)/2 := by
  let D := cutoff k n
  have hnat := cutoffLenUpper k n hk hn
  have hK : (1:Real)≤ (k:Real) := by exact_mod_cast (show 1≤k by omega)
  have hD : (2:Real)≤D := by exact_mod_cast hd
  have hc : (n:Real)≤((k:Real)-1)*((D:Real)+1) := by
    have hsub : ((k-1:Nat):Real)=(k:Real)-1 := by rw [Nat.cast_sub (show 1≤k by omega)]; norm_num
    have h0 : (n:Real)≤((k-1:Nat):Real)*((D:Real)+1) := by exact_mod_cast hnat
    rwa [hsub] at h0
  have hmul := mul_nonneg (show 0≤(k:Real)-1 by linarith) (show 0≤(D:Real)-2 by linarith)
  change ((n:Real)+(D:Real))/(D:Real) ≤ (3*(k:Real)-1)/2
  apply (div_le_iff₀ (by positivity : (0:Real)<D)).mpr
  nlinarith

noncomputable def normR (k n : Nat) : Real :=
  lg ((n:Real)/(optimum k n n:Real))/Real.sqrt (lg n)

noncomputable def normBeta (k D : Nat) (hk : 2≤k) : Real :=
  lg (1/beta k D (by omega))/Real.sqrt (lg D)

theorem normDiffBound (k n : Nat) (hk : 2≤k) (hn : 0<n) (hd : 2≤cutoff k n) :
    0 ≤ normBeta k (cutoff k n) hk - normR k n ∧
    normBeta k (cutoff k n) hk - normR k n ≤
      lg ((3*(k:Real)-1)/2)/Real.sqrt (lg (cutoff k n)) := by
  have h := fullLogGap k n hk hn hd
  dsimp at h
  have hR : (1:Real)/((optimum k n n:Real)/n) = (n:Real)/(optimum k n n:Real) := by
    rw [one_div_div]
  rw [hR] at h
  have hr := lgMono (by positivity : (0:Real)<((n:Real)+(cutoff k n:Real))/(cutoff k n:Real))
    (cutoffRatioBound k n hk hn hd)
  exact ⟨h.1,h.2.trans (div_le_div_of_nonneg_right hr (Real.sqrt_nonneg _))⟩

theorem normDiffTendsto (k : Nat) (hk : 2≤k) :
    Tendsto (fun n => normBeta k (cutoff k n) hk - normR k n) atTop (nhds 0) := by
  have hD := cutoffAtTop k hk
  have hN : ∀ᶠ n : Nat in atTop, 0<n := eventually_gt_atTop 0
  have hDc : ∀ᶠ n in atTop, 2≤cutoff k n := (tendsto_atTop.mp hD) 2
  have hl : Tendsto (fun n => lg (cutoff k n)) atTop atTop := by
    unfold lg
    have ha := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hD)
    simpa only [Function.comp_def,div_eq_mul_inv] using
      ha.atTop_mul_const (show 0<(Real.log 2)⁻¹ by positivity)
  have hs := Real.tendsto_sqrt_atTop.comp hl
  have ht := hs.const_div_atTop (lg ((3*(k:Real)-1)/2))
  apply squeeze_zero' _ _ ht
  · filter_upwards [hN,hDc] with n hn hd
    exact (normDiffBound k n hk hn hd).1
  · filter_upwards [hN,hDc] with n hn hd
    exact (normDiffBound k n hk hn hd).2

#print axioms cutoffRatioBound
#print axioms normDiffBound
#print axioms normDiffTendsto


theorem cutoffRightInv (k D : Nat) (hk : 2≤k) :
    cutoff k ((k-1)*D+1)=D := by
  unfold cutoff
  rw [Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by omega)]

theorem cutoffMapAtTop (k : Nat) (hk : 2≤k) :
    map (cutoff k) atTop=atTop := by
  have ht := cutoffAtTop k hk
  have hr : Tendsto (fun D : Nat => (k-1)*D+1) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop b] with D hD
    have h := Nat.le_mul_of_pos_left D (show 0<k-1 by omega)
    omega
  have hh : map (cutoff k) (map (fun D : Nat => (k-1)*D+1) atTop)=atTop := by
    rw [map_map]
    have he : cutoff k ∘ (fun D : Nat => (k-1)*D+1)=id := funext fun D => cutoffRightInv k D hk
    rw [he,map_id]
  apply le_antisymm ht
  calc
    atTop = map (cutoff k) (map (fun D : Nat => (k-1)*D+1) atTop) := hh.symm
    _ ≤ map (cutoff k) atTop := map_mono hr

theorem normRNonneg (k n : Nat) (hk : 2≤k) (hn : 0<n) : 0≤normR k n := by
  have hbet := betaPositive k (cutoff k n) hk
  have hdelta : (0:Real)<(optimum k n n:Real)/n := hbet.trans_le (betaUpper k n hk hn)
  have hr : 0<optimum k n n := by
    by_contra! h
    have hz : optimum k n n=0 := by omega
    simp [hz] at hdelta
  have hratio : (1:Real)≤(n:Real)/(optimum k n n:Real) :=
    (le_div_iff₀ (by positivity)).mpr (by simpa using (show (optimum k n n:Real)≤(n:Real) by exact_mod_cast optimumLeLength k n n))
  unfold normR
  apply div_nonneg _ (Real.sqrt_nonneg _)
  have h := lgMono (by norm_num : (0:Real)<1) hratio
  simpa [lg] using h

theorem exactLimsupLiminf (k : Nat) (hk : 2≤k) :
    limsup (fun D => ENNReal.ofReal (normBeta k D hk)) atTop =
      limsup (fun n => ENNReal.ofReal (normR k n)) atTop ∧
    liminf (fun D => ENNReal.ofReal (normBeta k D hk)) atTop =
      liminf (fun n => ENNReal.ofReal (normR k n)) atTop := by
  let u := fun n => ENNReal.ofReal (normR k n)
  let v := fun n => ENNReal.ofReal (normBeta k (cutoff k n) hk - normR k n)
  let w := fun n => ENNReal.ofReal (normBeta k (cutoff k n) hk)
  have hv : Tendsto v atTop (nhds 0) := by
    have ht := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (normDiffTendsto k hk)
    simpa [v,Function.comp_def] using ht
  have he : w =ᶠ[atTop] u+v := by
    filter_upwards [eventually_gt_atTop 0, (tendsto_atTop.mp (cutoffAtTop k hk)) 2] with n hn hd
    have h1 := normRNonneg k n hk hn
    have h2 := (normDiffBound k n hk hn hd).1
    change ENNReal.ofReal (normBeta k (cutoff k n) hk)=ENNReal.ofReal (normR k n)+ENNReal.ofReal (normBeta k (cutoff k n) hk - normR k n)
    rw [←ENNReal.ofReal_add h1 h2,add_sub_cancel]
  constructor
  · calc
      _ = limsup w atTop := by change _=limsup ((fun D => ENNReal.ofReal (normBeta k D hk)) ∘ cutoff k) atTop; rw [limsup_comp,cutoffMapAtTop k hk]
      _ = limsup (u+v) atTop := limsup_congr he
      _ = _ := ENNReal.limsup_add_of_right_tendsto_zero hv u
  · calc
      _ = liminf w atTop := by change _=liminf ((fun D => ENNReal.ofReal (normBeta k D hk)) ∘ cutoff k) atTop; rw [liminf_comp,cutoffMapAtTop k hk]
      _ = liminf (u+v) atTop := liminf_congr he
      _ = _ := ENNReal.liminf_add_of_right_tendsto_zero hv u

#print axioms cutoffMapAtTop
#print axioms exactLimsupLiminf


theorem denseBracketScalar (u l v a b c : Real) (ha : 0<a)
    (hab : a≤b) (hbc : b≤c) (hu : 0≤u) (hul : u≤l) (hlv : l≤v) :
    (u/a)*(a/c)≤l/b ∧ l/b≤(v/c)*(c/a) := by
  have hb := ha.trans_le hab
  have hc := hb.trans_le hbc
  have he1 : (u/a)*(a/c)=u/c := by field_simp
  have he2 : (v/c)*(c/a)=v/a := by field_simp
  rw [he1,he2]
  constructor
  · exact (div_le_div_of_nonneg_right hul hc.le).trans
      (div_le_div_of_nonneg_left (hu.trans hul) hb hbc)
  · exact (div_le_div_of_nonneg_right hlv hb.le).trans
      (div_le_div_of_nonneg_left (hu.trans (hul.trans hlv)) ha hab)

theorem logBetaMono (k D E : Nat) (hk : 2≤k) (h : D≤E) :
    lg (1/beta k D (by omega)) ≤ lg (1/beta k E (by omega)) :=
  lgMono (by have hh := betaPositive k D hk; positivity)
    (one_div_le_one_div_of_le (betaPositive k E hk) (betaMonotoneD k D E (by omega) h))

theorem normBetaBracket (k L D U : Nat) (hk : 2≤k) (hL : 2≤L)
    (hLD : L≤D) (hDU : D≤U) :
    normBeta k L hk * (Real.sqrt (lg L)/Real.sqrt (lg U)) ≤ normBeta k D hk ∧
    normBeta k D hk ≤ normBeta k U hk * (Real.sqrt (lg U)/Real.sqrt (lg L)) := by
  have hL' : 0<lg L := by
    unfold lg
    exact div_pos (Real.log_pos (by exact_mod_cast (show 1<L by omega))) (Real.log_pos (by norm_num))
  have hbeta : beta k L (by omega)≤1 := by
    have h0 := betaUpper k ((k-1)*L+1) hk (by omega)
    rw [cutoffRightInv k L hk] at h0
    exact h0.trans ((div_le_one (by positivity)).mpr (by exact_mod_cast optimumLeLength k ((k-1)*L+1) ((k-1)*L+1)))
  have hu : 0≤lg (1/beta k L (by omega)) := by
    have hh := lgMono (show (0:Real)<1 by norm_num) ((le_div_iff₀ (betaPositive k L hk)).mpr (by simpa using hbeta))
    simpa [lg] using hh
  exact denseBracketScalar _ _ _ _ _ _ (Real.sqrt_pos.2 hL')
    (Real.sqrt_le_sqrt (lgMono (by positivity) (by exact_mod_cast hLD)))
    (Real.sqrt_le_sqrt (lgMono (by exact_mod_cast (show 0<D by omega)) (by exact_mod_cast hDU)))
    hu (logBetaMono k L D hk hLD) (logBetaMono k D U hk hDU)

#print axioms denseBracketScalar
#print axioms normBetaBracket
end DFlowAllN
