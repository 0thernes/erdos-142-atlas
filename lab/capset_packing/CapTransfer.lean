module
public import CapSetTransfer
@[expose] public section
/-! Reconstruction of the two discarded ports and the exact two-score spectral bridge.
   Matrix literals come from check.py. The finite-packing premises below are proved
   in the manuscript, not inferred in Lean from an integer matrix alone. -/
namespace Cap4aTransfer
open CapSetWorldRecord.BootstrapRecord CapSetWorldRecord.CapSetTransfer
open CapSetWorldRecord.Sync27
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 2048
set_option maxRecDepth 4096

def closedPorts (b : Nat) : Nat → List Triple → Nat → Prop
  | _, [], a => a = b
  | pos, t :: ts, a =>
    total (src (halfOf pos)) t = a ∧
    closedPorts b (pos+1) ts (total (dst (halfOf pos)) t)

theorem restoreChain {b pos a : Nat} {ts : List Triple}
    (hp : closedPorts b pos ts a) (hg : ∀ t ∈ ts, good t) :
    chain b pos ts a := by
  induction ts generalizing pos a with
  | nil => exact hp
  | cons t ts ih =>
    exact ⟨hg t (by simp), hp.1, ih hp.2 (fun u h => hg u (List.mem_cons_of_mem _ h))⟩

def scalar (x : Nat) := (x / 16) % 2
def leaf (x : Nat) := (x / 32) % 2

/-- The two erased bits are the only exceptions allowed to local compatibility. -/
structure Layer where
  first : Triple
  middle : List Triple
  last : Triple
  len : middle.length = 25
  root : Nat
  ports : closedPorts root 0 (first :: middle ++ [last]) root
  alphabetOK : ∀ t ∈ (first :: middle ++ [last]),
    t.x ∈ alphabet ∧ t.y ∈ alphabet ∧ t.z ∈ alphabet
  masked : ∀ t ∈ (first :: middle ++ [last]), conflicts t ≠ 0 →
    (t = first ∧ total scalar t = 2) ∨ (t = last ∧ total leaf t = 2)
  hx : accepted Triple.x (first :: middle ++ [last])
  hy : accepted Triple.y (first :: middle ++ [last])
  hz : accepted Triple.z (first :: middle ++ [last])

def outSum (L : Layer) := 3 - total scalar L.first
def inSum (L : Layer) := total leaf L.last
def identical (L : Layer) := ∀ t ∈ (L.first :: L.middle ++ [L.last]), same t

theorem restored (L : Layer) (ho : outSum L ≠ 1) (hi : inSum L ≠ 2) :
    identical L := by
  have hg : ∀ t ∈ (L.first :: L.middle ++ [L.last]), good t := by
    intro t ht
    obtain ⟨ha,hb,hc⟩ := L.alphabetOK t ht
    refine ⟨ha,hb,hc,?_⟩
    apply Classical.byContradiction
    intro h
    rcases L.masked t ht h with ⟨hf1,hf⟩ | ⟨hl1,hl⟩
    · apply ho
      unfold outSum
      rw [← hf1,hf]
    · apply hi
      unfold inSum
      rw [← hl1,hl]
  exact synchronization (by simp [L.len]) (restoreChain L.ports hg) L.hx L.hy L.hz

theorem equalBoundary (L : Layer) (h : identical L) :
    (outSum L = 0 ∨ outSum L = 3) ∧ (inSum L = 0 ∨ inSum L = 3) := by
  have hf := h L.first (by simp)
  have hl := h L.last (by simp)
  unfold outSum inSum total
  rw [hf.1, hf.2, hl.1, hl.2]
  unfold scalar leaf
  omega

/-- Stack ordered from the outer to the inner walk. -/
def stacked : List Layer → Nat → Nat → Prop
  | [], i, j => i = j
  | L :: ls, i, j => i = outSum L ∧ stacked ls (inSum L) j

theorem nestedRecovery {ls : List Layer} {i j : Nat} (h : stacked ls i j)
    (hj : j ≠ 2) : i ≠ 2 ∧ (i ≠ 1 → ∀ L ∈ ls, identical L) := by
  induction ls generalizing i with
  | nil =>
    change i = j at h
    exact ⟨h.symm ▸ hj, by simp⟩
  | cons L ls ih =>
    obtain ⟨ho,hrest⟩ := h
    subst i
    obtain ⟨hinner,htail⟩ := ih hrest
    constructor
    · intro hb
      have := (equalBoundary L (restored L (by omega) hinner)).1
      omega
    · intro hx U hu
      have he := restored L hx hinner
      have := (equalBoundary L he).2
      rcases List.mem_cons.mp hu with rfl | hm
      · exact he
      · exact htail (by omega) U hm

/-- Fixed terminal, for example three copies of input colour 0. -/
theorem fixedEndpoints {ls : List Layer} (h : stacked ls 0 0) :
    ∀ L ∈ ls, identical L :=
  (nestedRecovery h (by decide)).2 (by decide)

def W : Nat := 10 ^ (8 * 134)

/-- Both choices of terminal port admit actual ternary witnesses, with
    one common integer loss independent of the number of layers. -/
def FinitePacking (M : Mat2) : Prop :=
  ∃ C : Nat, 0 < C ∧ ∀ k : Nat, ∀ e ∈ ([(1,0),(0,1)] : List (Nat × Nat)),
    ∃ A : List Nat, IsCapSet3 (964*k) A ∧
    (mvPow M k e).1 ≤ C * W ^ k * A.length

theorem lin (M : Mat2) (k : Nat) (v : Nat × Nat) :
    (mvPow M k v).1 = (mvPow M k (1,0)).1*v.1 + (mvPow M k (0,1)).1*v.2 ∧
    (mvPow M k v).2 = (mvPow M k (1,0)).2*v.1 + (mvPow M k (0,1)).2*v.2 := by
  induction k with
  | zero => simp [mvPow]
  | succ k ih =>
    simp only [mvPow,mvMul,ih.1,ih.2,Nat.mul_add,Nat.add_mul,Nat.mul_assoc]
    constructor <;> ac_rfl

def Dominates (M : Mat2) (n d : Nat) : Prop :=
  ∃ v : Nat × Nat, 0 < v.1 ∧ 0 < v.2 ∧ ∀ k : Nat,
    (W * n^964)^k * v.1 ≤ (d^964)^k * (mvPow M k v).1

theorem close {M : Mat2} {n d : Nat} (cert : Dominates M n d)
    (pack : FinitePacking M) : CapGrowthAtLeast n d := by
  obtain ⟨v,hv,hv',growth⟩ := cert
  obtain ⟨C,hC,hk⟩ := pack
  refine ⟨C * (v.1+v.2),Nat.mul_pos hC (by omega), fun k => ⟨964*k, by omega, ?_⟩⟩
  have hbound (e : Nat × Nat) (h : e ∈ [(1,0),(0,1)]) :
      (mvPow M k e).1 ≤ C * W^k * cap3 (964*k) := by
    obtain ⟨A,ok,mass⟩ := hk k e h
    exact Nat.le_trans mass (Nat.mul_le_mul_left _ (cap3_ge_of_witness ok))
  have hrow : (mvPow M k v).1 ≤ C * W^k * cap3 (964*k) * (v.1+v.2) := by
    rw [(lin M k v).1,Nat.mul_add]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (hbound (1,0) (by simp)))
      (Nat.mul_le_mul_right _ (hbound (0,1) (by simp)))
  have hw : 0 < W ^ k := Nat.pow_pos (by unfold W; exact Nat.pow_pos (by decide))
  apply Nat.le_of_mul_le_mul_left _ hw
  calc
    W^k * n^(964*k) = (W * n^964)^k := by rw [Nat.mul_pow,Nat.pow_mul]
    _ ≤ (W * n^964)^k * v.1 := Nat.le_mul_of_pos_right _ hv
    _ ≤ (d^964)^k * (mvPow M k v).1 := growth k
    _ ≤ (d^964)^k * (C * W^k * cap3 (964*k) * (v.1+v.2)) := Nat.mul_le_mul_left _ hrow
    _ = W^k * (C * (v.1+v.2) * d^(964*k) * cap3 (964*k)) := by
      rw [Nat.pow_mul]; ac_rfl

def oneD (r : RoundCert) : Mat2 := ofNMat2 (computeL27 r.Xi r.Oi)

theorem dominate1D (r : RoundCert) (h : ExactWalkMatrixGrowth r) :
    Dominates (oneD r) r.t.1 r.t.2 := by
  obtain ⟨v,hv,hv',ok⟩ := h
  refine ⟨v,hv,hv',fun k => ?_⟩
  have hpos : 0 < scale12^k := Nat.pow_pos (by decide)
  apply Nat.le_of_mul_le_mul_left _ hpos
  calc
    scale12^k * ((W * r.t.1^964)^k * v.1) =
        (scale12 * (W * r.t.1^964))^k * v.1 := by rw [Nat.mul_pow scale12 (W * r.t.1^964),Nat.mul_assoc]
    _ ≤ ((scale12 + 1) * (W * r.t.1^964))^k * v.1 :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.le_succ _)) k)
    _ ≤ (scale12 * r.t.2^964)^k * (mvPow (oneD r) k v).1 := (ok k).1
    _ = _ := by rw [Nat.mul_pow,Nat.mul_assoc]

def UniformPacking : Prop :=
  ∀ r : RoundCert, CapGrowthAtLeast r.z.1 r.z.2 → ExactRoundRates r → FinitePacking (oneD r)

theorem recoverLu (fill : UniformPacking) : LuRecursiveCapSetStep := by
  intro r _ seed prices spectral
  exact close (dominate1D r spectral) (fill r seed prices)

-- BEGIN INTEGER CERTIFICATE
def twoD : Mat2 := ⟨2142255159884111752965406372615327919519274942750380416738362929618046866072352840326864314570479724644567714763660543613745973497330654494118910593208543389381495419963228696965672369589189443104753007568785492041590011717962840005804020455627606209173665274261422258209592369543360681974660223819002235769675472428306385980753193764537196246361328109298540808745259476957538172639384775000003660452678185057976319092343719869349978012921372121855409004646935972386255057237141274867586609071585700676632037871830694592812215431064107516865172842653273371737811119225177237110444613890917106167405245433930039270443285376888712026113440096486199359355034292080130185336265316811096579201680907914627642165347950062486730488442633287849351457963246151907735666053192808835265286283454933189456584268030661031303892770184115184127265235551663412659812007504661945331684026769122491807210862560253658321960143495259903991304603978488246668125181889802472408652106897801420888175451766799870727524157426808044167697584568704198377423294925608737734248774275556362625768397018437742747128923841292213509880826162292329571812436677192465023877582801112000531228824953915740576450028572802936456299161807653613863731072005613261556071743262761211242355376472775786062397341876725742644800858890838453332981866818303833691973356454524521428119353957265341978116178079941388967797298270009670169046151887931830173696,
  3381458809342556297447824783929678998964193888909561541067283866682634687979348976549252279714900566221383126869484890105969138312226153239529152746564175638295680861822964575100754917248501197123455593346524802163468630790708581619088394147842445869429465225643004363581665127430486468673181586480089459189415767249907314440323963691792038750442659184570816509332389364095079499251107048779856014762100539841977560394634339514659944721331634914818879002301079937314629723062926158674059889343929213192602684185641918801037283470219743109944817593861440720369246079497622177735163185473741286532481816624008002360630621001851841576969224044813671140634036933694101287416714280910030538604992904096298079885185375068230264381295358580684413696230921406207248271463288396576214729485396355661155044195598492209801394847128109944968295831342741231192394697128931106199474527095393490283294205768026428578606542375082435908520459922035669998259235869631598810773690256111351227706459967671856449412374980213332631650115058661773707572295855987192576873620571646403044861383865698291324053548794751542331814391411453632450331742107918686869965924738344565184204267548251871508031456342201033626396963268471023700650288458230656448026715744196115428595057478397348063924398499786010806488714945376772304724532218350524704193991436532928133071357964094551826353028779484142814501882482542830726084597358036133085184,
  1875789623292364988542317121898412018496851215195982684615892677028793503681601025226423481731817297555503264251863477978657984335535871400897930852014456232851210113936271150742359724635713266277351863780162424409713450167258459160912399782521459819291402878113246467786463877894514923253118396948691174758203240806203222390282861327989075767210530378662003854744358720559406114390678159313208270295242463905954719927974697103885141593180195313045197621062123729499035067962383696522726673842580019319201056250320125927390285579423649770400858058997853762239794693774792511475942102549444589939577169221697516601691069854353310829136734178088158493215333604835243495530673329068450165510469406361827256248077390905453149960771976269700597624241858692841672833286447562163385132323600484709738136243653810437120866475846022003817409116318850493322050909290184777142167669082188163321148441521223313274652298430615020620548735264829616914555707494333947532279337283811547788302215548047199601883016908630476388149452983937016833725053113191249256738624450958906133879139525992948839805602928566496674740685700162937102629666356072473737199829691022545137790236495932550341014713132576829754585281535065478468165708002001053808277523154450542260322775442884599581472244737649320273838809999623459743093171848653920206846094731880309103187821740307345480574189506515856645221806087656287656154347220141699235840,
  3057733120906302463686559506828208631156401729935772066188364456114896549996617975552829812714624869086321244399263245081346172178615485025160801544326125856499758323674807723289981821930064326484830886223782128779996423798367525158686741426926785322892252831920385039497286309286915587606066314908167836225724921988900521343619321276694999949859585498033113643338380990665847503226461785714973613651163467433217642973190060307549085550340025438155360706490649613332220103063348936058586985376372317487271884256914408228484906882536136922016046988590161190800066006035101927784840506109251625086263028466748628934201025241683394909762155534407750984569501352502053098663044510374669131682738337344346992327045650155155652122584387963500912247944763342161986499521247051227482770025236627318607984623045875175311203442912272766996774090972264974041454442939713965724312901402624267407348135106295125533596738175596756814602009897896718163030335067655127949707538314725620482341051950928569219376425521025931890869481240771867097013526768809974117937467295248221301371633467360709114378187818376478464173853385230499924708819828583403611066298614867982163266835089036959903382426032229291397817364060794436755725565994844203801654822385014507399677726984842560890665459438643949475750918313684831685890474930742604543594538768385947676726322109064936499212154580573636462130487250874764806525909119720793047040⟩
-- END INTEGER CERTIFICATE

def target : Nat := 2229716338273918
def denom : Nat := 10^15

def scaleMatrix (x : Nat) (M : Mat2) : Mat2 := ⟨x*M.a,x*M.b,x*M.c,x*M.d⟩

theorem strictGrid :
    let A := scaleMatrix (denom^964) twoD
    let s := W * target^964
    let t := W * (target+1)^964
    A.a < s ∧ A.d < s ∧ 0 < A.b ∧
    (s-A.a)*(s-A.d) < A.b*A.c ∧
    A.b*A.c < (t-A.a)*(t-A.d) ∧
    22297163382 * denom < target * 10^10 := by
  decide +kernel

theorem dominate2D : Dominates twoD target denom := by
  let A := scaleMatrix (denom^964) twoD
  let s := W * target^964
  obtain ⟨ha,_,hb,hdet,_,_⟩ := strictGrid
  obtain ⟨v,hv,hv',H⟩ := perron_2x2_lower_all_powers A s ha hb (Nat.le_of_lt hdet)
  refine ⟨v,hv,hv',fun k => ?_⟩
  have hj := mvPow_scaled_mono A twoD 1 (denom^964)
    (by rw [Nat.one_mul]; exact Nat.le_refl _) (by rw [Nat.one_mul]; exact Nat.le_refl _)
    (by rw [Nat.one_mul]; exact Nat.le_refl _) (by rw [Nat.one_mul]; exact Nat.le_refl _) v k
  rw [Nat.one_pow,Nat.one_mul] at hj
  exact Nat.le_trans (H k).1 hj.1

def FinalPacking : Prop :=
  CapGrowthAtLeast round2.z.1 round2.z.2 → ExactRoundRates round2 → FinitePacking twoD

theorem certificate4a (step : UniformPacking) (last : FinalPacking) :
    CapGrowthAtLeast target denom := by
  have H := recoverLu step
  have h0 := H round0 (Or.inl rfl) cap_growth_seed_two round0_exact_rates round0_walk_growth
  have h1 := H round1 (Or.inr (Or.inl rfl)) (capGrowth_of_rat_eq (by decide) (by decide)
    chain_continuity.2.1.symm h0) round1_exact_rates round1_walk_growth
  exact close dominate2D (last (capGrowth_of_rat_eq (by decide) (by decide)
    chain_continuity.2.2.1.symm h1) round2_exact_rates)

/-- The packed paths need only be constructed on positive denominators.
    The carrier QPos is actually an unrestricted pair of naturals. -/
def Regular (r : RoundCert) : Prop :=
  0 < r.z.1 ∧ 0 < r.z.2 ∧ 0 < r.s.2 ∧ 0 < r.v.2 ∧ 0 < r.p.2 ∧ 0 < r.q.2

theorem ratesRegular (r : RoundCert) (h : CapGrowthAtLeast r.z.1 r.z.2)
    (hr : ExactRoundRates r) : Regular r := by
  have denomPos {z x R : QPos} {b : Nat} (hRate : ExactRateInequality z x b R) (hb : 0 < b) :
      0 < R.2 := by
    apply Classical.byContradiction
    intro hn
    have hz : R.2 = 0 := by omega
    simp [ExactRateInequality, hz, Nat.zero_pow hb] at hRate
  obtain ⟨hs,hv,hp,hq,_⟩ := hr
  have hz1 : 0 < r.z.1 := by
    apply Classical.byContradiction
    intro hn
    have hz : r.z.1 = 0 := by omega
    simp [ExactRateInequality, rateA, qDiv, qMul, hz] at hs
  have hz2 : 0 < r.z.2 := by
    obtain ⟨C,_,hc⟩ := h
    obtain ⟨n,hn,hb⟩ := hc 1
    apply Classical.byContradiction
    intro hn'
    have hz : r.z.2 = 0 := by omega
    rw [hz,Nat.zero_pow hn,Nat.mul_zero,Nat.zero_mul] at hb
    exact Nat.not_le_of_lt (Nat.pow_pos hz1) hb
  exact ⟨hz1,hz2,denomPos hs (by decide),denomPos hv (by decide),
    denomPos hp (by decide),denomPos hq (by decide)⟩

/-- A fibre decomposition is enough to certify a union. Conditions on a
    triple concern only its layer data and membership in one common fibre. -/
theorem nestedCap (n : Nat) (A : List Nat) (fibre : Nat → Nat)
    (hnd : A.Nodup) (hb : ∀ x ∈ A, x < 3^n)
    (hc : ∀ i, IsCapSet3 n (A.filter (fun x => fibre x == i)))
    (layers : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, addF3 n x z = addF3 n y y →
      ∃ ls : List Layer, ∃ j : Nat, j ≠ 2 ∧ stacked ls 0 j ∧
        ((∀ L ∈ ls, identical L) → fibre x = fibre y ∧ fibre y = fibre z)) :
    IsCapSet3 n A := by
  refine ⟨hnd,hb,?_⟩
  intro x hx y hy z hz eq
  obtain ⟨ls,j,hj,hs,bridge⟩ := layers x hx y hy z hz eq
  obtain ⟨hxy,hyz⟩ := bridge ((nestedRecovery hs hj).2 (by decide))
  exact (hc (fibre y)).2.2 x (by simp [hx,hxy]) y (by simp [hy]) z (by simp [hz,hyz]) eq

#print axioms ratesRegular
#print axioms nestedCap

#print axioms nestedRecovery
#print axioms fixedEndpoints
#print axioms close
#print axioms recoverLu
#print axioms strictGrid
#print axioms dominate2D
#print axioms certificate4a
end Cap4aTransfer
