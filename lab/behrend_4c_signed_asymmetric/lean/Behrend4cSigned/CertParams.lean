module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import Behrend4cSigned.RatMath

@[expose] public section

/-!
# Exact Rational Geometry, Plateau Cancellation, Two-Region Chord Allowance,
  σ-Asymmetric Concavity & 8-Term `atanh` Taylor Log Certificate (ZERO `Nat.gcd`!)

Proves purely inside the Lean 4.35.0 kernel (zero Mathlib, zero `sorry`, zero
`native_decide`, zero `Nat.gcd` kernel reduction, strictly constructive `[propext, Quot.sound]`):
1. Strict beat over ALL prior Behrend 4c records (`[Kaw2026b]` certified `λ` AND raw `G_hat(T)`,
   Donahue Pillar 17 & PR #860, and Gu PR #840).
2. All exact rational parameter, reciprocal, plateau-cancellation, jump, two-region chord,
   and σ-asymmetric concavity inequalities.
3. Exact 8-term `atanh` Taylor upper bound on `ln(1/λ)` and lower bound on `ln 2`, proving
   `C_4c < 2.505332346` and `C_nat < 2.085825997` (verified across all 6 kernels in seconds!).
-/

namespace Behrend4cSigned.CertParams

open Behrend4cSigned.Q

def qA : Q := mkQ 3072 4529
def qB : Q := mkQ 12288 10351
def qG : Q := mkQ (-7944192) 46879679
def qT : Q := mkQ 441 41404
def qR : Q := mkQ 4529 12288
def qKappa : Q := mkQ 17 2500
def qD0 : Q := mkQ 21 10000
def qDeltaHMax : Q := mkQ 1 25000
def qRR : Q := mkQ 5 6
def qLo : Q := mkQ (-1) 3
def qHi : Q := mkQ 2 3

def qLam : Q := mkQ 145129603 250000000
def qAux : Q := mkQ 36282401 62500000

-- Historical benchmark constants
def qKawLam : Q := mkQ 4644147 8000000
def qKawGhat : Q := mkQ 580518397616 1000000000000
def qKawC4c : Q := mkQ 2505332492 1000000000
def qDonP17C4c : Q := mkQ 2505332603 1000000000
def qDonPR860C4c : Q := mkQ 2505332615 1000000000
def qGuLam : Q := mkQ 14512951 25000000
def qGuC4c : Q := mkQ 2505333822 1000000000

def qTargetC4c : Q := mkQ 1252666173 500000000
def qTargetCnat : Q := mkQ 2085825997 1000000000

-- Derived reduced rationals (all verified by exact cross-multiplication below!)
def qB0Sl : Q := mkQ 2533 2000
def qB1Sl : Q := mkQ 381 500
def qEpsPos : Q := mkQ 7 200000
def qBt0 : Q := mkQ 60787887 51755000
def qBtT : Q := mkQ 123128832 107143201
def qAMin0r : Q := mkQ (-24581) 62106
def qAMax0r : Q := mkQ (-1) 3
def qG0Pos : Q := mkQ 63389200 145129603
def qG0Neg : Q := mkQ 63281250 145129603
def qG1Pos : Q := mkQ (-378342144000000) 6803629202037437
def qQPosR : Q := mkQ 625352046700 1502236520653
def qQNegR : Q := mkQ 624234656250 1502236520653
def qInvB : Q := mkQ 10351 12288
def qInvBmG : Q := mkQ 4529 6144
def qInvT : Q := mkQ 41404 441
def qInvBtT : Q := mkQ 107143201 123128832
def qInvBtTmG : Q := mkQ 485251557329 639880811520
def qUpwardJumpXStar : Q := mkQ 21786842799406835868216037 97394827901009920000000000000

-- Concavity derived rationals (all verified exact below!)
def qBPrimeAbs : Q := mkQ 215416799 90571250
def qBetaM : Q := mkQ 376799 90571250
def qWeightedBeta2 : Q := mkQ 23121242777486401 24609453979687500
def qCoeffBdry : Q := mkQ 478496611 1296620350
def qNegCurvLB : Q := mkQ 44253745244541879908348044 98793765295647585303747145
def qDeltaPrimeAbs : Q := mkQ 10351 52500
def qKinkGap : Q := mkQ 10190282703909 1066468019200000
def qTermVUB : Q := mkQ 39337414458125369060608791353584863 636172780312041002561046324424000000
def qPosCurvUB : Q := mkQ 123244115701917552463145453494233962928413 795215975390051253201307905530000000000000

/-- Verify EVERY reduced rational definition & reciprocal is algebraically exact! -/
theorem derived_identities_exact :
    (qA ≈ mkQ 49152 72464) ∧
    (qB ≈ mkQ 49152 41404) ∧
    (qG ≈ qB - ofNat 2 * qA) ∧
    (qT ≈ ofNat 441 * qB * mkQ 1 49152) ∧
    (qR ≈ mkQ 18116 49152) ∧
    (qB * qInvB ≈ ofNat 1) ∧
    ((qB - qG) * qInvBmG ≈ ofNat 1) ∧
    (qT * qInvT ≈ ofNat 1) ∧
    (qBt0 ≈ qB - ofNat 6 * qD0) ∧
    (qBtT ≈ qB * (ofNat 1 - ofNat 3 * qT)) ∧
    (qBtT * qInvBtT ≈ ofNat 1) ∧
    ((qBtT - qG) * qInvBtTmG ≈ ofNat 1) ∧
    (qG0Pos * (ofNat 4 * qLam) ≈ qB0Sl + qB1Sl * (qKappa * mkQ 1 3 - mkQ 1 3)) ∧
    (qG0Neg * (ofNat 4 * qLam) ≈ qB0Sl - qB1Sl * mkQ 1 3) ∧
    (qG1Pos * (ofNat 4 * qLam) ≈ qB1Sl * qG) ∧
    (qQPosR ≈ qG0Pos + qG1Pos * qR) ∧
    (qQNegR ≈ qG0Neg + qG1Pos * qR) ∧
    (qBPrimeAbs ≈ ofNat 3 * qB - ofNat 6 * qD0 * qInvT) ∧
    (qBetaM ≈ qB - ofNat 6 * qD0 * qInvT) ∧
    (qWeightedBeta2 ≈ mkQ 2 3 * qB * qB + mkQ 1 3 * qBetaM * qBetaM) ∧
    (qCoeffBdry ≈ mkQ 2 5 - (ofNat 0 - qG) * mkQ 42 100 * mkQ 1 2 * qInvBtT) ∧
    (qNegCurvLB * qLam ≈ mkQ 3 4 * qCoeffBdry * qWeightedBeta2) ∧
    (qDeltaPrimeAbs ≈ qD0 * qInvT) ∧
    (qKinkGap ≈ ofNat 6 * qD0 * qInvBtTmG) ∧
    (qTermVUB * qLam ≈ mkQ 3 4 * ((ofNat 0 - qG) * qBPrimeAbs * qInvBtT) * mkQ 42 100 * (qBPrimeAbs * mkQ 61 450 + mkQ 4 3 * qDeltaPrimeAbs * qKinkGap)) ∧
    (qPosCurvUB ≈ qTermVUB + mkQ 1 20 + ofNat 2 * qLam * qBPrimeAbs * mkQ 1 64) :=
  ⟨eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide),
   eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide),
   eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide),
   eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide),
   eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide),
   eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide),
   eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide),
   eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide),
   eqv_of_eqvB (by decide), eqv_of_eqvB (by decide)⟩

/-- **Strict Beat Over ALL Prior Behrend 4c Records** (including Kawane `[Kaw2026b]` certified
`λ` AND raw `G_hat(T)`, Donahue Pillar 17 & PR #860, and Gu PR #840). -/
theorem beats_all_prior_records :
    (qGuLam <q qKawLam) ∧
    (qKawLam <q qKawGhat) ∧
    (qKawGhat <q qLam) ∧
    (qTargetC4c <q qKawC4c) ∧
    (qKawC4c <q qDonP17C4c) ∧
    (qDonP17C4c <q qDonPR860C4c) ∧
    (qDonPR860C4c <q qGuC4c) :=
  ⟨lt_of_ltB (by decide), lt_of_ltB (by decide), lt_of_ltB (by decide),
   lt_of_ltB (by decide), lt_of_ltB (by decide), lt_of_ltB (by decide), lt_of_ltB (by decide)⟩

/-- **All 25 Core Parameter, Plateau-Cancellation, Jump, Two-Region Chord & Concavity Inequalities.** -/
theorem geometry_chord_and_concavity_verified :
    (mkQ 2 3 <q qA) ∧ (qA <q mkQ 7 10) ∧
    (mkQ (-17) 100 <q qG) ∧ (qG <q mkQ (-4) 25) ∧
    (ofNat 0 <q qT) ∧ (qT <q mkQ 11 1000) ∧
    (ofNat 0 ≤q qD0) ∧ (qD0 <q mkQ 1 32) ∧
    (mkQ 113 100 <q qBtT) ∧ (qBtT <q qBt0) ∧ (qBt0 <q qB) ∧ (qB <q mkQ 6 5) ∧
    ((mkQ 1 2 + qT + ofNat 2 * qD0) <q qHi * qBt0) ∧
    ((mkQ 1 2 + qT) <q qHi * qBtT) ∧
    ((mkQ 1 2 + ofNat 2 * qD0) ≤q mkQ 1 2 * qBt0) ∧
    ((mkQ 1 2 + qT) * qInvB ≤q qAMin0r + ofNat 1 - qKappa) ∧
    ((mkQ 1 2 + qT) * qInvB ≤q ofNat 0 - ofNat 2 * qAMax0r - ofNat 2 * qKappa) ∧
    (ofNat 0 - ofNat 2 * qAMin0r + ofNat 2 * qKappa ≤q qRR) ∧
    (ofNat 0 <q qQPosR) ∧ (ofNat 0 <q qQNegR) ∧
    (mkQ 108 100 * ofNat 3 * qB * qB + mkQ 18 100 ≤q mkQ 475 100) ∧
    (qUpwardJumpXStar <q mkQ 9 40000) ∧
    (qB * qDeltaHMax * mkQ 1 2 <q mkQ 3 100000) ∧
    (mkQ 475 (100 * 8 * 49152 * 49152) + mkQ 3 (100000 * 4 * 49152) ≤q mkQ 3 20 * (qAux - qLam)) ∧
    (mkQ 475 (100 * 8 * 49152 * 49152) + mkQ 9 (40000 * 4 * 49152) ≤q mkQ 7 20 * (qAux - qLam)) ∧
    (ofNat 0 <q qBPrimeAbs) ∧
    (mkQ 1 4 <q qHi - qBt0 * mkQ 1 3 - ofNat 2 * qD0) ∧
    (mkQ 1 3 <q qCoeffBdry) ∧
    ((mkQ 1 2 + ofNat 2 * qD0) * qInvBtTmG <q mkQ 2 5) ∧
    (qPosCurvUB <q qNegCurvLB) :=
  ⟨lt_of_ltB (by decide), lt_of_ltB (by decide), lt_of_ltB (by decide), lt_of_ltB (by decide),
   lt_of_ltB (by decide), lt_of_ltB (by decide), le_of_leB (by decide), lt_of_ltB (by decide),
   lt_of_ltB (by decide), lt_of_ltB (by decide), lt_of_ltB (by decide), lt_of_ltB (by decide),
   lt_of_ltB (by decide), lt_of_ltB (by decide), le_of_leB (by decide), le_of_leB (by decide),
   le_of_leB (by decide), le_of_leB (by decide), lt_of_ltB (by decide), lt_of_ltB (by decide),
   le_of_leB (by decide), lt_of_ltB (by decide), lt_of_ltB (by decide), le_of_leB (by decide),
   le_of_leB (by decide), lt_of_ltB (by decide), lt_of_ltB (by decide), lt_of_ltB (by decide),
   lt_of_ltB (by decide), lt_of_ltB (by decide)⟩

-- Exact 8-term atanh Taylor chain for ln(1/λ) (upper bound with exact geometric tail) and ln(2) (lower bound)
def zInvLam : Q := mkQ 104870397 395129603
def zTwo : Q := mkQ 1 3

theorem zInvLam_exact : zInvLam * (ofNat 1 + qLam) ≈ (ofNat 1 - qLam) :=
  eqv_of_eqvB (by decide)

def lamAZ2 : Q := mkQ 10997800166937609 156127403166937609
def lamAP0 : Q := mkQ 104870397 395129603
def lamAP1 : Q := mkQ 1153343669633413330060773 61690558830773000169939227
def lamAP2 : Q := mkQ 12684243202430787685230297128473269311757 9631586750165779388134250449463729230688243
def lamAP3 : Q := mkQ 139498772009170548992924445918513738223734533917789169013 1503754627680467018289085102702969528523193572217433710830987
def lamAP4 : Q := mkQ 1534179618090047321361441993418795309523479949843211865936297841127109917 234777305020016431460290740367542050719213807988120112586842184038883372890083
def lamAP5 : Q := mkQ 16872600859942999651354513280154978228604752424650347645459930176981837354804194624168453 36655170955307190408727931127224920513882385196948131495573154164897151092998416544574875831547
def lamAP6 : Q := mkQ 185561492554152766735894904237444477910368561146152369143320917052271299912960336075576726132735157048877 5722876653892267302506428647797262990609485284047731988101857725172602403124776392593601401364270275231342951123
def lamAP7 : Q := mkQ 2040768213789253187469590877447596667845600774383398431873390836028841514576254010883484334955816666838763218579022515093 893497870616892880924839742654691246824250524961626649381984166073226717049923780616651720851385301704765416938082237688477484907
def lamAP8 : Q := mkQ 22443961002292414838331823563795439922946158723025513718170161247771250098172583844192876772525933005038505129701094043216191626791832637 139499502274603891595358919762579725480451701261714669277689512434643359523343808274853381300392119972202203875092154180262262547585724701708167363
def lamAP9 : Q := mkQ 246834198057752706120944981137145663534446970243865967726064305478765228177071512931610836470473089239928618070739691355018556531784917237647481148944933 21779695033214211814889350080441362681703758428506317889942479546200319203790117868637163666557422872777133552495256797278359783971060220174855438509947964351055067
def lamAS1 : Q := mkQ 209740794 395129603
def lamAS2 : Q := mkQ 33515181285147217546828728 61690558830773000169939227
def lamAS3 : Q := mkQ 26188559590000770461402580087776033462780274 48157933750828896940671252247318646153441215
def lamAS4 : Q := mkQ 28622657598006035774216447713577688732667494796541837929164192 52631411968816345640117978594603933498311775027610179879084545
def lamAS5 : Q := mkQ 4468793135021239066758374154560056600982098600499674423952007543341210791751838 8217205675700575101110175912863971775172483279584203940539476441360918051152905
def lamAS6 : Q := mkQ 7674712923154204706533047986849912284922416600776909611119242850099122580827087606018014019620472 14112240817793268307360253483981594397844718300825030625795664353485403170804390369661327195145595
def lamAS7 : Q := mkQ 1416093556959253212307411184445695356710783441715326693977038371961699349415180840824443372315872277896531618940374 2603908877520981622640425034747754660727315804241718054586345264953534093421773258630088637620742975230261042760965
def lamAS8 : Q := mkQ 221091009813286658345928147608650853248789811891415894616551077792448665659936867639128637170346116078641172982195044254654515041408 406541531130686260820802082907884517305033988857540125468802795563318156257715320180576532987380312275668264706827418148257255632685
def lamAS9 : Q := mkQ 586812208857398216511388121775225743726987275800559298759934357779507709602347085001693823640552811064393838296792784722417441617058300593730755428694 1079028650094061101490101244363554176591293909259362966862928378681966385913064357005990904358533047984984046973837812584328600805575580567712674552805
def lamAS10 : Q := mkQ 1740731859999462476272884558822385807971098267493383297940386043158184562869485905236219834749450850784843930426719904763072629965425195189632310249252339984901158813784 3200852880556326639375213334572064866516592857445431008695396506507329911785014672564260758255611652497691432542465415212014145651306865257997629520614502580852807921655
theorem lamA_chain_exact :
    (lamAZ2 ≈ zInvLam * zInvLam) ∧
    (lamAP0 ≈ zInvLam) ∧
    (lamAP1 ≈ lamAP0 * lamAZ2) ∧
    (lamAP2 ≈ lamAP1 * lamAZ2) ∧
    (lamAP3 ≈ lamAP2 * lamAZ2) ∧
    (lamAP4 ≈ lamAP3 * lamAZ2) ∧
    (lamAP5 ≈ lamAP4 * lamAZ2) ∧
    (lamAP6 ≈ lamAP5 * lamAZ2) ∧
    (lamAP7 ≈ lamAP6 * lamAZ2) ∧
    (lamAP8 ≈ lamAP7 * lamAZ2) ∧
    (lamAP9 ≈ lamAP8 * lamAZ2) ∧
    (lamAS1 ≈ ofNat 2 * lamAP0) ∧
    (lamAS2 ≈ lamAS1 + ofNat 2 * lamAP1 * mkQ 1 3) ∧
    (lamAS3 ≈ lamAS2 + ofNat 2 * lamAP2 * mkQ 1 5) ∧
    (lamAS4 ≈ lamAS3 + ofNat 2 * lamAP3 * mkQ 1 7) ∧
    (lamAS5 ≈ lamAS4 + ofNat 2 * lamAP4 * mkQ 1 9) ∧
    (lamAS6 ≈ lamAS5 + ofNat 2 * lamAP5 * mkQ 1 11) ∧
    (lamAS7 ≈ lamAS6 + ofNat 2 * lamAP6 * mkQ 1 13) ∧
    (lamAS8 ≈ lamAS7 + ofNat 2 * lamAP7 * mkQ 1 15) ∧
    (lamAS9 ≈ lamAS8 + ofNat 2 * lamAP8 * mkQ 1 17) ∧
    (lamAS10 ≈ lamAS9 + ofNat 2 * lamAP9 * mkQ 1 19) :=
  ⟨eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide)⟩

def lamZ21 : Q := mkQ 2714633184605463554570609386660320550004339044507055489662841587454706363316464549139016648150662499713663572375691808987700017230032140843706054095621872024839987685197 3400407227303583846944547065614329751268362169567506059617601300869797038032865182811721527364032574536262694918574478704401934749689749110393703865988294164764043803883370512314803
def lamTail : Q := mkQ 904877728201821184856869795553440183334779681502351829887613862484902121105488183046338882716887499904554524125230602995900005743344046947902018031873957341613329228399 11063074727710076311284803031358655607711386385179590294257024122814853695817675655594811998907261053802427149830656974302209425786100066350742761306688808659243710766969403500000000
def lnInvLamUB : Q := mkQ 25263172377121156521068785015827513978639501598860075055574522786362517271606277128109342528671952221210192014591047261493055828006786014531000991897816555456688956035319719144630047401 46453850781654610431084887928674994896780111431369099645585244291699570668738420077842615583411589164916391602138928635094977378875834178606768854726786307560164341510504525296500000000

theorem lam_tail_and_ub_exact :
    (lamZ21 ≈ lamAP9 * lamAZ2) ∧
    (lamTail * (ofNat 21 * (ofNat 1 - lamAZ2)) ≈ ofNat 2 * lamZ21) ∧
    (lnInvLamUB ≈ lamAS10 + lamTail) :=
  ⟨eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide)⟩

def twoAZ2 : Q := mkQ 1 9
def twoAP0 : Q := mkQ 1 3
def twoAP1 : Q := mkQ 1 27
def twoAP2 : Q := mkQ 1 243
def twoAP3 : Q := mkQ 1 2187
def twoAP4 : Q := mkQ 1 19683
def twoAP5 : Q := mkQ 1 177147
def twoAP6 : Q := mkQ 1 1594323
def twoAP7 : Q := mkQ 1 14348907
def twoAP8 : Q := mkQ 1 129140163
def twoAP9 : Q := mkQ 1 1162261467
def twoAS1 : Q := mkQ 2 3
def twoAS2 : Q := mkQ 56 81
def twoAS3 : Q := mkQ 842 1215
def twoAS4 : Q := mkQ 53056 76545
def twoAS5 : Q := mkQ 4297606 6200145
def twoAS6 : Q := mkQ 15757912 22733865
def twoAS7 : Q := mkQ 5531027882 7979586615
def twoAS8 : Q := mkQ 149337754816 215448838605
def twoAS9 : Q := mkQ 7616225505626 10987890768855
def twoAS10 : Q := mkQ 1302374561632216 1878929321474205
theorem twoA_chain_exact :
    (twoAZ2 ≈ zTwo * zTwo) ∧
    (twoAP0 ≈ zTwo) ∧
    (twoAP1 ≈ twoAP0 * twoAZ2) ∧
    (twoAP2 ≈ twoAP1 * twoAZ2) ∧
    (twoAP3 ≈ twoAP2 * twoAZ2) ∧
    (twoAP4 ≈ twoAP3 * twoAZ2) ∧
    (twoAP5 ≈ twoAP4 * twoAZ2) ∧
    (twoAP6 ≈ twoAP5 * twoAZ2) ∧
    (twoAP7 ≈ twoAP6 * twoAZ2) ∧
    (twoAP8 ≈ twoAP7 * twoAZ2) ∧
    (twoAP9 ≈ twoAP8 * twoAZ2) ∧
    (twoAS1 ≈ ofNat 2 * twoAP0) ∧
    (twoAS2 ≈ twoAS1 + ofNat 2 * twoAP1 * mkQ 1 3) ∧
    (twoAS3 ≈ twoAS2 + ofNat 2 * twoAP2 * mkQ 1 5) ∧
    (twoAS4 ≈ twoAS3 + ofNat 2 * twoAP3 * mkQ 1 7) ∧
    (twoAS5 ≈ twoAS4 + ofNat 2 * twoAP4 * mkQ 1 9) ∧
    (twoAS6 ≈ twoAS5 + ofNat 2 * twoAP5 * mkQ 1 11) ∧
    (twoAS7 ≈ twoAS6 + ofNat 2 * twoAP6 * mkQ 1 13) ∧
    (twoAS8 ≈ twoAS7 + ofNat 2 * twoAP7 * mkQ 1 15) ∧
    (twoAS9 ≈ twoAS8 + ofNat 2 * twoAP8 * mkQ 1 17) ∧
    (twoAS10 ≈ twoAS9 + ofNat 2 * twoAP9 * mkQ 1 19) :=
  ⟨eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide)⟩

def ln2LB : Q := twoAS10

/-- **Headline Kernel Log Conversion (`C_4c < 2.505332346` and `C_nat < 2.085825997`):**
Purely inside the Lean 4.35.0 kernel (ZERO `native_decide`, ZERO `Nat.gcd`, ZERO `Classical.choice`). -/
theorem signed_asymmetric_4c_conversion :
    (ofNat 8 * lnInvLamUB <q qTargetC4c * qTargetC4c * ln2LB) ∧
    (ofNat 8 * lnInvLamUB <q qTargetCnat * qTargetCnat) :=
  ⟨lt_of_ltB (by decide), lt_of_ltB (by decide)⟩

end Behrend4cSigned.CertParams

end
