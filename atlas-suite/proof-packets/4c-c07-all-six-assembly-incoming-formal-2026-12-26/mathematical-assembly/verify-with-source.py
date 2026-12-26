from pathlib import Path
import hashlib, json, re, argparse
from fractions import Fraction as F
from math import factorial
A=None
PACKETS=[
'Dot-C07-LiteralHBaseDirect-2026-12-26','Dot-C07-LiteralSignedGainDirect-2026-12-26',
'Dot-C07-LiteralHighGainDirect-2026-12-26','Dot-C07-DirectedSemanticDirect-2026-12-26',
'Dot-C07-LiteralOrdinaryGain-IndependentReview-2026-12-26',
'Dot-C07-LiteralHighGain-IndependentReview-2026-12-26',
'Dot-C07-DirectedSemanticIndependent-2026-12-26',
'Dot-C07-LiteralFinalReductionLean-2026-12-25','Dot-C07-LiteralGainRemainingLean-2026-12-25',
'Dot-C07-LiteralOrdinaryGainLean-2026-12-25','Dot-C07-LiteralGainCasesLean-2026-12-25',
'Dot-C07-LiteralRateAssemblyLean-2026-12-25','Dot-C07-LiteralRPCompleteLean-2026-12-25',
'Dot-C07-LiteralScalarRangesLean-2026-12-25','Dot-C07-LiteralAllUpperLean-2026-12-25',
'Dot-C07-EncodedHeightBridgeLean-2026-12-25','Dot-4c-Transfer-2026-12-24',
'Dot-4c-Tower8-Volume-2026-12-24','Dot-4c-Tower7-Energy-2026-12-24']
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def verify():
    records={}
    for name in PACKETS:
        p=A/name; m=p/'SHA256SUMS'; count=0
        for line in m.read_text(encoding='utf-8-sig').splitlines():
            if not line.strip(): continue
            h, rel=line.split(None,1); rel=rel.strip().lstrip('*')
            f=p/rel; assert f.resolve().is_relative_to(p.resolve()),rel
            assert sha(f)==h.lower(),(name,rel)
            count+=1
        records[name]={'manifest_sha256':sha(m),'members':count}
    lean=A/PACKETS[7]/'C07LiteralFinalReduction.lean'
    text=lean.read_text(encoding='utf8')
    # Exact named hypotheses: verify every source signature occurs exactly once,
    # with the exact codomain, domains and signs, excluding whitespace only.
    norm=lambda s:re.sub(r'\s+','',s)
    t=norm(text)
    expected=[
       'hBase : ∀ s, Reachable s → nonOrd s=false → zEff s < z1 → oldBase s+cutGain s ≤ kernel s.x 0',
       'hPlus : ∀ s, Reachable s → nonOrd s=false → zEff s < z1 → 0 ≤ s.h → ENNReal.ofReal oldV65*F s+removedMass s ≤ oldBase s',
       'hMinus : ∀ s, Reachable s → nonOrd s=false → zEff s < z1 → s.h ≤ 0 → ENNReal.ofReal oldV65*F s ≤ oldBase s+addedMass s',
       'hPre : ∀ s, Reachable s → z1 ≤ zEff s → zEff s ≤ 1/2 → ENNReal.ofReal oldV65*F s+ENNReal.ofReal gapPre ≤ volumeOp f s',
       'hMark : ∀ s, Reachable s → 1/2 < zEff s → ENNReal.ofReal oldV65*F s+ENNReal.ofReal gapMark ≤ volumeOp f s',
       'hRows : ∀ s, Reachable s → (muV65-oldV65)*rowUpper s+muV65*height s ≤ rowGain s+(C07ActualRow.rowIncoming s).toReal',
       '∃ N0 : Nat, ∀ N : Nat, N0 ≤ N → (N:ℝ)*(2:ℝ)^(-cV65*Real.sqrt (Real.logb 2 (N:ℝ))) ≤ (rothNumberNat N:ℝ)']
    for x in expected: assert t.count(norm(x))==1,x
    rate=(A/'Dot-4c-Transfer-2026-12-24'/'TowerRateTransfer.lean').read_text(encoding='utf8')
    for x in ['def muV65 : ℝ := 580518528116805469013 / 10^21',
              'def rV65 : ℝ := 580518528116805469012 / 10^21',
              'def cV65 : ℝ := 25053318842698252 / 10^16']:
        assert norm(x) in norm(rate),x
    mu=F(580518528116805469013,10**21); r=F(580518528116805469012,10**21); c=F(25053318842698252,10**16)
    la=F(580518527690,10**12)
    L=F(543833560839667094753659,10**24)
    B=F(693147180559945309417232,10**24)
    # Positive exp partial sum and exact exp_bound remainder from source.
    s=lambda x:sum(x**i/factorial(i) for i in range(21))
    assert 0<la<r<mu<1
    assert 1/r<s(L)
    assert s(B)+B**21*F(22,21*factorial(21))<2
    gap=c*c-F(8)*L/B
    assert gap>0
    assert F(12968,10**4)+F(3131775882656928,10**24)<2
    assert F(137000,10**15)>F(28265,10**15)>0
    receipt=json.loads((lean.parent/'C07LiteralFinalReduction-receipt.json').read_text(encoding='utf-8-sig'))
    assert receipt['exit']==0 and sha(lean)==receipt['source'].lower()
    return {'packets':records,'total_manifest_members':sum(v['members'] for v in records.values()),'final_source_sha256':sha(lean),
            'final_local_receipt':receipt,'mu':str(mu),'r':str(r),'c':str(c),
            'mu_minus_r':str(mu-r),'strict_squared_slack':str(gap),
            'source_signatures_checked':len(expected),
            'scope':'manifests and exact source/rate joins, not new Lean or a full rerun of dependent symbolic engines'}
if __name__=='__main__':
    p=argparse.ArgumentParser(); p.add_argument('--audit-root',type=Path,required=True); p.add_argument('--compare',type=Path); args=p.parse_args(); A=args.audit_root
    result=verify()
    if args.compare: assert result==json.loads(args.compare.read_text(encoding='utf-8-sig'))
    print(json.dumps(result,indent=2,sort_keys=True))
