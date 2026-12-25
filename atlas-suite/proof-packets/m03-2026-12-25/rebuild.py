"""Rebuild published original Lean sources without regenerating them. Requires elan."""
import argparse, os, subprocess, sys
from pathlib import Path
root=Path(__file__).resolve().parent
P={"reverse-transfer":("4.35.0", ["KFreeUpperBounds","ReverseTransfer"]), "weighted":("4.36.0", ["WeightedGVN","DensityWeights","BalancedWeighted","WeightedR4"]), "adaptive":("4.36.0", ["AdaptiveR4","AdaptiveBounds"]), "rank-filter":("4.36.0", ["RankFilter","ProductCounts","MultiBlock"]), "density-band":("4.35.0", ["DensityBand"]), "oai-rate":("4.36.0", ["RateArithmetic"]), "reset-barrier":("4.35.0", ["ResetBridge","BandTargets"]), "relative-mixing":("4.36.0", ["RelativeMixing"])}
def rebuild(name):
    p=root/name; tc, modules=P[name]; env=os.environ.copy(); env['LEAN_NUM_THREADS']='1'; paths=[p]; dep=[]
    if name=='weighted':
        b=p/'baseline'; paths.append(b)
        dep=[(b,'Wave8Crowns/'+x) for x in 'AdditiveCore BertrandPrimes BohrSets ExactRat RationalFourier RationalDFT FourierHelpers BSGAndRuzsaModel GowersU3InverseZ HeilbronnAndBertrand Gowers1998R4Z'.split()]
    if name=='adaptive':
        rebuild('weighted'); paths.extend([root/'weighted',root/'weighted'/'baseline'])
    if name=='density-band':
        b=p/'baseline'; paths.append(b); dep=[(b,'KFreeUpperBounds'),(b,'FiniteRemainders')]
    if name=='relative-mixing': dep=[(p,'Wave8Apex/Core')]
    env['LEAN_PATH']=os.pathsep.join(map(str,paths)); tool='+leanprover/lean4:v'+tc
    for cwd,m in dep+[(p,m) for m in modules]:
        subprocess.run(['lean',tool,'-DmaxHeartbeats=1000000','-o',m+'.olean',m+'.lean'],cwd=cwd,env=env,check=True)
    for m in modules:
        subprocess.run(['leanchecker',tool,'--fresh',m.replace('/','.')],cwd=p,env=env,check=True)
    if name not in {'density-band','reset-barrier'}:
        f='rate-replay.py' if name=='oai-rate' else 'replay.py'
        subprocess.run([sys.executable,f],cwd=p,env=env,check=True)
if __name__=='__main__':
    ap=argparse.ArgumentParser(); ap.add_argument('packet',choices=P); rebuild(ap.parse_args().packet)
