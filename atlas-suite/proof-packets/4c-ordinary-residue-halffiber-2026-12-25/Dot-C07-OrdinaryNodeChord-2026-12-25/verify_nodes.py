
from pathlib import Path
from fractions import Fraction as Q
import json,hashlib,subprocess,importlib.util,tempfile,time,sys
P=Path(__file__).parent
PROFILE=Path(sys.argv[1])
source_id="84c664f225da18904e753b2914ee212a08296e7578703f9590d191aa2f1b8d9b";profile_id="911e5b8f12e5731356e8907ee95b1b401d7da229da88fca37f307ea98b1aa86b"
blob=subprocess.check_output(["gh","api","repos/ZachL111/erdos-142/contents/two-regime-tower/verify.py?ref=98fc98548185f391bccb8c0db36ca92de371645b","-H","Accept: application/vnd.github.raw+json"])
raw=PROFILE.read_bytes()
assert hashlib.sha256(blob).hexdigest()==source_id and hashlib.sha256(raw).hexdigest()==profile_id
d=json.loads(raw)
with tempfile.TemporaryDirectory() as tmp:
 p=Path(tmp)/"verify.py";p.write_bytes(blob)
 spec=importlib.util.spec_from_file_location("source",p);A=importlib.util.module_from_spec(spec);spec.loader.exec_module(A)
 W=d["w_ord"];P0=d["pre_knots_0"];H0=d["h_knots_0"];u,v=A.build_cell_endpoints(W,P0,H0)
 sums,s2,s3,diff,at=A.primitives_cells(u,v)
 lam=Q(d["lam"]);aux=Q(d["aux"]);assert lam==Q("0.580518527690") and aux-lam==Q(82,10**12)
 qc=A.cubic_Q_constants()
 print("start node rows",flush=True);started=time.monotonic()
 den,rows=A.build_stage1_rows(lam,aux,qc,A.eps_pos,A.eps_neg,A.c_chi0_p,A.c_chi1_p,A.c_chi0_m,A.c_chi1_m)
 vals=A.eval_stage1_rows_exact(rows,den,u,v,sums)
 assert len(vals)==len(W)==89617
 exact_hasher=hashlib.sha256()
 def pv(i,rem,scale):
  return scale*scale*sums[i]+2*scale*rem*u[i]+rem*rem*diff[i]
 for row,floorval in zip(rows,vals):
  i0,t0,i1,t1,i2,t2,i3,t3,j0,s0,j1,s1,j2,s22,j3,s3,c0,c1,c2,di=row
  raw=c0*(2*(pv(i1,t1,den)-pv(i0,t0,den))+pv(i2,t2,den)-pv(i3,t3,den))+c1*(pv(j0,s0,den*den)-pv(j1,s1,den*den)-pv(j2,s22,den*den)+pv(j3,s3,den*den))+c2
  assert raw//di==floorval
  exact_hasher.update((str(Q(raw,di)*aux/A.unit)+"\n").encode())
 margins=[a-b for a,b in zip(vals,W)]
 assert min(margins)>=0
 print("all nodes passed",len(vals),"minimum integer margin",min(margins),"elapsed",time.monotonic()-started,flush=True)
 slopes=[Q((b-a)*A.n,A.unit) for a,b in zip(u,v)]
 assert min(slopes)>=0 and max(slopes)<=Q(108,100)
 jumps=[(i,Q(u[i]-v[i-1],A.unit)) for i in range(1,A.last) if u[i]!=v[i-1]]
 assert len(jumps)==48 and max(abs(j) for _,j in jumps)<=Q(1,2000000)
 res={"source_sha256":source_id,"profile_sha256":profile_id,"rate":str(lam),"aux":str(aux),"ordinary_nodes":len(vals),"ordinary_cells":len(vals)-1,"min_floor_margin":min(margins),"max_floor_margin":max(margins),"source_exact_node_values_sha256":exact_hasher.hexdigest(),"node_floor_values_sha256":hashlib.sha256(json.dumps(vals,separators=(",",":")).encode()).hexdigest(),"node_floor_margins_sha256":hashlib.sha256(json.dumps(margins,separators=(",",":")).encode()).hexdigest(),"all_profile_cell_slopes_nonnegative":True,"minimum_profile_slope":str(min(slopes)),"maximum_profile_slope":str(max(slopes)),"profile_jumps":[[i,str(j)] for i,j in jumps],"profile_cell_count":len(u),"scope":"fresh actual pinned source integer row replay, ordinary nodes only; continuum derivative audit separate"}
 (P/"node-replay.json").write_text(json.dumps(res,indent=2)+"\n",encoding="utf8",newline="\n")
 (P/"node-floors.json").write_text(json.dumps(vals,separators=(",",":"))+"\n",encoding="utf8",newline="\n")
 print("done")
