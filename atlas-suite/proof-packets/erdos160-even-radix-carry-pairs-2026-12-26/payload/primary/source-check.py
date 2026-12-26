from pathlib import Path
import subprocess,hashlib,json,argparse
P=Path(__file__).resolve().parent
ap=argparse.ArgumentParser();ap.add_argument("--repo",type=Path,required=True);a=ap.parse_args()
for row in json.loads((P/"source-countercontrols.json").read_text()):
 p=row["path"];pin=row["commit"]
 b=subprocess.check_output(["git","-C",str(a.repo),"show",pin+":"+p])
 assert hashlib.sha256(b).hexdigest()==row["sha256"]
 assert subprocess.check_output(["git","-C",str(a.repo),"rev-parse",pin+":"+p]).decode().strip()==row["git_blob"]
 c=list(map(int,b.split()));q=len(c);w=row["bad_wrapped_AP"]
 assert q==row["q"] and len(set(c))==row["k"]
 xs=[(w["a"]+j*w["d"])%q for j in range(4)]
 assert xs==w["vertices"] and [c[x] for x in xs]==w["labels"] and len(set(xs))==4 and len(set(w["labels"]))<3
 print("Exact pinned cyclic countercontrol",q,row["k"],xs,w["labels"])
