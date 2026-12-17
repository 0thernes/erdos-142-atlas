"""Run all 4,168 fixed 20-set checks, partitioned into resumable tasks."""
from pathlib import Path
import hashlib,json,subprocess,concurrent.futures,sys,os
root=Path(__file__).resolve().parent
exe=root/('fast.exe' if os.name=='nt' else 'fast')
out=root/'proof20'
out.mkdir(exist_ok=True)
h=hashlib.sha256((root/'fast.cpp').read_bytes()).hexdigest()
tasks=[(a,i,min(i+124,n),n) for a,n in [(0,3122),(2,1046)] for i in range(1,n+1,125)]
def work(t):
 a,start,end,n=t
 name=out/f'{a}_{start}_{end}.log'
 token=f'range {start} {end} class {a} n 212 goal 44 interval 20 20'
 def valid(s):return s.startswith(token+'\n') and s.endswith('EXHAUSTED\n') and f'class {a} size 20 visited {n} ' in s and 'WITNESS' not in s
 if name.exists():
  assert valid(name.read_text()) and name.with_suffix('.source').read_text()==h
  return
 tmp=name.with_suffix('.running')
 with tmp.open('w') as stream:
  subprocess.run([str(exe),'212','44','20','20','0',str(start),str(end),str(a)],cwd=root,stdout=stream,check=True)
 text=tmp.read_text()
 if 'WITNESS' in text:print(text,flush=True)
 assert valid(text),text[-400:]
 name.with_suffix('.source').write_text(h)
 tmp.replace(name)
 print('passed',t,flush=True)
if __name__=='__main__':
 if not __debug__:raise ValueError('Assertions must be enabled')
 with concurrent.futures.ThreadPoolExecutor(max_workers=int(sys.argv[1]) if len(sys.argv)>1 else 1) as pool:list(pool.map(work,tasks))
 print('EXHAUSTED',len(tasks),sum(e-i+1 for a,i,e,n in tasks),h)
