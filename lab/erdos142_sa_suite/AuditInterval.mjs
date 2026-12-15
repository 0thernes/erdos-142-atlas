// SPDX-License-Identifier: Apache-2.0 OR MIT
// Alexander Stephen Donahue. Run node AuditInterval.mjs in the source bundle.
// File contents are parsed as data. This script does not run the adjacent files.
import {readFileSync} from 'node:fs';
const read=name=>readFileSync(new URL(name,import.meta.url),'utf8').replaceAll('\r','');
const tex=read('IntervalSA.tex'),lean=read('IntervalBounds.lean'),dual=read('VerifyDual.mjs'),primal=read('VerifySA3.mjs');
function check(b,msg){if(!b)throw Error(msg)}
function equal(a,b){return JSON.stringify(a)===JSON.stringify(b)}
const S=t=>t.includes('varnothing')?[]:t.split(',').map(Number)
const fromTex=[...tex.matchAll(/^(\d+) & (\d+) & (\d+) & \$(.*?)\$ & \$(.*?)\$ /gm)].map(([,a,b,c,p,q])=>[+a,+b,+c,S(p),S(q)])
const fromLean=[...lean.matchAll(/^  (\d+) \* row w (\d+) (\d+) (\[.*?\]) (\[.*?\])/gm)].map(([,a,b,c,p,q])=>[+a,+b,+c,JSON.parse(p),JSON.parse(q)])
const nine=JSON.parse(dual.split('const nine=')[1].split(';')[0])
const all=JSON.parse(dual.split('const globalRows=')[1].split(';')[0])
check(nine.length===9&&all.length===36&&equal(fromTex,fromLean)&&equal(fromTex,nine.concat(all)),'certificate rows differ')
const projected=JSON.parse(primal.split('const dualRows = ')[1].split(';')[0]).map(([w,[x,y],p,q])=>[w,x,y-x,p,q])
check(equal(projected,nine),'projected rows differ')
check(!/\b(sorry|admit|axiom|native_decide)\b/.test(lean),'unexpected Lean token')
console.log('The 45 row entries agree across sources. This check does not compile Lean.')
const W=JSON.parse(primal.split('const table = ')[1].split(';')[0])
const paperTable={}
for(let [,w,t] of tex.matchAll(/^(\d+) & \$\((.*)\)\$ /gm)){
 for(let [,a,b,c] of ('('+t+')').matchAll(/\((\d+),(\d+),(\d+)\)/g))paperTable['D'+[a,b,c].join('_')]=+w
}
check(Object.keys(W).length===34&&equal(Object.entries(W).sort(),Object.entries(paperTable).sort()),'four-site tables differ')
function gcd(a,b){return b?gcd(b,a%b):a}
function name(S){
 const r=[...new Set(S)].sort((x,y)=>x-y)
 if(r.length<3)return ['M','a','b'][r.length]
 for(let i=0;i<r.length;i++)for(let j=i+1;j<r.length;j++)if(r.includes(2*r[j]-r[i]))return 'zero'
 const d=r.slice(1).map((x,i)=>x-r[i]),g=d.reduce(gcd)
 if(d[0]>d.at(-1))d.reverse()
 return (r.length===3?'T':'D')+d.map(x=>x/g).join('_')
}
function v(S){
 const k=name(S)
 if(k[0]!=='D')return ({M:416,a:160,b:50,zero:0,T1_2:20,T1_3:12,T1_7:16})[k]??10
 let h=[...new Set(S)]
 let tags=h.map(t=>v(h.filter(x=>t!==x))).filter(z=>z!==10)
 return tags.length>1?W[k]??0:tags[0]===20?2:tags[0]===16?1:0
}
const N=19,C=new Map()
function get(S){let m=S.reduce((a,b)=>a|1<<b,0);if(!C.has(m))C.set(m,v(S));return C.get(m)}
function evalrow(P,Q,E){
 if(Q.length)return evalrow(P,Q.slice(1),E)-evalrow(P.concat(Q[0]),Q.slice(1),E)
 if(E===null)return get(P)
 return 2*get(P)-E.map(x=>get(P.concat(x))).reduce((a,b)=>a+b,0)
}
let lifts=0,atoms=0
function rec(P,Q,x,max,E){
 if(P.length+Q.length===max){
 if(evalrow(P,Q,E)<0)throw Error(JSON.stringify([P,Q,E]))
 if(E===null)atoms++;else lifts++;
 return
 }
 for(let j=x;j<N;j++){rec(P.concat(j),Q,j+1,max,E);rec(P,Q.concat(j),j+1,max,E)}
}
for(let r=0;r<=4;r++)rec([],[],0,r,null)
for(let d=1;2*d<N;d++)for(let a=0;a+2*d<N;a++)for(let r=0;r<=3;r++)rec([],[],0,r,[a,a+d,a+2*d])
check(lifts===686475&&atoms===70491&&C.size===5036,'unexpected coverage')
console.log('PASS',{N,lifts,atoms,moments:C.size})
