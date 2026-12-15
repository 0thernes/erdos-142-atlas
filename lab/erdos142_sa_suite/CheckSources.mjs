// SPDX-License-Identifier: Apache-2.0 OR MIT
// Alexander Stephen Donahue. Run node CheckSources.mjs in the five-file bundle.
// Reads the four adjacent files as data. Does not run either adjacent script.
// Separate invocation of both verifiers is required for the complete certificate checks.
import {readFileSync} from 'node:fs';
const read=name=>readFileSync(new URL(name,import.meta.url),'utf8').replaceAll('\r','');
const tex=read('ProgressionBounds.tex'),lean=read('ProgressionBounds.lean'),cyclic=read('PrimeCycles.mjs'),six=read('SixRatios.mjs');
function check(b,msg){if(!b)throw Error(msg)}
function equal(a,b){return JSON.stringify(a)===JSON.stringify(b)}
function part(t,k){return JSON.parse(t.split(k)[1].split(';')[0])}
const S=t=>t.includes('varnothing')?[]:t.split(',').map(Number)
const fromTex=[...tex.matchAll(/^(\d+) & (\d+) & (\d+) & \$(.*?)\$ & \$(.*?)\$ /gm)].map(([,a,b,c,p,q])=>[+a,+b,+c,S(p),S(q)])
const fromLean=[...lean.matchAll(/^  (\d+) \* row w (\d+) (\d+) (\[.*?\]) (\[.*?\])/gm)].map(([,a,b,c,p,q])=>[+a,+b,+c,JSON.parse(p),JSON.parse(q)])
const local=part(six,'const dual19='),all=part(six,'const global36=')
check(local.length===19&&all.length===36&&equal(fromTex,fromLean)&&equal(fromTex,local.concat(all)),'certificate rows differ')
check(!/\b(sorry|admit|axiom|native_decide)\b/.test(lean),'unexpected Lean token')
const W=part(six,'const W='),paperTable={};
for(let [,w,t] of tex.matchAll(/^(\d+) & \$\((.*)\)\$ /gm)){
 for(let [,a,b,c] of ('('+t+')').matchAll(/\((\d+),(\d+),(\d+)\)/g))paperTable['D'+[a,b,c].join('_')]=+w
}
check(Object.keys(paperTable).length===118&&equal(Object.entries(W).filter(([k])=>k.startsWith('D')).sort(),Object.entries(paperTable).sort()),'four-site tables differ')
const keys=part(six,'const tags=').map(pair=>pair.join('_'))
check(tex.includes('Triple &'+keys.map(k=>W['T'+k]).join('&'))&&tex.includes('Four sites, one marked face &'+keys.map(k=>W['one_'+k]).join('&')),'special weights')
const env=[];
for(let [,a,b] of tex.matchAll(/\\(begin|end)\{([^}]+)\}/g))if(a==='begin')env.push(b);else check(env.pop()===b,'environment '+b)
check(!env.length,'unclosed environment')
const labels=[...tex.matchAll(/\\(?:label|bibitem)\{([^}]+)\}/g)].map(m=>m[1]);
check(labels.length===new Set(labels).size,'duplicate label')
for(let [,references] of tex.matchAll(/\\(?:ref|eqref|cite)\{([^}]+)\}/g))for(let k of references.split(','))check(labels.includes(k),'reference '+k)
let primes=part(cyclic,'const certificates = ')
function terms(s){
 let v={}; for(let [,sg,w,k] of s.matchAll(/([+-]?)\s*(\d+) \* ([abM]|[tq]\d+)/g))v[k]=(sg==='-'?-1:1)*Number(w);return v
}
let count=0
for(let {p,a,m,dual} of primes){
 const txt=lean.split('theorem upper'+p+' ')[1].split('#print')[0]
 check(txt.includes(': '+m+' * a ≤ '+a+' * M'),'statement '+p)
 const eqs=[...txt.matchAll(/\(h(\d+) : 0 ≤ ([^\n)]+)\)/g)].map(t=>terms(t[2]))
 const wts=[...txt.matchAll(/\(by decide : \(0 : Int\) ≤ (\d+)\) h\d+/g)].map(t=>+t[1])
 check(equal(wts,dual.map(r=>r[0]))&&eqs.length===dual.length,'prime coefficients '+p)

 function orbit(A){
  let u=[...new Set(A)];if(u.length<3)return ['M','a','b'][u.length]
  for(let i of u)for(let j of u)if(j!==i&&u.includes((2*j-i+p)%p))return null
  let best=Infinity
  for(let i of u)for(let d=1;d<p;d++){
    let v=u.map(j=>((j-i+p)*d)%p).sort((x,y)=>x-y)
    if(v[1]===1)best=Math.min(best,v.length===3?v[2]:v[2]*p+v[3])
  }
  return (u.length===3?'t':'q')+best
 }
 for(let i=0;i<dual.length;i++){
  let [,atom,P,Q]=dual[i],vec={}
  function add(t,x){if(t!==null)vec[t]=(vec[t]??0)+x}
  for(let j=0;j<(1<<Q.length);j++){
    let U=P.concat(Q.filter((_,k)=>j&(1<<k))),sg=(U.length-P.length)%2?-1:1
    add(orbit(U),atom?sg:2*sg)
    if(!atom)for(let z of [0,1,2])add(orbit(U.concat(z)),-sg)
  }
  for(let k of Object.keys({...vec,...eqs[i]}))check((vec[k]??0)===(eqs[i][k]??0),'orbit expansion '+[p,i,k])
 }

 const sum={}
 for(let i=0;i<eqs.length;i++)for(let [key,val] of Object.entries(eqs[i]))sum[key]=(sum[key]??0)+wts[i]*val
 check(sum.M>0&&sum.M*m===-sum.a*a,'ratio '+p)
 for(let [key,v] of Object.entries(sum))if(v&&key!=='M'&&key!=='a')check(v<0&&txt.includes('0 ≤ '+key+')'),'sign '+p)
 check(tex.includes([p,'$'+a+'/'+m+'$',dual.length,8*p*(p-1)*(p-2)/6,8*(p-2)*(p-3),sum.M,-sum.a].join('&')),'paper '+p)
 count+=eqs.length
}
check(count===141,'number of prime rows')
console.log('55 interval rows, 118 exceptional shapes and 141 cyclic row weights checked. No compilation is implied.')
function independent(C){
let {p,W,dual}=C;let dict=new Map()
function code(A){return A.slice().sort((a,b)=>a-b).reduce((i,k)=>i*p+k,1)}
for(let [key,v] of Object.entries(W)){
 let x=+key.slice(1),rep=key.startsWith('t')?[0,1,x]:key.startsWith("q")?[0,1,Math.floor(x/p),x%p]:null
 if(!rep)continue
 for(let d=1;d<p;d++)for(let b=0;b<p;b++){
 let i=code(rep.map(k=>(k*d+b)%p))
 if(dict.has(i)&&dict.get(i)!==v)throw Error('collision')
 dict.set(i,v)
 }
}
let atoms=0,lifts=0
function evalset(A,edge){
 let m=new Int32Array(1<<A.length)
 for(let i=0;i<m.length;i++){
 let S=A.filter((_,j)=>i&(1<<j))
 function val(t){return t.length===0?W.M:t.length===1?W.a:t.length===2?W.b:dict.get(code(t))||0}
 m[i]=val(S)
 if(edge){m[i]*=2;for(let e=0;e<3;e++)m[i]-=val(S.includes(e)?S:[...S,e])}
 }
 for(let j=0;j<m.length;j++)for(let k=j+1;k<m.length;k++)if((j&k)===j){
 let s=k^j,sign=1;while(s){s&=s-1;sign=-sign}
 m[j]+=sign*m[k]
 }
 if(m.some(x=>x<0))throw Error('negative at '+[p,A,edge]);
 if(edge)lifts+=8;else atoms+=16
}
for(let i=0;i<p;i++)for(let j=i+1;j<p;j++)for(let k=j+1;k<p;k++){
 evalset([i,j,k],true);
 for(let l=k+1;l<p;l++)evalset([i,j,k,l],false)
}
return [p,lifts,atoms]
}
const stats=primes.map(independent)
const total=stats.reduce(([a,b],[p,c,d])=>[a+c,b+d],[0,0])
check(equal(total,[659816,13333232]),'unexpected cyclic coverage')
console.log('Independent prime replay passed.',{lifts:total[0],atoms:total[1]})
