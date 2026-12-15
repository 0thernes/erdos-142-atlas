#!/usr/bin/env node
// SPDX-License-Identifier: Apache-2.0 OR MIT
// Alexander Stephen Donahue. Deterministic checks for the endpoint extension.
// Node.js, no packages. All mathematical comparisons use exact integers.
'use strict';
const records = [
  { k: 4, b: 5, G: [1,2,3], p: 2, q: 3, c: 7, d: 4 },
  { k: 5, b: 45, G: [6,8,9,10,12,16,17,18,19,21,22,24,25,26,27,31,33,34,35,37],
    p: 11, q: 14, c: 11, d: 6 }
];
function check(cond, message) { if (!cond) throw Error(message); }
function verifyBase(k, b, G) {
  const g = new Set(G);
  check(g.size === G.length && G.every(x=>Number.isInteger(x) && x>=0 && x<b), 'digits');
  let checked = 0;
  for (let a=0; a<b; ++a) for (let d=1; d<b; ++d) {
    let i=0;
    while (i<k && g.has((a+i*d)%b)) ++i;
    check(i<k,'cyclic AP at '+a+' with step '+d);
    ++checked;
  }
  const steps = [];
  for (let x=0; x<b; ++x) {
    if (g.has(x)) { steps.push(0); continue; }
    let D=0;
    for (let d=1-b;d<b; ++d) {
      if (!d) continue;
      let i=1;
      while (i<k && g.has(x+i*d)) ++i;
      if (i===k && Math.abs(d)>Math.abs(D)) D=d;
    }
    check(D!==0,'missing digit '+x+' lacks endpoint completion');
    steps.push(D);
  }
  return {checked,steps};
}
function greedy(k,m) {
  const H = new Set();
  for (let x=m-1; x>=0; --x) {
    let blocked=false;
    for (let d=1; x+(k-1)*d<m; ++d) {
      let i=1;
      while (i<k && H.has(x+i*d)) ++i;
      if (i===k) { blocked=true; break; }
    }
    if (!blocked) H.add(x);
  }
  return H;
}
// Independent interval check by scanning ordinary APs in the closed range [0,N].
function verifyLayer(k,N,A) {
  const covered=new Set(A);
  check([...A].every(x=>x>=0 && x<N),'out-of-range site');
  for (let d=1;(k-1)*d<=N;++d) for (let a=0;a+(k-1)*d<=N;++a) {
    let holes=0, hole=-1;
    for (let i=0;i<k;++i) if (!A.has(a+i*d)) { ++holes; hole=i; if (holes>=2) break; }
    check(holes!==0,'ordinary AP');
    if (holes===1 && (hole===0 || hole===k-1)) covered.add(a+hole*d);
  }
  check(covered.size===N+1,'uncovered endpoint');
}
function build(k,b,G,N) {
  if (N<(k-1)*b) return greedy(k,N);
  const A = new Set();
  for (const x of build(k,b,G,Math.floor(N/b))) for (const r of G) A.add(b*x+r);
  return A;
}
function replay({k,b,G,p,q,c,d}) {
  const base=verifyBase(k,b,G);
  check(BigInt(G.length)**BigInt(q) > BigInt(b)**BigInt(p),'exponent');
  const sizes=[];
  for (let m=1;m<(k-1)*b;++m) {
    const H=greedy(k,m);
    if (m>=k-1) verifyLayer(k,m,H);
    else check(H.size===m,'short interval');
    check(BigInt(d*H.size)**BigInt(q) < BigInt(c)**BigInt(q)*BigInt(m)**BigInt(p),'constant');
    sizes.push(H.size);
  }
  const tests=[(k-1)*b,(k-1)*b+1,k*b-1,k*b,(k-1)*b*b-1,(k-1)*b*b,(k-1)*b*b+1];
  for (const N of tests) verifyLayer(k,N,build(k,b,G,N));
  let rejected=0;
  for (const x of G) {
    try { verifyBase(k,b,G.filter(y=>y!==x)); }
    catch { ++rejected; }
  }
  check(rejected===G.length,'digit deletion accepted');
  return {k,b,G,base,topSizesStartingAtOne:sizes,intervalTests:tests,rejected,constant:[c,d]};
}
check(20n**19n<45n**15n,'15/19 comparison');
console.log(JSON.stringify(records.map(replay),null,2));
