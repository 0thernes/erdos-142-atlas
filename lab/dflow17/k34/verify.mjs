// SPDX-License-Identifier: Apache-2.0
// Exact period and aligned concatenation verifier. Run with node verify.mjs.
const assert=(ok,why)=>{if(!ok)throw Error(why)};
function cyclic(k,D,n,support){
  const s=new Set(support);
  for(const x of support)for(let d=1;d<=D;++d){
    let full=true;
    for(let t=1;t<k;t++)if(!s.has((x+t*d)%n))full=false;
    if(full)return false;
  }
  return true;
}
// The zero-based t-th occupied position is at most floor(t*n/m) in a
// rotation starting at a minimum of n*prefixCount - m*prefixLength.
function enumerate(k,D,n,m){
  assert((k===3||k===4)&&1<=D&&D<n&&n<=128&&0<m&&m<=n,"domain");
  const ban=new Int32Array(4*(n**(k-1)+n*n+n));
  const set=new Int32Array(m),caps=new Int32Array(m);
  // Sort the distinct sites of each edge. Its maximum site is forbidden
  // when all the others have been selected. This includes repeated residues.
  for(let i=0;i<n;i++)for(let d=1;d<=D;d++){
    const e=[...new Set(Array.from({length:k},(_,j)=>(i+j*d)%n))].sort((a,b)=>a-b);
    const x=e.pop(),y=e.pop(),z=e.pop(),w=e.pop();
    const id=z===undefined?y:w===undefined?n+y*n+z:n+n*n+(y*n+z)*n+w;
    ban[4*id+(x>>>5)]|=1<<(x&31);
  }
  for(let i=0;i<m;i++)caps[i]=Math.floor(i*n/m);
  let calls=0;
  const solutions=[];
  function pc(a){
    a-=(a>>>1)&0x55555555;
    a=(a&0x33333333)+((a>>>2)&0x33333333);
    return (((a+(a>>>4))&0xf0f0f0f)*0x1010101)>>>24;
  }
  function dfs(a,b,c,h,t){
    if(t===m){solutions.push([...set]);return;}
    ++calls;
    if(pc(a)+pc(b)+pc(c)+pc(h)<m-t)return;
    while(a|b|c|h){
      let x;
      if(a){x=31-Math.clz32(a&-a);a&=a-1;}
      else if(b){x=63-Math.clz32(b&-b);b&=b-1;}
      else if(c){x=95-Math.clz32(c&-c);c&=c-1;}
      else{x=127-Math.clz32(h&-h);h&=h-1;}
      if(x>caps[t])return;
      set[t]=x;
      let A=ban[4*x],B=ban[4*x+1],C=ban[4*x+2],H=ban[4*x+3];
      for(let i=0;i<t;i++){
        const y=set[i],p=4*(n+x*n+y);
        A|=ban[p];B|=ban[p+1];C|=ban[p+2];H|=ban[p+3];
        if(k===4)for(let j=0;j<i;j++){
          const q=4*(n+n*n+(x*n+y)*n+set[j]);
          A|=ban[q];B|=ban[q+1];C|=ban[q+2];H|=ban[q+3];
        }
      }
      dfs(a&~A,b&~B,c&~C,h&~H,t+1);
    }
  }
  const bits=i=>i<=0?0:i>=32?-1:(1<<i)-1;
  dfs(bits(n),bits(n-32),bits(n-64),bits(n-96),0);
  return {calls,solutions};
}
function selftest(){
  for(const k of [3,4])for(let n=2;n<=11;n++)
    for(const d of new Set([1,Math.floor(n/2),n-1])){
      const groups=Array.from({length:n+1},()=>[]);
      for(let mask=1;mask<1<<n;mask++){
        const s=[];
        for(let x=0;x<n;x++)if(mask&(1<<x))s.push(x);
        if(s.every((x,t)=>s.length*x<=n*t)&&cyclic(k,d,n,s))groups[s.length].push(s.join(","));
      }
      for(let m=1;m<=n;m++){
        const test=enumerate(k,d,n,m).solutions.map(s=>s.join(","));
        assert(JSON.stringify(groups[m].sort())===JSON.stringify(test.sort()),"subset check");
      }
    }
}
function rotations(n,solutions){
  const known=new Map();
  for(const s of solutions)for(let v=0;v<n;++v){
    const word=Array(n).fill(0);
    for(const x of s)word[(x+v)%n]=1;
    known.set(word.join(""),word);
  }
  return known;
}
function orbit(n,support){
  const gcd=(a,b)=>b?gcd(b,a%b):a,images=[];
  for(let u=1;u<n;u++)if(gcd(u,n)===1)images.push(support.map(x=>(u*x)%n));
  return rotations(n,images);
}
function spans(k,D,n,word){
  for(let x=0;x<n;x++)if(word[x])for(let d=1;d<=D;d++){
    const end=x+(k-1)*d;
    if(end<word.length-n||end>=word.length)continue;
    let ok=true;
    for(let t=1;t<k;t++)if(!word[x+t*d]){ok=false;break;}
    if(ok)return true;
  }
  return false;
}
// Check every zero of the middle block of a legal triple. Turning it on
// must complete an AP inside these three blocks, with no wraparound.
function middle(k,D,n,word){
  next:for(let x=n;x<2*n;x++)if(!word[x]){
    for(let d=1;d<=D;d++)for(let i=0;i<k;i++){
      const start=x-i*d;
      if(start<0||start+(k-1)*d>=word.length)continue;
      let ok=true;
      for(let j=0;j<k;j++)if(j!==i&&!word[start+j*d]){ok=false;break;}
      if(ok)continue next;
    }
    throw Error("a center block can be enlarged");
  }
}
function compatibility(k,D,n,words){
  const N=words.length,edges=words.map(()=>[]);
  let distinct=0;
  for(let i=0;i<N;i++){
    const p=words[i],ban=new Uint8Array(n);
    // Filter pairs with all but the last site of an AP in the first block.
    for(let x=0;x<n;x++)if(p[x])for(let d=1;d<=D;d++){
      const end=x+(k-1)*d;
      if(end<n||end-d>=n||end>=2*n)continue;
      let ok=true;
      for(let t=1;t<k-1;t++)if(!p[x+t*d]){ok=false;break;}
      if(ok)ban[end-n]=1;
    }
    outer:for(let j=0;j<N;j++){
      const q=words[j];
      for(let x=0;x<n;x++)if(q[x]&&ban[x])continue outer;
      if(spans(k,D,n,p.concat(q)))continue;
      edges[i].push(j);
      if(i!==j)distinct++;
    }
    assert(edges[i].includes(i),"self loop");
    middle(k,D,n,p.concat(p,p));
  }
  if(k===4){
    assert(!distinct,"unexpected mixed pair");
    return {D,distinct};
  }
  assert((k-1)*D<=2*n,"three-block sufficiency");
  const left=new Set(),right=new Set();
  let mixed=0;
  for(let i=0;i<N;i++)for(const j of edges[i])for(const r of edges[j]){
    if(i===j&&j===r)continue;
    mixed++;
    if(spans(k,D,n,words[i].concat(words[j],words[r])))continue;
    middle(k,D,n,words[i].concat(words[j],words[r]));
    assert(i!==r&&(i===j||j===r),"triple not AAB or ABB");
    (i===j?left:right).add(i+","+r);
  }
  assert(distinct===68&&mixed===136,"pair or triple candidates");
  assert(left.size===right.size&&[...left].every(key=>right.has(key)),"asymmetric triples");
  assert(new Set([...left].flatMap(key=>key.split(","))).size===2*left.size,"shared endpoints");
  assert(left.size===(D<=86?4:D===87?2:0),"switch count");
  return {D,distinct,mixed,switches:[...left]};
}
function verify(k,D,n,m,limit,witness){
  assert(cyclic(k,n-1,n,witness)&&new Set(witness).size===m,"witness");
  const eq=enumerate(k,D,n,m);
  const known=rotations(n,eq.solutions),images=orbit(n,witness);
  assert(known.size===images.size&&[...known.keys()].every(s=>images.has(s)),"orbit");
  assert(known.size===(k===3?1092:110),"class count");
  const words=[...known.values()],joins=[];
  for(let d=D;d<=(k===3?n-1:D);d++)joins.push(compatibility(k,d,n,words));
  const periods=[];
  for(let p=D+1;p<=limit;p++){
    const need=Math.floor(p*m/n)+1;
    const {calls,solutions}=enumerate(k,D,p,need);
    assert(!solutions.length,"improvement at "+p+" for k="+k);
    periods.push([p,need,calls]);
  }
  return {k,D,n,m,limit,equalityCalls:eq.calls,normalized:eq.solutions,orbit:known.size,joins,periods};
}
selftest();
const tri=verify(3,85,91,17,105,[0,5,9,12,14,20,30,33,34,37,39,47,49,53,83,88,90]);
const four=verify(4,35,55,21,73,[0,6,13,15,17,18,21,23,31,32,33,35,36,40,41,42,45,47,48,49,52]);
console.log(JSON.stringify({tri,four}));
