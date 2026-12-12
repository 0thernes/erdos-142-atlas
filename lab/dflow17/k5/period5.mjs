// SPDX-License-Identifier: Apache-2.0
// Node.js, no dependencies. Replay with node period5.mjs.
// Proves an upper bound ONLY on periodic words with 1 <= n <= 2D + 2.
function gcd(a,b) { return b === 0 ? a : gcd(b,a % b); }

function search(n, D, run) {
  // Given a maximum unit-step run of length 'run', fix 0,...,run-1.
  // Forbid 'run+1' on unit steps. For all other steps forbid five.
  const edges = [];
  const incidence = Array.from({length:n}, () => []);
  const missing = new Uint8Array(n*D);
  for (let d=1; d<=D; ++d) {
    const size = gcd(n,d) === 1 ? run+1 : 5;
    for (let i=0; i<n; ++i) {
      const e = [...new Set(Array.from({length:size}, (_,j) => (i+j*d)%n))];
      for (const site of e) incidence[site].push(edges.length);
      missing[edges.length] = e.length;
      edges.push(e);
    }
  }
  const taken = new Uint8Array(n);
  const blocked = new Int32Array(n);
  function put(i) {
    if (taken[i] || blocked[i]) throw new Error("invalid branch");
    taken[i] = 1;
    for (const j of incidence[i]) {
      if (--missing[j] === 1) for (const a of edges[j]) if (!taken[a]) ++blocked[a];
    }
  }
  function pop(i) {
    for (const j of incidence[i]) {
      if (missing[j]++ === 1) for (const a of edges[j]) if (!taken[a]) --blocked[a];
    }
    taken[i] = 0;
  }
  // Explore all extensions in increasing order. A site is blocked iff some
  // edge has it as its only missing element. Blocking is monotone as we add.
  let nodes = 0;
  function visit(start, left) {
    ++nodes;
    if (!left) throw new Error("counterexample n="+n+" word="+taken.join(""));
    let j = start;
    for (let count=left; count>0; --count) {
      while (j<n && blocked[j]) ++j;
      if (j===n) return;
      ++j;
    }
    for (let i=start; i<=n-left; ++i) if (!blocked[i]) {
      put(i);
      visit(i+1,left-1);
      pop(i);
    }
  }
  for (let i=0; i<run; ++i) put(i);
  visit(run, Math.floor(5*n/9)+1-run);
  return nodes;
}

// Up through n=52, a D=25 exclusion implies the same D=26 exclusion.
// n<=D forces the empty word (step n). Even n<=2D has at most n/2
// occupied positions (step n/2). This leaves the following cases.
for (let n=26; n<=54; ++n) {
  const D = n<=52 ? 25 : 26;
  if (n%2===0 && n<=2*D) continue;
  const counts = [4,3,2].map(run => search(n,D,run));
  console.log([D,n,Math.floor(5*n/9)+1,...counts].join(" "));
}

// Positive control from the Atlas, CutoffFrontierV021.W27.
const W = new Set([0,1,2,3,5,6,7,8,10,11,12,13,15,17,25]);
if (9 * W.size !== 5 * 27) throw new Error("wrong weight");
for (let d=1; d<=26; ++d) for (let i=0; i<27; ++i) {
  if ([0,1,2,3,4].every(j => W.has((i+j*d)%27))) throw new Error("bad W27");
}
console.log("Verified restricted optimum 5/9 for D=25 through period 52 and D=26 through period 54.");
