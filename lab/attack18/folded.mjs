// Exhaustive search for large reflection cores of 3-AP-free sets in [212].
// Requires plain Node.js. No solver, OEIS table, random choices, or timeout.
// Usage: node folded.mjs test   OR   node folded.mjs 20 213
// Coordinates inside the program start at zero. Public witnesses start at one.

function check(condition, message) {
  if (!condition) throw new Error(message)
}

function pop(x) {
  x = x - ((x >>> 1) & 0x55555555)
  x = (x & 0x33333333) + ((x >>> 2) & 0x33333333)
  return (((x + (x >>> 4)) & 0x0f0f0f0f) * 0x01010101) >>> 24
}

// Enumerate K-subsets of the floor(N/2) pairs {i,N-1-i} whose union is
// 3-AP-free. For odd N the singleton centre is omitted. Each bit matrix has
// one row per pair with 4 signed 32-bit words per row. A set bit represents
// a conflict. JS shifts use the low 5 bits of the count.
function enumerate(N, K, force, visit) {
  check(Number.isInteger(N) && N > 0 && N <= 256, 'bad N')
  check(Number.isInteger(K) && K >= (force ? 1 : 0) && K <= N/2, 'bad K')
  const m = Math.floor(N/2), fold = x => Math.min(x, N - 1 - x)
  const stride = 4 * 128
  const binary = new Int32Array(stride)
  const triple = new Int32Array(stride * 128)
  function addEdge(table, base, i, j) {
    table[base + 4*i + (j >> 5)] |= 1 << j
    table[base + 4*j + (i >> 5)] |= 1 << i
  }
  for (let a = 0; a < N; ++a) {
    for (let b = a+1; 2*b-a < N; ++b) {
      const [i,j,k] = new Set([fold(a), fold(b), fold(2*b-a)])
      check(j !== undefined, 'one orbit cannot contain three sites')
      if (i===m || j===m || k===m) continue
      if (k === undefined) {
        addEdge(binary, 0, i, j)
      } else {
        addEdge(triple, i*stride, j, k)
        addEdge(triple, j*stride, k, i)
        addEdge(triple, k*stride, i, j)
      }
    }
  }

  // For a current partial choice S of depth l, the link graph G_S contains
  // binary conflicts and every edge uv for which {s,u,v} is a forbidden
  // folded triple for some s in S. Any valid extension is independent in G_S.
  const link = new Int32Array(stride * (K+1))
  const order = new Int32Array(128 * K), color = new Int32Array(128 * K)
  const chosen = new Int32Array(K), levels = Array(K+1).fill(0)
  const mask = new Int32Array(4)
  for (let i=0; i<m; ++i) mask[i>>5] |= 1 << i
  link.set(binary)
  if (force) {
    chosen[0] = 0
    mask[0] &= ~1
    for (let j=0; j<4; ++j) mask[j] &= ~binary[j]
    for (let j=0; j<stride; ++j) link[stride+j] = binary[j] | triple[j]
  }

  function dfs(l, A, B, C, D) {
    ++levels[l]
    const need = K-l
    if (need === 0) {
      visit([...chosen])
      return
    }
    if (pop(A)+pop(B)+pop(C)+pop(D) < need) return
    const base = l*stride, start = l*128
    let p=start, u=A, v=B, q=C, r=D, groups=0
    // Greedily cover the remaining candidates with disjoint conflict cliques.
    // Each new clique starts with all unassigned vertices. Its next admissible
    // vertices are common neighbours of all its members. No self-loops exist.
    while (u | v | q | r) {
      let a=u, b=v, c=q, d=r
      ++groups
      while (a | b | c | d) {
        let i
        if (a) { i=31-Math.clz32(a & -a); u ^= 1 << i }
        else if (b) { i=63-Math.clz32(b & -b); v ^= 1 << i }
        else if (c) { i=95-Math.clz32(c & -c); q ^= 1 << i }
        else { i=127-Math.clz32(d & -d); r ^= 1 << i }
        const j=base+4*i
        a &= link[j]
        b &= link[j+1]
        c &= link[j+2]
        d &= link[j+3]
        order[p]=i
        color[p++]=groups
      }
    }
    // Partition extensions by the last vertex in this order. Its prefix
    // contains at most color[p] independent choices, one per clique.
    while (p > start && color[--p] >= need) {
      const i=order[p]
      if (i>=96) D ^= 1 << i
      else if (i>=64) C ^= 1 << i
      else if (i>=32) B ^= 1 << i
      else A ^= 1 << i
      chosen[l]=i
      const j=base+4*i
      const a=A & ~link[j], b=B & ~link[j+1]
      const c=C & ~link[j+2], d=D & ~link[j+3]
      if (pop(a)+pop(b)+pop(c)+pop(d) < need-1) continue
      // Only rows for surviving vertices are read in the child. Rebuild
      // them from scratch so stale siblings cannot constrain this branch.
      for (let s=0; s<4; ++s) {
        let bits = s===0 ? a : s===1 ? b : s===2 ? c : d
        while (bits) {
          const t=4*(32*s + 31 - Math.clz32(bits & -bits))
          bits &= bits-1
          for (let h=t; h<t+4; ++h) {
            link[base+stride+h] = link[base+h] | triple[i*stride+h]
          }
        }
      }
      dfs(l+1,a,b,c,d)
    }
  }
  dfs(force ? 1 : 0, ...mask)
  return {nodes: levels.reduce((a,b) => a+b, 0), levels}
}

function unfold(N, core) {
  return core.flatMap(i => [i, N-1-i]).sort((a,b) => a-b)
}

// Remove each site which, added to S, completes a progression with two
// members of S, in any of the three possible roles.
function candidates(N, sites) {
  const allowed = new Uint8Array(N).fill(1)
  for (let i=0; i<sites.length; ++i) {
    const x=sites[i]
    allowed[x]=0
    for (let j=0; j<i; ++j) {
      const y=sites[j]
      if (2*x-y >= 0 && 2*x-y < N) allowed[2*x-y]=0
      if (2*y-x >= 0 && 2*y-x < N) allowed[2*y-x]=0
      if ((x+y)%2===0) allowed[(x+y)/2]=0
    }
  }
  const list=[]
  for (let i=0; i<N; ++i) if (allowed[i]) list.push(i)
  return list
}

function isFree(sites) {
  const s = new Set(sites)
  if (s.size !== sites.length) return false
  for (const x of sites) {
    for (const y of sites) {
      if (x < y && s.has(2*y-x)) return false
    }
  }
  return true
}

// Search arbitrary extra sites, including singletons from different pairs.
// Every extension has a unique increasing sequence of added sites. Stop at
// the target if it is reached. Otherwise return the exact largest extension.
function extend(sites, pool, target) {
  let best = sites.slice()
  function dfs(rest) {
    if (sites.length > best.length) best=sites.slice()
    for (let i=0; i<rest.length; ++i) {
      if (best.length===target || sites.length+rest.length-i<=best.length) return
      const x=rest[i], next=[]
      outer: for (let j=i+1; j<rest.length; ++j) {
        const y=rest[j]
        for (const z of sites) {
          if (x+y===2*z || x+z===2*y || y+z===2*x) continue outer
        }
        next.push(y)
      }
      sites.push(x)
      dfs(next)
      sites.pop()
    }
  }
  dfs(pool)
  return best
}

function report(K, axis, force=false) {
  const N=212, target=44, L=axis-1
  check(axis===212 || axis===213, 'bad axis')
  const eligibleHistogram={}, maxSizeHistogram={}, shifts={}
  let witness=[], cores=0, placements=0
  const {nodes, levels} = enumerate(L, K, force, core => {
    ++cores
    const centered=unfold(L, core)
    check(isFree(centered), 'invalid core')
    // In one-based coordinates x+y=axis. By reflection it suffices to
    // consider sums <=213. Any core with sum axis - 2t can be translated
    // right by t into [1,axis-1]. Its original minimum was at least 1.
    // Undo all such translations. Full extensions always use all 212 sites.
    for (let t=0; t<=centered[0]; ++t) {
      ++placements
      const sites=centered.map(x=>x-t)
      const pool=candidates(N, sites)
      const best=extend(sites, pool, target)
      check(isFree(best), 'invalid extension')
      shifts[t]=(shifts[t]||0)+1
      eligibleHistogram[pool.length]=(eligibleHistogram[pool.length]||0)+1
      maxSizeHistogram[best.length]=(maxSizeHistogram[best.length]||0)+1
      if (best.length>witness.length) witness=best
    }
  })
  check(cores===levels[K], 'leaf count mismatch')
  return {N, pairs:K, axis, forceEndpoints:force, target, nodes, levels, cores,
          placements,shifts, eligibleHistogram, maxSizeHistogram, reachesTarget:witness.length===target,
          witness:witness.sort((a,b) => a-b).map(x => x+1)}
}

function selfTest() {
  let checks=0, extensions=0
  for (const N of [2,3,4,5,6,7,8,9,10,11,12,15,16,19,20,21,22,23,24,29,30,31,32]) {
    const m=Math.floor(N/2), expected=Array.from({length:m+1}, () => [])
    for (let mask=0; mask<2**m; ++mask) {
      const core=[]
      for (let i=0; i<m; ++i) if (mask & (1<<i)) core.push(i)
      const sites=unfold(N,core)
      if (!isFree(sites)) continue
      expected[core.length].push(mask)
      if (N<=12) {
        let best=0
        for (let subset=0; subset<2**N; ++subset) {
          if (sites.some(x=>!(subset & (1<<x)))) continue
          const full=[]
          for (let i=0; i<N; ++i) if (subset & (1<<i)) full.push(i)
          if (full.length > best && isFree(full)) best=full.length
        }
        const extension=extend(sites, candidates(N,sites), N)
        check(isFree(extension) && best===extension.length, 'extension mismatch')
        ++extensions
      }
    }
    for (const force of [false,true]) {
      for (let K=force?1:0; K<=m; ++K) {
        const seen=[]
        enumerate(N,K,force,core => seen.push(core.reduce((s,i)=>s+(1<<i),0)))
        const wanted=expected[K].filter(mask=>!force || (mask & 1))
        check(String(seen.sort((a,b) => a-b))===String(wanted), 'core mismatch')
        ++checks
      }
    }
  }
  // Exercise word boundaries with independent direct tests for pairs of orbits.
  for (const N of [64,66,128,130,192,194,211,212,255,256]) {
    let count=0
    for (let i=0; i<Math.floor(N/2); ++i) {
      for (let j=i+1; j<Math.floor(N/2); ++j) if (isFree(unfold(N,[i,j]))) ++count
    }
    const {levels}=enumerate(N,2,false,core => check(isFree(unfold(N,core)), 'bad pair'))
    check(levels[2]===count,'boundary mismatch')
    ++checks
  }
  return {passed:true, checks, extensions}
}

const args=process.argv.slice(2)
check((args.length===1 && args[0]==='test') ||
      (['19','20','21','22'].includes(args[0]) && ['212','213'].includes(args[1]) &&
       (args.length===2 || (args.length===3 && args[2]==='--endpoints'))),
      'Usage: node folded.mjs test OR node folded.mjs <19|20|21|22> <212|213> [--endpoints]')
const result=args[0]==='test' ? selfTest() : report(Number(args[0]),Number(args[1]),args.includes('--endpoints'))
console.log(JSON.stringify(result,null,2))
