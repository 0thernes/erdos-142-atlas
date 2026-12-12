/**
 * Independent finite checker for 65 points near the ternary seed in [0,364].
 * Run with Node.js: node half_check.mjs 8
 * No input files or dependencies. Bit masks are signed Int32, including bit 31.
 *
 * For a deletion budget b < 32, 182 cannot occur: its 32 disjoint reflected
 * seed pairs would each need a deletion. After reflection there are >=33
 * points to the left. Fix exactly 33 of those, taking every surviving left
 * seed and the smallest k+1 left newcomers if k left seeds were deleted.
 * Enumerate the compatible right seed masks, then fill EVERY remaining hole,
 * with no restriction to the right half on the extra newcomers.
 */

function check(budget) {
  if (!Number.isInteger(budget) || budget < 0 || budget > 12)
    throw new Error("Expected a deletion budget in 0..12");

  const ap = (x, y, z) => x+y === 2*z || x+z === 2*y || y+z === 2*x;
  const range = n => Array.from({length: n}, (_, i) => i);
  const seed = range(64).map(i => parseInt(i.toString(2), 3));
  const left = seed.slice(0, 32), right = seed.slice(32);
  const outsiders = range(365).filter(x => !seed.includes(x));
  const low = x => x & -x;
  const index = x => 31 - Math.clz32(x);
  function count(x) {
    let n = 0;
    while (x) { x &= x-1; n++; }
    return n;
  }

  // Given two nonseed sites, which seed sites complete a progression?
  function conflict(side) {
    return range(182).map(x => Int32Array.from(range(182), y => {
      let m = 0;
      for (let i = 0; i < 32; i++) if (ap(x, y, side[i])) m |= 1<<i;
      return m;
    }));
  }
  const leftPair = conflict(left), rightPair = conflict(right);
  const xs = outsiders.filter(x => x < 182);

  // Partition the two-seed blockers for each left newcomer into LL, LR, RR.
  // Index by one distinguished LL edge: it has to meet the left deletions.
  const ll = [], lr = [], rr = [], pivot = [];
  const buckets = range(32).map(() => []);
  for (const x of xs) {
    ll[x] = []; lr[x] = []; rr[x] = [];
    for (let a = 0; a < 64; a++) for (let b = a+1; b < 64; b++) {
      if (!ap(x, seed[a], seed[b])) continue;
      if (b < 32) ll[x].push((1<<a) | (1<<b));
      else if (a < 32) lr[x].push(1<<a, 1<<(b-32));
      else rr[x].push((1<<(a-32)) | (1<<(b-32)));
    }
    if (!ll[x].length) throw new Error("Missing LL edge for " + x);
    pivot[x] = ll[x].pop();
    for (let t = pivot[x]; t; t &= t-1) buckets[index(low(t))].push(x);
  }

  // Generic final search. Each candidate is tested directly against all
  // current pairs. A new triple may also use two or three new candidates.
  function extension(fixed, need, last) {
    function fits(x) {
      for (let i = 0; i < fixed.length; i++)
        for (let j = 0; j < i; j++) if (ap(x, fixed[i], fixed[j])) return false;
      return true;
    }
    if (need === 0) return fixed.slice();
    const pool = outsiders.filter(x => x > last && x !== 182 && fits(x));
    function visit(start, n) {
      if (!n) return fixed.slice();
      for (let j = start; j <= pool.length-n; j++) {
        if (!fits(pool[j])) continue;
        fixed.push(pool[j]);
        const A = visit(j+1, n-1);
        fixed.pop();
        if (A) return A;
      }
      return null;
    }
    return visit(0, need);
  }

  const table = [];
  for (let k = 0; k <= budget; k++) {
    const b = budget-k;
    const row = {k, masks: 0, leftPrefixes: 0, rightMasks: 0, maxPool: 0};
    table.push(row);
    const pool = new Int32Array(182), forced = new Int32Array(182);
    const stack = new Int32Array(k+1);
    const lists = buckets.map(B => B.filter(x => b > 0 || rr[x].length === 0));
    let del, n;

    // Enumerate exactly the supersets of 'must' of size <=b meeting every
    // remaining RR edge. Split on one uncovered edge into disjoint cases.
    function complete(must) {
      const edges = [];
      for (const x of stack) edges.push(...rr[x]);
      let counted = false;
      function extras(D, free, room) {
        if (!counted) { row.leftPrefixes++; counted = true; }
        row.rightMasks++;
        const fixed = left.filter((_,i) => !(del & (1<<i)))
          .concat(Array.from(stack), right.filter((_,i) => !(D & (1<<i))));
        let last = -1;
        for (const x of stack) last = Math.max(x, last);
        const witness = extension(fixed, count(D), last);
        if (witness) throw new Error("Found 65 sites (zero-based): " +
          JSON.stringify(witness.sort((a,b) => a-b)));
        if (room) while (free) {
          const t = low(free);
          free ^= t;
          extras(D|t, free, room-1);
        }
      }
      function hit(D, free, room) {
        for (const edge of edges) {
          if (D & edge) continue;
          if (!room) return;
          let choices = free & edge;
          while (choices) {
            const t = low(choices);
            free ^= t;
            choices ^= t;
            hit(D|t, free, room-1);
          }
          return;
        }
        extras(D, free, room);
      }
      hit(must, ~must, b-count(must));
    }

    // Enumerate all k+1-subsets compatible with the surviving left seed.
    // The order of pool is immaterial. 'must' records all LR blockers so
    // far, plus every right seed blocked by a pair of chosen newcomers.
    function select(start, size, must) {
      if (size === k+1) { complete(must); return; }
      next: for (let j = start; j+ k+1-size <= n; j++) {
        const x = pool[j];
        let D = must | forced[x];
        for (let h = 0; h < size; h++) {
          const y = stack[h];
          if (leftPair[x][y] & ~del) continue next;
          D |= rightPair[x][y];
          for (let i = 0; i < h; i++) if (ap(x, y, stack[i])) continue next;
        }
        if (count(D) > b) continue;
        stack[size] = x;
        select(j+1, size+1, D);
      }
    }

    function scan(mask) {
      row.masks++;
      del = mask; n = 0;
      for (let t = mask; t; t &= t-1) {
        const v = low(t), B = lists[index(v)];
        next: for (let j = 0; j < B.length; j++) {
          const x = B[j];
          if (low(pivot[x] & mask) !== v) continue;  // admit only once
          const E = ll[x];
          for (let i = 0; i < E.length; i++) if (!(E[i] & mask)) continue next;
          let D = 0;
          const F = lr[x];
          for (let i = 0; i < F.length; i += 2)
            if (!(F[i] & mask)) D |= F[i+1];
          const used = count(D);
          if (used > b) continue;
          if (used === b) {
            const R = rr[x];
            for (let i = 0; i < R.length; i++) if (!(R[i] & D)) continue next;
          }
          forced[x] = D;
          pool[n++] = x;
        }
      }
      if (n > row.maxPool) row.maxPool = n;
      if (n > k) select(0, 0, 0);
    }
    function combinations(start, r, mask) {
      if (!r) { scan(mask); return; }
      for (let i = start; i+r <= 32; i++) combinations(i+1, r-1, mask | (1<<i));
    }
    combinations(0, k, 0);
    let expected = 1;
    for (let j = 1; j <= k; j++) expected = expected*(33-j)/j;
    if (row.masks !== expected) throw new Error("Deletion mask count mismatch");
  }
  return {budget, table, witnesses: 0};
}

const budget = Number(process.argv[2] ?? 8);
console.log(JSON.stringify(check(budget), null, 2));
