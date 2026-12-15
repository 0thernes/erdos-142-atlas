// Exact replay for the one-sided thinning paper. Run with node replay.mjs.
// Coordinates in units of 1/W. All geometry fits in safe integers on this grid.
// Heights and squared costs are multiplied by W^2 and computed with BigInt.
// Only the inherited part of a low row is needed in the lower-bound argument.
function replay(dim, n) {
  const unit = 15 * n, W = 32 * unit, w = BigInt(W);
  const p = j => j === 1 ? 5 : j === 2 ? 6 : 7;
  const beta = j => j === 3 ? 4 * unit : j === 4 ? 72 * n : 80 * n;
  const fold = x => x >= W / 2 ? x - W / 2 : x;
  const sq = x => BigInt(x) ** 2n;
  const R = [0n, 0n, 2n];
  for (let j = 3; j <= dim; j++) R[j] = BigInt(64 * n) * R[j-1] + 2n;
  const cache = new Map(), sites = new Set();
  let triples = 0;

  function potential(xs) {
    const key = xs.join(',');
    if (cache.has(key)) return cache.get(key);
    const j = xs.length, t = xs.at(-1), x = xs.at(-2), u = fold(x);
    const pre = xs.slice(0, -1), low = t < W / 4;
    const check = valid => {
      if (!valid) throw Error('invalid site ' + key + ' d=' + dim + ' n=' + n);
    };
    check(xs.every(s => Number.isSafeInteger(s) && 0 <= s && s < W));
    check(t < 24 * unit && (!low || t <= 8 * unit - 15));
    let v = 2n * sq(t);
    if (j === 2) {
      if (low) {
        check(u < 8 * unit && u < t + 48 * n);
        v += 2n * sq(u);
      } else {
        check(x >= t - 192 * n && x < 16 * unit);
        v += 2n * sq(x);
      }
    } else if (low) {
      check(t - 8 * unit + beta(j) <= u && u < t + beta(j) && u < 8 * unit);
      pre[j-2] = u;
      v += 2n * sq(u) + potential(pre);
    } else {
      check(x >= t - 16 * unit + beta(j));
      v += potential(pre);
    }
    if (low) v += R[j] * (BigInt(256 * n) * BigInt(8 * unit - t) * w - 4n * w * w);
    check(0n <= v && v <= R[j] * BigInt(64 * n) * w * w);
    cache.set(key, v);
    return v;
  }

  function compare(a, b, c) {
    const [x, y, z] = [a, b, c].map(v => v.concat(Array(dim - v.length).fill(8 * unit)));
    for (let i = 0; i < dim; i++) {
      if ((x[i] + z[i] - 2*y[i]) % W !== 0) throw Error('midpoint congruence');
    }
    const cost = x.reduce((s, t, i) => s + sq(t - z[i]), 0n);
    if (potential(x) + potential(z) < 2n * potential(y) + cost) throw Error('law');
    triples++;
    for (const v of [x, y, z]) sites.add(v.join(','));
  }

  for (let m = 2; m <= dim; m++) {
    const a = p(m - 1), q = a + 8, c = a - 4;
    const base = Array.from({length: m - 2}, (_, i) => p(i + 1) * unit);
    const X = (j, step) => [...base, j * unit, 8 * unit + 15 * step];
    const G = s => X(s, 0);
    const low = X(a, -1), shift = X(a + 16, -1);
    for (let s = c + 1; s < q; s++) compare(G(s-1), G(s), G(s+1));
    for (const [j, dir] of [[a, -1], [a, 1], [q, 1]]) {
      for (let i = 1; i < n; i++) compare(X(j, (i-1)*dir), X(j, i*dir), X(j, (i+1)*dir));
    }
    compare(low, shift, low);
    compare(shift, low, shift);
    compare(shift, G(q), X(a, 1));
    compare(shift, G(c), X(q, 1));
    if (m < 3) continue;
    const h = p(m - 2);
    const row = (x, s) => [...base.slice(0, -1), x * unit, s * unit];
    const D = s => row(h + 8, s), U = s => row(h + 16, s);
    for (const k of [6, 7]) {
      compare(U(k), G(k), U(k));
      compare(G(k), U(k), G(k));
    }
    compare(U(6), D(23), G(8));
    compare(U(7), row(h - 4, 8), D(9));
    for (let s = 9; s < 23; s++) compare(D(s-1), D(s), D(s+1));
  }
  return [triples, sites.size];
}

let cases = 0, comparisons = 0, sitesPerCaseSummed = 0;
for (let d = 2; d <= 14; d++) {
  for (const n of [1, 2, 3, 7, 16, 31, 64]) {
    const [count, sites] = replay(d, n);
    if (count !== (d - 1) * (3*n + 12) + (d - 2) * 20) throw Error('coverage');
    cases++;
    comparisons += count;
    sitesPerCaseSummed += sites;
  }
}
console.log(JSON.stringify({cases, comparisons, sitesPerCaseSummed}));
