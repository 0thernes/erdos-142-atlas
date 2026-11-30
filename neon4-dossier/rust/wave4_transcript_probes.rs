// Zero-unsafe exact Wave 4 solvers for Erdős #142 transcript objects (#1, #9, #12, #15, #18, #21, #24, #25)
// plus Option D (minimum-destruction lookahead greedy vs. base-3 Cantor up to N = 10,000).
// Author: Alexander Stephen Donahue (0thernes) with Gemini 4 Neon.

use std::env;
use std::time::Instant;

/// Generic exact maximum independent set on a 3-uniform hypergraph over 0..n (n <= 64)
/// using bitmask branch-and-bound with exact degree-sorted / popcount pruning.
fn exact_3uniform_mis(n: usize, triples: &[(usize, usize, usize)]) -> (usize, Vec<usize>, u64) {
    assert!(n <= 64);
    let mut bad_pair = vec![vec![0u64; n]; n];
    for &(a, b, c) in triples {
        bad_pair[a][b] |= 1u64 << c;
        bad_pair[b][a] |= 1u64 << c;
        bad_pair[a][c] |= 1u64 << b;
        bad_pair[c][a] |= 1u64 << b;
        bad_pair[b][c] |= 1u64 << a;
        bad_pair[c][b] |= 1u64 << a;
    }

    let full_mask: u64 = if n == 64 { u64::MAX } else { (1u64 << n) - 1 };

    struct Ctx<'a> {
        n: usize,
        full_mask: u64,
        bad_pair: &'a [Vec<u64>],
        best_sz: usize,
        best_mask: u64,
        nodes: u64,
    }

    fn dfs(ctx: &mut Ctx, idx: usize, cur_mask: u64, cur_sz: usize, ban: u64) {
        ctx.nodes += 1;
        if cur_sz > ctx.best_sz {
            ctx.best_sz = cur_sz;
            ctx.best_mask = cur_mask;
        }
        if idx >= ctx.n {
            return;
        }
        let suffix = ctx.full_mask & !((1u64 << idx) - 1);
        let avail = suffix & !ban;
        if cur_sz + (avail.count_ones() as usize) <= ctx.best_sz {
            return;
        }
        // Jump directly to next available bit
        let next = avail.trailing_zeros() as usize;
        if next >= ctx.n {
            return;
        }
        // Branch 1: include `next`
        let mut new_ban = ban;
        let mut m = cur_mask;
        while m != 0 {
            let x = m.trailing_zeros() as usize;
            new_ban |= ctx.bad_pair[x][next];
            m &= m - 1;
        }
        dfs(ctx, next + 1, cur_mask | (1u64 << next), cur_sz + 1, new_ban);
        // Branch 2: exclude `next`
        dfs(ctx, next + 1, cur_mask, cur_sz, ban);
    }

    // Greedy seed for faster pruning
    let mut seed_mask = 0u64;
    let mut seed_ban = 0u64;
    for i in 0..n {
        if (seed_ban & (1u64 << i)) == 0 {
            let mut m = seed_mask;
            while m != 0 {
                let x = m.trailing_zeros() as usize;
                seed_ban |= bad_pair[x][i];
                m &= m - 1;
            }
            seed_mask |= 1u64 << i;
        }
    }

    let mut ctx = Ctx {
        n,
        full_mask,
        bad_pair: &bad_pair,
        best_sz: seed_mask.count_ones() as usize,
        best_mask: seed_mask,
        nodes: 0,
    };
    dfs(&mut ctx, 0, 0, 0, 0);
    let mut witness = Vec::new();
    for i in 0..n {
        if (ctx.best_mask & (1u64 << i)) != 0 {
            witness.push(i + 1);
        }
    }
    (ctx.best_sz, witness, ctx.nodes)
}

fn triples_std_3ap(n: usize) -> Vec<(usize, usize, usize)> {
    let mut t = Vec::new();
    for a in 1..=n {
        for c in (a + 2..=n).step_by(2) {
            let b = (a + c) / 2;
            t.push((a - 1, b - 1, c - 1));
        }
    }
    t
}

/// Object #1: Klein-Bottle (distinct a,b,c in 1..N avoiding a+c=2b and a+c+2b=2N+2)
fn triples_klein_bottle(n: usize) -> Vec<(usize, usize, usize)> {
    let mut t = triples_std_3ap(n);
    for a in 1..=n {
        for c in (a + 1)..=n {
            if (a + c) % 2 == 0 && 2 * n + 2 > a + c {
                let b = (2 * n + 2 - a - c) / 2;
                if b >= 1 && b <= n && b != a && b != c {
                    let mut v = [a - 1, b - 1, c - 1];
                    v.sort();
                    t.push((v[0], v[1], v[2]));
                }
            }
        }
    }
    t.sort();
    t.dedup();
    t
}

/// Object #18: Carryless Binary XOR (distinct a,b,c in 1..N with a ^ c = 2*b)
fn triples_xor_shift(n: usize) -> Vec<(usize, usize, usize)> {
    let mut t = Vec::new();
    for a in 1..=n {
        for c in (a + 1)..=n {
            let x = a ^ c;
            if x % 2 == 0 {
                let b = x / 2;
                if b >= 1 && b <= n && b != a && b != c {
                    let mut v = [a - 1, b - 1, c - 1];
                    v.sort();
                    t.push((v[0], v[1], v[2]));
                }
            }
        }
    }
    t.sort();
    t.dedup();
    t
}

/// Object #21: Braid-word (forbid 3-APs with common difference d >= 2; allow d = 1)
fn triples_braid_ge2(n: usize) -> Vec<(usize, usize, usize)> {
    let mut t = Vec::new();
    for a in 1..=n {
        for c in (a + 4..=n).step_by(2) {
            let b = (a + c) / 2;
            t.push((a - 1, b - 1, c - 1));
        }
    }
    t
}

/// Object #12: AM-GM hybrid (forbid a+c=2b AND forbid a*c=b^2)
fn triples_am_gm(n: usize) -> Vec<(usize, usize, usize)> {
    let mut t = triples_std_3ap(n);
    for a in 1..=n {
        for b in (a + 1)..=n {
            let bb = b * b;
            if bb % a == 0 {
                let c = bb / a;
                if c > b && c <= n {
                    t.push((a - 1, b - 1, c - 1));
                }
            }
        }
    }
    t.sort();
    t.dedup();
    t
}

fn big_omega(mut x: usize) -> usize {
    let mut cnt = 0;
    let mut p = 2;
    while p * p <= x {
        while x % p == 0 {
            cnt += 1;
            x /= p;
        }
        p += 1;
    }
    if x > 1 {
        cnt += 1;
    }
    cnt
}

/// Object #25: Omega-dual (forbid 3-APs where ALSO Omega(a) + Omega(c) = 2*Omega(b))
fn triples_omega_dual(n: usize) -> Vec<(usize, usize, usize)> {
    let om: Vec<usize> = (0..=n).map(big_omega).collect();
    let mut t = Vec::new();
    for a in 1..=n {
        for c in (a + 2..=n).step_by(2) {
            let b = (a + c) / 2;
            if om[a] + om[c] == 2 * om[b] {
                t.push((a - 1, b - 1, c - 1));
            }
        }
    }
    t
}

/// Object #9: Parity-locked mixed-parity-free balanced |E| = |O| = m
fn exact_parity_locked(n: usize) -> (usize, Vec<usize>, u64) {
    assert!(n <= 64);
    let mut bad_pair = vec![vec![0u64; n]; n];
    for a in 1..=n {
        for c in (a + 2..=n).step_by(2) {
            let b = (a + c) / 2;
            if (a % 2) != (b % 2) {
                let (ia, ib, ic) = (a - 1, b - 1, c - 1);
                bad_pair[ia][ib] |= 1u64 << ic;
                bad_pair[ib][ia] |= 1u64 << ic;
                bad_pair[ia][ic] |= 1u64 << ib;
                bad_pair[ic][ia] |= 1u64 << ib;
                bad_pair[ib][ic] |= 1u64 << ia;
                bad_pair[ic][ib] |= 1u64 << ia;
            }
        }
    }
    let full_mask: u64 = if n == 64 { u64::MAX } else { (1u64 << n) - 1 };
    let mut odd_mask = 0u64;
    let mut even_mask = 0u64;
    for i in 0..n {
        if (i + 1) % 2 == 1 {
            odd_mask |= 1u64 << i;
        } else {
            even_mask |= 1u64 << i;
        }
    }

    struct Ctx<'a> {
        n: usize,
        full_mask: u64,
        odd_mask: u64,
        even_mask: u64,
        bad_pair: &'a [Vec<u64>],
        best_m: usize,
        best_mask: u64,
        nodes: u64,
    }

    fn dfs(ctx: &mut Ctx, idx: usize, cur_mask: u64, odd_cnt: usize, even_cnt: usize, ban: u64) {
        ctx.nodes += 1;
        let bal = odd_cnt.min(even_cnt);
        if bal > ctx.best_m {
            ctx.best_m = bal;
            ctx.best_mask = cur_mask;
        }
        if idx >= ctx.n {
            return;
        }
        let suffix = ctx.full_mask & !((1u64 << idx) - 1);
        let avail = suffix & !ban;
        let max_o = odd_cnt + ((avail & ctx.odd_mask).count_ones() as usize);
        let max_e = even_cnt + ((avail & ctx.even_mask).count_ones() as usize);
        if max_o.min(max_e) <= ctx.best_m {
            return;
        }
        let next = avail.trailing_zeros() as usize;
        if next >= ctx.n {
            return;
        }
        let mut new_ban = ban;
        let mut m = cur_mask;
        while m != 0 {
            let x = m.trailing_zeros() as usize;
            new_ban |= ctx.bad_pair[x][next];
            m &= m - 1;
        }
        let is_odd = (next + 1) % 2 == 1;
        dfs(
            ctx,
            next + 1,
            cur_mask | (1u64 << next),
            odd_cnt + usize::from(is_odd),
            even_cnt + usize::from(!is_odd),
            new_ban,
        );
        dfs(ctx, next + 1, cur_mask, odd_cnt, even_cnt, ban);
    }

    let mut ctx = Ctx {
        n,
        full_mask,
        odd_mask,
        even_mask,
        bad_pair: &bad_pair,
        best_m: n / 4, // guaranteed by n % 4 in {0, 1}
        best_mask: 0,
        nodes: 0,
    };
    // Build mod4 seed witness
    let mut seed = 0u64;
    let (mut oc, mut ec) = (0usize, 0usize);
    for i in 0..n {
        let v = i + 1;
        if v % 4 == 1 && oc < n / 4 {
            seed |= 1u64 << i;
            oc += 1;
        } else if v % 4 == 0 && ec < n / 4 {
            seed |= 1u64 << i;
            ec += 1;
        }
    }
    ctx.best_mask = seed;
    dfs(&mut ctx, 0, 0, 0, 0, 0);
    // Trim witness to exact balance best_m
    let mut ev = Vec::new();
    let mut od = Vec::new();
    for i in 0..n {
        if (ctx.best_mask & (1u64 << i)) != 0 {
            if (i + 1) % 2 == 0 {
                ev.push(i + 1);
            } else {
                od.push(i + 1);
            }
        }
    }
    ev.truncate(ctx.best_m);
    od.truncate(ctx.best_m);
    let mut w = Vec::new();
    w.extend(ev);
    w.extend(od);
    w.sort();
    (ctx.best_m, w, ctx.nodes)
}

/// Object #15: Exact bounded-gap (syndetic) 3-AP-free set on [1..n] with max gap <= tau
/// (including boundary gaps a_1 <= tau and n+1 - a_last <= tau).
/// Returns (max_size, witness) or (0, []) if infeasible!
fn exact_syndetic_3ap(n: usize, tau: usize) -> (usize, Vec<usize>, u64) {
    assert!(n <= 64);
    let triples = triples_std_3ap(n);
    let mut bad_pair = vec![vec![0u64; n]; n];
    for &(a, b, c) in &triples {
        bad_pair[a][b] |= 1u64 << c;
        bad_pair[b][a] |= 1u64 << c;
        bad_pair[a][c] |= 1u64 << b;
        bad_pair[c][a] |= 1u64 << b;
        bad_pair[b][c] |= 1u64 << a;
        bad_pair[c][b] |= 1u64 << a;
    }

    struct Ctx<'a> {
        n: usize,
        tau: usize,
        full_mask: u64,
        bad_pair: &'a [Vec<u64>],
        best_sz: usize,
        best_mask: u64,
        nodes: u64,
    }

    // last_pos = 0 means no elements chosen yet (virtual anchor at 0); elements are 1..=n, end anchor is n+1.
    fn dfs(ctx: &mut Ctx, last_pos: usize, cur_mask: u64, cur_sz: usize, ban: u64) {
        ctx.nodes += 1;
        // Can we terminate here? Need (n+1) - last_pos <= tau
        if ctx.n + 1 <= last_pos + ctx.tau && cur_sz > ctx.best_sz {
            ctx.best_sz = cur_sz;
            ctx.best_mask = cur_mask;
        }
        if last_pos >= ctx.n {
            return;
        }
        // Upper bound on remaining additions
        let suffix = ctx.full_mask & !((1u64 << last_pos) - 1);
        let avail_all = suffix & !ban;
        if cur_sz + (avail_all.count_ones() as usize) <= ctx.best_sz {
            return;
        }
        // Next element x (1-indexed) must satisfy last_pos + 1 <= x <= min(n, last_pos + tau)
        let hi = (last_pos + ctx.tau).min(ctx.n);
        let lo_idx = last_pos; // 0-indexed for 1-indexed (last_pos + 1)
        let hi_mask = if hi == 64 { u64::MAX } else { (1u64 << hi) - 1 };
        let lo_mask = if lo_idx == 0 { 0u64 } else { (1u64 << lo_idx) - 1 };
        let mut candidates = (hi_mask ^ lo_mask) & !ban;
        // Branch in descending or ascending order
        while candidates != 0 {
            let idx = candidates.trailing_zeros() as usize;
            candidates &= candidates - 1;
            let mut new_ban = ban;
            let mut m = cur_mask;
            while m != 0 {
                let x = m.trailing_zeros() as usize;
                new_ban |= ctx.bad_pair[x][idx];
                m &= m - 1;
            }
            dfs(ctx, idx + 1, cur_mask | (1u64 << idx), cur_sz + 1, new_ban);
        }
    }

    let full_mask: u64 = if n == 64 { u64::MAX } else { (1u64 << n) - 1 };
    let mut ctx = Ctx {
        n,
        tau,
        full_mask,
        bad_pair: &bad_pair,
        best_sz: 0,
        best_mask: 0,
        nodes: 0,
    };
    dfs(&mut ctx, 0, 0, 0, 0);
    let mut w = Vec::new();
    for i in 0..n {
        if (ctx.best_mask & (1u64 << i)) != 0 {
            w.push(i + 1);
        }
    }
    (ctx.best_sz, w, ctx.nodes)
}

/// Object #24: Max |R| + |B| for disjoint 3-AP-free R, B in [1..n] (2-color Erdos #142)
fn exact_disjoint_2color(n: usize) -> (usize, Vec<usize>, Vec<usize>, u64) {
    assert!(n <= 40);
    let triples = triples_std_3ap(n);
    let mut bad_pair = vec![vec![0u64; n]; n];
    for &(a, b, c) in &triples {
        bad_pair[a][b] |= 1u64 << c;
        bad_pair[b][a] |= 1u64 << c;
        bad_pair[a][c] |= 1u64 << b;
        bad_pair[c][a] |= 1u64 << b;
        bad_pair[b][c] |= 1u64 << a;
        bad_pair[c][b] |= 1u64 << a;
    }
    let full_mask: u64 = (1u64 << n) - 1;

    struct Ctx<'a> {
        n: usize,
        full_mask: u64,
        bad_pair: &'a [Vec<u64>],
        best_tot: usize,
        best_r: u64,
        best_b: u64,
        nodes: u64,
    }

    fn dfs(ctx: &mut Ctx, idx: usize, r_m: u64, b_m: u64, r_ban: u64, b_ban: u64, tot: usize) {
        ctx.nodes += 1;
        if tot > ctx.best_tot {
            ctx.best_tot = tot;
            ctx.best_r = r_m;
            ctx.best_b = b_m;
        }
        if idx >= ctx.n {
            return;
        }
        let suffix = ctx.full_mask & !((1u64 << idx) - 1);
        // Any remaining element must be allowed in R OR allowed in B
        let usable = suffix & (!(r_ban & b_ban));
        if tot + (usable.count_ones() as usize) <= ctx.best_tot {
            return;
        }
        let next = usable.trailing_zeros() as usize;
        if next >= ctx.n {
            return;
        }
        let bit = 1u64 << next;
        let can_r = (r_ban & bit) == 0;
        let can_b = (b_ban & bit) == 0;
        // Symmetry breaking: if r_m == 0 and b_m == 0, only put first chosen element in R
        if can_r {
            let mut nr_ban = r_ban;
            let mut m = r_m;
            while m != 0 {
                let x = m.trailing_zeros() as usize;
                nr_ban |= ctx.bad_pair[x][next];
                m &= m - 1;
            }
            dfs(ctx, next + 1, r_m | bit, b_m, nr_ban, b_ban, tot + 1);
        }
        if can_b && r_m != 0 {
            let mut nb_ban = b_ban;
            let mut m = b_m;
            while m != 0 {
                let x = m.trailing_zeros() as usize;
                nb_ban |= ctx.bad_pair[x][next];
                m &= m - 1;
            }
            dfs(ctx, next + 1, r_m, b_m | bit, r_ban, nb_ban, tot + 1);
        }
        dfs(ctx, next + 1, r_m, b_m, r_ban, b_ban, tot);
    }

    let mut ctx = Ctx {
        n,
        full_mask,
        bad_pair: &bad_pair,
        best_tot: 0,
        best_r: 0,
        best_b: 0,
        nodes: 0,
    };
    dfs(&mut ctx, 0, 0, 0, 0, 0, 0);
    let mut r_vec = Vec::new();
    let mut b_vec = Vec::new();
    for i in 0..n {
        if (ctx.best_r & (1u64 << i)) != 0 {
            r_vec.push(i + 1);
        }
        if (ctx.best_b & (1u64 << i)) != 0 {
            b_vec.push(i + 1);
        }
    }
    (ctx.best_tot, r_vec, b_vec, ctx.nodes)
}

/// Option D: Minimum-Destruction O(N^2) Lookahead Greedy vs Base-3 Cantor
fn option_d_greedy(n: usize) -> usize {
    let mut a_set: Vec<usize> = Vec::new();
    let mut banned = vec![false; n];
    // Maintain incremental newly-banned score or compute directly (fast in Rust even to N=10000!)
    // Actually O(|A| * N) per added element -> O(|A|^2 * N) ~ 500^2 * 10000 is slow if naive;
    // Maintain cost[x] incrementally in O(N) per addition!!
    //Wait: cost[x] = number of UNBANNED y != x that would become newly banned if x is added.
    // Whenever a new element a_new is added to A:
    //   1. First mark a_new and all y banned by (a_old, a_new) as newly banned.
    //   2. For every newly banned y, decrement cost[x] for all pairs (a_old, x) that would have banned y (or recompute cost[x] using bitset / simple scan — at |A| <= 450, N <= 5000, |A|*N ~ 2M per step * 450 = 9e8 ops ~ 0.4s in Rust -O3!).
    let mut unbanned: Vec<usize> = (0..n).collect();
    while !unbanned.is_empty() {
        let mut best_x = usize::MAX;
        let mut best_cost = usize::MAX;
        for &x in &unbanned {
            let mut cost = 0usize;
            for &a in &a_set {
                if 2 * x >= a {
                    let y1 = 2 * x - a;
                    if y1 < n && !banned[y1] && y1 != x {
                        cost += 1;
                    }
                }
                if 2 * a >= x {
                    let y2 = 2 * a - x;
                    if y2 < n && !banned[y2] && y2 != x {
                        cost += 1;
                    }
                }
                if (a + x) % 2 == 0 {
                    let y3 = (a + x) / 2;
                    if !banned[y3] && y3 != x {
                        cost += 1;
                    }
                }
                if cost >= best_cost {
                    break;
                }
            }
            if cost < best_cost {
                best_cost = cost;
                best_x = x;
                if cost == 0 {
                    break;
                }
            }
        }
        if best_x == usize::MAX {
            break;
        }
        banned[best_x] = true;
        for &a in &a_set {
            if 2 * best_x >= a {
                let y1 = 2 * best_x - a;
                if y1 < n {
                    banned[y1] = true;
                }
            }
            if 2 * a >= best_x {
                let y2 = 2 * a - best_x;
                if y2 < n {
                    banned[y2] = true;
                }
            }
            if (a + best_x) % 2 == 0 {
                banned[(a + best_x) / 2] = true;
            }
        }
        a_set.push(best_x);
        unbanned.retain(|&u| !banned[u]);
    }
    a_set.len()
}

fn stanley_cantor_size(n: usize) -> usize {
    let mut cnt = 0;
    for mut x in 0..n {
        let mut ok = true;
        while x > 0 {
            if x % 3 == 2 {
                ok = false;
                break;
            }
            x /= 3;
        }
        if ok {
            cnt += 1;
        }
    }
    cnt
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() < 2 {
        eprintln!("Usage: wave4_transcript_probes <kb|xor|alt|braid|amgm|omega|disj|syndetic|optd> [n1 n2]");
        std::process::exit(2);
    }
    match args[1].as_str() {
        "kb" => {
            let n1: usize = args[2].parse().unwrap();
            let n2: usize = args[3].parse().unwrap();
            for n in n1..=n2 {
                let t0 = Instant::now();
                let (sz, w, nodes) = exact_3uniform_mis(n, &triples_klein_bottle(n));
                println!(
                    "{{\"obj\":\"klein_bottle\",\"n\":{},\"val\":{},\"witness\":{:?},\"nodes\":{},\"t_s\":{:.4}}}",
                    n, sz, w, nodes, t0.elapsed().as_secs_f64()
                );
            }
        }
        "xor" => {
            let n1: usize = args[2].parse().unwrap();
            let n2: usize = args[3].parse().unwrap();
            for n in n1..=n2 {
                let t0 = Instant::now();
                let (sz, w, nodes) = exact_3uniform_mis(n, &triples_xor_shift(n));
                let odd_pop = (1..=n).filter(|x| x.count_ones() % 2 == 1).count();
                println!(
                    "{{\"obj\":\"xor_shift\",\"n\":{},\"val\":{},\"odd_pop_lb\":{},\"witness\":{:?},\"nodes\":{},\"t_s\":{:.4}}}",
                    n, sz, odd_pop, w, nodes, t0.elapsed().as_secs_f64()
                );
            }
        }
        "braid" => {
            let n1: usize = args[2].parse().unwrap();
            let n2: usize = args[3].parse().unwrap();
            for n in n1..=n2 {
                let t0 = Instant::now();
                let (sz, w, nodes) = exact_3uniform_mis(n, &triples_braid_ge2(n));
                println!(
                    "{{\"obj\":\"braid_ge2\",\"n\":{},\"val\":{},\"witness\":{:?},\"nodes\":{},\"t_s\":{:.4}}}",
                    n, sz, w, nodes, t0.elapsed().as_secs_f64()
                );
            }
        }
        "amgm" => {
            let n1: usize = args[2].parse().unwrap();
            let n2: usize = args[3].parse().unwrap();
            for n in n1..=n2 {
                let t0 = Instant::now();
                let (sz, w, nodes) = exact_3uniform_mis(n, &triples_am_gm(n));
                println!(
                    "{{\"obj\":\"am_gm\",\"n\":{},\"val\":{},\"witness\":{:?},\"nodes\":{},\"t_s\":{:.4}}}",
                    n, sz, w, nodes, t0.elapsed().as_secs_f64()
                );
            }
        }
        "omega" => {
            let n1: usize = args[2].parse().unwrap();
            let n2: usize = args[3].parse().unwrap();
            for n in n1..=n2 {
                let t0 = Instant::now();
                let (sz, w, nodes) = exact_3uniform_mis(n, &triples_omega_dual(n));
                println!(
                    "{{\"obj\":\"omega_dual\",\"n\":{},\"val\":{},\"witness\":{:?},\"nodes\":{},\"t_s\":{:.4}}}",
                    n, sz, w, nodes, t0.elapsed().as_secs_f64()
                );
            }
        }
        "alt" => {
            let n1: usize = args[2].parse().unwrap();
            let n2: usize = args[3].parse().unwrap();
            for n in n1..=n2 {
                let t0 = Instant::now();
                let (m, w, nodes) = exact_parity_locked(n);
                println!(
                    "{{\"obj\":\"parity_locked\",\"n\":{},\"m\":{},\"size\":{},\"witness\":{:?},\"nodes\":{},\"t_s\":{:.4}}}",
                    n, m, 2 * m, w, nodes, t0.elapsed().as_secs_f64()
                );
            }
        }
        "disj" => {
            let n1: usize = args[2].parse().unwrap();
            let n2: usize = args[3].parse().unwrap();
            for n in n1..=n2 {
                let t0 = Instant::now();
                let (tot, r, b, nodes) = exact_disjoint_2color(n);
                println!(
                    "{{\"obj\":\"disjoint_2color\",\"n\":{},\"val\":{},\"r\":{:?},\"b\":{:?},\"nodes\":{},\"t_s\":{:.4}}}",
                    n, tot, r, b, nodes, t0.elapsed().as_secs_f64()
                );
            }
        }
        "syndetic" => {
            let n1: usize = args[2].parse().unwrap();
            let n2: usize = args[3].parse().unwrap();
            for n in n1..=n2 {
                let t0 = Instant::now();
                let mut tau_min = n + 1;
                let mut sz_at_min = 0;
                let mut w_min = Vec::new();
                for tau in 1..=(n + 1) {
                    let (sz, w, _) = exact_syndetic_3ap(n, tau);
                    if sz > 0 {
                        tau_min = tau;
                        sz_at_min = sz;
                        w_min = w;
                        break;
                    }
                }
                println!(
                    "{{\"obj\":\"syndetic_tau_min\",\"n\":{},\"tau_min\":{},\"size_at_tau_min\":{},\"witness\":{:?},\"t_s\":{:.4}}}",
                    n, tau_min, sz_at_min, w_min, t0.elapsed().as_secs_f64()
                );
            }
        }
        "optd" => {
            let ns = [20, 41, 81, 100, 150, 211, 243, 365, 500, 729, 1000, 1500, 2187, 3000, 5000];
            for &n in &ns {
                let t0 = Instant::now();
                let g = option_d_greedy(n);
                let c = stanley_cantor_size(n);
                println!(
                    "{{\"obj\":\"option_d_greedy\",\"n\":{},\"greedy\":{},\"cantor\":{},\"ratio_vs_cantor\":{:.4},\"t_s\":{:.4}}}",
                    n, g, c, (g as f64) / (c as f64), t0.elapsed().as_secs_f64()
                );
            }
        }
        _ => {
            eprintln!("Unknown subcommand");
            std::process::exit(2);
        }
    }
}
