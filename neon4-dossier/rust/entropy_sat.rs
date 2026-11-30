#![forbid(unsafe_code)]
//! High-speed exact entropy I_3(N), full independence polynomial Z_N(z) (with log-concavity audit),
//! and exact saturation number s_3(N) (minimum maximal 3-AP-free set) in zero-unsafe Rust.
//!
//! Uses exact u128 bit-reversal shift trick: reflecting all chosen bits `a < x` across `x`
//! computes ALL future blocked positions `2*x - a` in ONE `reverse_bits()` + ONE right shift!

use std::env;
use std::thread;
use std::time::Instant;

/// Exact enumeration of all 3-AP-free subsets of [0, n) using u128 bit-reversal blocking.
/// Returns exact coefficient vector `counts[j]` = #{3-AP-free A subset [n] with |A| = j}.
fn exact_partition_3(n: usize, n_threads: usize) -> Vec<u128> {
    assert!(n <= 63, "n <= 63 required for 2*x < 128");
    let full_mask: u128 = if n == 0 { 0 } else { (1u128 << n) - 1 };

    // Collect frontier tasks at depth `split_depth` (or direct DFS for small n)
    let split_depth = if n <= 20 || n_threads <= 1 { 0 } else { n.min(10) };

    #[inline(always)]
    fn dfs(site: usize, n: usize, chosen: u128, blocked: u128, size: usize, full: u128, counts: &mut [u128; 64]) {
        // Count the current set itself (all remaining sites skipped)
        counts[size] += 1;
        // Iterate only over UNBLOCKED remaining sites >= site!
        let mut avail = (full ^ blocked) & !((1u128 << site) - 1);
        while avail != 0 {
            let x = avail.trailing_zeros() as usize;
            avail &= avail - 1;
            // Adding x blocks all y = 2*x - a for a in chosen (a < x).
            // Since chosen has bits strictly < x, chosen.reverse_bits() has bits at 127 - a.
            // Shifting right by (127 - 2*x) puts bit (127 - a) at 2*x - a!
            let new_block = if chosen != 0 {
                (chosen.reverse_bits() >> (127 - 2 * x)) & full
            } else {
                0
            };
            let next_chosen = chosen | (1u128 << x);
            let next_blocked = blocked | new_block;
            // Fast leaf check when no sites > x remain unblocked
            let rem = (full ^ next_blocked) & !((1u128 << (x + 1)) - 1);
            if rem == 0 {
                counts[size + 1] += 1;
            } else {
                dfs(x + 1, n, next_chosen, next_blocked, size + 1, full, counts);
            }
        }
    }

    if split_depth == 0 {
        let mut counts = [0u128; 64];
        dfs(0, n, 0, 0, 0, full_mask, &mut counts);
        let deg = (0..64).rev().find(|&j| counts[j] > 0).unwrap_or(0);
        return counts[..=deg].to_vec();
    }

    // Generate all valid states deciding sites 0..split_depth (exact partition of the search tree!)
    let mut tasks: Vec<(u128, u128, usize)> = Vec::new();
    fn gen_prefix(site: usize, limit: usize, chosen: u128, blocked: u128, size: usize, full: u128, out: &mut Vec<(u128, u128, usize)>) {
        if site == limit {
            out.push((chosen, blocked, size));
            return;
        }
        // Skip site
        gen_prefix(site + 1, limit, chosen, blocked, size, full, out);
        // Take site if not blocked
        if (blocked & (1u128 << site)) == 0 {
            let new_block = if chosen != 0 {
                (chosen.reverse_bits() >> (127 - 2 * site)) & full
            } else {
                0
            };
            gen_prefix(site + 1, limit, chosen | (1u128 << site), blocked | new_block, size + 1, full, out);
        }
    }
    gen_prefix(0, split_depth, 0, 0, 0, full_mask, &mut tasks);

    let chunk_size = (tasks.len() + n_threads - 1) / n_threads;
    let partial_results: Vec<[u128; 64]> = thread::scope(|s| {
        let mut handles = Vec::new();
        for chunk in tasks.chunks(chunk_size.max(1)) {
            handles.push(s.spawn(move || {
                let mut local = [0u128; 64];
                for &(chosen, blocked, size) in chunk {
                    dfs(split_depth, n, chosen, blocked, size, full_mask, &mut local);
                }
                local
            }));
        }
        handles.into_iter().map(|h| h.join().unwrap()).collect()
    });

    let mut total = [0u128; 64];
    for p in partial_results {
        for j in 0..64 {
            total[j] += p[j];
        }
    }
    let deg = (0..64).rev().find(|&j| total[j] > 0).unwrap_or(0);
    total[..=deg].to_vec()
}

/// Exact minimum maximal 3-AP-free subset s_3(N) via MRV branch-and-bound in u128 bitmasks!
fn exact_s3(n: usize) -> (usize, Vec<usize>) {
    assert!(n <= 127);
    let full: u128 = (1u128 << n) - 1;

    // Precompute pair_blocks[v]: list of (u, bmask) where {u, v} blocks bmask
    let mut pair_blocks: Vec<Vec<(usize, u128)>> = vec![Vec::new(); n];
    let mut partner_pairs: Vec<Vec<(usize, usize)>> = vec![Vec::new(); n];
    let mut pair_map = vec![vec![0u128; n]; n];
    for d in 1..=((n.saturating_sub(1)) / 2) {
        for a in 0..(n - 2 * d) {
            let b = a + d;
            let c = a + 2 * d;
            pair_map[a][b] |= 1u128 << c;
            pair_map[b][a] |= 1u128 << c;
            pair_map[a][c] |= 1u128 << b;
            pair_map[c][a] |= 1u128 << b;
            pair_map[b][c] |= 1u128 << a;
            pair_map[c][b] |= 1u128 << a;
            partner_pairs[a].push((b, c));
            partner_pairs[b].push((a, c));
            partner_pairs[c].push((a, b));
        }
    }
    for u in 0..n {
        for v in 0..n {
            if pair_map[u][v] != 0 {
                pair_blocks[u].push((v, pair_map[u][v]));
            }
        }
    }

    // Greedy seed upper bound (center-out tends to give near-optimal tiny maximal sets!)
    let mut order: Vec<usize> = (0..n).collect();
    order.sort_by(|&a, &b| {
        let da = (2 * a as isize - (n as isize - 1)).abs();
        let db = (2 * b as isize - (n as isize - 1)).abs();
        da.cmp(&db).then(a.cmp(&b))
    });
    let mut best_mask: u128 = 0;
    let mut best_blk: u128 = 0;
    for &v in &order {
        if (best_blk & (1u128 << v)) == 0 {
            let mut nb = best_blk;
            for &(u, bm) in &pair_blocks[v] {
                if (best_mask & (1u128 << u)) != 0 {
                    nb |= bm;
                }
            }
            if ((best_mask | (1u128 << v)) & nb) == 0 {
                best_mask |= 1u128 << v;
                best_blk = nb;
            }
        }
    }
    // Also try max-degree-first greedy
    let mut deg_order: Vec<usize> = (0..n).collect();
    deg_order.sort_by(|&a, &b| partner_pairs[b].len().cmp(&partner_pairs[a].len()));
    let mut m2: u128 = 0;
    let mut b2: u128 = 0;
    for &v in &deg_order {
        if (b2 & (1u128 << v)) == 0 {
            let mut nb = b2;
            for &(u, bm) in &pair_blocks[v] {
                if (m2 & (1u128 << u)) != 0 {
                    nb |= bm;
                }
            }
            if ((m2 | (1u128 << v)) & nb) == 0 {
                m2 |= 1u128 << v;
                b2 = nb;
            }
        }
    }
    if m2.count_ones() < best_mask.count_ones() {
        best_mask = m2;
    }
    let mut best: usize = best_mask.count_ones() as usize;

    #[inline(always)]
    fn add_v(chosen: u128, blocked: u128, v: usize, pair_blocks: &[Vec<(usize, u128)>]) -> Option<(u128, u128)> {
        if (blocked & (1u128 << v)) != 0 {
            return None;
        }
        let mut nb = blocked;
        for &(u, bm) in &pair_blocks[v] {
            if (chosen & (1u128 << u)) != 0 {
                nb |= bm;
            }
        }
        let nc = chosen | (1u128 << v);
        if (nc & nb) != 0 {
            return None;
        }
        Some((nc, nb))
    }

    fn search(
        chosen: u128,
        blocked: u128,
        forbidden: u128,
        full: u128,
        pair_blocks: &[Vec<(usize, u128)>],
        partner_pairs: &[Vec<(usize, usize)>],
        best: &mut usize,
        best_mask: &mut u128,
    ) {
        let s = chosen.count_ones() as usize;
        if s >= *best {
            return;
        }
        let unsat = full ^ (chosen | blocked);
        if unsat == 0 {
            *best = s;
            *best_mask = chosen;
            return;
        }
        let max_add = *best - 1 - s;
        if max_add == 0 {
            return;
        }
        let unsat_cnt = unsat.count_ones() as usize;
        // Exact upper bound on how many unsatisfied vertices `max_add` additions can cover
        if max_add + 3 * (s * max_add + max_add * (max_add - 1) / 2) < unsat_cnt {
            return;
        }

        // MRV: pick unsatisfied vertex with fewest valid covering options
        let mut best_deg = usize::MAX;
        let mut best_opts: Vec<(u8, u8)> = Vec::new(); // (x, 255) for single, (u, w) for pair
        let mut tmp_opts: Vec<(u8, u8)> = Vec::new();

        let mut tmp = unsat;
        while tmp != 0 {
            let v = tmp.trailing_zeros() as usize;
            tmp &= tmp - 1;
            tmp_opts.clear();
            if (forbidden & (1u128 << v)) == 0 {
                tmp_opts.push((v as u8, 255));
            }
            let bf = blocked | forbidden;
            for &(u, w) in &partner_pairs[v] {
                let u_in = (chosen & (1u128 << u)) != 0;
                let w_in = (chosen & (1u128 << w)) != 0;
                if u_in && w_in {
                    continue;
                }
                if u_in {
                    if (bf & (1u128 << w)) == 0 {
                        tmp_opts.push((w as u8, 255));
                    }
                } else if w_in {
                    if (bf & (1u128 << u)) == 0 {
                        tmp_opts.push((u as u8, 255));
                    }
                } else if s + 2 < *best && (bf & ((1u128 << u) | (1u128 << w))) == 0 {
                    tmp_opts.push((u as u8, w as u8));
                }
                if tmp_opts.len() >= best_deg {
                    break;
                }
            }
            if tmp_opts.is_empty() {
                return;
            }
            if tmp_opts.len() < best_deg {
                best_deg = tmp_opts.len();
                best_opts.clear();
                best_opts.extend_from_slice(&tmp_opts);
                if best_deg == 1 {
                    break;
                }
            }
        }

        // Single-vertex options first (smaller branch & allow forbidding!)
        best_opts.sort_by_key(|&(_, w)| if w == 255 { 0 } else { 1 });
        let mut cur_forb = forbidden;
        for (a, b) in best_opts {
            if b == 255 {
                let x = a as usize;
                if (cur_forb & (1u128 << x)) == 0 {
                    if let Some((nc, nb)) = add_v(chosen, blocked, x, pair_blocks) {
                        search(nc, nb, cur_forb, full, pair_blocks, partner_pairs, best, best_mask);
                    }
                    cur_forb |= 1u128 << x;
                }
            } else {
                let (u, w) = (a as usize, b as usize);
                if (cur_forb & ((1u128 << u) | (1u128 << w))) == 0 {
                    if let Some((c1, b1)) = add_v(chosen, blocked, u, pair_blocks) {
                        if let Some((c2, b2)) = add_v(c1, b1, w, pair_blocks) {
                            search(c2, b2, cur_forb, full, pair_blocks, partner_pairs, best, best_mask);
                        }
                    }
                }
            }
        }
    }

    search(0, 0, 0, full, &pair_blocks, &partner_pairs, &mut best, &mut best_mask);

    // Independent verification of maximality & 3-AP-freeness
    let witness: Vec<usize> = (0..n).filter(|&i| (best_mask & (1u128 << i)) != 0).map(|i| i + 1).collect();
    assert_eq!(witness.len(), best);
    for d in 1..=((n.saturating_sub(1)) / 2) {
        assert_eq!(best_mask & (best_mask >> d) & (best_mask >> (2 * d)), 0, "witness has 3-AP!");
    }
    for v in 0..n {
        if (best_mask & (1u128 << v)) == 0 {
            let blocked_v = partner_pairs[v].iter().any(|&(u, w)| (best_mask & ((1u128 << u) | (1u128 << w))) == ((1u128 << u) | (1u128 << w)));
            assert!(blocked_v, "witness not maximal at {}", v + 1);
        }
    }
    (best, witness)
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() < 4 {
        eprintln!("Usage: entropy_sat entropy <n_start> <n_end> [threads] | entropy_sat sat <n_start> <n_end>");
        std::process::exit(2);
    }
    let mode = &args[1];
    let n_start: usize = args[2].parse().unwrap();
    let n_end: usize = args[3].parse().unwrap();

    if mode == "entropy" {
        let threads: usize = args.get(4).map(|s| s.parse().unwrap()).unwrap_or(16);
        for n in n_start..=n_end {
            let t0 = Instant::now();
            let coeffs = exact_partition_3(n, threads);
            let elapsed = t0.elapsed().as_secs_f64();
            let r3 = coeffs.len() - 1;
            let total_i: u128 = coeffs.iter().sum();
            let mut lc_fail: Vec<usize> = Vec::new();
            for j in 1..r3 {
                if coeffs[j] * coeffs[j] < coeffs[j - 1] * coeffs[j + 1] {
                    lc_fail.push(j);
                }
            }
            let ratio = (total_i as f64).log2() / (r3 as f64);
            let ext_count = coeffs[r3];
            println!(
                "{{\"n\":{},\"r3\":{},\"I3\":{},\"log2_I3_over_r3\":{:.8},\"extremizer_count\":{},\"log_concave\":{},\"lc_fails\":{:?},\"t_s\":{:.4}}}",
                n, r3, total_i, ratio, ext_count, lc_fail.is_empty(), lc_fail, elapsed
            );
        }
    } else if mode == "sat" {
        for n in n_start..=n_end {
            let t0 = Instant::now();
            let (s3, witness) = exact_s3(n);
            let elapsed = t0.elapsed().as_secs_f64();
            let lb = (((1.0 + (1.0 + 24.0 * (n as f64)).sqrt()) / 6.0).ceil()) as usize;
            assert!(2 * n <= 2 * s3 + 3 * s3 * (s3 - 1));
            println!(
                "{{\"n\":{},\"s3\":{},\"theo_lb\":{},\"slack\":{},\"witness\":{:?},\"t_s\":{:.4}}}",
                n, s3, lb, s3 - lb, witness, elapsed
            );
        }
    } else {
        eprintln!("Unknown mode: {}", mode);
        std::process::exit(2);
    }
}
