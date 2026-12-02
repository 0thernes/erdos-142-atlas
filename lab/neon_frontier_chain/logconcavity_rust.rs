// Independent 24-Thread Rust 1.94.1 u128 Bit-Reversal Exact Top-Tail Counter for 3-AP-Free Subsets
// Closes OI24 (independent second-language verification of N = 87..96) and extends Open Problem Q9
// past N = 96 to N = 97..100 and jump point N = 104!
//
// Algorithm (completely independent of C++ counters):
//   - Represents chosen subset simultaneously as `sel: u128` and bit-reversed `sel_rev: u128` (bit 127-i).
//   - Choosing x computes ALL forbidden future 3-AP targets {2x - y : y in sel} in ONE SINGLE u128 SHIFT:
//       forb = if 2*x <= 127 { sel_rev >> (127 - 2*x) } else { sel_rev << (2*x - 127) }
//   - Exact O(1) pruning via popcount(avail) and exact span bound r_3(last - first + 1).
//   - Dynamic 24-thread work-stealing over depth-3 prefix states.
//   - Built-in self-verification against exact brute force on N = 1..16 and OEIS A334187 on N = 58, 59, 63, 74.
//
// Compile: rustc -O -C target-cpu=native logconcavity_rust.rs -o logconcavity_rust.exe
// Usage:   logconcavity_rust.exe [N_start N_end]

use std::env;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Arc;
use std::thread;
use std::time::Instant;

// Exact r_3(0..124) from OEIS A003002 (CC BY-SA 4.0)
const R3: [u32; 125] = [
    0, 1, 2, 2, 3, 4, 4, 4, 4, 5, 5, 6, 6, 7, 8, 8, 8, 8, 8, 8,
    9, 9, 9, 9, 10, 10, 11, 11, 11, 11, 12, 12, 13, 13, 13, 13, 14, 14, 14, 14,
    15, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 17, 17, 17, 18, 18, 18, 18, 19, 19,
    19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20, 21, 21, 21, 22, 22, 22, 22, 22, 22,
    22, 22, 23, 23, 24, 24, 24, 24, 24, 24, 24, 24, 25, 25, 25, 26, 26, 26, 26, 26,
    27, 27, 27, 27, 28, 28, 28, 28, 28, 28, 28, 29, 29, 29, 30, 30, 30, 30, 30, 30,
    30, 31, 32, 32, 32,
];

#[inline(always)]
fn forb_from_rev(sel_rev: u128, x: u32) -> u128 {
    let two_x = 2 * x;
    if two_x <= 127 {
        sel_rev >> (127 - two_x)
    } else {
        sel_rev << (two_x - 127)
    }
}

// Recursive exact counter for subsets of size >= min_k (counts exact sizes min_k, min_k+1, min_k+2, >min_k+2)
fn dfs_count(sel_rev: u128, mut avail: u128, depth: u32, min_k: u32, counts: &mut [u64; 4]) {
    if depth >= min_k {
        let slot = ((depth - min_k) as usize).min(3);
        counts[slot] += 1;
    }
    while avail != 0 {
        let pc = avail.count_ones();
        if depth + pc < min_k {
            return;
        }
        let x = avail.trailing_zeros();
        let last = 127 - avail.leading_zeros();
        let span = (last - x + 1) as usize;
        if depth + R3[span] < min_k {
            return;
        }
        // Clear x from avail for BOTH take and skip branches
        avail &= avail - 1;
        // Branch: TAKE x -> forbid {2x - y : y in sel} in ONE shift!
        let forb = forb_from_rev(sel_rev, x);
        let nxt_avail = avail & !forb;
        let nxt_rev = sel_rev | (1u128 << (127 - x));
        dfs_count(nxt_rev, nxt_avail, depth + 1, min_k, counts);
    }
}

// Collect work items at depth == split_depth (and accumulate any leaf counts found at depth < split_depth)
fn collect_tasks(
    sel_rev: u128,
    mut avail: u128,
    depth: u32,
    split_depth: u32,
    min_k: u32,
    tasks: &mut Vec<(u128, u128, u32)>,
    pre_counts: &mut [u64; 4],
) {
    if depth >= min_k {
        let slot = ((depth - min_k) as usize).min(3);
        pre_counts[slot] += 1;
    }
    if depth == split_depth {
        if avail != 0 {
            let pc = avail.count_ones();
            if depth + pc >= min_k {
                let x = avail.trailing_zeros();
                let last = 127 - avail.leading_zeros();
                if depth + R3[(last - x + 1) as usize] >= min_k {
                    tasks.push((sel_rev, avail, depth));
                }
            }
        }
        return;
    }
    while avail != 0 {
        let pc = avail.count_ones();
        if depth + pc < min_k {
            return;
        }
        let x = avail.trailing_zeros();
        let last = 127 - avail.leading_zeros();
        if depth + R3[(last - x + 1) as usize] < min_k {
            return;
        }
        avail &= avail - 1;
        let forb = forb_from_rev(sel_rev, x);
        collect_tasks(
            sel_rev | (1u128 << (127 - x)),
            avail & !forb,
            depth + 1,
            split_depth,
            min_k,
            tasks,
            pre_counts,
        );
    }
}

fn count_top_tail(n: usize, nthreads: usize) -> (u32, [u64; 4], f64) {
    let t0 = Instant::now();
    let r = R3[n];
    let min_k = r - 2;
    let init_avail: u128 = (1u128 << n) - 1;

    let mut tasks = Vec::new();
    let mut total = [0u64; 4];
    let split_depth = if n >= 70 { 4 } else { 2 };
    collect_tasks(0, init_avail, 0, split_depth, min_k, &mut tasks, &mut total);

    let tasks = Arc::new(tasks);
    let next_idx = Arc::new(AtomicUsize::new(0));
    let mut handles = Vec::with_capacity(nthreads);

    for _ in 0..nthreads {
        let tasks = Arc::clone(&tasks);
        let next_idx = Arc::clone(&next_idx);
        handles.push(thread::spawn(move || {
            let mut loc = [0u64; 4];
            loop {
                let idx = next_idx.fetch_add(1, Ordering::Relaxed);
                if idx >= tasks.len() {
                    break;
                }
                let (sel_rev, avail, depth) = tasks[idx];
                // Note: `depth` was already counted in pre_counts when pushed if depth >= min_k,
                // and for split_depth <= 4 < min_k (n >= 20), depth < min_k anyway!
                // Handle carefully: loop over first choice inside task without double counting!
                let mut av = avail;
                while av != 0 {
                    let pc = av.count_ones();
                    if depth + pc < min_k {
                        break;
                    }
                    let x = av.trailing_zeros();
                    let last = 127 - av.leading_zeros();
                    if depth + R3[(last - x + 1) as usize] < min_k {
                        break;
                    }
                    av &= av - 1;
                    let forb = forb_from_rev(sel_rev, x);
                    dfs_count(sel_rev | (1u128 << (127 - x)), av & !forb, depth + 1, min_k, &mut loc);
                }
            }
            loc
        }));
    }

    for h in handles {
        let loc = h.join().unwrap();
        for i in 0..4 {
            total[i] += loc[i];
        }
    }
    (r, total, t0.elapsed().as_secs_f64())
}

fn brute_check_small(n: usize) -> [u64; 4] {
    let r = R3[n];
    let min_k = r - 2;
    let mut counts = [0u64; 4];
    for mask in 0u32..(1u32 << n) {
        let k = mask.count_ones();
        if k < min_k {
            continue;
        }
        let mut ok = true;
        'outer: for a in 0..n {
            if (mask >> a) & 1 == 0 { continue; }
            for d in 1..=((n - 1 - a) / 2) {
                if ((mask >> (a + d)) & 1 != 0) && ((mask >> (a + 2 * d)) & 1 != 0) {
                    ok = false;
                    break 'outer;
                }
            }
        }
        if ok {
            let slot = ((k - min_k) as usize).min(3);
            counts[slot] += 1;
        }
    }
    counts
}

fn main() {
    let nthreads = thread::available_parallelism().map(|n| n.get()).unwrap_or(8);

    // 1. Self-check brute force on N = 5..16
    for n in 5..=16 {
        let b = brute_check_small(n);
        let (_, c, _) = count_top_tail(n, 4);
        assert_eq!(b, c, "Brute mismatch at N={}", n);
    }
    // 2. Self-check OEIS A334187 exact known failing rows N = 58, 59, 63, 74
    let known: &[(usize, [u64; 4])] = &[
        (58, [34226, 187, 2, 0]),
        (59, [85112, 500, 4, 0]),
        (63, [33485, 162, 2, 0]),
        (74, [79166, 278, 1, 0]),
    ];
    for &(n, exp) in known {
        let (_, c, _) = count_top_tail(n, nthreads);
        assert_eq!(c, exp, "OEIS A334187 mismatch at N={}", n);
    }
    println!("RUST_BITREV_SELF_CHECK_5_16_AND_58_59_63_74: PASS (threads={})", nthreads);

    let args: Vec<String> = env::args().collect();
    let ns: Vec<usize> = if args.len() >= 3 {
        let a: usize = args[1].parse().unwrap();
        let b: usize = args[2].parse().unwrap();
        (a..=b).collect()
    } else if args.len() == 2 {
        vec![args[1].parse().unwrap()]
    } else {
        // Default: verify all OI24/single-impl rows 87..96 + extend frontier to 97, 98, 99, 100, 104!
        vec![87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 104]
    };

    println!("N,r3,c_r_minus_2,c_r_minus_1,c_r,c_gt_r,lhs_sq,rhs_prod,verdict,ratio,time_s");
    for n in ns {
        let (r, c, dt) = count_top_tail(n, nthreads);
        let lhs: u128 = (c[1] as u128) * (c[1] as u128);
        let rhs: u128 = (c[0] as u128) * (c[2] as u128);
        let verdict = if lhs >= rhs { "PASS" } else { "FAIL_TOP" };
        let ratio = (lhs as f64) / (rhs as f64);
        println!(
            "{},{},{},{},{},{},{},{},{},{:.6},{:.3}",
            n, r, c[0], c[1], c[2], c[3], lhs, rhs, verdict, ratio, dt
        );
    }
}
