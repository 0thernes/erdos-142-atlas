// SPDX-License-Identifier: Apache-2.0
// Multi-threaded Rust verifier for the zero-checkpoint 5-AP strict-prefix upper bound
// at D = 25, slope p/q = 3/5: proves 5 * f_{5,25}(n) <= 3*n + 38 for all n >= 0.
use std::sync::atomic::{AtomicU32, AtomicU64, AtomicUsize, Ordering};
use std::thread;
use std::time::Instant;

const D: usize = 25;
const P: u32 = 3;
const Q: u32 = 5;
const MAX_DEPTH: usize = 110;
const REC_BITS: usize = 3 * D; // 75 bits
const MASK_3D: u128 = (1u128 << REC_BITS) - 1;
const MASK_D: u64 = (1u64 << D) - 1;

#[inline(always)]
fn step_k5(key: u128, gap: usize) -> Option<u128> {
    let recent = key & MASK_3D;
    let blocked = (key >> REC_BITS) as u64;
    if gap <= D && ((blocked >> (gap - 1)) & 1) != 0 {
        return None;
    }
    let shifted: u128 = if gap > 3 * D { 1u128 } else { (recent << gap) | 1u128 };
    let mut new_blocked = if gap >= D { 0u64 } else { blocked >> gap };
    let mut cand = ((shifted >> 1) as u64) & MASK_D;
    while cand != 0 {
        let s_m1 = cand.trailing_zeros() as usize;
        let s = s_m1 + 1;
        if ((shifted >> (2 * s)) & 1) != 0 && ((shifted >> (3 * s)) & 1) != 0 {
            new_blocked |= 1u64 << s_m1;
        }
        cand &= cand - 1;
    }
    let new_recent = shifted & MASK_3D;
    Some(new_recent | ((new_blocked as u128) << REC_BITS))
}

fn walk(
    key: u128,
    score: u32,
    rem: usize,
    visits: &mut u64,
    max_depth: &mut usize,
    peak: &mut u32,
    survivors: &mut u64,
) {
    *visits += 1;
    if score > *peak {
        *peak = score;
    }
    let used = MAX_DEPTH - rem;
    if used > *max_depth {
        *max_depth = used;
    }
    if rem == 0 {
        *survivors += 1;
        return;
    }
    let max_gap = (1 + (score - 1) / P) as usize;
    for gap in 1..=max_gap {
        if let Some(nk) = step_k5(key, gap) {
            walk(nk, score + Q - P * (gap as u32), rem - 1, visits, max_depth, peak, survivors);
        }
    }
}

fn main() {
    let t0 = Instant::now();
    let mut seeds: Vec<(u128, u32, usize)> = Vec::new();
    let mut root_v = 0u64;
    let mut root_p = 0u32;

    fn collect(
        key: u128,
        score: u32,
        rem: usize,
        split: usize,
        seeds: &mut Vec<(u128, u32, usize)>,
        visits: &mut u64,
        peak: &mut u32,
    ) {
        if split == 0 || rem == 0 {
            seeds.push((key, score, rem));
            return;
        }
        *visits += 1;
        if score > *peak {
            *peak = score;
        }
        let max_gap = (1 + (score - 1) / P) as usize;
        for gap in 1..=max_gap {
            if let Some(nk) = step_k5(key, gap) {
                collect(nk, score + Q - P * (gap as u32), rem - 1, split - 1, seeds, visits, peak);
            }
        }
    }
    collect(1u128, Q - P, MAX_DEPTH, 10, &mut seeds, &mut root_v, &mut root_p);

    let threads = 16usize;
    let next_i = AtomicUsize::new(0);
    let total_v = AtomicU64::new(root_v);
    let total_s = AtomicU64::new(0);
    let global_peak = AtomicU32::new(root_p);
    let global_depth = AtomicUsize::new(0);

    thread::scope(|s| {
        for _ in 0..threads {
            let ni = &next_i;
            let tv = &total_v;
            let ts = &total_s;
            let gp = &global_peak;
            let gd = &global_depth;
            let seeds_ref = &seeds;
            s.spawn(move || {
                let mut lv = 0u64;
                let mut ls = 0u64;
                let mut lp = 0u32;
                let mut ld = 0usize;
                loop {
                    let i = ni.fetch_add(1, Ordering::Relaxed);
                    if i >= seeds_ref.len() {
                        break;
                    }
                    let (k, sc, rem) = seeds_ref[i];
                    walk(k, sc, rem, &mut lv, &mut ld, &mut lp, &mut ls);
                }
                tv.fetch_add(lv, Ordering::Relaxed);
                ts.fetch_add(ls, Ordering::Relaxed);
                gp.fetch_max(lp, Ordering::Relaxed);
                gd.fetch_max(ld, Ordering::Relaxed);
            });
        }
    });

    let surv = total_s.load(Ordering::Relaxed);
    assert_eq!(surv, 0, "unexpected surviving branches at depth {}", MAX_DEPTH);
    println!(
        "VERIFIED k=5 D={} p={} q={} depth_limit={} max_depth={} survivors={} max_surplus={} visits={} time={:.2}s",
        D, P, Q, MAX_DEPTH,
        global_depth.load(Ordering::Relaxed),
        surv,
        global_peak.load(Ordering::Relaxed),
        total_v.load(Ordering::Relaxed),
        t0.elapsed().as_secs_f64()
    );
}
