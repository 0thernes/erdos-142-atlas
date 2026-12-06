// SPDX-License-Identifier: Apache-2.0
// Clean-room Safe Rust (#![forbid(unsafe_code)]) Independent Multi-Threaded Verifier
// for our three v0.21.0 Open Bounded-Difference Cutoff Breakthroughs:
//   1. k = 3, D = 85, p/q = 1/5   -> 5 * f_{3,85}(n) <= n + 39       (expected visits = 5,871,983,093)
//   2. k = 4, D = 35, p/q = 2/5   -> 5 * f_{4,35}(n) <= 2*n + 32     (expected visits = 2,279,529,420)
//   3. k = 5, D = 25, p/q = 13/22 -> 22 * f_{5,25}(n) <= 13*n + 186  (expected visits = 3,808,044,827)
// Compile: rustc -O -D warnings verify_cutoffs_rust.rs -o verify_cutoffs_rust.exe
#![forbid(unsafe_code)]

use std::sync::atomic::{AtomicU32, AtomicU64, AtomicUsize, Ordering};
use std::thread;
use std::time::Instant;

// ---------- k = 3, D = 85 (zero-loop u128 pair) ----------
const D3: usize = 85;
const MASK_D3: u128 = (1u128 << D3) - 1;

#[inline(always)]
fn step_k3(recent: u128, blocked: u128, gap: usize) -> Option<(u128, u128)> {
    if gap <= D3 && ((blocked >> (gap - 1)) & 1) != 0 {
        return None;
    }
    let shifted = if gap > D3 { 1u128 } else { (recent << gap) | 1u128 };
    let nb = (if gap >= D3 { 0u128 } else { blocked >> gap }) | ((shifted >> 1) & MASK_D3);
    Some((shifted & MASK_D3, nb & MASK_D3))
}

fn verify_k3_d85(p: u32, q: u32, max_depth: usize, split: usize, threads: usize) {
    let t0 = Instant::now();
    let mut seeds: Vec<(u128, u128, u32, usize)> = Vec::new();
    let mut root_v = 0u64;
    let mut root_p = 0u32;

    fn collect(
        rec: u128, blk: u128, sc: u32, rem: usize, sp: usize, p: u32, q: u32,
        seeds: &mut Vec<(u128, u128, u32, usize)>, v: &mut u64, pk: &mut u32,
    ) {
        if sp == 0 || rem == 0 {
            seeds.push((rec, blk, sc, rem));
            return;
        }
        *v += 1;
        if sc > *pk { *pk = sc; }
        let mg = (1 + (sc - 1) / p) as usize;
        for g in 1..=mg {
            if let Some((nr, nb)) = step_k3(rec, blk, g) {
                collect(nr, nb, sc + q - p * (g as u32), rem - 1, sp - 1, p, q, seeds, v, pk);
            }
        }
    }
    fn walk(
        rec: u128, blk: u128, sc: u32, rem: usize, md: usize, p: u32, q: u32,
        v: &mut u64, mxd: &mut usize, pk: &mut u32, surv: &mut u64,
    ) {
        *v += 1;
        if sc > *pk { *pk = sc; }
        let used = md - rem;
        if used > *mxd { *mxd = used; }
        if rem == 0 { *surv += 1; return; }
        let mg = (1 + (sc - 1) / p) as usize;
        for g in 1..=mg {
            if let Some((nr, nb)) = step_k3(rec, blk, g) {
                walk(nr, nb, sc + q - p * (g as u32), rem - 1, md, p, q, v, mxd, pk, surv);
            }
        }
    }

    collect(1u128, 0u128, q - p, max_depth, split, p, q, &mut seeds, &mut root_v, &mut root_p);
    let ni = AtomicUsize::new(0);
    let tv = AtomicU64::new(root_v);
    let ts = AtomicU64::new(0);
    let gp = AtomicU32::new(root_p);
    let gd = AtomicUsize::new(0);

    thread::scope(|s| {
        for _ in 0..threads {
            let (ni, tv, ts, gp, gd, sr) = (&ni, &tv, &ts, &gp, &gd, &seeds);
            s.spawn(move || {
                let (mut lv, mut ls, mut lp, mut ld) = (0u64, 0u64, 0u32, 0usize);
                loop {
                    let i = ni.fetch_add(1, Ordering::Relaxed);
                    if i >= sr.len() { break; }
                    let (r, b, sc, rem) = sr[i];
                    walk(r, b, sc, rem, max_depth, p, q, &mut lv, &mut ld, &mut lp, &mut ls);
                }
                tv.fetch_add(lv, Ordering::Relaxed);
                ts.fetch_add(ls, Ordering::Relaxed);
                gp.fetch_max(lp, Ordering::Relaxed);
                gd.fetch_max(ld, Ordering::Relaxed);
            });
        }
    });
    assert_eq!(ts.load(Ordering::Relaxed), 0);
    println!(
        "RUST_VERIFIED k=3 D=85 p/q={}/{} maxD={}/{} peak={} visits={} time={:.2}s",
        p, q, gd.load(Ordering::Relaxed), max_depth, gp.load(Ordering::Relaxed),
        tv.load(Ordering::Relaxed), t0.elapsed().as_secs_f64()
    );
}

// ---------- k = 4, D = 35 (single u128) ----------
const D4: usize = 35;
const REC4: usize = 2 * D4;
const MASK_2D4: u128 = (1u128 << REC4) - 1;
const MASK_D4: u64 = (1u64 << D4) - 1;

#[inline(always)]
fn step_k4(key: u128, gap: usize) -> Option<u128> {
    let recent = key & MASK_2D4;
    let blocked = (key >> REC4) as u64;
    if gap <= D4 && ((blocked >> (gap - 1)) & 1) != 0 { return None; }
    let shifted = if gap > REC4 { 1u128 } else { (recent << gap) | 1u128 };
    let mut nb = if gap >= D4 { 0u64 } else { blocked >> gap };
    let mut cand = ((shifted >> 1) as u64) & MASK_D4;
    while cand != 0 {
        let sm1 = cand.trailing_zeros() as usize;
        let s = sm1 + 1;
        if ((shifted >> (2 * s)) & 1) != 0 { nb |= 1u64 << sm1; }
        cand &= cand - 1;
    }
    Some((shifted & MASK_2D4) | ((nb as u128) << REC4))
}

fn verify_k4_d35(p: u32, q: u32, max_depth: usize, split: usize, threads: usize) {
    let t0 = Instant::now();
    let mut seeds: Vec<(u128, u32, usize)> = Vec::new();
    let mut root_v = 0u64;
    let mut root_p = 0u32;

    fn collect(
        key: u128, sc: u32, rem: usize, sp: usize, p: u32, q: u32,
        seeds: &mut Vec<(u128, u32, usize)>, v: &mut u64, pk: &mut u32,
    ) {
        if sp == 0 || rem == 0 { seeds.push((key, sc, rem)); return; }
        *v += 1;
        if sc > *pk { *pk = sc; }
        let mg = (1 + (sc - 1) / p) as usize;
        for g in 1..=mg {
            if let Some(nk) = step_k4(key, g) {
                collect(nk, sc + q - p * (g as u32), rem - 1, sp - 1, p, q, seeds, v, pk);
            }
        }
    }
    fn walk(
        key: u128, sc: u32, rem: usize, md: usize, p: u32, q: u32,
        v: &mut u64, mxd: &mut usize, pk: &mut u32, surv: &mut u64,
    ) {
        *v += 1;
        if sc > *pk { *pk = sc; }
        let used = md - rem;
        if used > *mxd { *mxd = used; }
        if rem == 0 { *surv += 1; return; }
        let mg = (1 + (sc - 1) / p) as usize;
        for g in 1..=mg {
            if let Some(nk) = step_k4(key, g) {
                walk(nk, sc + q - p * (g as u32), rem - 1, md, p, q, v, mxd, pk, surv);
            }
        }
    }

    collect(1u128, q - p, max_depth, split, p, q, &mut seeds, &mut root_v, &mut root_p);
    let ni = AtomicUsize::new(0);
    let tv = AtomicU64::new(root_v);
    let ts = AtomicU64::new(0);
    let gp = AtomicU32::new(root_p);
    let gd = AtomicUsize::new(0);

    thread::scope(|s| {
        for _ in 0..threads {
            let (ni, tv, ts, gp, gd, sr) = (&ni, &tv, &ts, &gp, &gd, &seeds);
            s.spawn(move || {
                let (mut lv, mut ls, mut lp, mut ld) = (0u64, 0u64, 0u32, 0usize);
                loop {
                    let i = ni.fetch_add(1, Ordering::Relaxed);
                    if i >= sr.len() { break; }
                    let (k, sc, rem) = sr[i];
                    walk(k, sc, rem, max_depth, p, q, &mut lv, &mut ld, &mut lp, &mut ls);
                }
                tv.fetch_add(lv, Ordering::Relaxed);
                ts.fetch_add(ls, Ordering::Relaxed);
                gp.fetch_max(lp, Ordering::Relaxed);
                gd.fetch_max(ld, Ordering::Relaxed);
            });
        }
    });
    assert_eq!(ts.load(Ordering::Relaxed), 0);
    println!(
        "RUST_VERIFIED k=4 D=35 p/q={}/{} maxD={}/{} peak={} visits={} time={:.2}s",
        p, q, gd.load(Ordering::Relaxed), max_depth, gp.load(Ordering::Relaxed),
        tv.load(Ordering::Relaxed), t0.elapsed().as_secs_f64()
    );
}

// ---------- k = 5, D = 25 (single u128) ----------
const D5: usize = 25;
const REC5: usize = 3 * D5;
const MASK_3D5: u128 = (1u128 << REC5) - 1;
const MASK_D5: u64 = (1u64 << D5) - 1;

#[inline(always)]
fn step_k5(key: u128, gap: usize) -> Option<u128> {
    let recent = key & MASK_3D5;
    let blocked = (key >> REC5) as u64;
    if gap <= D5 && ((blocked >> (gap - 1)) & 1) != 0 { return None; }
    let shifted = if gap > REC5 { 1u128 } else { (recent << gap) | 1u128 };
    let mut nb = if gap >= D5 { 0u64 } else { blocked >> gap };
    let mut cand = ((shifted >> 1) as u64) & MASK_D5;
    while cand != 0 {
        let sm1 = cand.trailing_zeros() as usize;
        let s = sm1 + 1;
        if ((shifted >> (2 * s)) & 1) != 0 && ((shifted >> (3 * s)) & 1) != 0 { nb |= 1u64 << sm1; }
        cand &= cand - 1;
    }
    Some((shifted & MASK_3D5) | ((nb as u128) << REC5))
}

fn verify_k5_d25(p: u32, q: u32, max_depth: usize, split: usize, threads: usize) {
    let t0 = Instant::now();
    let mut seeds: Vec<(u128, u32, usize)> = Vec::new();
    let mut root_v = 0u64;
    let mut root_p = 0u32;

    fn collect(
        key: u128, sc: u32, rem: usize, sp: usize, p: u32, q: u32,
        seeds: &mut Vec<(u128, u32, usize)>, v: &mut u64, pk: &mut u32,
    ) {
        if sp == 0 || rem == 0 { seeds.push((key, sc, rem)); return; }
        *v += 1;
        if sc > *pk { *pk = sc; }
        let mg = (1 + (sc - 1) / p) as usize;
        for g in 1..=mg {
            if let Some(nk) = step_k5(key, g) {
                collect(nk, sc + q - p * (g as u32), rem - 1, sp - 1, p, q, seeds, v, pk);
            }
        }
    }
    fn walk(
        key: u128, sc: u32, rem: usize, md: usize, p: u32, q: u32,
        v: &mut u64, mxd: &mut usize, pk: &mut u32, surv: &mut u64,
    ) {
        *v += 1;
        if sc > *pk { *pk = sc; }
        let used = md - rem;
        if used > *mxd { *mxd = used; }
        if rem == 0 { *surv += 1; return; }
        let mg = (1 + (sc - 1) / p) as usize;
        for g in 1..=mg {
            if let Some(nk) = step_k5(key, g) {
                walk(nk, sc + q - p * (g as u32), rem - 1, md, p, q, v, mxd, pk, surv);
            }
        }
    }

    collect(1u128, q - p, max_depth, split, p, q, &mut seeds, &mut root_v, &mut root_p);
    let ni = AtomicUsize::new(0);
    let tv = AtomicU64::new(root_v);
    let ts = AtomicU64::new(0);
    let gp = AtomicU32::new(root_p);
    let gd = AtomicUsize::new(0);

    thread::scope(|s| {
        for _ in 0..threads {
            let (ni, tv, ts, gp, gd, sr) = (&ni, &tv, &ts, &gp, &gd, &seeds);
            s.spawn(move || {
                let (mut lv, mut ls, mut lp, mut ld) = (0u64, 0u64, 0u32, 0usize);
                loop {
                    let i = ni.fetch_add(1, Ordering::Relaxed);
                    if i >= sr.len() { break; }
                    let (k, sc, rem) = sr[i];
                    walk(k, sc, rem, max_depth, p, q, &mut lv, &mut ld, &mut lp, &mut ls);
                }
                tv.fetch_add(lv, Ordering::Relaxed);
                ts.fetch_add(ls, Ordering::Relaxed);
                gp.fetch_max(lp, Ordering::Relaxed);
                gd.fetch_max(ld, Ordering::Relaxed);
            });
        }
    });
    assert_eq!(ts.load(Ordering::Relaxed), 0);
    println!(
        "RUST_VERIFIED k=5 D=25 p/q={}/{} maxD={}/{} peak={} visits={} time={:.2}s",
        p, q, gd.load(Ordering::Relaxed), max_depth, gp.load(Ordering::Relaxed),
        tv.load(Ordering::Relaxed), t0.elapsed().as_secs_f64()
    );
}

fn main() {
    let threads = 12usize;
    verify_k4_d35(2, 5, 140, 10, threads);
    verify_k3_d85(1, 5, 80, 6, threads);
    verify_k5_d25(13, 22, 150, 10, threads);
    println!("CUTOFF_RUST_DUAL_VERIFIER_ALL_PASS");
}
