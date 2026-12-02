// SPDX-License-Identifier: Apache-2.0
//! Independent Safe-Rust (`#![forbid(unsafe_code)]`) Verifier for Compressed Block-Checkpoint D-Flow Certificates.
//! Independently verifies AP3BLK64, AP3B128!, AP4BLK64, AP5BLK64, AP6BLK64 certificates with
//! ZERO unsafe code, ZERO inline assembly, and ZERO shared code with C++20 or Zig.
//!
//! Compile: rustc -O neon4-dossier/rust/verify_dflow_cert.rs -o .tmp/verify_dflow_cert_rs.exe
#![forbid(unsafe_code)]

use std::convert::TryInto;
use std::env;
use std::fs;
use std::process;

fn read_u32(data: &[u8], off: &mut usize) -> u32 {
    let b: [u8; 4] = data[*off..*off + 4].try_into().expect("truncated u32");
    *off += 4;
    u32::from_le_bytes(b)
}

fn read_u64(data: &[u8], off: &mut usize) -> u64 {
    let b: [u8; 8] = data[*off..*off + 8].try_into().expect("truncated u64");
    *off += 8;
    u64::from_le_bytes(b)
}

fn mask64(n: u32) -> u64 {
    if n == 0 { 0 } else if n >= 64 { u64::MAX } else { (1u64 << n) - 1 }
}

fn mask128(n: u32) -> u128 {
    if n == 0 { 0 } else if n >= 128 { u128::MAX } else { (1u128 << n) - 1 }
}

#[derive(Default)]
struct Stats { checked: u64, leaves: u64, max_seen: u32 }

fn walk_k3(
    d: u32, p: u32, q: u32, peak: u32, rows: &[(u64, u64, u32)],
    recent: u64, blocked: u64, score: u32, depth: u32, stats: &mut Stats,
) -> Result<(), String> {
    stats.checked += 1;
    if score > stats.max_seen { stats.max_seen = score; }
    if score > peak { return Err(format!("score {} > peak {}", score, peak)); }
    if depth == 0 {
        stats.leaves += 1;
        let idx = rows.binary_search_by_key(&(recent, blocked), |r| (r.0, r.1))
            .map_err(|_| format!("missing k=3 checkpoint ({}, {})", recent, blocked))?;
        if rows[idx].2 < score {
            return Err(format!("dominance violation: stored {} < leaf {}", rows[idx].2, score));
        }
        return Ok(());
    }
    let rmask = mask64(d + 1);
    let bmask = mask64(d);
    let max_gap = 1 + (score - 1) / p;
    for g in 1..=max_gap {
        if g <= d && ((blocked >> (g - 1)) & 1) != 0 { continue; }
        let nrec = (1u64 | if g <= d { recent << g } else { 0 }) & rmask;
        let mut nblk = if g < d { blocked >> g } else { 0 };
        for h in 1..=d {
            if ((nrec >> h) & 1) != 0 { nblk |= 1u64 << (h - 1); }
        }
        nblk &= bmask;
        walk_k3(d, p, q, peak, rows, nrec, nblk, score + q - p * g, depth - 1, stats)?;
    }
    Ok(())
}

fn walk_k3_wide(
    d: u32, p: u32, q: u32, peak: u32, rows: &[(u128, u128, u32)],
    recent: u128, blocked: u128, score: u32, depth: u32, stats: &mut Stats,
) -> Result<(), String> {
    stats.checked += 1;
    if score > stats.max_seen { stats.max_seen = score; }
    if score > peak { return Err(format!("score {} > peak {}", score, peak)); }
    if depth == 0 {
        stats.leaves += 1;
        let idx = rows.binary_search_by_key(&(recent, blocked), |r| (r.0, r.1))
            .map_err(|_| "missing k=3 wide checkpoint".to_string())?;
        if rows[idx].2 < score {
            return Err(format!("dominance violation: stored {} < leaf {}", rows[idx].2, score));
        }
        return Ok(());
    }
    let rmask = mask128(d + 1);
    let bmask = mask128(d);
    let max_gap = 1 + (score - 1) / p;
    for g in 1..=max_gap {
        if g <= d && ((blocked >> (g - 1)) & 1) != 0 { continue; }
        let nrec = (1u128 | if g <= d { recent << g } else { 0 }) & rmask;
        let nblk = (if g < d { blocked >> g } else { 0 }) | ((nrec >> 1) & bmask);
        walk_k3_wide(d, p, q, peak, rows, nrec, nblk, score + q - p * g, depth - 1, stats)?;
    }
    Ok(())
}

fn walk_k4(
    d: u32, p: u32, q: u32, peak: u32, rows: &[(u64, u32, u32)],
    recent: u64, blocked: u32, score: u32, depth: u32, stats: &mut Stats,
) -> Result<(), String> {
    stats.checked += 1;
    if score > stats.max_seen { stats.max_seen = score; }
    if score > peak { return Err(format!("score {} > peak {}", score, peak)); }
    if depth == 0 {
        stats.leaves += 1;
        let idx = rows.binary_search_by_key(&(recent, blocked), |r| (r.0, r.1))
            .map_err(|_| format!("missing k=4 checkpoint ({}, {})", recent, blocked))?;
        if rows[idx].2 < score {
            return Err(format!("dominance violation: stored {} < leaf {}", rows[idx].2, score));
        }
        return Ok(());
    }
    let rmask = mask64(2 * d);
    let bmask = mask64(d) as u32;
    let max_gap = 1 + (score - 1) / p;
    for g in 1..=max_gap {
        if g <= d && ((blocked >> (g - 1)) & 1) != 0 { continue; }
        let shifted = if g <= 2 * d && g < 64 { recent << g } else { 0 };
        let mut fresh = 0u32;
        for e in 1..=d {
            if ((shifted >> e) & 1) != 0 && ((shifted >> (2 * e)) & 1) != 0 {
                fresh |= 1u32 << (e - 1);
            }
        }
        let old = if g < d { blocked >> g } else { 0 };
        walk_k4(d, p, q, peak, rows, (1u64 | shifted) & rmask, (old | fresh) & bmask, score + q - p * g, depth - 1, stats)?;
    }
    Ok(())
}

fn walk_k56(
    k: u32, d: u32, p: u32, q: u32, peak: u32, rows: &[(u128, u32, u32)],
    recent: u128, blocked: u32, score: u32, depth: u32, stats: &mut Stats,
) -> Result<(), String> {
    stats.checked += 1;
    if score > stats.max_seen { stats.max_seen = score; }
    if score > peak { return Err(format!("score {} > peak {}", score, peak)); }
    if depth == 0 {
        stats.leaves += 1;
        let idx = rows.binary_search_by_key(&(recent, blocked), |r| (r.0, r.1))
            .map_err(|_| "missing k=5/6 checkpoint".to_string())?;
        if rows[idx].2 < score {
            return Err(format!("dominance violation: stored {} < leaf {}", rows[idx].2, score));
        }
        return Ok(());
    }
    let rmask = mask128((k - 2) * d);
    let bmask = mask64(d) as u32;
    let max_gap = 1 + (score - 1) / p;
    for g in 1..=max_gap {
        if g <= d && ((blocked >> (g - 1)) & 1) != 0 { continue; }
        let shifted = if g < (k - 1) * d && g < 128 { recent << g } else { 0 };
        let mut fresh = 0u32;
        for e in 1..=d {
            let hit = if k == 5 {
                ((shifted >> e) & 1) != 0 && ((shifted >> (2 * e)) & 1) != 0 && ((shifted >> (3 * e)) & 1) != 0
            } else {
                ((shifted >> e) & 1) != 0 && ((shifted >> (2 * e)) & 1) != 0
                    && ((shifted >> (3 * e)) & 1) != 0 && ((shifted >> (4 * e)) & 1) != 0
            };
            if hit { fresh |= 1u32 << (e - 1); }
        }
        let old = if g < d { blocked >> g } else { 0 };
        walk_k56(k, d, p, q, peak, rows, (1u128 | shifted) & rmask, (old | fresh) & bmask, score + q - p * g, depth - 1, stats)?;
    }
    Ok(())
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() != 2 {
        eprintln!("Usage: {} <cert_path>", args[0]);
        process::exit(2);
    }
    let data = fs::read(&args[1]).unwrap_or_else(|e| { eprintln!("read error: {}", e); process::exit(1); });
    if data.len() < 36 { eprintln!("truncated header"); process::exit(1); }
    let magic = &data[0..8];
    let mut off = 8usize;
    let d = read_u32(&data, &mut off);
    let p = read_u32(&data, &mut off);
    let q = read_u32(&data, &mut off);
    let first = read_u32(&data, &mut off);
    let block = read_u32(&data, &mut off);
    let peak = read_u32(&data, &mut off);
    let count = read_u32(&data, &mut off) as usize;
    let mut stats = Stats::default();

    let res: Result<u32, String> = match magic {
        b"AP3BLK64" => {
            if data.len() != 36 + count * 20 { Err("bad file length".into()) } else {
                let mut rows: Vec<(u64, u64, u32)> = Vec::with_capacity(count);
                for i in 0..count {
                    let r = (read_u64(&data, &mut off), read_u64(&data, &mut off), read_u32(&data, &mut off));
                    if r.2 == 0 || r.2 > peak { eprintln!("bad row score"); process::exit(1); }
                    if i > 0 && (r.0, r.1) <= (rows[i - 1].0, rows[i - 1].1) { eprintln!("unsorted"); process::exit(1); }
                    rows.push(r);
                }
                walk_k3(d, p, q, peak, &rows, 1, 0, q - p, first, &mut stats)
                    .and_then(|_| { for &r in &rows { walk_k3(d, p, q, peak, &rows, r.0, r.1, r.2, block, &mut stats)?; } Ok(3) })
            }
        }
        b"AP3B128!" => {
            if data.len() != 36 + count * 36 { Err("bad file length".into()) } else {
                let mut rows: Vec<(u128, u128, u32)> = Vec::with_capacity(count);
                for i in 0..count {
                    let r0 = read_u64(&data, &mut off); let r1 = read_u64(&data, &mut off);
                    let b0 = read_u64(&data, &mut off); let b1 = read_u64(&data, &mut off);
                    let sc = read_u32(&data, &mut off);
                    let rec = ((r1 as u128) << 64) | (r0 as u128);
                    let blk = ((b1 as u128) << 64) | (b0 as u128);
                    if sc == 0 || sc > peak { eprintln!("bad row score"); process::exit(1); }
                    if i > 0 && (rec, blk) <= (rows[i - 1].0, rows[i - 1].1) { eprintln!("unsorted"); process::exit(1); }
                    rows.push((rec, blk, sc));
                }
                walk_k3_wide(d, p, q, peak, &rows, 1, 0, q - p, first, &mut stats)
                    .and_then(|_| { for &r in &rows { walk_k3_wide(d, p, q, peak, &rows, r.0, r.1, r.2, block, &mut stats)?; } Ok(3) })
            }
        }
        b"AP4BLK64" => {
            if data.len() != 36 + count * 16 { Err("bad file length".into()) } else {
                let mut rows: Vec<(u64, u32, u32)> = Vec::with_capacity(count);
                for i in 0..count {
                    let r = (read_u64(&data, &mut off), read_u32(&data, &mut off), read_u32(&data, &mut off));
                    if r.2 == 0 || r.2 > peak { eprintln!("bad row score"); process::exit(1); }
                    if i > 0 && (r.0, r.1) <= (rows[i - 1].0, rows[i - 1].1) { eprintln!("unsorted"); process::exit(1); }
                    rows.push(r);
                }
                walk_k4(d, p, q, peak, &rows, 1, 0, q - p, first, &mut stats)
                    .and_then(|_| { for &r in &rows { walk_k4(d, p, q, peak, &rows, r.0, r.1, r.2, block, &mut stats)?; } Ok(4) })
            }
        }
        b"AP5BLK64" | b"AP6BLK64" => {
            let k = if magic == b"AP5BLK64" { 5 } else { 6 };
            if data.len() != 36 + count * 24 { Err("bad file length".into()) } else {
                let mut rows: Vec<(u128, u32, u32)> = Vec::with_capacity(count);
                for i in 0..count {
                    let lo = read_u64(&data, &mut off); let hi = read_u64(&data, &mut off);
                    let blk = read_u32(&data, &mut off); let sc = read_u32(&data, &mut off);
                    let rec = ((hi as u128) << 64) | (lo as u128);
                    if sc == 0 || sc > peak { eprintln!("bad row score"); process::exit(1); }
                    if i > 0 && (rec, blk) <= (rows[i - 1].0, rows[i - 1].1) { eprintln!("unsorted"); process::exit(1); }
                    rows.push((rec, blk, sc));
                }
                walk_k56(k, d, p, q, peak, &rows, 1, 0, q - p, first, &mut stats)
                    .and_then(|_| { for &r in &rows { walk_k56(k, d, p, q, peak, &rows, r.0, r.1, r.2, block, &mut stats)?; } Ok(k) })
            }
        }
        _ => Err("unknown magic".into()),
    };

    match res {
        Ok(k) => println!("RUST_SAFE_VERIFIED_OK k={} D={} frac={}/{} peak={} (max_seen={}) ckpt={} checked={} leaves={}",
                          k, d, p, q, peak, stats.max_seen, count, stats.checked, stats.leaves),
        Err(e) => { eprintln!("RUST_VERIFY_FAILED: {}", e); process::exit(1); }
    }
}
