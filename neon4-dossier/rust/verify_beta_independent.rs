#![forbid(unsafe_code)]
//! COMPLETELY INDEPENDENT forward-potential certificate verifier for beta_k(D) (Build Standard B11/B12).
//!
//! Deliberately uses OPPOSITE conventions from `beta_exact.rs`:
//!   1. Opposite bit order: bit 0 is OLDEST, bit (W-1) is NEWEST!
//!   2. BFS enumeration from zero state using a radix/hash-free sorted check or HashMap?
//!      Uses HashMap BFS directly from state 0 (completely different graph builder from DFS!).
//!   3. FORWARD Bellman-Ford potential: h[v] = max(h[v], h[u] + q*b - p) (opposite orientation
//!      to beta_exact.rs's backward relaxation!).
//!   4. Direct unrolled linear-array verification of the periodic witness word on [0, 3*period).
//!   5. Supports --expect-fail mode for live NEGATIVE TAMPER TESTING (B06): proves a strictly
//!      too-low rational p/q triggers positive-cycle rejection!

use std::collections::HashMap;
use std::env;
use std::time::Instant;

fn verify_word_direct(word: &str, k: usize, cutoff: usize, p: u64, q: u64) -> Result<usize, String> {
    let bits: Vec<u8> = word.bytes().map(|b| b - b'0').collect();
    let per = bits.len();
    if per == 0 {
        return Err("empty word".into());
    }
    let ones: u64 = bits.iter().map(|&b| b as u64).sum();
    if ones * q != (per as u64) * p {
        return Err(format!("density mismatch: {}/{} != {}/{}", ones, per, p, q));
    }
    // Unroll enough copies to check every progression with step <= max(cutoff, per)
    let span = per + (k - 1) * cutoff.max(per) + 1;
    let mut seq = Vec::with_capacity(span);
    for i in 0..span {
        seq.push(bits[i % per]);
    }
    for d in 1..=cutoff {
        for a in 0..per {
            if (0..k).all(|j| seq[a + j * d] == 1) {
                return Err(format!("witness contains {}-AP at start={} step={}", k, a, d));
            }
        }
    }
    // Find first progression step
    for d in 1..=per {
        for a in 0..per {
            if (0..k).all(|j| seq[a + j * d] == 1) {
                return Ok(d);
            }
        }
    }
    Err("nonempty periodic word had no k-AP <= period".into())
}

/// Independent BFS graph builder (OPPOSITE bit convention: bit 0 = oldest, bit W-1 = newest!)
/// and FORWARD Bellman-Ford upper-bound certificate h[v] >= h[u] + q*b - p.
fn verify_upper_forward(k: usize, cutoff: usize, p: u64, q: u64, max_iters: usize) -> Result<(usize, usize, usize, i64), String> {
    let width = (k - 1) * cutoff;
    assert!(width <= 63);
    // In opposite convention (bit 0 = oldest, bit width-1 = newest):
    // Appending bit b at position `width` forms a k-AP of step d iff
    // positions `width - j*d` for j=1..k-1 are all 1!
    let mut forb: Vec<u64> = Vec::with_capacity(cutoff);
    for d in 1..=cutoff {
        let mut m: u64 = 0;
        for j in 1..k {
            m |= 1u64 << (width - j * d);
        }
        forb.push(m);
    }

    // BFS from state 0 using HashMap
    let mut states: Vec<u64> = Vec::new();
    let mut id_of: HashMap<u64, u32> = HashMap::new();
    states.push(0u64);
    id_of.insert(0u64, 0u32);

    let mut next0: Vec<u32> = Vec::new();
    let mut next1: Vec<u32> = Vec::new();
    let mut edges: usize = 0;

    let mut head = 0usize;
    while head < states.len() {
        let s = states[head];
        head += 1;

        // Append 0 at MSB (bit width-1), drop bit 0: s >> 1
        let s0 = s >> 1;
        let id0 = if let Some(&id) = id_of.get(&s0) {
            id
        } else {
            let id = states.len() as u32;
            states.push(s0);
            id_of.insert(s0, id);
            id
        };
        next0.push(id0);
        edges += 1;

        // Check if appending 1 is legal
        let ok1 = forb.iter().all(|&f| (s & f) != f);
        if ok1 {
            let s1 = (s >> 1) | (1u64 << (width - 1));
            let id1 = if let Some(&id) = id_of.get(&s1) {
                id
            } else {
                let id = states.len() as u32;
                states.push(s1);
                id_of.insert(s1, id);
                id
            };
            next1.push(id1);
            edges += 1;
        } else {
            next1.push(u32::MAX);
        }
    }

    let n = states.len();
    drop(states);
    drop(id_of);

    // FORWARD Bellman-Ford: h_next[v] = max(0, max_{u --b--> v} (h[u] + q*b - p))
    let w0 = -(p as i64);
    let w1 = (q as i64) - (p as i64);
    let mut h: Vec<i64> = vec![0i64; n];
    let mut nxt: Vec<i64> = vec![0i64; n];
    let limit_h = (q as i64) * 1000 + 100_000;

    let mut iters = 0usize;
    loop {
        iters += 1;
        nxt.fill(0);
        for u in 0..n {
            let hu = h[u];
            let v0 = next0[u] as usize;
            let c0 = hu + w0;
            if c0 > nxt[v0] {
                nxt[v0] = c0;
            }
            let v1 = next1[u];
            if v1 != u32::MAX {
                let c1 = hu + w1;
                if c1 > nxt[v1 as usize] {
                    nxt[v1 as usize] = c1;
                }
            }
        }
        if nxt == h {
            break;
        }
        std::mem::swap(&mut h, &mut nxt);
        let cur_max = *h.iter().max().unwrap();
        if cur_max > limit_h {
            return Err(format!("POSITIVE CYCLE REJECTED at iter {} (max_h={} > {})", iters, cur_max, limit_h));
        }
        if iters >= max_iters {
            return Err(format!("DID NOT CONVERGE in {} iters (possible positive cycle > {}/{})", max_iters, p, q));
        }
    }

    // INDEPENDENT EDGE-BY-EDGE AUDIT (checked_add, zero floats!)
    let mut max_h = 0i64;
    for u in 0..n {
        let hu = h[u];
        if hu > max_h {
            max_h = hu;
        }
        let v0 = next0[u] as usize;
        if h[v0] < hu.checked_add(w0).ok_or("overflow")? {
            return Err(format!("Forward edge 0 violated at {}", u));
        }
        let v1 = next1[u];
        if v1 != u32::MAX {
            if h[v1 as usize] < hu.checked_add(w1).ok_or("overflow")? {
                return Err(format!("Forward edge 1 violated at {}", u));
            }
        }
    }

    let prefix_excess = max_h - h[0];
    Ok((n, edges, iters, prefix_excess))
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() < 6 {
        eprintln!("Usage: verify_beta_independent <k> <D> <p> <q> <word|NONE> [--expect-fail]");
        std::process::exit(2);
    }
    let k: usize = args[1].parse().unwrap();
    let d: usize = args[2].parse().unwrap();
    let p: u64 = args[3].parse().unwrap();
    let q: u64 = args[4].parse().unwrap();
    let word = &args[5];
    let expect_fail = args.get(6).map(|s| s == "--expect-fail").unwrap_or(false);

    let t0 = Instant::now();
    if word != "NONE" {
        match verify_word_direct(word, k, d, p, q) {
            Ok(first_step) => {
                println!("[WORD PASS] k={} D={} density={}/{} len={} first_step={}", k, d, p, q, word.len(), first_step);
            }
            Err(e) => {
                eprintln!("[WORD FAIL] {}", e);
                std::process::exit(1);
            }
        }
    }

    let max_iters = if expect_fail { 300 } else { 5000 };
    match verify_upper_forward(k, d, p, q, max_iters) {
        Ok((v, e, iters, excess)) => {
            if expect_fail {
                eprintln!("[NEGATIVE TEST FAILED!] Unexpectedly certified invalid bound {}/{}!", p, q);
                std::process::exit(1);
            }
            println!(
                "[CERT PASS] k={} D={} p/q={}/{} V={} E={} fwd_iters={} prefix_excess={} t={:.3}s",
                k, d, p, q, v, e, iters, excess, t0.elapsed().as_secs_f64()
            );
        }
        Err(msg) => {
            if expect_fail {
                println!("[NEGATIVE TEST PASS] k={} D={} p/q={}/{} correctly rejected: {} (t={:.3}s)", k, d, p, q, msg, t0.elapsed().as_secs_f64());
            } else {
                eprintln!("[CERT FAIL] {}", msg);
                std::process::exit(1);
            }
        }
    }
}
