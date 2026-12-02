// SPDX-License-Identifier: Apache-2.0
// Clean-room independent Rust (#![forbid(unsafe_code)]) verifier for bounded-difference
// upper-bound certificates and periodic Roth-escape witnesses (cross-language verification
// against the C++20 / x86-64 BMI2-SHLD ASM prover in `hpc_cutoff_engine.cpp` and the
// independent Zig 0.17 verifier in `verify_cutoffs.zig`).

#![forbid(unsafe_code)]

use std::collections::{HashMap, VecDeque};
use std::env;
use std::time::Instant;

struct Verifier {
    k: usize,
    win_mask: u128,
    ap_masks: Vec<u128>,
}

impl Verifier {
    fn new(k: usize, d: usize) -> Self {
        let l = (k - 1) * d;
        assert!(l <= 126, "window L={} exceeds u128", l);
        let win_mask: u128 = (1u128 << l) - 1;
        let mut ap_masks = Vec::with_capacity(d);
        for step in 1..=d {
            let mut m: u128 = 0;
            for j in 1..=(k - 1) {
                let pos = j * step - 1;
                m |= 1u128 << pos;
            }
            ap_masks.push(m);
        }
        Self { k, win_mask, ap_masks }
    }

    #[inline]
    fn can_append_one(&self, st: u128) -> bool {
        for &m in &self.ap_masks {
            if (st & m) == m {
                return false;
            }
        }
        true
    }

    fn verify_periodic(&self, word: &str) -> (usize, usize, Option<usize>) {
        let bytes = word.as_bytes();
        let p = bytes.len();
        let ones = bytes.iter().filter(|&&b| b == b'1').count();
        let mut first_ap = None;
        for step in 1..=p {
            let mut hit = false;
            for a in 0..p {
                if (0..self.k).all(|j| bytes[(a + j * step) % p] == b'1') {
                    hit = true;
                    break;
                }
            }
            if hit {
                first_ap = Some(step);
                break;
            }
        }
        (ones, p, first_ap)
    }

    fn minimal_period(word: &str) -> usize {
        let b = word.as_bytes();
        let n = b.len();
        for p in 1..=n {
            if n % p == 0 && (0..n).all(|i| b[i] == b[i % p]) {
                return p;
            }
        }
        n
    }

    fn prove_upper(&self, p: i32, q: i32, max_states: usize) -> Result<(usize, i32, usize, f64), String> {
        let t0 = Instant::now();
        let mut surp: HashMap<u128, (i32, bool)> = HashMap::with_capacity(1 << 18);
        let mut queue: VecDeque<u128> = VecDeque::with_capacity(1 << 16);
        surp.insert(0u128, (0, true));
        queue.push_back(0u128);
        let mut max_s: i32 = 0;

        while let Some(st) = queue.pop_front() {
            let s = {
                let entry = surp.get_mut(&st).unwrap();
                entry.1 = false;
                entry.0
            };
            if s > max_s {
                max_s = s;
            }
            if s - p >= 0 {
                let st0 = (st << 1) & self.win_mask;
                let ns = s - p;
                match surp.get_mut(&st0) {
                    Some((os, inq)) => {
                        if ns > *os {
                            *os = ns;
                            if !*inq {
                                *inq = true;
                                queue.push_back(st0);
                            }
                        }
                    }
                    None => {
                        if surp.len() >= max_states {
                            return Err(format!("STATE_CAP {}", surp.len()));
                        }
                        surp.insert(st0, (ns, true));
                        queue.push_back(st0);
                    }
                }
            }
            if s + q - p >= 0 && self.can_append_one(st) {
                let st1 = ((st << 1) | 1u128) & self.win_mask;
                let ns = s + q - p;
                match surp.get_mut(&st1) {
                    Some((os, inq)) => {
                        if ns > *os {
                            *os = ns;
                            if !*inq {
                                *inq = true;
                                queue.push_back(st1);
                            }
                        }
                    }
                    None => {
                        if surp.len() >= max_states {
                            return Err(format!("STATE_CAP {}", surp.len()));
                        }
                        surp.insert(st1, (ns, true));
                        queue.push_back(st1);
                    }
                }
            }
        }

        // Independent edge-check pass over EVERY state!
        let mut edges: usize = 0;
        for (&st, &(s, _)) in &surp {
            if s - p >= 0 {
                let st0 = (st << 1) & self.win_mask;
                let &(s0, _) = surp.get(&st0).ok_or_else(|| "missing edge 0".to_string())?;
                if s0 < s - p {
                    return Err("violated edge 0".to_string());
                }
                edges += 1;
            }
            if s + q - p >= 0 && self.can_append_one(st) {
                let st1 = ((st << 1) | 1u128) & self.win_mask;
                let &(s1, _) = surp.get(&st1).ok_or_else(|| "missing edge 1".to_string())?;
                if s1 < s + q - p {
                    return Err("violated edge 1".to_string());
                }
                edges += 1;
            }
        }
        Ok((surp.len(), max_s, edges, t0.elapsed().as_secs_f64()))
    }
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() > 1 && args[1] == "--verify-records" {
        println!("=== Clean-Room Safe Rust (#![forbid(unsafe_code)]) Independent Cutoff Audit ===");

        // 1. Periodic Roth-escape witnesses for k=6 D=7 and k=6 D=8
        let v67 = Verifier::new(6, 7);
        let w123 = "110111101101011110111000111110110111011100101101111011110110100111011101101111100011101111010110111101100011111011011111000";
        let (o123, p123, fap123) = v67.verify_periodic(w123);
        let mp123 = Verifier::minimal_period(w123);
        assert_eq!((o123, p123, fap123, mp123), (84, 123, Some(8), 123), "k=6 D=7 P=123 mismatch!");
        println!("  [PASS] k=6 D=7 EXACT period-123 Roth escape: {}/{} = 28/41 ({:.6}), min_period={}, first_ap={}",
                 o123, p123, o123 as f64 / p123 as f64, mp123, fap123.unwrap());

        let w50 = "01111100111110010111110001111101101111100011111010";
        let (o50, p50, fap50) = v67.verify_periodic(w50);
        assert_eq!((o50, p50, fap50), (34, 50, Some(8)), "period-50 witness mismatch!");
        println!("  [PASS] k=6 D=7 period-50 Roth escape:  {}/{} = 17/25 ({:.6}), first_ap={}",
                 o50, p50, o50 as f64 / p50 as f64, fap50.unwrap());

        let w37 = "1110011101101011110101111010110111001";
        let (o37, p37, fap37) = v67.verify_periodic(w37);
        assert_eq!((o37, p37, fap37), (25, 37, Some(8)), "period-37 witness mismatch!");
        println!("  [PASS] k=6 D=7 period-37 Roth escape:  {}/{} ({:.6}), first_ap={}",
                 o37, p37, o37 as f64 / p37 as f64, fap37.unwrap());

        let v68 = Verifier::new(6, 8);
        let w412 = "0011101111010010111001111011110011101111010011111000111011110011101111010011111001011110111001111011100011111001011110111001111011110011101001011110111001111011110011111001001110111001111011110011111001011110101001111011110011111001011110111001101011110011111011001110111001101011110111101011001110111001101111100111101011001110111101001111100111101111001010111101001111100111101111001110111001001111100111101111";
        let (o412, p412, fap412) = v68.verify_periodic(w412);
        let mp412 = Verifier::minimal_period(w412);
        assert_eq!((o412, p412, fap412, mp412), (277, 412, Some(9), 412), "k=6 D=8 P=412 mismatch!");
        println!("  [PASS] k=6 D=8 EXACT period-412 Roth escape: {}/{} ({:.6}), min_period={}, first_ap={}",
                 o412, p412, o412 as f64 / p412 as f64, mp412, fap412.unwrap());

        let w180 = "011111001011110101001111011110011111001011110111001101011110011111001011110111001111011100011111001011110111001111011110011101001011110111001111011110011111001001110111001111011110";
        let (o180, p180, fap180) = v68.verify_periodic(w180);
        assert_eq!((o180, p180, fap180), (121, 180, Some(9)), "k=6 D=8 P=180 mismatch!");
        println!("  [PASS] k=6 D=8 period-180 Roth escape: {}/{} ({:.6}), first_ap={}",
                 o180, p180, o180 as f64 / p180 as f64, fap180.unwrap());

        // 2. Independently re-prove BOTH exact closing upper bounds bit-for-bit against ASM/C++20!
        let upper_cases = [
            (6, 7, 28, 41, 312285, 174, 329224),
            (6, 8, 39, 58, 2230349, 262, 2372626),
            (6, 8, 277, 412, 2288742, 1862, 2435294),
        ];
        for (k, d, p, q, exp_st, exp_ms, exp_ed) in upper_cases {
            let v = Verifier::new(k, d);
            let (st, ms, ed, secs) = v.prove_upper(p, q, 4_000_000).expect("prove failed");
            assert_eq!((st, ms, ed), (exp_st, exp_ms, exp_ed),
                       "MISMATCH against C++/ASM at k={} D={} {}/{}!", k, d, p, q);
            println!("  [EXACT MATCH] k={} D={} {}/{} ({:.6}): states={} max_surplus={} verified_edges={} ({:.3}s)",
                     k, d, p, q, p as f64 / q as f64, st, ms, ed, secs);
        }
        println!("ALL SAFE RUST VERIFICATIONS PASSED 100% BIT-FOR-BIT (beta_6(7)=28/41 & beta_6(8)=277/412 EXACT)!");
        return;
    }

    if args.len() < 5 {
        eprintln!("Usage: verify_cutoffs --verify-records | <k> <D> <p> <q>");
        std::process::exit(2);
    }
    let k: usize = args[1].parse().unwrap();
    let d: usize = args[2].parse().unwrap();
    let p: i32 = args[3].parse().unwrap();
    let q: i32 = args[4].parse().unwrap();
    let v = Verifier::new(k, d);
    match v.prove_upper(p, q, 8_000_000) {
        Ok((st, ms, ed, secs)) => {
            println!("RUST_PROVED k={} D={} {}/{} states={} max_surplus={} verified_edges={} secs={:.3}", k, d, p, q, st, ms, ed, secs);
        }
        Err(e) => {
            println!("RUST_FAILED k={} D={} {}/{}: {}", k, d, p, q, e);
            std::process::exit(1);
        }
    }
}
