// SPDX-License-Identifier: Apache-2.0
// Independent Safe Rust 1.94.1 (#![forbid(unsafe_code)], zero external crates)
// cross-verifier for the World-First k = 7 Bounded-Difference Density Ladder beta_7(1..48).

#![forbid(unsafe_code)]

use std::collections::VecDeque;

#[inline]
fn hash_u128(x: u128) -> u64 {
    let lo = x as u64;
    let hi = (x >> 64) as u64;
    let mut h = lo ^ hi.wrapping_mul(0x9e3779b97f4a7c15);
    h ^= h >> 30;
    h = h.wrapping_mul(0xbf58476d1ce4e5b9);
    h ^= h >> 27;
    h = h.wrapping_mul(0x94d049bb133111eb);
    h ^ (h >> 31)
}

struct ProofResult {
    proved: bool,
    reason: &'static str,
    states: usize,
    visits: u64,
    max_surplus: i32,
    verified_edges: u64,
}

fn solve_k7(d_cut: u32, p: i32, q: i32, cap_bits: u32, visit_cap: u64, surplus_cap: i32) -> ProofResult {
    let rec_bits: u32 = 5 * d_cut;
    let rec_store: u32 = rec_bits - 1;
    let key_bits: u32 = rec_store + d_cut;
    assert!(key_bits <= 108);

    let rec_mask: u128 = (1u128 << rec_bits) - 1;
    let blk_mask: u64 = (1u64 << d_cut) - 1;
    let key_mask: u128 = (1u128 << key_bits) - 1;
    let best_shift: u32 = 108;
    let state_shift: u32 = 126;
    let best_mask: u128 = (1u128 << 18) - 1;

    let cap: usize = 1usize << cap_bits;
    let mask: usize = cap - 1;
    let max_states: usize = (cap * 72) / 100;

    let mut table: Vec<u128> = vec![0u128; cap];
    let mut queue: VecDeque<usize> = VecDeque::with_capacity(1 << 16);

    let pack_key = |rec: u128, blk: u64| -> u128 { (rec >> 1) | ((blk as u128) << rec_store) };
    let pack_slot = |key: u128, best: i32, st: u8| -> u128 {
        key | ((best as u128) << best_shift) | ((st as u128) << state_shift)
    };
    let step = |rec: u128, blk: u64, gap: u32| -> (u128, u64) {
        let mut next_blk: u64 = if gap >= d_cut { 0 } else { blk >> gap };
        if gap <= d_cut {
            let max_a = d_cut - gap;
            let cand_mask: u64 = if max_a >= 63 { !0u64 } else { (1u64 << (max_a + 1)) - 1 };
            let mut cand: u64 = (rec as u64) & cand_mask;
            while cand != 0 {
                let a = cand.trailing_zeros();
                cand &= cand - 1;
                let e = a + gap;
                if ((rec >> (2 * a + gap)) & 1) != 0
                    && ((rec >> (3 * a + 2 * gap)) & 1) != 0
                    && ((rec >> (4 * a + 3 * gap)) & 1) != 0
                    && ((rec >> (5 * a + 4 * gap)) & 1) != 0
                {
                    next_blk |= 1u64 << (e - 1);
                }
            }
        }
        let next_rec: u128 = if gap >= rec_bits { 1 } else { ((rec << gap) | 1) & rec_mask };
        (next_rec, next_blk & blk_mask)
    };

    let init_key = pack_key(1, 0);
    let init_sc = q - p;
    let mut max_s = init_sc;
    let mut states: usize = 1;
    {
        let mut idx = (hash_u128(init_key) as usize) & mask;
        while (table[idx] >> state_shift) != 0 { idx = (idx + 1) & mask; }
        table[idx] = pack_slot(init_key, init_sc, 2);
        queue.push_back(idx);
    }

    let mut visits: u64 = 0;
    let mut proved = true;
    let mut reason: &'static str = "PROVED";

    while let Some(idx) = queue.pop_front() {
        let word = table[idx];
        let key = word & key_mask;
        let surplus = ((word >> best_shift) & best_mask) as i32;
        table[idx] = pack_slot(key, surplus, 1);
        visits += 1;
        if visits > visit_cap { proved = false; reason = "VISIT_CAP"; break; }
        if surplus > surplus_cap { proved = false; reason = "SURPLUS_CAP"; break; }

        let rec = ((key & ((1u128 << rec_store) - 1)) << 1) | 1;
        let blk = (key >> rec_store) as u64;
        let max_gap = (1 + (surplus - 1) / p) as u32;

        for gap in 1..=max_gap {
            if gap <= d_cut && ((blk >> (gap - 1)) & 1) != 0 { continue; }
            let sc = surplus + q - p * (gap as i32);
            if sc <= 0 { continue; }
            let (nrec, nblk) = step(rec, blk, gap);
            let nkey = pack_key(nrec, nblk);
            let mut nidx = (hash_u128(nkey) as usize) & mask;
            loop {
                let nw = table[nidx];
                let nst = (nw >> state_shift) as u8;
                if nst == 0 {
                    if states >= max_states { proved = false; reason = "STATE_CAP"; break; }
                    table[nidx] = pack_slot(nkey, sc, 2);
                    states += 1;
                    if sc > max_s { max_s = sc; }
                    queue.push_back(nidx);
                    break;
                }
                if (nw & key_mask) == nkey {
                    let old_best = ((nw >> best_shift) & best_mask) as i32;
                    if sc > old_best {
                        if sc > max_s { max_s = sc; }
                        table[nidx] = pack_slot(nkey, sc, 2);
                        if nst == 1 { queue.push_back(nidx); }
                    }
                    break;
                }
                nidx = (nidx + 1) & mask;
            }
            if !proved { break; }
        }
        if !proved { break; }
    }

    let mut edges: u64 = 0;
    if proved {
        for &word in &table {
            if (word >> state_shift) == 0 { continue; }
            let key = word & key_mask;
            let surplus = ((word >> best_shift) & best_mask) as i32;
            assert!(surplus <= max_s);
            let rec = ((key & ((1u128 << rec_store) - 1)) << 1) | 1;
            let blk = (key >> rec_store) as u64;
            let max_gap = (1 + (surplus - 1) / p) as u32;
            for gap in 1..=max_gap {
                if gap <= d_cut && ((blk >> (gap - 1)) & 1) != 0 { continue; }
                let sc = surplus + q - p * (gap as i32);
                if sc <= 0 { continue; }
                let (nrec, nblk) = step(rec, blk, gap);
                let nkey = pack_key(nrec, nblk);
                let mut nidx = (hash_u128(nkey) as usize) & mask;
                while (table[nidx] >> state_shift) != 0 && (table[nidx] & key_mask) != nkey {
                    nidx = (nidx + 1) & mask;
                }
                assert!((table[nidx] >> state_shift) != 0, "Missing edge");
                let nb = ((table[nidx] >> best_shift) & best_mask) as i32;
                assert!(nb >= sc, "Potential violated");
                edges += 1;
            }
        }
    }

    println!("RUST_K7 D={} {}/{} ({:.7}): {} states={} visits={} max_surplus={} verified_edges={}",
        d_cut, p, q, (p as f64) / (q as f64), reason, states, visits, max_s, edges);
    ProofResult { proved, reason, states, visits, max_surplus: max_s, verified_edges: edges }
}

fn check_witness(d_cut: usize, word: &str) -> (bool, usize, usize, usize) {
    let b = word.as_bytes();
    let p = b.len();
    let ones = b.iter().filter(|&&c| c == b'1').count();
    let mut valid = true;
    'outer: for d in 1..=d_cut {
        for r in 0..p {
            if (0..7).all(|j| b[(r + j * d) % p] == b'1') { valid = false; break 'outer; }
        }
    }
    let mut first_ap = 0;
    'outer2: for d in 1..=p {
        for r in 0..p {
            if (0..7).all(|j| b[(r + j * d) % p] == b'1') { first_ap = d; break 'outer2; }
        }
    }
    (valid, ones, p, first_ap)
}

fn main() {
    let w7 = "1111110";
    let w49_spike = "1111101001101110111111011111100111110101111011110";
    let w49_tamper = "1111111001101110111111011111100111110101111011110";
    let w49_cantor = "1111110111111011111101111110111111011111100000000";

    let c1 = check_witness(6, w7);
    let c2 = check_witness(7, w49_spike);
    let c3 = check_witness(7, w49_tamper);
    let c4 = check_witness(48, w49_cantor);
    println!("WITNESS_K7_D6: valid={} {}/{} first_ap={}", c1.0, c1.1, c1.2, c1.3);
    println!("WITNESS_K7_D7_SPIKE: valid={} {}/{} first_ap={}", c2.0, c2.1, c2.2, c2.3);
    println!("TAMPER_K7_D7_BIT5: valid={} {}/{} first_ap={}", c3.0, c3.1, c3.2, c3.3);
    println!("WITNESS_K7_D48_CANTOR: valid={} {}/{} first_ap={}", c4.0, c4.1, c4.2, c4.3);
    assert!(c1 == (true, 6, 7, 7) && c2 == (true, 37, 49, 8) && !c3.0 && c4 == (true, 36, 49, 49));

    let r6 = solve_k7(6, 6, 7, 16, 100_000, 500);
    assert!(r6.proved && r6.states == 6 && r6.visits == 6 && r6.max_surplus == 6 && r6.verified_edges == 5);
    let r7 = solve_k7(7, 37, 49, 20, 2_000_000, 500);
    assert!(r7.proved && r7.states == 120_875 && r7.visits == 127_080 && r7.max_surplus == 247 && r7.verified_edges == 125_631);
    let r7_neg = solve_k7(7, 36, 49, 20, 2_000_000, 400);
    assert!(!r7_neg.proved && r7_neg.reason != "PROVED");
    let r8 = solve_k7(8, 31, 42, 25, 50_000_000, 500);
    assert!(r8.proved && r8.states == 21_382_876 && r8.visits == 34_182_867 && r8.max_surplus == 241 && r8.verified_edges == 25_168_805);
    let r9 = solve_k7(9, 36, 49, 24, 20_000_000, 500);
    assert!(r9.proved && r9.states == 5_243_761 && r9.visits == 7_215_653 && r9.max_surplus == 288 && r9.verified_edges == 5_689_173);
    let r9_neg = solve_k7(9, 5, 7, 22, 5_000_000, 100);
    assert!(!r9_neg.proved && r9_neg.reason != "PROVED");

    let tot = r6.verified_edges + r7.verified_edges + r8.verified_edges + r9.verified_edges;
    assert_eq!(tot, 30_983_614);
    println!("RUST_K7_ALL_PASS total_verified_edges={}", tot);
}
