// SPDX-License-Identifier: Apache-2.0
// Independent Safe Rust 1.94.1 cross-verifier for the bounded-difference D-flow frontier.
//
// Zero unsafe code (#![forbid(unsafe_code)]), zero external crates, completely independent
// implementation from `dflow_packed16.zig`:
//   - Independent SplitMix64 hashing and linear-probing 128-bit slot table.
//   - Independently re-verifies all periodic lower-bound witnesses, exact `first_ap` Roth-escape
//     margins, adversarial negative tamper controls, AND exact compressed potential closures:
//       * beta_6(7)  = 28/41   (100,139 states, max_surplus=174, P=123 witness)
//       * beta_6(8)  = 277/412 (691,626 states, max_surplus=1862, P=412 witness)
//       * beta_6(9)  = 75/112  (708,137 states, max_surplus=514, P=112 witness)
//       * beta_6(10) = 17/26   (25,877,634 states, max_surplus=131, P=26 witness)
//       * beta_6(11) in [13/20, 15/23] (14,417,469 states, max_surplus=119, P=60 witness)
//       * Five25:   beta_5(25) <= 14/23 (36,960,473 states, max_surplus=156; independent compressed-DP check alongside sharper Lean Cutoff5_25 <= 3/5)
//       * Triple52: beta_3(52) <= 2/9   (42,843,103 states, max_surplus=62;  independent compressed-DP check alongside sharper Lean Cutoff52Plateau = 14/65)
//
// Compile: rustc -O -C target-cpu=native verify_dflow.rs -o verify_dflow.exe
// Run:     ./verify_dflow.exe          (full bit-for-bit cross-verification)
//          ./verify_dflow.exe --fast   (witnesses + exact k=6 D=7..9 + negative controls)

#![forbid(unsafe_code)]

use std::env;

#[inline]
fn hash_u128(x: u128) -> usize {
    let lo = x as u64;
    let hi = (x >> 64) as u64;
    let mut h = lo.wrapping_add(hi.wrapping_mul(0x517cc1b727220a95));
    h ^= h >> 33;
    h = h.wrapping_mul(0xff51afd7ed558ccd);
    h ^= h >> 33;
    h = h.wrapping_mul(0xc4ceb9fe1a85ec53);
    (h ^ (h >> 33)) as usize
}

#[derive(Debug)]
struct ProofStats {
    proved: bool,
    reason: &'static str,
    states: usize,
    visits: u64,
    max_surplus: i32,
    verified_edges: u64,
}

#[inline]
fn step_state(k: u32, d: u32, rec_bits: u32, rec_mask: u128, blk_mask: u64, rec: u128, blk: u64, gap: u32) -> (u128, u64) {
    let mut next_blk: u64 = if gap >= d { 0 } else { blk >> gap };
    if gap <= d {
        if k == 3 {
            let shifted = ((rec as u64).wrapping_shl(gap - 1)) & blk_mask;
            next_blk |= shifted;
        } else {
            let max_a = d - gap;
            let cand_mask = if max_a >= 63 { !0u64 } else { (1u64 << (max_a + 1)) - 1 };
            let mut cand = (rec as u64) & cand_mask;
            while cand != 0 {
                let a = cand.trailing_zeros();
                cand &= cand - 1;
                let e = a + gap;
                let mut ok = true;
                for m in 2..(k - 1) {
                    let idx = m * a + (m - 1) * gap;
                    if ((rec >> idx) & 1) == 0 {
                        ok = false;
                        break;
                    }
                }
                if ok {
                    next_blk |= 1u64 << (e - 1);
                }
            }
        }
    }
    let next_rec: u128 = if gap >= rec_bits {
        1u128
    } else {
        ((rec << gap) | 1u128) & rec_mask
    };
    (next_rec, next_blk & blk_mask)
}

fn verify_upper(
    k: u32,
    d: u32,
    p: i32,
    q: i32,
    cap_bits: u32,
    visit_cap: u64,
    surplus_cap: i32,
) -> ProofStats {
    let rec_bits = (k - 2) * d;
    let rec_store = rec_bits - 1;
    let key_bits = rec_store + d;
    assert!(key_bits <= 108, "key_bits={} exceeds 108", key_bits);

    let rec_mask: u128 = (1u128 << rec_bits) - 1;
    let rec_store_mask: u128 = (1u128 << rec_store) - 1;
    let blk_mask: u64 = (1u64 << d) - 1;
    let key_mask: u128 = (1u128 << key_bits) - 1;
    let best_shift: u32 = 108;
    let state_shift: u32 = 126;
    let best_mask: u128 = (1u128 << 18) - 1;

    let cap: usize = 1usize << cap_bits;
    let mask = cap - 1;
    let max_states = (cap * 72) / 100;

    let mut table: Vec<u128> = vec![0u128; cap];
    let mut queue: Vec<u32> = vec![0u32; cap];
    let mut qh: usize = 0;
    let mut qt: usize = 0;

    let pack_key = |rec: u128, blk: u64| -> u128 { (rec >> 1) | ((blk as u128) << rec_store) };
    let pack_slot = |key: u128, best: i32, st: u128| -> u128 {
        key | ((best as u128) << best_shift) | (st << state_shift)
    };

    let init_key = pack_key(1, 0);
    let init_sc = q - p;
    let mut max_s = init_sc;
    let mut states: usize = 1;
    {
        let mut idx = hash_u128(init_key) & mask;
        while (table[idx] >> state_shift) != 0 {
            idx = (idx + 1) & mask;
        }
        table[idx] = pack_slot(init_key, init_sc, 2);
        queue[qt] = idx as u32;
        qt = (qt + 1) & mask;
    }

    let mut visits: u64 = 0;
    let mut proved = true;
    let mut reason: &'static str = "PROVED";

    while qh != qt {
        let idx = queue[qh] as usize;
        qh = (qh + 1) & mask;
        let word = table[idx];
        let key = word & key_mask;
        let surplus = ((word >> best_shift) & best_mask) as i32;
        table[idx] = pack_slot(key, surplus, 1);
        visits += 1;

        if visits > visit_cap {
            proved = false;
            reason = "VISIT_CAP";
            break;
        }
        if surplus > surplus_cap {
            proved = false;
            reason = "SURPLUS_CAP";
            break;
        }

        let rec = ((key & rec_store_mask) << 1) | 1u128;
        let blk = (key >> rec_store) as u64;
        let max_gap = (1 + (surplus - 1) / p) as u32;

        for gap in 1..=max_gap {
            if gap <= d && (((blk >> (gap - 1)) & 1) != 0) {
                continue;
            }
            let sc = surplus + q - p * (gap as i32);
            if sc <= 0 {
                continue;
            }
            let (nrec, nblk) = step_state(k, d, rec_bits, rec_mask, blk_mask, rec, blk, gap);
            let nkey = pack_key(nrec, nblk);
            let mut nidx = hash_u128(nkey) & mask;
            loop {
                let nw = table[nidx];
                let nst = nw >> state_shift;
                if nst == 0 {
                    if states >= max_states {
                        proved = false;
                        reason = "STATE_CAP";
                        break;
                    }
                    table[nidx] = pack_slot(nkey, sc, 2);
                    states += 1;
                    if sc > max_s {
                        max_s = sc;
                    }
                    queue[qt] = nidx as u32;
                    qt = (qt + 1) & mask;
                    break;
                }
                if (nw & key_mask) == nkey {
                    let old_best = ((nw >> best_shift) & best_mask) as i32;
                    if sc > old_best {
                        if sc > max_s {
                            max_s = sc;
                        }
                        table[nidx] = pack_slot(nkey, sc, 2);
                        if nst == 1 {
                            queue[qt] = nidx as u32;
                            qt = (qt + 1) & mask;
                        }
                    }
                    break;
                }
                nidx = (nidx + 1) & mask;
            }
            if !proved {
                break;
            }
        }
        if !proved {
            break;
        }
    }

    let mut verified_edges: u64 = 0;
    if proved {
        for &word in &table {
            if (word >> state_shift) == 0 {
                continue;
            }
            let key = word & key_mask;
            let surplus = ((word >> best_shift) & best_mask) as i32;
            assert!(surplus <= max_s, "max_surplus invariant violated");
            let rec = ((key & rec_store_mask) << 1) | 1u128;
            let blk = (key >> rec_store) as u64;
            let max_gap = (1 + (surplus - 1) / p) as u32;
            for gap in 1..=max_gap {
                if gap <= d && (((blk >> (gap - 1)) & 1) != 0) {
                    continue;
                }
                let sc = surplus + q - p * (gap as i32);
                if sc <= 0 {
                    continue;
                }
                let (nrec, nblk) = step_state(k, d, rec_bits, rec_mask, blk_mask, rec, blk, gap);
                let nkey = pack_key(nrec, nblk);
                let mut nidx = hash_u128(nkey) & mask;
                while (table[nidx] >> state_shift) != 0 && (table[nidx] & key_mask) != nkey {
                    nidx = (nidx + 1) & mask;
                }
                assert!((table[nidx] >> state_shift) != 0, "missing closed state!");
                let nb = ((table[nidx] >> best_shift) & best_mask) as i32;
                assert!(nb >= sc, "potential closure inequality failed!");
                verified_edges += 1;
            }
        }
    }

    println!(
        "RUST_VERIFIED k={} D={} {}/{} ({:.7}): {} states={} visits={} max_surplus={} verified_edges={}",
        k, d, p, q, (p as f64) / (q as f64), reason, states, visits, max_s, verified_edges
    );
    ProofStats { proved, reason, states, visits, max_surplus: max_s, verified_edges }
}

fn check_witness(k: usize, d: usize, word: &str) -> (bool, usize, usize, usize) {
    let b = word.as_bytes();
    let per = b.len();
    let ones = b.iter().filter(|&&c| c == b'1').count();
    assert!(b.iter().all(|&c| c == b'0' || c == b'1'), "non-binary char");
    let mut first_ap = per;
    for step in 1..=per {
        let mut hit = false;
        for start in 0..per {
            if (0..k).all(|j| b[(start + j * step) % per] == b'1') {
                hit = true;
                break;
            }
        }
        if hit {
            first_ap = step;
            break;
        }
    }
    (first_ap > d, ones, per, first_ap)
}

fn assert_match(tag: &str, st: &ProofStats, exp_states: usize, exp_surplus: i32, exp_edges: u64) {
    assert!(st.proved, "{}: expected PROVED, got {}", tag, st.reason);
    assert!(st.visits >= st.states as u64, "{}: visits < states", tag);
    assert_eq!(st.states, exp_states, "{}: state count mismatch vs Zig", tag);
    assert_eq!(st.max_surplus, exp_surplus, "{}: max_surplus mismatch vs Zig", tag);
    assert_eq!(st.verified_edges, exp_edges, "{}: verified_edges mismatch vs Zig", tag);
}

fn main() {
    let fast = env::args().any(|a| a == "--fast");

    println!("=== 1. SAFE-RUST WITNESS & ROTH-ESCAPE VERIFICATION ===");
    let cases = [
        ("k6_D7",  6usize,  7usize, 84usize, 123usize,  8usize, "110101111011100011111011011101110010110111101111011010011101110110111110001110111101011011110110001111101101111100011011110"),
        ("k6_D8",  6,       8,     277,      412,       9,      "1111011110011101111010010111001111011110011101111010011111000111011110011101111010011111001011110111001111011100011111001011110111001111011110011101001011110111001111011110011111001001110111001111011110011111001011110101001111011110011111001011110111001101011110011111011001110111001101011110111101011001110111001101111100111101011001110111101001111100111101111001010111101001111100111101111001110111001001111100"),
        ("k6_D9",  6,       9,      75,      112,      10,      "1111010110011101111010011111001011110111001101011110011111011001110111001101011110111101011001110111001101111100"),
        ("k6_D10", 6,      10,      17,       26,      11,      "01011011111000101110111101"),
        ("k6_D11", 6,      11,      39,       60,      12,      "101111100001111011011010111001111011110001101101111100011101"),
        ("k5_D25", 5,      25,      15,       27,      27,      "111101111011110101000000010"),
        ("k3_D52", 3,      52,      14,       65,      65,      "11000001100000000110011000000001100000110000000000010100000000000"),
    ];
    for (name, k, d, e_ones, e_per, e_fap, w) in cases {
        let (ok, ones, per, fap) = check_witness(k, d, w);
        assert!(ok && ones == e_ones && per == e_per && fap == e_fap,
            "{}: witness mismatch ({}, {}/{}, fap={})", name, ok, ones, per, fap);
        println!("  WITNESS {} PASS: {}/{} = {:.7}, first_ap={} (strictly > D={})", name, ones, per, (ones as f64)/(per as f64), fap, d);
    }

    // Negative tamper control on witnesses: flipping bit 4 of w_k6_d7 ('0' -> '1') creates a 6-AP of step <= 7!
    {
        let mut tampered = cases[0].6.as_bytes().to_vec();
        tampered[4] = b'1';
        let (ok, _, _, fap) = check_witness(6, 7, std::str::from_utf8(&tampered).unwrap());
        assert!(!ok, "tampered witness should have failed!");
        println!("  TAMPER_WITNESS_REJECTED PASS: flipped bit 4 of k6_D7 gave first_ap={}", fap);
    }

    // Adversarial negative potential controls (ratios strictly below exact values MUST fail)
    println!("\n=== 2. ADVERSARIAL NEGATIVE POTENTIAL CONTROLS ===");
    let n7 = verify_upper(6, 7, 27, 40, 20, 2_000_000, 1500);
    assert!(!n7.proved, "27/40 < 28/41 MUST NOT prove!");
    let n8 = verify_upper(6, 8, 121, 180, 22, 4_000_000, 4000);
    assert!(!n8.proved, "121/180 < 277/412 MUST NOT prove!");
    let n9 = verify_upper(6, 9, 2, 3, 20, 2_000_000, 1500);
    assert!(!n9.proved, "2/3 < 75/112 MUST NOT prove!");

    println!("\n=== 3. EXACT BIT-FOR-BIT CROSS-VERIFICATION OF k=6 D=7, 8, 9 ===");
    let r7 = verify_upper(6, 7, 28, 41, 20, 20_000_000, 15000);
    assert_match("k6_D7_28_41", &r7, 100_139, 174, 110_887);
    let r8 = verify_upper(6, 8, 277, 412, 22, 40_000_000, 15000);
    assert_match("k6_D8_277_412", &r8, 691_626, 1862, 785_693);
    let r9 = verify_upper(6, 9, 75, 112, 22, 40_000_000, 15000);
    assert_match("k6_D9_75_112", &r9, 708_137, 514, 774_971);

    if fast {
        println!("RUST_FAST_CROSS_VERIFY_ALL_PASS");
        return;
    }

    println!("\n=== 4. FULL BIT-FOR-BIT CROSS-VERIFICATION OF k=6 D=10..11, FIVE25, TRIPLE52 ===");
    let r10 = verify_upper(6, 10, 17, 26, 26, 140_000_000, 15000);
    assert_match("k6_D10_17_26", &r10, 25_877_634, 131, 29_620_165);
    let r11 = verify_upper(6, 11, 15, 23, 26, 140_000_000, 15000);
    assert_match("k6_D11_15_23", &r11, 14_417_469, 119, 15_433_246);
    let r5_25 = verify_upper(5, 25, 14, 23, 26, 140_000_000, 15000);
    assert_match("Five25_14_23", &r5_25, 36_960_473, 156, 37_293_872);
    let r3_52 = verify_upper(3, 52, 2, 9, 26, 140_000_000, 15000);
    assert_match("Triple52_2_9", &r3_52, 42_843_103, 62, 43_646_342);

    println!("RUST_FULL_CROSS_VERIFY_ALL_PASS");
}
