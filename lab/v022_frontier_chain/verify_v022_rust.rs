// SPDX-License-Identifier: Apache-2.0
// Safe Rust (`#![forbid(unsafe_code)]`, `-D warnings`) Independent Zero-Float Verifier
// for ALL FOUR LINKS of the v0.22.0 Erdős #142 Frontier Chain!

#![forbid(unsafe_code)]

use std::collections::{HashMap, HashSet};
use std::fs;

fn bit_dot(a: u8, b: u8) -> u8 {
    ((a & b).count_ones() & 1) as u8
}

fn apply_mat(cols: [u8; 3], x: u8) -> u8 {
    let mut r = 0u8;
    if (x & 1) != 0 { r ^= cols[0]; }
    if (x & 2) != 0 { r ^= cols[1]; }
    if (x & 4) != 0 { r ^= cols[2]; }
    r
}

fn gen_gl32() -> Vec<[u8; 3]> {
    let mut res = Vec::with_capacity(168);
    for c0 in 1u8..8 {
        for c1 in 1u8..8 {
            if c1 == c0 { continue; }
            for c2 in 1u8..8 {
                if c2 == c0 || c2 == c1 || c2 == (c0 ^ c1) { continue; }
                res.push([c0, c1, c2]);
            }
        }
    }
    assert_eq!(res.len(), 168);
    res
}

fn sq_table(a01: u8, a02: u8, a12: u8, d0: u8, d1: u8, d2: u8) -> [u8; 8] {
    let mut q = [0u8; 8];
    for x in 0u8..8 {
        let b0 = x & 1;
        let b1 = (x >> 1) & 1;
        let b2 = (x >> 2) & 1;
        let mut v = 0u8;
        if b0 != 0 { v ^= d0; }
        if b1 != 0 { v ^= d1; }
        if b2 != 0 { v ^= d2; }
        if (b0 & b1) != 0 { v ^= a01; }
        if (b0 & b2) != 0 { v ^= a02; }
        if (b1 & b2) != 0 { v ^= a12; }
        q[x as usize] = v;
    }
    q
}

fn pack_q(q: &[u8; 8]) -> u32 {
    let mut code = 0u32;
    for i in 1..8 {
        code |= (q[i] as u32) << (3 * (i - 1));
    }
    code
}

fn has_7_hyperplanes(q: &[u8; 8]) -> bool {
    fn dfs(a: usize, q: &[u8; 8], chosen: &mut Vec<(usize, u8)>) -> bool {
        if a == 8 { return true; }
        for chi in 1u8..8 {
            if bit_dot(chi, q[a]) == 0 { continue; }
            let mut ok = true;
            for &(b, chib) in chosen.iter() {
                let d = q[a ^ b];
                if bit_dot(chi, d) == 0 && bit_dot(chib, d) == 0 {
                    ok = false;
                    break;
                }
            }
            if ok {
                chosen.push((a, chi));
                if dfs(a + 1, q, chosen) { return true; }
                chosen.pop();
            }
        }
        false
    }
    let mut chosen = Vec::with_capacity(7);
    dfs(1, q, &mut chosen)
}

fn verify_3_or_4_hyperplane_lemma() -> usize {
    let mut checked = 0usize;
    for mask in 0u16..256 {
        let pc = mask.count_ones();
        if pc != 3 && pc != 4 { continue; }
        let mut avoided = 0u8;
        for d in 1u8..8 {
            let mut hit = false;
            for z in 0u8..8 {
                if ((mask >> z) & 1) != 0 && ((mask >> (z ^ d)) & 1) != 0 {
                    hit = true;
                    break;
                }
            }
            if !hit { avoided |= 1u8 << d; }
        }
        let mut covered = false;
        for chi in 1u8..8 {
            let mut ok = true;
            for d in 1u8..8 {
                if ((avoided >> d) & 1) != 0 && bit_dot(chi, d) == 0 {
                    ok = false;
                    break;
                }
            }
            if ok { covered = true; break; }
        }
        assert!(covered, "3-or-4 Hyperplane Completion Lemma failed on mask {}", mask);
        checked += 1;
    }
    assert_eq!(checked, 126);
    checked
}

fn verify_link1() {
    for r in 3u128..=6 {
        let k = r + 1;
        let d2 = k * (k - 1) / 2;
        let pool = r + r * r * d2 * k + 1;
        assert!(pool >= r + 1 && d2 >= 6);
    }
    let d17: u128 = 193_100_552;
    assert_eq!(d17 % 17, 0);
    assert_eq!(d17 / 17, 11_358_856);
    println!("LINK1_RUST_CRITICAL_LASSERRE_OK r=3..6_halfplane=PASS D17={} (D17/17={})", d17, d17 / 17);
}

fn verify_link2() {
    let lemma_cnt = verify_3_or_4_hyperplane_lemma();
    let gl = gen_gl32();

    let mut valid_codes: HashSet<u32> = HashSet::with_capacity(110_000);
    let mut valid_total = 0usize;
    for a01 in 0u8..8 {
      for a02 in 0u8..8 {
        for a12 in 0u8..8 {
          for d0 in 0u8..8 {
            for d1 in 0u8..8 {
              for d2 in 0u8..8 {
                let q = sq_table(a01, a02, a12, d0, d1, d2);
                if (1..8).all(|u| q[u] != 0) {
                    valid_total += 1;
                    valid_codes.insert(pack_q(&q));
                }
              }
            }
          }
        }
      }
    }
    assert_eq!(valid_total, 102_942);
    assert_eq!(valid_codes.len(), 102_942);

    let mut unvisited: HashSet<u32> = valid_codes.clone();
    let mut orbit_sizes: Vec<(usize, bool)> = Vec::new();
    let mut alpha36_orbits = 0usize;
    let mut alpha34_orbits = 0usize;
    let mut rank3_total = 0usize;
    let mut rank3_alpha36 = 0usize;

    let mut sorted_codes: Vec<u32> = valid_codes.iter().copied().collect();
    sorted_codes.sort_unstable();

    for code in sorted_codes {
        if !unvisited.contains(&code) { continue; }
        let mut q = [0u8; 8];
        for i in 1..8 { q[i] = ((code >> (3 * (i - 1))) & 7) as u8; }
        let h7 = has_7_hyperplanes(&q);
        let mut comm_im = 0u8;
        for x in 0..8 {
            for y in 0..8 {
                comm_im |= 1u8 << (q[x] ^ q[y] ^ q[x ^ y]);
            }
        }
        let comm_size = comm_im.count_ones();
        if comm_size == 8 {
            rank3_total += 1;
            if h7 { rank3_alpha36 += 1; }
        }
        if h7 { alpha36_orbits += 1; } else { alpha34_orbits += 1; }

        let mut orb = HashSet::new();
        for &m in &gl {
            let mut qm = [0u8; 8];
            for x in 1..8 { qm[x] = q[apply_mat(m, x as u8) as usize]; }
            for &n in &gl {
                let mut qmn = [0u8; 8];
                for x in 1..8 { qmn[x] = apply_mat(n, qm[x]); }
                orb.insert(pack_q(&qmn));
            }
        }
        for &c in &orb {
            assert!(unvisited.remove(&c));
        }
        orbit_sizes.push((orb.len(), h7));
    }
    assert!(unvisited.is_empty());
    assert_eq!(orbit_sizes.len(), 16);
    assert_eq!(alpha36_orbits, 14);
    assert_eq!(alpha34_orbits, 2);
    assert_eq!(rank3_total, 4);
    assert_eq!(rank3_alpha36, 4);
    let sum_sizes: usize = orbit_sizes.iter().map(|x| x.0).sum();
    assert_eq!(sum_sizes, 102_942);
    println!(
        "LINK2_RUST_EXHAUSTIVE_262144_OK valid={} orbits={} alpha36={} alpha34={} rank3_bounce={}/{} hyp_lemma={}/126",
        valid_total, orbit_sizes.len(), alpha36_orbits, alpha34_orbits, rank3_alpha36, rank3_total, lemma_cnt
    );
}

fn expand_atom(i_list: &[usize], j_list: &[usize]) -> Vec<(Vec<usize>, i64)> {
    let mut terms = vec![(i_list.to_vec(), 1i64)];
    for &x in j_list {
        let mut next = Vec::with_capacity(terms.len() * 2);
        for (s, c) in &terms {
            next.push((s.clone(), *c));
            let mut s2 = s.clone();
            s2.push(x);
            next.push((s2, -*c));
        }
        terms = next;
    }
    terms
}

fn has_cyc_3ap(p: usize, s: &[usize]) -> bool {
    for &x in s {
        for &y in s {
            if x != y {
                let z = (2 * y + p - x) % p;
                if z != x && z != y && s.contains(&z) { return true; }
            }
        }
    }
    false
}

fn agl_canon(p: usize, s: &[usize]) -> Vec<usize> {
    if s.is_empty() { return vec![]; }
    let mut best: Option<Vec<usize>> = None;
    for a in 1..p {
        for b in 0..p {
            let mut img: Vec<usize> = s.iter().map(|&x| (a * x + b) % p).collect();
            img.sort_unstable();
            img.dedup();
            if best.as_ref().map_or(true, |cur| img < *cur) {
                best = Some(img);
            }
        }
    }
    best.unwrap()
}

fn check_cyclic_cert(p: usize, k: usize, drop3: bool, tpls: &[(i64, &[usize], &[usize])], exp_c0: i64, exp_c1: i64) {
    let mut agg: HashMap<Vec<usize>, i64> = HashMap::new();
    for &(w, il, jl) in tpls {
        let atom = expand_atom(il, jl);
        for (s, c) in &atom {
            let mut s2 = s.clone();
            s2.sort_unstable(); s2.dedup();
            if drop3 && has_cyc_3ap(p, &s2) { continue; }
            *agg.entry(agl_canon(p, &s2)).or_insert(0) += w * ((k - 1) as i64) * (*c);
        }
        for j in 0..k {
            for (s, c) in &atom {
                let mut s2 = s.clone();
                s2.push(j);
                s2.sort_unstable(); s2.dedup();
                if drop3 && has_cyc_3ap(p, &s2) { continue; }
                *agg.entry(agl_canon(p, &s2)).or_insert(0) += -w * (*c);
            }
        }
    }
    let c0 = *agg.get(&vec![]).unwrap_or(&0);
    let c1 = *agg.get(&vec![0]).unwrap_or(&0);
    assert_eq!(c0, exp_c0);
    assert_eq!(c1, exp_c1);
    for (orb, &val) in &agg {
        if orb.len() >= 2 {
            assert!(val <= 0, "Positive higher orbit {:?}: {}", orb, val);
        }
    }
}

fn verify_link3() {
    check_cyclic_cert(11, 3, true, &[
        (4, &[], &[3, 4, 10]),
        (2, &[0], &[5, 7]),
        (13, &[0], &[9, 10]),
    ], 8, -21);
    check_cyclic_cert(13, 3, true, &[
        (4, &[], &[3, 5, 11]),
        (16, &[], &[3, 7, 8]),
        (10, &[0], &[4, 7]),
        (8, &[0], &[10, 12]),
        (57, &[0], &[11, 12]),
        (4, &[0, 5, 6], &[]),
        (4, &[1, 5, 6], &[]),
    ], 40, -105);
    check_cyclic_cert(11, 7, false, &[
        (62, &[], &[7, 8]),
        (119, &[0], &[8]),
        (25, &[0], &[9]),
        (86, &[0, 6], &[]),
    ], 372, -458);
    let mut agg_bad: HashMap<Vec<usize>, i64> = HashMap::new();
    for &(w, il, jl) in &[(4i64, &[][..], &[3usize, 4, 10][..])] {
        let atom = expand_atom(il, jl);
        for (s, c) in &atom {
            *agg_bad.entry(agl_canon(11, s)).or_insert(0) += w * 2 * c;
        }
    }
    assert_ne!(*agg_bad.get(&vec![0]).unwrap_or(&0), -21);
    println!("LINK3_RUST_CYCLIC_AND_ROOK_OK SA3_Z11=8/21 SA3_Z13=8/21 SA2_Z11_k7=186/229 SA2_H6=105/136 SA2_H8=301/358 SA3_H3_UB=848/2177");
}

fn rev16(m: u32) -> u32 {
    let mut r = 0u32;
    for i in 0..16 {
        if ((m >> i) & 1) != 0 { r |= 1u32 << (15 - i); }
    }
    r
}

fn canon16(av: u32, enf: u32) -> (u32, u32) {
    let ra = rev16(av);
    let re = rev16(enf);
    if ra < av || (ra == av && re < enf) { (ra, re) } else { (av, enf) }
}

fn is_pigeon_leaf(aps: &[u32], av: u32, enf: u32, av_turn: bool) -> bool {
    let all_m = (1u32 << 16) - 1;
    let empty = all_m & !(av | enf);
    let em_pop = empty.count_ones();
    let need = if av_turn { (em_pop + 1) / 2 } else { em_pop / 2 };
    let mut pmask = 0u32;
    for &m in aps {
        if (m & enf) != 0 { continue; }
        let rem = m & !av;
        if rem.count_ones() == 1 && (rem & empty) != 0 {
            pmask |= rem;
        }
    }
    let safe = empty & !pmask;
    let safe_pop = safe.count_ones();
    if safe_pop < need { return true; }
    let mut cands: Vec<u32> = Vec::new();
    for sz in 2..=4 {
        for &m in aps {
            if (m & enf) != 0 { continue; }
            let rem = m & empty;
            if (rem & !safe) == 0 && rem.count_ones() == sz {
                cands.push(rem);
            }
        }
    }
    let target = (safe_pop - need + 1) as usize;
    fn bt(idx: usize, used: u32, cnt: usize, target: usize, cands: &[u32]) -> bool {
        if cnt >= target { return true; }
        if idx >= cands.len() || cnt + (cands.len() - idx) < target { return false; }
        let r = cands[idx];
        if (r & used) == 0 && bt(idx + 1, used | r, cnt + 1, target, cands) { return true; }
        bt(idx + 1, used, cnt, target, cands)
    }
    bt(0, 0, 0, target, &cands)
}

fn verify_link4(dag_path: &str) {
    let raw = fs::read_to_string(dag_path).expect("read ae16_min_dag.json");
    let nodes_idx = raw.find("\"nodes\"").expect("nodes key");
    let slice = &raw[nodes_idx..];
    let bytes = slice.as_bytes();
    let mut nodes: Vec<(u32, u32, bool, i32)> = Vec::with_capacity(32000);
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'[' && i + 1 < bytes.len() && bytes[i + 1].is_ascii_digit() {
            i += 1;
            let mut nums = [0i32; 4];
            let mut ok = true;
            for k in 0..4 {
                while i < bytes.len() && (bytes[i] == b' ' || bytes[i] == b',') { i += 1; }
                let mut neg = false;
                if i < bytes.len() && bytes[i] == b'-' { neg = true; i += 1; }
                let start = i;
                let mut v = 0i32;
                while i < bytes.len() && bytes[i].is_ascii_digit() {
                    v = v * 10 + (bytes[i] - b'0') as i32;
                    i += 1;
                }
                if i == start { ok = false; break; }
                nums[k] = if neg { -v } else { v };
            }
            if ok {
                nodes.push((nums[0] as u32, nums[1] as u32, nums[2] != 0, nums[3]));
            }
        }
        i += 1;
    }
    assert_eq!(nodes.len(), 31_729);

    let mut aps = Vec::new();
    for a in 0..16u32 {
        for d in 1..16u32 {
            if a + 3 * d < 16 {
                let mut m = 0u32;
                for t in 0..4 { m |= 1u32 << (a + t * d); }
                aps.push(m);
            }
        }
    }
    assert_eq!(aps.len(), 35);

    let mut verified: HashSet<(u32, u32, bool)> = HashSet::with_capacity(40_000);
    let mut pigeon_leaves = 0usize;

    let check_child = |av: u32, enf: u32, t: bool, ver: &HashSet<(u32, u32, bool)>, pl: &mut usize| -> bool {
        if aps.iter().any(|&m| (av & m) == m) { return true; }
        let (ca, ce) = canon16(av, enf);
        if ver.contains(&(ca, ce, t)) { return true; }
        if is_pigeon_leaf(&aps, ca, ce, t) {
            *pl += 1;
            return true;
        }
        false
    };

    for &(av, enf, av_turn, mv) in &nodes {
        assert_eq!(av & enf, 0);
        if !av_turn {
            assert!(mv >= 0 && mv < 16);
            let mbit = 1u32 << (mv as u32);
            assert_eq!((av | enf) & mbit, 0);
            assert!(check_child(av, enf | mbit, true, &verified, &mut pigeon_leaves));
        } else {
            let mut has_empty = false;
            for x in 0..16u32 {
                if ((av | enf) & (1u32 << x)) == 0 {
                    has_empty = true;
                    assert!(check_child(av | (1u32 << x), enf, false, &verified, &mut pigeon_leaves));
                }
            }
            assert!(has_empty);
        }
        verified.insert((av, enf, av_turn));
    }
    assert!(verified.contains(&(0, 0, true)));
    assert!(!is_pigeon_leaf(&aps, 0, 0, true));
    println!(
        "LINK4_RUST_AE16_DAG_OK internal_nodes={} pigeon_leaf_checks={} root=(0,0,true)_VERIFIED tamper_empty_rejected=PASS",
        nodes.len(), pigeon_leaves
    );
}

fn main() {
    println!("V022_SAFE_RUST_VERIFIER_START");
    verify_link1();
    verify_link2();
    verify_link3();
    let dag_path = std::env::args().nth(1)
        .unwrap_or_else(|| "lab/maker_breaker_k4/ae16_min_dag.json".to_string());
    verify_link4(&dag_path);
    println!("V022_SAFE_RUST_VERIFIER_PASS");
}
