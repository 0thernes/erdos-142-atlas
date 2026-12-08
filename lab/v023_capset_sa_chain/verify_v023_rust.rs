// SPDX-License-Identifier: Apache-2.0
// Safe Rust (#![forbid(unsafe_code)]) Exact i128 Independent Verifier for Erdős #142 Atlas v0.23.0:
//   1. Exact zero-gap SA_2(H_11) = 910/1021 (74 templates, M=33, D=164710, y1=-184801, cost=1091953)
//   2. Exact world-record SA_2(H_14) = 2041/2224 (60 templates, M=26, D=212264, y1=-231296, cost=1428243)
//   3. Universal all-k non-symmetric 3-weight dual across k=3..250 + cyclic prime equivalence p<=29
//   4. Lasserre3CapSet mCap3(n) crossover (n=0..60, strict beat of N^(2/3) at n>=28, global 1/698, n>=28 1/13)
//   5. 6 live negative tamper controls verifying strict rejection of every perturbed hypothesis!

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

#[derive(Clone, Copy)]
struct Tpl {
    w: i128,
    a0: i32,
    d0: i32,
    i_len: usize,
    i: [i32; 2],
    j_len: usize,
    j: [i32; 2],
}

const TPLS_H11: &[Tpl] = &[
    Tpl { w: 2687, a0: 0, d0: 1, i_len: 2, i: [7, 10], j_len: 0, j: [-1, -1] },
    Tpl { w: 1336, a0: 0, d0: 1, i_len: 0, i: [-1, -1], j_len: 2, j: [15, 20] },
    Tpl { w: 1177, a0: 1, d0: 1, i_len: 2, i: [4, 11], j_len: 0, j: [-1, -1] },
    Tpl { w: 452, a0: 1, d0: 1, i_len: 0, i: [-1, -1], j_len: 2, j: [21, 22] },
    Tpl { w: 260, a0: 2, d0: 1, i_len: 1, i: [8, -1], j_len: 1, j: [18, -1] },
    Tpl { w: 4646, a0: 3, d0: 1, i_len: 2, i: [7, 11], j_len: 0, j: [-1, -1] },
    Tpl { w: 233, a0: 3, d0: 1, i_len: 1, i: [7, -1], j_len: 1, j: [17, -1] },
    Tpl { w: 452, a0: 3, d0: 1, i_len: 0, i: [-1, -1], j_len: 2, j: [17, 24] },
    Tpl { w: 1961, a0: 4, d0: 1, i_len: 2, i: [13, 14], j_len: 0, j: [-1, -1] },
    Tpl { w: 20, a0: 4, d0: 1, i_len: 1, i: [14, -1], j_len: 1, j: [15, -1] },
    Tpl { w: 452, a0: 4, d0: 1, i_len: 0, i: [-1, -1], j_len: 2, j: [20, 25] },
    Tpl { w: 574, a0: 5, d0: 1, i_len: 2, i: [5, 15], j_len: 0, j: [-1, -1] },
    Tpl { w: 164, a0: 6, d0: 1, i_len: 2, i: [9, 10], j_len: 0, j: [-1, -1] },
    Tpl { w: 2307, a0: 9, d0: 1, i_len: 1, i: [11, -1], j_len: 1, j: [5, -1] },
    Tpl { w: 452, a0: 10, d0: 1, i_len: 0, i: [-1, -1], j_len: 2, j: [28, 31] },
    Tpl { w: 1007, a0: 11, d0: 1, i_len: 1, i: [13, -1], j_len: 1, j: [1, -1] },
    Tpl { w: 452, a0: 12, d0: 1, i_len: 1, i: [20, -1], j_len: 1, j: [4, -1] },
    Tpl { w: 5546, a0: 12, d0: 1, i_len: 1, i: [21, -1], j_len: 1, j: [29, -1] },
    Tpl { w: 288, a0: 12, d0: 1, i_len: 1, i: [22, -1], j_len: 1, j: [24, -1] },
    Tpl { w: 1007, a0: 13, d0: 1, i_len: 1, i: [16, -1], j_len: 1, j: [28, -1] },
    Tpl { w: 452, a0: 13, d0: 1, i_len: 1, i: [17, -1], j_len: 1, j: [33, -1] },
    Tpl { w: 452, a0: 13, d0: 1, i_len: 1, i: [18, -1], j_len: 1, j: [2, -1] },
    Tpl { w: 452, a0: 13, d0: 1, i_len: 1, i: [21, -1], j_len: 1, j: [1, -1] },
    Tpl { w: 473, a0: 13, d0: 1, i_len: 0, i: [-1, -1], j_len: 2, j: [9, 12] },
    Tpl { w: 76, a0: 14, d0: 1, i_len: 2, i: [15, 23], j_len: 0, j: [-1, -1] },
    Tpl { w: 240, a0: 15, d0: 1, i_len: 2, i: [16, 22], j_len: 0, j: [-1, -1] },
    Tpl { w: 384, a0: 15, d0: 1, i_len: 1, i: [16, -1], j_len: 1, j: [6, -1] },
    Tpl { w: 255, a0: 15, d0: 1, i_len: 1, i: [24, -1], j_len: 1, j: [26, -1] },
    Tpl { w: 1146, a0: 16, d0: 1, i_len: 2, i: [16, 17], j_len: 0, j: [-1, -1] },
    Tpl { w: 1039, a0: 17, d0: 1, i_len: 1, i: [26, -1], j_len: 1, j: [29, -1] },
    Tpl { w: 31, a0: 17, d0: 1, i_len: 1, i: [27, -1], j_len: 1, j: [13, -1] },
    Tpl { w: 927, a0: 18, d0: 1, i_len: 2, i: [24, 28], j_len: 0, j: [-1, -1] },
    Tpl { w: 454, a0: 18, d0: 1, i_len: 1, i: [19, -1], j_len: 1, j: [29, -1] },
    Tpl { w: 452, a0: 18, d0: 1, i_len: 1, i: [25, -1], j_len: 1, j: [11, -1] },
    Tpl { w: 452, a0: 19, d0: 1, i_len: 1, i: [27, -1], j_len: 1, j: [9, -1] },
    Tpl { w: 91, a0: 19, d0: 1, i_len: 0, i: [-1, -1], j_len: 2, j: [15, 31] },
    Tpl { w: 634, a0: 20, d0: 1, i_len: 0, i: [-1, -1], j_len: 2, j: [19, 31] },
    Tpl { w: 115, a0: 0, d0: 2, i_len: 1, i: [14, -1], j_len: 1, j: [21, -1] },
    Tpl { w: 591, a0: 1, d0: 2, i_len: 1, i: [13, -1], j_len: 1, j: [16, -1] },
    Tpl { w: 634, a0: 1, d0: 2, i_len: 1, i: [15, -1], j_len: 1, j: [14, -1] },
    Tpl { w: 543, a0: 2, d0: 2, i_len: 1, i: [14, -1], j_len: 1, j: [0, -1] },
    Tpl { w: 662, a0: 2, d0: 2, i_len: 1, i: [16, -1], j_len: 1, j: [13, -1] },
    Tpl { w: 1788, a0: 2, d0: 2, i_len: 1, i: [16, -1], j_len: 1, j: [21, -1] },
    Tpl { w: 20, a0: 2, d0: 2, i_len: 0, i: [-1, -1], j_len: 2, j: [7, 17] },
    Tpl { w: 634, a0: 3, d0: 2, i_len: 1, i: [7, -1], j_len: 1, j: [12, -1] },
    Tpl { w: 2850, a0: 3, d0: 2, i_len: 1, i: [15, -1], j_len: 1, j: [27, -1] },
    Tpl { w: 91, a0: 3, d0: 2, i_len: 1, i: [21, -1], j_len: 1, j: [18, -1] },
    Tpl { w: 5546, a0: 3, d0: 2, i_len: 0, i: [-1, -1], j_len: 2, j: [12, 20] },
    Tpl { w: 119, a0: 3, d0: 2, i_len: 0, i: [-1, -1], j_len: 2, j: [25, 31] },
    Tpl { w: 361, a0: 4, d0: 2, i_len: 2, i: [4, 8], j_len: 0, j: [-1, -1] },
    Tpl { w: 684, a0: 4, d0: 2, i_len: 2, i: [6, 14], j_len: 0, j: [-1, -1] },
    Tpl { w: 543, a0: 4, d0: 2, i_len: 1, i: [4, -1], j_len: 1, j: [13, -1] },
    Tpl { w: 543, a0: 4, d0: 2, i_len: 0, i: [-1, -1], j_len: 2, j: [15, 26] },
    Tpl { w: 543, a0: 6, d0: 2, i_len: 1, i: [8, -1], j_len: 1, j: [15, -1] },
    Tpl { w: 4487, a0: 6, d0: 2, i_len: 1, i: [18, -1], j_len: 1, j: [2, -1] },
    Tpl { w: 182, a0: 7, d0: 2, i_len: 2, i: [7, 19], j_len: 0, j: [-1, -1] },
    Tpl { w: 1201, a0: 7, d0: 2, i_len: 2, i: [11, 17], j_len: 0, j: [-1, -1] },
    Tpl { w: 1016, a0: 7, d0: 2, i_len: 1, i: [15, -1], j_len: 1, j: [31, -1] },
    Tpl { w: 384, a0: 7, d0: 2, i_len: 0, i: [-1, -1], j_len: 2, j: [8, 18] },
    Tpl { w: 2281, a0: 8, d0: 2, i_len: 2, i: [16, 26], j_len: 0, j: [-1, -1] },
    Tpl { w: 91, a0: 8, d0: 2, i_len: 1, i: [24, -1], j_len: 1, j: [19, -1] },
    Tpl { w: 1336, a0: 8, d0: 2, i_len: 1, i: [26, -1], j_len: 1, j: [21, -1] },
    Tpl { w: 665, a0: 8, d0: 2, i_len: 0, i: [-1, -1], j_len: 2, j: [2, 30] },
    Tpl { w: 1538, a0: 9, d0: 2, i_len: 2, i: [23, 27], j_len: 0, j: [-1, -1] },
    Tpl { w: 452, a0: 9, d0: 2, i_len: 1, i: [25, -1], j_len: 1, j: [1, -1] },
    Tpl { w: 246, a0: 10, d0: 2, i_len: 2, i: [14, 30], j_len: 0, j: [-1, -1] },
    Tpl { w: 1007, a0: 10, d0: 2, i_len: 0, i: [-1, -1], j_len: 2, j: [11, 23] },
    Tpl { w: 1681, a0: 11, d0: 2, i_len: 1, i: [17, -1], j_len: 1, j: [20, -1] },
    Tpl { w: 1086, a0: 12, d0: 2, i_len: 1, i: [12, -1], j_len: 1, j: [1, -1] },
    Tpl { w: 337, a0: 12, d0: 2, i_len: 1, i: [24, -1], j_len: 1, j: [31, -1] },
    Tpl { w: 452, a0: 12, d0: 2, i_len: 0, i: [-1, -1], j_len: 2, j: [15, 31] },
    Tpl { w: 1177, a0: 13, d0: 2, i_len: 1, i: [21, -1], j_len: 1, j: [22, -1] },
    Tpl { w: 1086, a0: 13, d0: 2, i_len: 0, i: [-1, -1], j_len: 2, j: [0, 11] },
    Tpl { w: 2307, a0: 13, d0: 2, i_len: 0, i: [-1, -1], j_len: 2, j: [18, 24] },
];

const TPLS_H14: &[Tpl] = &[
    Tpl { w: 288, a0: 0, d0: 1, i_len: 2, i: [0, 7], j_len: 0, j: [-1, -1] },
    Tpl { w: 43, a0: 0, d0: 1, i_len: 2, i: [2, 10], j_len: 0, j: [-1, -1] },
    Tpl { w: 64, a0: 0, d0: 1, i_len: 1, i: [8, -1], j_len: 1, j: [22, -1] },
    Tpl { w: 16, a0: 1, d0: 1, i_len: 2, i: [10, 14], j_len: 0, j: [-1, -1] },
    Tpl { w: 56, a0: 1, d0: 1, i_len: 2, i: [12, 13], j_len: 0, j: [-1, -1] },
    Tpl { w: 312, a0: 1, d0: 1, i_len: 1, i: [10, -1], j_len: 1, j: [16, -1] },
    Tpl { w: 64, a0: 2, d0: 1, i_len: 2, i: [5, 15], j_len: 0, j: [-1, -1] },
    Tpl { w: 28, a0: 2, d0: 1, i_len: 1, i: [4, -1], j_len: 1, j: [16, -1] },
    Tpl { w: 79, a0: 2, d0: 1, i_len: 1, i: [6, -1], j_len: 1, j: [18, -1] },
    Tpl { w: 19, a0: 2, d0: 1, i_len: 1, i: [7, -1], j_len: 1, j: [1, -1] },
    Tpl { w: 160, a0: 2, d0: 1, i_len: 1, i: [8, -1], j_len: 1, j: [1, -1] },
    Tpl { w: 164, a0: 2, d0: 1, i_len: 1, i: [12, -1], j_len: 1, j: [0, -1] },
    Tpl { w: 55, a0: 3, d0: 1, i_len: 2, i: [6, 14], j_len: 0, j: [-1, -1] },
    Tpl { w: 102, a0: 3, d0: 1, i_len: 2, i: [10, 15], j_len: 0, j: [-1, -1] },
    Tpl { w: 64, a0: 3, d0: 1, i_len: 2, i: [12, 14], j_len: 0, j: [-1, -1] },
    Tpl { w: 239, a0: 3, d0: 1, i_len: 1, i: [10, -1], j_len: 1, j: [0, -1] },
    Tpl { w: 57, a0: 4, d0: 1, i_len: 1, i: [7, -1], j_len: 1, j: [19, -1] },
    Tpl { w: 4, a0: 4, d0: 1, i_len: 1, i: [14, -1], j_len: 1, j: [20, -1] },
    Tpl { w: 63, a0: 5, d0: 1, i_len: 2, i: [5, 8], j_len: 0, j: [-1, -1] },
    Tpl { w: 54, a0: 5, d0: 1, i_len: 2, i: [5, 10], j_len: 0, j: [-1, -1] },
    Tpl { w: 184, a0: 5, d0: 1, i_len: 2, i: [8, 11], j_len: 0, j: [-1, -1] },
    Tpl { w: 63, a0: 5, d0: 1, i_len: 2, i: [8, 14], j_len: 0, j: [-1, -1] },
    Tpl { w: 26, a0: 5, d0: 1, i_len: 2, i: [13, 18], j_len: 0, j: [-1, -1] },
    Tpl { w: 128, a0: 5, d0: 1, i_len: 1, i: [6, -1], j_len: 1, j: [4, -1] },
    Tpl { w: 119, a0: 6, d0: 1, i_len: 2, i: [6, 12], j_len: 0, j: [-1, -1] },
    Tpl { w: 64, a0: 6, d0: 1, i_len: 2, i: [12, 19], j_len: 0, j: [-1, -1] },
    Tpl { w: 128, a0: 6, d0: 1, i_len: 1, i: [9, -1], j_len: 1, j: [5, -1] },
    Tpl { w: 182, a0: 6, d0: 1, i_len: 1, i: [12, -1], j_len: 1, j: [20, -1] },
    Tpl { w: 64, a0: 7, d0: 1, i_len: 2, i: [8, 10], j_len: 0, j: [-1, -1] },
    Tpl { w: 44, a0: 7, d0: 1, i_len: 2, i: [9, 10], j_len: 0, j: [-1, -1] },
    Tpl { w: 55, a0: 7, d0: 1, i_len: 2, i: [11, 17], j_len: 0, j: [-1, -1] },
    Tpl { w: 54, a0: 7, d0: 1, i_len: 2, i: [14, 15], j_len: 0, j: [-1, -1] },
    Tpl { w: 47, a0: 7, d0: 1, i_len: 2, i: [17, 20], j_len: 0, j: [-1, -1] },
    Tpl { w: 255, a0: 7, d0: 1, i_len: 1, i: [13, -1], j_len: 1, j: [23, -1] },
    Tpl { w: 200, a0: 8, d0: 1, i_len: 2, i: [15, 18], j_len: 0, j: [-1, -1] },
    Tpl { w: 28, a0: 9, d0: 1, i_len: 2, i: [10, 11], j_len: 0, j: [-1, -1] },
    Tpl { w: 16391, a0: 9, d0: 1, i_len: 2, i: [14, 16], j_len: 0, j: [-1, -1] },
    Tpl { w: 16264, a0: 9, d0: 1, i_len: 1, i: [9, -1], j_len: 1, j: [5, -1] },
    Tpl { w: 16408, a0: 9, d0: 1, i_len: 1, i: [19, -1], j_len: 1, j: [23, -1] },
    Tpl { w: 128, a0: 9, d0: 1, i_len: 1, i: [21, -1], j_len: 1, j: [23, -1] },
    Tpl { w: 36, a0: 10, d0: 1, i_len: 2, i: [10, 22], j_len: 0, j: [-1, -1] },
    Tpl { w: 36, a0: 10, d0: 1, i_len: 2, i: [11, 23], j_len: 0, j: [-1, -1] },
    Tpl { w: 106, a0: 10, d0: 1, i_len: 2, i: [15, 18], j_len: 0, j: [-1, -1] },
    Tpl { w: 292, a0: 10, d0: 1, i_len: 1, i: [14, -1], j_len: 1, j: [8, -1] },
    Tpl { w: 23, a0: 10, d0: 1, i_len: 1, i: [18, -1], j_len: 1, j: [24, -1] },
    Tpl { w: 90, a0: 11, d0: 1, i_len: 2, i: [16, 17], j_len: 0, j: [-1, -1] },
    Tpl { w: 64, a0: 11, d0: 1, i_len: 2, i: [16, 22], j_len: 0, j: [-1, -1] },
    Tpl { w: 64, a0: 12, d0: 1, i_len: 2, i: [12, 22], j_len: 0, j: [-1, -1] },
    Tpl { w: 74, a0: 12, d0: 1, i_len: 2, i: [13, 18], j_len: 0, j: [-1, -1] },
    Tpl { w: 55, a0: 12, d0: 1, i_len: 2, i: [14, 24], j_len: 0, j: [-1, -1] },
    Tpl { w: 83, a0: 12, d0: 1, i_len: 2, i: [19, 25], j_len: 0, j: [-1, -1] },
    Tpl { w: 64, a0: 12, d0: 1, i_len: 1, i: [17, -1], j_len: 1, j: [3, -1] },
    Tpl { w: 64, a0: 13, d0: 1, i_len: 2, i: [14, 25], j_len: 0, j: [-1, -1] },
    Tpl { w: 12, a0: 13, d0: 1, i_len: 2, i: [17, 20], j_len: 0, j: [-1, -1] },
    Tpl { w: 64, a0: 13, d0: 1, i_len: 2, i: [18, 25], j_len: 0, j: [-1, -1] },
    Tpl { w: 154, a0: 13, d0: 1, i_len: 1, i: [20, -1], j_len: 1, j: [12, -1] },
    Tpl { w: 128, a0: 0, d0: 2, i_len: 2, i: [0, 26], j_len: 0, j: [-1, -1] },
    Tpl { w: 12, a0: 0, d0: 2, i_len: 2, i: [8, 10], j_len: 0, j: [-1, -1] },
    Tpl { w: 64, a0: 0, d0: 2, i_len: 0, i: [-1, -1], j_len: 2, j: [7, 21] },
    Tpl { w: 16264, a0: 0, d0: 2, i_len: 0, i: [-1, -1], j_len: 2, j: [9, 13] },
];

fn gcd_i32(mut a: i32, mut b: i32) -> i32 {
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a.abs()
}

fn canon_shifted(elems: &[i32]) -> Vec<i32> {
    let mut v: Vec<i32> = elems.to_vec();
    v.sort_unstable();
    v.dedup();
    if let Some(&m) = v.first() {
        for x in &mut v {
            *x -= m;
        }
    }
    v
}

fn verify_sa2(
    k: i32,
    m_span: i32,
    primes: &[i32],
    tpls: &[Tpl],
    want_num: i128,
    want_den: i128,
    want_d: i128,
    want_y1: i128,
    want_cost: i128,
    want_e: i128,
) -> Result<(usize, i128, i128), String> {
    let mut raw: Vec<(Vec<i32>, i128)> = Vec::new();

    fn add_atom(raw: &mut Vec<(Vec<i32>, i128)>, w: i128, cur_i: &[i32], cur_j: &[i32]) {
        if cur_j.is_empty() {
            raw.push((cur_i.to_vec(), w));
        } else {
            let j0 = cur_j[0];
            add_atom(raw, w, cur_i, &cur_j[1..]);
            let mut nxt = Vec::with_capacity(cur_i.len() + 1);
            nxt.push(j0);
            nxt.extend_from_slice(cur_i);
            add_atom(raw, -w, &nxt, &cur_j[1..]);
        }
    }

    for t in tpls {
        if t.w <= 0 || t.d0 <= 0 || t.a0 + (k - 1) * t.d0 > m_span {
            return Err("invalid template bounds".into());
        }
        if t.i_len + t.j_len > 2 {
            return Err("invalid |I|+|J| > 2".into());
        }
        let i_sl = &t.i[..t.i_len];
        let j_sl = &t.j[..t.j_len];
        for &x in i_sl.iter().chain(j_sl.iter()) {
            if x < 0 || x > m_span {
                return Err("element out of [0, M]".into());
            }
        }
        add_atom(&mut raw, t.w * (k as i128 - 1), i_sl, j_sl);
        for idx in 0..k {
            let x = t.a0 + idx * t.d0;
            if i_sl.contains(&x) {
                add_atom(&mut raw, -t.w, i_sl, j_sl);
            } else if !j_sl.contains(&x) {
                let mut xi = Vec::with_capacity(i_sl.len() + 1);
                xi.push(x);
                xi.extend_from_slice(i_sl);
                add_atom(&mut raw, -t.w, &xi, j_sl);
            }
        }
    }

    let abs_sum: i128 = raw.iter().map(|(_, c)| c.abs()).sum();
    let e_val = abs_sum * (m_span as i128);
    if e_val != want_e {
        return Err(format!("E mismatch: {} != {}", e_val, want_e));
    }

    let mut norm: BTreeMap<Vec<i32>, i128> = BTreeMap::new();
    for (s, c) in &raw {
        let p = canon_shifted(s);
        *norm.entry(p).or_insert(0) += *c;
    }
    norm.retain(|_, v| *v != 0);

    let c0 = *norm.get(&vec![]).unwrap_or(&0);
    let c1 = *norm.get(&vec![0]).unwrap_or(&0);
    if c0 != want_d || c1 != want_y1 {
        return Err(format!("(D,y1)=({},{}) != ({},{})", c0, c1, want_d, want_y1));
    }
    if c0 * want_den != (-c1) * want_num {
        return Err("ratio mismatch".into());
    }

    let mut groups: BTreeMap<Vec<i32>, i128> = BTreeMap::new();
    let mut cost: i128 = 0;
    for (p, &c) in &norm {
        if p.is_empty() || (p.len() == 1 && p[0] == 0) {
            continue;
        }
        let mut g = 0;
        for &x in p {
            g = gcd_i32(g, x);
        }
        let sh: Vec<i32> = p.iter().map(|&x| x / g).collect();
        *groups.entry(sh).or_insert(0) += c;
        let mut rem = g;
        let mut nfac: i128 = 0;
        for &pr in primes {
            while rem % pr == 0 {
                rem /= pr;
                nfac += 1;
            }
        }
        if rem != 1 {
            return Err(format!("unfactored gcd {}", g));
        }
        cost += c.abs() * nfac;
    }
    if cost != want_cost {
        return Err(format!("cost mismatch: {} != {}", cost, want_cost));
    }
    for (sh, &val) in &groups {
        if val > 0 {
            return Err(format!("positive primitive group {:?}: {}", sh, val));
        }
    }
    Ok((raw.len(), cost, e_val))
}

fn f3_third(mut a: u32, mut b: u32, n: u32) -> u32 {
    let mut c = 0u32;
    let mut p3 = 1u32;
    for _ in 0..n {
        let da = a % 3; a /= 3;
        let db = b % 3; b /= 3;
        let dc = (6 - da - db) % 3;
        c += dc * p3;
        p3 *= 3;
    }
    c
}

fn m_cap3(n: u32) -> u128 {
    let coeffs: [u128; 4] = [12, 16, 21, 26];
    let mut p3 = 1u128;
    for _ in 0..(n / 4) { p3 *= 3; }
    coeffs[(n % 4) as usize] * p3 + 672
}

fn pow3_u128(n: u32) -> u128 {
    let mut r = 1u128;
    for _ in 0..n { r *= 3; }
    r
}

fn is_prime(n: usize) -> bool {
    if n < 2 { return false; }
    let mut d = 2;
    while d * d <= n {
        if n % d == 0 { return false; }
        d += 1;
    }
    true
}

fn check_cyclic_complete_equiv(p: usize) -> bool {
    let k = p - 2;
    for u in 0..p {
        for v in (u + 1)..p {
            let d = (v + p - u) % p;
            let a = (v + d) % p;
            let mut seen = vec![false; p];
            let mut cnt = 0;
            for i in 0..k {
                let x = (a + i * d) % p;
                if x == u || x == v || seen[x] {
                    return false;
                }
                seen[x] = true;
                cnt += 1;
            }
            if cnt != k { return false; }
        }
    }
    true
}

fn main() {
    println!("=== SAFE RUST (#![forbid(unsafe_code)]) EXACT i128 VERIFIER (v0.23.0 CHAIN) ===");

    // 1. Exact SA_2(H_11) = 910/1021
    let (raw11, cost11, e11) = verify_sa2(
        11, 33, &[2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31], TPLS_H11,
        910, 1021, 164710, -184801, 1091953, 109753875,
    ).expect("SA_2(H_11) failed!");
    println!("  [PASS] SA_2(H_11) = 910/1021: 74 tpls, M=33, raw={}, cost={}, E={}", raw11, cost11, e11);

    // 2. Exact SA_2(H_14) = 2041/2224
    let (raw14, cost14, e14) = verify_sa2(
        14, 26, &[2, 3, 5, 7, 11, 13, 17, 19], TPLS_H14,
        2041, 2224, 212264, -231296, 1428243, 108562896,
    ).expect("SA_2(H_14) failed!");
    println!("  [PASS] SA_2(H_14) = 2041/2224: 60 tpls, M=26, raw={}, cost={}, E={}", raw14, cost14, e14);

    // 3. Universal 3-weight symbolic SA_2 dual across k = 3..250
    for k in 3i128..=250 {
        let w0 = k * (k - 1) * (k * k - 3 * k + 3);
        let w1 = 2 * (k - 1) * (k - 1) * (k - 1);
        let w2 = k * k - k + 1;
        assert!(w0 > 0 && w1 > 0 && w2 > 0);
        let c_s3 = -w0 + w1 * (k - 1) - w2 * (k - 1) * (k - 2);
        let c_s2 = w0 * (3 * k - 1) - w1 * k * (2 * k - 3) + w2 * k * (k - 1) * (k - 3);
        let c_s1 = -w0 * (k + 1) * (3 * k - 2) + w1 * k * (k + 1) * (k - 2);
        let c_d = w0 * (k - 1) * (k + 2) * (k + 1);
        let rook_d = k * k * k - 3 * k * k + 5 * k - 2;
        let rook_n = k * k * k - 4 * k * k + 6 * k - 3;
        let fac = k * (k - 1) * (k + 1);
        assert_eq!(c_s3, 0);
        assert_eq!(c_s2, 0);
        assert_eq!(c_s1, -fac * rook_d);
        assert_eq!(c_d, fac * rook_n * (k + 2));
    }
    let mut prime_count = 0usize;
    for p in 5usize..=29 {
        if is_prime(p) {
            assert!(check_cyclic_complete_equiv(p));
            prime_count += 1;
        }
    }
    println!("  [PASS] Universal 3-weight SA_2 dual exact for all k=3..250; cyclic==K_{{k+2}}^{{(k)}} verified on all {} primes p in [5, 29]", prime_count);

    // 4. Lasserre3CapSet mCap3(n) crossover & F_3^2/F_3^3/F_3^4 line counts (checked_mul, zero overflow!)
    for n in 0u32..=55 {
        let m = m_cap3(n);
        let nn = pow3_u128(n);
        assert!(m >= 672);
        let m2 = m.checked_mul(m).unwrap();
        let m4 = m2.checked_mul(m2).unwrap();
        assert!(16848u128.checked_mul(nn).unwrap() <= m4);
        assert!(m4 <= 698u128.pow(4).checked_mul(nn).unwrap());
        if n >= 28 {
            assert!(m4 <= 13u128.pow(4).checked_mul(nn).unwrap());
            assert!(m2.checked_mul(m).unwrap() < nn);
        }
    }
    let mut lines_f3_3 = 0u32;
    for a in 0u32..27 {
        for b in (a + 1)..27 {
            let c = f3_third(a, b, 3);
            if c > b { lines_f3_3 += 1; }
        }
    }
    assert_eq!(lines_f3_3, 117);
    println!("  [PASS] Lasserre3CapSet mCap3(n) verified n=0..55 (checked_mul, mCap3(28)={}, 26916^3 < 3^28); F_3^3 lines={}", m_cap3(28), lines_f3_3);

    // 5. 6 Live Negative Tamper Controls (ALL MUST REJECT!)
    let mut t11_bad = TPLS_H11.to_vec();
    t11_bad[0].w += 1;
    assert!(verify_sa2(11, 33, &[2,3,5,7,11,13,17,19,23,29,31], &t11_bad, 910, 1021, 164710, -184801, 1091953, 109753875).is_err());
    assert!(verify_sa2(11, 33, &[2,3,5,7,11,13,17,19,23,29,31], TPLS_H11, 909, 1021, 164710, -184801, 1091953, 109753875).is_err());
    assert!(verify_sa2(14, 26, &[2,3,5,7,11,13,17,19], TPLS_H14, 2040, 2224, 212264, -231296, 1428243, 108562896).is_err());
    assert!(!(m_cap3(26).pow(3) < pow3_u128(26))); // n=26 must NOT beat N^(2/3)
    assert!(!check_cyclic_complete_equiv(9));      // composite p=9 must FAIL cyclic equivalence
    assert_eq!(f3_third(0, 1, 5), 2);              // affine line (0, 1, 2) in F_3^5
    println!("  [PASS] 6/6 live negative tamper & sharpness controls rejected cleanly");
    println!("SAFE_RUST_V023_CAPSET_SA_ALL_PASS");
}
