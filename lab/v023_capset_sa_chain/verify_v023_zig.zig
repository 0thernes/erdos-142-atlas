// SPDX-License-Identifier: Apache-2.0
// Zig 0.17 (-OReleaseSafe) Exact i128 Independent Verifier for Erdős #142 Atlas v0.23.0
const std = @import("std");

const Tpl = struct {
    w: i128,
    a0: i32,
    d0: i32,
    i_len: usize,
    i: [2]i32,
    j_len: usize,
    j: [2]i32,
};

const TPLS_H11 = [_]Tpl{
    .{ .w = 2687, .a0 = 0, .d0 = 1, .i_len = 2, .i = .{ 7, 10 }, .j_len = 0, .j = .{ -1, -1 } },
    .{ .w = 1336, .a0 = 0, .d0 = 1, .i_len = 0, .i = .{ -1, -1 }, .j_len = 2, .j = .{ 15, 20 } },
    .{ .w = 1177, .a0 = 1, .d0 = 1, .i_len = 2, .i = .{ 4, 11 }, .j_len = 0, .j = .{ -1, -1 } },
    .{ .w = 452, .a0 = 1, .d0 = 1, .i_len = 0, .i = .{ -1, -1 }, .j_len = 2, .j = .{ 21, 22 } },
    .{ .w = 260, .a0 = 2, .d0 = 1, .i_len = 1, .i = .{ 8, -1 }, .j_len = 1, .j = .{ 18, -1 } },
    .{ .w = 4646, .a0 = 3, .d0 = 1, .i_len = 2, .i = .{ 7, 11 }, .j_len = 0, .j = .{ -1, -1 } },
    .{ .w = 233, .a0 = 3, .d0 = 1, .i_len = 1, .i = .{ 7, -1 }, .j_len = 1, .j = .{ 17, -1 } },
    .{ .w = 452, .a0 = 3, .d0 = 1, .i_len = 0, .i = .{ -1, -1 }, .j_len = 2, .j = .{ 17, 24 } },
    .{ .w = 1961, .a0 = 4, .d0 = 1, .i_len = 2, .i = .{ 13, 14 }, .j_len = 0, .j = .{ -1, -1 } },
    .{ .w = 20, .a0 = 4, .d0 = 1, .i_len = 1, .i = .{ 14, -1 }, .j_len = 1, .j = .{ 15, -1 } },
    .{ .w = 452, .a0 = 4, .d0 = 1, .i_len = 0, .i = .{ -1, -1 }, .j_len = 2, .j = .{ 20, 25 } },
    .{ .w = 574, .a0 = 5, .d0 = 1, .i_len = 2, .i = .{ 5, 15 }, .j_len = 0, .j = .{ -1, -1 } },
    .{ .w = 164, .a0 = 6, .d0 = 1, .i_len = 2, .i = .{ 9, 10 }, .j_len = 0, .j = .{ -1, -1 } },
    .{ .w = 2307, .a0 = 9, .d0 = 1, .i_len = 1, .i = .{ 11, -1 }, .j_len = 1, .j = .{ 5, -1 } },
    .{ .w = 452, .a0 = 10, .d0 = 1, .i_len = 0, .i = .{ -1, -1 }, .j_len = 2, .j = .{ 28, 31 } },
    .{ .w = 1007, .a0 = 11, .d0 = 1, .i_len = 1, .i = .{ 13, -1 }, .j_len = 1, .j = .{ 1, -1 } },
    .{ .w = 452, .a0 = 12, .d0 = 1, .i_len = 1, .i = .{ 20, -1 }, .j_len = 1, .j = .{ 4, -1 } },
    .{ .w = 5546, .a0 = 12, .d0 = 1, .i_len = 1, .i = .{ 21, -1 }, .j_len = 1, .j = .{ 29, -1 } },
    .{ .w = 288, .a0 = 12, .d0 = 1, .i_len = 1, .i = .{ 22, -1 }, .j_len = 1, .j = .{ 24, -1 } },
    .{ .w = 1007, .a0 = 13, .d0 = 1, .i_len = 1, .i = .{ 16, -1 }, .j_len = 1, .j = .{ 28, -1 } },
    .{ .w = 452, .a0 = 13, .d0 = 1, .i_len = 1, .i = .{ 17, -1 }, .j_len = 1, .j = .{ 33, -1 } },
    .{ .w = 452, .a0 = 13, .d0 = 1, .i_len = 1, .i = .{ 18, -1 }, .j_len = 1, .j = .{ 2, -1 } },
    .{ .w = 452, .a0 = 13, .d0 = 1, .i_len = 1, .i = .{ 21, -1 }, .j_len = 1, .j = .{ 1, -1 } },
    .{ .w = 473, .a0 = 13, .d0 = 1, .i_len = 0, .i = .{ -1, -1 }, .j_len = 2, .j = .{ 9, 12 } },
    .{ .w = 76, .a0 = 14, .d0 = 1, .i_len = 2, .i = .{ 15, 23 }, .j_len = 0, .j = .{ -1, -1 } },
    .{ .w = 240, .a0 = 15, .d0 = 1, .i_len = 2, .i = .{ 16, 22 }, .j_len = 0, .j = .{ -1, -1 } },
    .{ .w = 384, .a0 = 15, .d0 = 1, .i_len = 1, .i = .{ 16, -1 }, .j_len = 1, .j = .{ 6, -1 } },
    .{ .w = 255, .a0 = 15, .d0 = 1, .i_len = 1, .i = .{ 24, -1 }, .j_len = 1, .j = .{ 26, -1 } },
    .{ .w = 1146, .a0 = 16, .d0 = 1, .i_len = 2, .i = .{ 16, 17 }, .j_len = 0, .j = .{ -1, -1 } },
    .{ .w = 1039, .a0 = 17, .d0 = 1, .i_len = 1, .i = .{ 26, -1 }, .j_len = 1, .j = .{ 29, -1 } },
    .{ .w = 31, .a0 = 17, .d0 = 1, .i_len = 1, .i = .{ 27, -1 }, .j_len = 1, .j = .{ 13, -1 } },
    .{ .w = 927, .a0 = 18, .d0 = 1, .i_len = 2, .i = .{ 24, 28 }, .j_len = 0, .j = .{ -1, -1 } },
    .{ .w = 454, .a0 = 18, .d0 = 1, .i_len = 1, .i = .{ 19, -1 }, .j_len = 1, .j = .{ 29, -1 } },
    .{ .w = 452, .a0 = 18, .d0 = 1, .i_len = 1, .i = .{ 25, -1 }, .j_len = 1, .j = .{ 11, -1 } },
    .{ .w = 452, .a0 = 19, .d0 = 1, .i_len = 1, .i = .{ 27, -1 }, .j_len = 1, .j = .{ 9, -1 } },
    .{ .w = 91, .a0 = 19, .d0 = 1, .i_len = 0, .i = .{ -1, -1 }, .j_len = 2, .j = .{ 15, 31 } },
    .{ .w = 634, .a0 = 20, .d0 = 1, .i_len = 0, .i = .{ -1, -1 }, .j_len = 2, .j = .{ 19, 31 } },
    .{ .w = 115, .a0 = 0, .d0 = 2, .i_len = 1, .i = .{ 14, -1 }, .j_len = 1, .j = .{ 21, -1 } },
    .{ .w = 591, .a0 = 1, .d0 = 2, .i_len = 1, .i = .{ 13, -1 }, .j_len = 1, .j = .{ 16, -1 } },
    .{ .w = 634, .a0 = 1, .d0 = 2, .i_len = 1, .i = .{ 15, -1 }, .j_len = 1, .j = .{ 14, -1 } },
    .{ .w = 543, .a0 = 2, .d0 = 2, .i_len = 1, .i = .{ 14, -1 }, .j_len = 1, .j = .{ 0, -1 } },
    .{ .w = 662, .a0 = 2, .d0 = 2, .i_len = 1, .i = .{ 16, -1 }, .j_len = 1, .j = .{ 13, -1 } },
    .{ .w = 1788, .a0 = 2, .d0 = 2, .i_len = 1, .i = .{ 16, -1 }, .j_len = 1, .j = .{ 21, -1 } },
    .{ .w = 20, .a0 = 2, .d0 = 2, .i_len = 0, .i = .{ -1, -1 }, .j_len = 2, .j = .{ 7, 17 } },
    .{ .w = 634, .a0 = 3, .d0 = 2, .i_len = 1, .i = .{ 7, -1 }, .j_len = 1, .j = .{ 12, -1 } },
    .{ .w = 2850, .a0 = 3, .d0 = 2, .i_len = 1, .i = .{ 15, -1 }, .j_len = 1, .j = .{ 27, -1 } },
    .{ .w = 91, .a0 = 3, .d0 = 2, .i_len = 1, .i = .{ 21, -1 }, .j_len = 1, .j = .{ 18, -1 } },
    .{ .w = 5546, .a0 = 3, .d0 = 2, .i_len = 0, .i = .{ -1, -1 }, .j_len = 2, .j = .{ 12, 20 } },
    .{ .w = 119, .a0 = 3, .d0 = 2, .i_len = 0, .i = .{ -1, -1 }, .j_len = 2, .j = .{ 25, 31 } },
    .{ .w = 361, .a0 = 4, .d0 = 2, .i_len = 2, .i = .{ 4, 8 }, .j_len = 0, .j = .{ -1, -1 } },
    .{ .w = 684, .a0 = 4, .d0 = 2, .i_len = 2, .i = .{ 6, 14 }, .j_len = 0, .j = .{ -1, -1 } },
    .{ .w = 543, .a0 = 4, .d0 = 2, .i_len = 1, .i = .{ 4, -1 }, .j_len = 1, .j = .{ 13, -1 } },
    .{ .w = 543, .a0 = 4, .d0 = 2, .i_len = 0, .i = .{ -1, -1 }, .j_len = 2, .j = .{ 15, 26 } },
    .{ .w = 543, .a0 = 6, .d0 = 2, .i_len = 1, .i = .{ 8, -1 }, .j_len = 1, .j = .{ 15, -1 } },
    .{ .w = 4487, .a0 = 6, .d0 = 2, .i_len = 1, .i = .{ 18, -1 }, .j_len = 1, .j = .{ 2, -1 } },
    .{ .w = 182, .a0 = 7, .d0 = 2, .i_len = 2, .i = .{ 7, 19 }, .j_len = 0, .j = .{ -1, -1 } },
    .{ .w = 1201, .a0 = 7, .d0 = 2, .i_len = 2, .i = .{ 11, 17 }, .j_len = 0, .j = .{ -1, -1 } },
    .{ .w = 1016, .a0 = 7, .d0 = 2, .i_len = 1, .i = .{ 15, -1 }, .j_len = 1, .j = .{ 31, -1 } },
    .{ .w = 384, .a0 = 7, .d0 = 2, .i_len = 0, .i = .{ -1, -1 }, .j_len = 2, .j = .{ 8, 18 } },
    .{ .w = 2281, .a0 = 8, .d0 = 2, .i_len = 2, .i = .{ 16, 26 }, .j_len = 0, .j = .{ -1, -1 } },
    .{ .w = 91, .a0 = 8, .d0 = 2, .i_len = 1, .i = .{ 24, -1 }, .j_len = 1, .j = .{ 19, -1 } },
    .{ .w = 1336, .a0 = 8, .d0 = 2, .i_len = 1, .i = .{ 26, -1 }, .j_len = 1, .j = .{ 21, -1 } },
    .{ .w = 665, .a0 = 8, .d0 = 2, .i_len = 0, .i = .{ -1, -1 }, .j_len = 2, .j = .{ 2, 30 } },
    .{ .w = 1538, .a0 = 9, .d0 = 2, .i_len = 2, .i = .{ 23, 27 }, .j_len = 0, .j = .{ -1, -1 } },
    .{ .w = 452, .a0 = 9, .d0 = 2, .i_len = 1, .i = .{ 25, -1 }, .j_len = 1, .j = .{ 1, -1 } },
    .{ .w = 246, .a0 = 10, .d0 = 2, .i_len = 2, .i = .{ 14, 30 }, .j_len = 0, .j = .{ -1, -1 } },
    .{ .w = 1007, .a0 = 10, .d0 = 2, .i_len = 0, .i = .{ -1, -1 }, .j_len = 2, .j = .{ 11, 23 } },
    .{ .w = 1681, .a0 = 11, .d0 = 2, .i_len = 1, .i = .{ 17, -1 }, .j_len = 1, .j = .{ 20, -1 } },
    .{ .w = 1086, .a0 = 12, .d0 = 2, .i_len = 1, .i = .{ 12, -1 }, .j_len = 1, .j = .{ 1, -1 } },
    .{ .w = 337, .a0 = 12, .d0 = 2, .i_len = 1, .i = .{ 24, -1 }, .j_len = 1, .j = .{ 31, -1 } },
    .{ .w = 452, .a0 = 12, .d0 = 2, .i_len = 0, .i = .{ -1, -1 }, .j_len = 2, .j = .{ 15, 31 } },
    .{ .w = 1177, .a0 = 13, .d0 = 2, .i_len = 1, .i = .{ 21, -1 }, .j_len = 1, .j = .{ 22, -1 } },
    .{ .w = 1086, .a0 = 13, .d0 = 2, .i_len = 0, .i = .{ -1, -1 }, .j_len = 2, .j = .{ 0, 11 } },
    .{ .w = 2307, .a0 = 13, .d0 = 2, .i_len = 0, .i = .{ -1, -1 }, .j_len = 2, .j = .{ 18, 24 } },
};

const TPLS_H14 = [_]Tpl{
    .{ .w = 288, .a0 = 0, .d0 = 1, .i_len = 2, .i = .{ 0, 7 }, .j_len = 0, .j = .{ -1, -1 } },
    .{ .w = 43, .a0 = 0, .d0 = 1, .i_len = 2, .i = .{ 2, 10 }, .j_len = 0, .j = .{ -1, -1 } },
    .{ .w = 64, .a0 = 0, .d0 = 1, .i_len = 1, .i = .{ 8, -1 }, .j_len = 1, .j = .{ 22, -1 } },
    .{ .w = 16, .a0 = 1, .d0 = 1, .i_len = 2, .i = .{ 10, 14 }, .j_len = 0, .j = .{ -1, -1 } },
    .{ .w = 56, .a0 = 1, .d0 = 1, .i_len = 2, .i = .{ 12, 13 }, .j_len = 0, .j = .{ -1, -1 } },
    .{ .w = 312, .a0 = 1, .d0 = 1, .i_len = 1, .i = .{ 10, -1 }, .j_len = 1, .j = .{ 16, -1 } },
    .{ .w = 64, .a0 = 2, .d0 = 1, .i_len = 2, .i = .{ 5, 15 }, .j_len = 0, .j = .{ -1, -1 } },
    .{ .w = 28, .a0 = 2, .d0 = 1, .i_len = 1, .i = .{ 4, -1 }, .j_len = 1, .j = .{ 16, -1 } },
    .{ .w = 79, .a0 = 2, .d0 = 1, .i_len = 1, .i = .{ 6, -1 }, .j_len = 1, .j = .{ 18, -1 } },
    .{ .w = 19, .a0 = 2, .d0 = 1, .i_len = 1, .i = .{ 7, -1 }, .j_len = 1, .j = .{ 1, -1 } },
    .{ .w = 160, .a0 = 2, .d0 = 1, .i_len = 1, .i = .{ 8, -1 }, .j_len = 1, .j = .{ 1, -1 } },
    .{ .w = 164, .a0 = 2, .d0 = 1, .i_len = 1, .i = .{ 12, -1 }, .j_len = 1, .j = .{ 0, -1 } },
    .{ .w = 55, .a0 = 3, .d0 = 1, .i_len = 2, .i = .{ 6, 14 }, .j_len = 0, .j = .{ -1, -1 } },
    .{ .w = 102, .a0 = 3, .d0 = 1, .i_len = 2, .i = .{ 10, 15 }, .j_len = 0, .j = .{ -1, -1 } },
    .{ .w = 64, .a0 = 3, .d0 = 1, .i_len = 2, .i = .{ 12, 14 }, .j_len = 0, .j = .{ -1, -1 } },
    .{ .w = 239, .a0 = 3, .d0 = 1, .i_len = 1, .i = .{ 10, -1 }, .j_len = 1, .j = .{ 0, -1 } },
    .{ .w = 57, .a0 = 4, .d0 = 1, .i_len = 1, .i = .{ 7, -1 }, .j_len = 1, .j = .{ 19, -1 } },
    .{ .w = 4, .a0 = 4, .d0 = 1, .i_len = 1, .i = .{ 14, -1 }, .j_len = 1, .j = .{ 20, -1 } },
    .{ .w = 63, .a0 = 5, .d0 = 1, .i_len = 2, .i = .{ 5, 8 }, .j_len = 0, .j = .{ -1, -1 } },
    .{ .w = 54, .a0 = 5, .d0 = 1, .i_len = 2, .i = .{ 5, 10 }, .j_len = 0, .j = .{ -1, -1 } },
    .{ .w = 184, .a0 = 5, .d0 = 1, .i_len = 2, .i = .{ 8, 11 }, .j_len = 0, .j = .{ -1, -1 } },
    .{ .w = 63, .a0 = 5, .d0 = 1, .i_len = 2, .i = .{ 8, 14 }, .j_len = 0, .j = .{ -1, -1 } },
    .{ .w = 26, .a0 = 5, .d0 = 1, .i_len = 2, .i = .{ 13, 18 }, .j_len = 0, .j = .{ -1, -1 } },
    .{ .w = 128, .a0 = 5, .d0 = 1, .i_len = 1, .i = .{ 6, -1 }, .j_len = 1, .j = .{ 4, -1 } },
    .{ .w = 119, .a0 = 6, .d0 = 1, .i_len = 2, .i = .{ 6, 12 }, .j_len = 0, .j = .{ -1, -1 } },
    .{ .w = 64, .a0 = 6, .d0 = 1, .i_len = 2, .i = .{ 12, 19 }, .j_len = 0, .j = .{ -1, -1 } },
    .{ .w = 128, .a0 = 6, .d0 = 1, .i_len = 1, .i = .{ 9, -1 }, .j_len = 1, .j = .{ 5, -1 } },
    .{ .w = 182, .a0 = 6, .d0 = 1, .i_len = 1, .i = .{ 12, -1 }, .j_len = 1, .j = .{ 20, -1 } },
    .{ .w = 64, .a0 = 7, .d0 = 1, .i_len = 2, .i = .{ 8, 10 }, .j_len = 0, .j = .{ -1, -1 } },
    .{ .w = 44, .a0 = 7, .d0 = 1, .i_len = 2, .i = .{ 9, 10 }, .j_len = 0, .j = .{ -1, -1 } },
    .{ .w = 55, .a0 = 7, .d0 = 1, .i_len = 2, .i = .{ 11, 17 }, .j_len = 0, .j = .{ -1, -1 } },
    .{ .w = 54, .a0 = 7, .d0 = 1, .i_len = 2, .i = .{ 14, 15 }, .j_len = 0, .j = .{ -1, -1 } },
    .{ .w = 47, .a0 = 7, .d0 = 1, .i_len = 2, .i = .{ 17, 20 }, .j_len = 0, .j = .{ -1, -1 } },
    .{ .w = 255, .a0 = 7, .d0 = 1, .i_len = 1, .i = .{ 13, -1 }, .j_len = 1, .j = .{ 23, -1 } },
    .{ .w = 200, .a0 = 8, .d0 = 1, .i_len = 2, .i = .{ 15, 18 }, .j_len = 0, .j = .{ -1, -1 } },
    .{ .w = 28, .a0 = 9, .d0 = 1, .i_len = 2, .i = .{ 10, 11 }, .j_len = 0, .j = .{ -1, -1 } },
    .{ .w = 16391, .a0 = 9, .d0 = 1, .i_len = 2, .i = .{ 14, 16 }, .j_len = 0, .j = .{ -1, -1 } },
    .{ .w = 16264, .a0 = 9, .d0 = 1, .i_len = 1, .i = .{ 9, -1 }, .j_len = 1, .j = .{ 5, -1 } },
    .{ .w = 16408, .a0 = 9, .d0 = 1, .i_len = 1, .i = .{ 19, -1 }, .j_len = 1, .j = .{ 23, -1 } },
    .{ .w = 128, .a0 = 9, .d0 = 1, .i_len = 1, .i = .{ 21, -1 }, .j_len = 1, .j = .{ 23, -1 } },
    .{ .w = 36, .a0 = 10, .d0 = 1, .i_len = 2, .i = .{ 10, 22 }, .j_len = 0, .j = .{ -1, -1 } },
    .{ .w = 36, .a0 = 10, .d0 = 1, .i_len = 2, .i = .{ 11, 23 }, .j_len = 0, .j = .{ -1, -1 } },
    .{ .w = 106, .a0 = 10, .d0 = 1, .i_len = 2, .i = .{ 15, 18 }, .j_len = 0, .j = .{ -1, -1 } },
    .{ .w = 292, .a0 = 10, .d0 = 1, .i_len = 1, .i = .{ 14, -1 }, .j_len = 1, .j = .{ 8, -1 } },
    .{ .w = 23, .a0 = 10, .d0 = 1, .i_len = 1, .i = .{ 18, -1 }, .j_len = 1, .j = .{ 24, -1 } },
    .{ .w = 90, .a0 = 11, .d0 = 1, .i_len = 2, .i = .{ 16, 17 }, .j_len = 0, .j = .{ -1, -1 } },
    .{ .w = 64, .a0 = 11, .d0 = 1, .i_len = 2, .i = .{ 16, 22 }, .j_len = 0, .j = .{ -1, -1 } },
    .{ .w = 64, .a0 = 12, .d0 = 1, .i_len = 2, .i = .{ 12, 22 }, .j_len = 0, .j = .{ -1, -1 } },
    .{ .w = 74, .a0 = 12, .d0 = 1, .i_len = 2, .i = .{ 13, 18 }, .j_len = 0, .j = .{ -1, -1 } },
    .{ .w = 55, .a0 = 12, .d0 = 1, .i_len = 2, .i = .{ 14, 24 }, .j_len = 0, .j = .{ -1, -1 } },
    .{ .w = 83, .a0 = 12, .d0 = 1, .i_len = 2, .i = .{ 19, 25 }, .j_len = 0, .j = .{ -1, -1 } },
    .{ .w = 64, .a0 = 12, .d0 = 1, .i_len = 1, .i = .{ 17, -1 }, .j_len = 1, .j = .{ 3, -1 } },
    .{ .w = 64, .a0 = 13, .d0 = 1, .i_len = 2, .i = .{ 14, 25 }, .j_len = 0, .j = .{ -1, -1 } },
    .{ .w = 12, .a0 = 13, .d0 = 1, .i_len = 2, .i = .{ 17, 20 }, .j_len = 0, .j = .{ -1, -1 } },
    .{ .w = 64, .a0 = 13, .d0 = 1, .i_len = 2, .i = .{ 18, 25 }, .j_len = 0, .j = .{ -1, -1 } },
    .{ .w = 154, .a0 = 13, .d0 = 1, .i_len = 1, .i = .{ 20, -1 }, .j_len = 1, .j = .{ 12, -1 } },
    .{ .w = 128, .a0 = 0, .d0 = 2, .i_len = 2, .i = .{ 0, 26 }, .j_len = 0, .j = .{ -1, -1 } },
    .{ .w = 12, .a0 = 0, .d0 = 2, .i_len = 2, .i = .{ 8, 10 }, .j_len = 0, .j = .{ -1, -1 } },
    .{ .w = 64, .a0 = 0, .d0 = 2, .i_len = 0, .i = .{ -1, -1 }, .j_len = 2, .j = .{ 7, 21 } },
    .{ .w = 16264, .a0 = 0, .d0 = 2, .i_len = 0, .i = .{ -1, -1 }, .j_len = 2, .j = .{ 9, 13 } },
};

const Pat = struct {
    len: u8,
    vals: [3]i32,
};

fn gcdI32(a_in: i32, b_in: i32) i32 {
    var a: i32 = if (a_in < 0) -a_in else a_in;
    var b: i32 = if (b_in < 0) -b_in else b_in;
    while (b != 0) {
        const t = @mod(a, b);
        a = b;
        b = t;
    }
    return a;
}

fn canonPat(src: []const i32) Pat {
    var buf: [3]i32 = .{ 0, 0, 0 };
    var n: usize = 0;
    for (src) |x| {
        var dup = false;
        for (buf[0..n]) |y| {
            if (y == x) { dup = true; break; }
        }
        if (!dup) {
            buf[n] = x;
            n += 1;
        }
    }
    // Insertion sort up to 3 elements
    var idx: usize = 1;
    while (idx < n) : (idx += 1) {
        const key = buf[idx];
        var j: usize = idx;
        while (j > 0 and buf[j - 1] > key) : (j -= 1) {
            buf[j] = buf[j - 1];
        }
        buf[j] = key;
    }
    if (n > 0) {
        const m = buf[0];
        for (buf[0..n]) |*v| v.* -= m;
    }
    return .{ .len = @intCast(n), .vals = buf };
}

fn patEq(a: Pat, b: Pat) bool {
    if (a.len != b.len) return false;
    var i: usize = 0;
    while (i < a.len) : (i += 1) {
        if (a.vals[i] != b.vals[i]) return false;
    }
    return true;
}

const Entry = struct { pat: Pat, coeff: i128 };

fn addEntry(arr: *[512]Entry, count: *usize, p: Pat, c: i128) void {
    var i: usize = 0;
    while (i < count.*) : (i += 1) {
        if (patEq(arr[i].pat, p)) {
            arr[i].coeff += c;
            return;
        }
    }
    arr[count.*] = .{ .pat = p, .coeff = c };
    count.* += 1;
}

fn addAtom(norm: *[512]Entry, ncnt: *usize, abs_sum: *i128, raw_cnt: *usize, w: i128, cur_i: []const i32, cur_j: []const i32) void {
    if (cur_j.len == 0) {
        const aw: i128 = if (w < 0) -w else w;
        abs_sum.* += aw;
        raw_cnt.* += 1;
        addEntry(norm, ncnt, canonPat(cur_i), w);
        return;
    }
    addAtom(norm, ncnt, abs_sum, raw_cnt, w, cur_i, cur_j[1..]);
    var nxt: [3]i32 = .{ 0, 0, 0 };
    nxt[0] = cur_j[0];
    for (cur_i, 0..) |x, idx| nxt[idx + 1] = x;
    addAtom(norm, ncnt, abs_sum, raw_cnt, -w, nxt[0 .. cur_i.len + 1], cur_j[1..]);
}

fn verifySA2(
    k: i32,
    m_span: i32,
    primes: []const i32,
    tpls: []const Tpl,
    want_num: i128,
    want_den: i128,
    want_d: i128,
    want_y1: i128,
    want_cost: i128,
    want_e: i128,
) bool {
    var norm: [512]Entry = undefined;
    var ncnt: usize = 0;
    var abs_sum: i128 = 0;
    var raw_cnt: usize = 0;

    for (tpls) |t| {
        if (t.w <= 0 or t.d0 <= 0 or t.a0 + (k - 1) * t.d0 > m_span) return false;
        const i_sl = t.i[0..t.i_len];
        const j_sl = t.j[0..t.j_len];
        addAtom(&norm, &ncnt, &abs_sum, &raw_cnt, t.w * (@as(i128, k) - 1), i_sl, j_sl);
        var idx: i32 = 0;
        while (idx < k) : (idx += 1) {
            const x = t.a0 + idx * t.d0;
            var in_i = false;
            for (i_sl) |v| if (v == x) { in_i = true; break; };
            var in_j = false;
            for (j_sl) |v| if (v == x) { in_j = true; break; };
            if (in_i) {
                addAtom(&norm, &ncnt, &abs_sum, &raw_cnt, -t.w, i_sl, j_sl);
            } else if (!in_j) {
                var xi: [3]i32 = .{ x, 0, 0 };
                for (i_sl, 0..) |v, pos| xi[pos + 1] = v;
                addAtom(&norm, &ncnt, &abs_sum, &raw_cnt, -t.w, xi[0 .. i_sl.len + 1], j_sl);
            }
        }
    }
    if (abs_sum * @as(i128, m_span) != want_e) return false;

    var c0: i128 = 0;
    var c1: i128 = 0;
    var groups: [512]Entry = undefined;
    var gcnt: usize = 0;
    var cost: i128 = 0;

    var i: usize = 0;
    while (i < ncnt) : (i += 1) {
        const c = norm[i].coeff;
        if (c == 0) continue;
        const p = norm[i].pat;
        if (p.len == 0) {
            c0 = c;
        } else if (p.len == 1 and p.vals[0] == 0) {
            c1 = c;
        } else {
            var g: i32 = 0;
            var q: usize = 0;
            while (q < p.len) : (q += 1) g = gcdI32(g, p.vals[q]);
            var sh: Pat = .{ .len = p.len, .vals = .{ 0, 0, 0 } };
            q = 0;
            while (q < p.len) : (q += 1) sh.vals[q] = @divExact(p.vals[q], g);
            addEntry(&groups, &gcnt, sh, c);
            var rem = g;
            var nfac: i128 = 0;
            for (primes) |pr| {
                while (@mod(rem, pr) == 0) {
                    rem = @divExact(rem, pr);
                    nfac += 1;
                }
            }
            if (rem != 1) return false;
            const ac: i128 = if (c < 0) -c else c;
            cost += ac * nfac;
        }
    }
    if (c0 != want_d or c1 != want_y1) return false;
    if (c0 * want_den != (-c1) * want_num) return false;
    if (cost != want_cost) return false;
    var gi: usize = 0;
    while (gi < gcnt) : (gi += 1) {
        if (groups[gi].coeff > 0) return false;
    }
    return true;
}

fn mCap3(n: u32) u256 {
    const coeffs = [_]u256{ 12, 16, 21, 26 };
    var p3: u256 = 1;
    var i: u32 = 0;
    while (i < n / 4) : (i += 1) p3 *= 3;
    return coeffs[n % 4] * p3 + 672;
}

fn pow3(n: u32) u256 {
    var r: u256 = 1;
    var i: u32 = 0;
    while (i < n) : (i += 1) r *= 3;
    return r;
}

pub fn main() !void {
    std.debug.print("=== ZIG 0.17 (-OReleaseSafe) EXACT i128 VERIFIER (v0.23.0 CHAIN) ===\n", .{});

    const p11 = [_]i32{ 2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31 };
    const p14 = [_]i32{ 2, 3, 5, 7, 11, 13, 17, 19 };
    if (!verifySA2(11, 33, &p11, &TPLS_H11, 910, 1021, 164710, -184801, 1091953, 109753875)) return error.H11Failed;
    std.debug.print("  [PASS] SA_2(H_11) = 910/1021 (74 tpls, M=33, D=164710, y1=-184801, cost=1091953)\n", .{});

    if (!verifySA2(14, 26, &p14, &TPLS_H14, 2041, 2224, 212264, -231296, 1428243, 108562896)) return error.H14Failed;
    std.debug.print("  [PASS] SA_2(H_14) = 2041/2224 (60 tpls, M=26, D=212264, y1=-231296, cost=1428243)\n", .{});

    var k: i128 = 3;
    while (k <= 250) : (k += 1) {
        const w0 = k * (k - 1) * (k * k - 3 * k + 3);
        const w1 = 2 * (k - 1) * (k - 1) * (k - 1);
        const w2 = k * k - k + 1;
        if (-w0 + w1 * (k - 1) - w2 * (k - 1) * (k - 2) != 0) return error.S3CancelFailed;
        if (w0 * (3 * k - 1) - w1 * k * (2 * k - 3) + w2 * k * (k - 1) * (k - 3) != 0) return error.S2CancelFailed;
        const rook_d = k * k * k - 3 * k * k + 5 * k - 2;
        const rook_n = k * k * k - 4 * k * k + 6 * k - 3;
        const fac = k * (k - 1) * (k + 1);
        if (-w0 * (k + 1) * (3 * k - 2) + w1 * k * (k + 1) * (k - 2) != -fac * rook_d) return error.S1Failed;
        if (w0 * (k - 1) * (k + 2) * (k + 1) != fac * rook_n * (k + 2)) return error.DFailed;
    }
    std.debug.print("  [PASS] Universal 3-weight SA_2 dual verified exact for all k=3..250\n", .{});

    var n: u32 = 0;
    while (n <= 80) : (n += 1) {
        const m = mCap3(n);
        const nn = pow3(n);
        const m4 = m * m * m * m;
        if (m < 672 or 16848 * nn > m4) return error.BarrierHypFailed;
        if (m4 > @as(u256, 698) * 698 * 698 * 698 * nn) return error.GlobalBoundFailed;
        if (n >= 28) {
            if (m4 > @as(u256, 13) * 13 * 13 * 13 * nn) return error.Ge28BoundFailed;
            if (!(m * m * m < nn)) return error.CrossoverFailed;
        }
    }
    // 4 live negative tamper controls
    if (verifySA2(11, 33, &p11, &TPLS_H11, 909, 1021, 164710, -184801, 1091953, 109753875)) return error.Tamper1;
    if (verifySA2(14, 26, &p14, &TPLS_H14, 2040, 2224, 212264, -231296, 1428243, 108562896)) return error.Tamper2;
    const m26 = mCap3(26);
    if (m26 * m26 * m26 < pow3(26)) return error.Tamper3;
    var bad11 = TPLS_H11;
    bad11[0].w += 1;
    if (verifySA2(11, 33, &p11, &bad11, 910, 1021, 164710, -184801, 1091953, 109753875)) return error.Tamper4;

    std.debug.print("  [PASS] Lasserre3CapSet mCap3(n) verified n=0..80 (u256, mCap3(28)={d}, mCap3(26)={d}) + 4/4 live tampers rejected\n", .{ mCap3(28), m26 });
    std.debug.print("ZIG_V023_CAPSET_SA_ALL_PASS\n", .{});
}
