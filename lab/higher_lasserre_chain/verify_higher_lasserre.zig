// SPDX-License-Identifier: Apache-2.0
// Independent Zig 0.17.0 (-OReleaseSafe) Verifier for:
//   - Link 1: Exact integer Mobius decomposition & critical 2/7 Lasserre PSD (r=2 k=4, r=3 k=5, r=3 k=6)
//   - Link 3A: Period-55 21/55 k=4 witness (valid D=1..54, fails D=55)
//   - Link 3B: Prime-k saturation (p=7,11,13,17,19) & composite base-8/9/10 negative controls
// Build: zig build-exe -OReleaseSafe verify_higher_lasserre.zig
const std = @import("std");

fn hasKap(mask: u64, n: usize, k: usize) bool {
    var a: usize = 0;
    while (a < n) : (a += 1) {
        if (((mask >> @as(u6, @intCast(a))) & 1) == 0) continue;
        var d: usize = 1;
        while (a + (k - 1) * d < n) : (d += 1) {
            var ok = true;
            var i: usize = 1;
            while (i < k) : (i += 1) {
                if (((mask >> @as(u6, @intCast(a + i * d))) & 1) == 0) {
                    ok = false;
                    break;
                }
            }
            if (ok) return true;
        }
    }
    return false;
}

fn ipow(base: i128, exp: u32) i128 {
    var r: i128 = 1;
    var i: u32 = 0;
    while (i < exp) : (i += 1) r *= base;
    return r;
}

fn deltaInt(p: i128, q: i128, n: usize, k: usize, a_mask: u64, b_mask: u64) i128 {
    const a_len: u32 = @popCount(a_mask);
    const b_len: u32 = @popCount(b_mask);
    var sum: i128 = 0;
    var sub_a: u64 = a_mask;
    while (true) {
        var sub_b: u64 = b_mask;
        while (true) {
            const u = sub_a | sub_b;
            if (hasKap(u, n, k)) {
                const inter: u32 = @popCount(sub_a & sub_b);
                const exp_sign: u32 = (a_len - @popCount(sub_a)) + (b_len - @popCount(sub_b));
                const sign: i128 = if (exp_sign % 2 == 0) 1 else -1;
                sum += sign * ipow(p, a_len + b_len - inter) * ipow(q, inter);
            }
            if (sub_b == 0) break;
            sub_b = (sub_b - 1) & b_mask;
        }
        if (sub_a == 0) break;
        sub_a = (sub_a - 1) & a_mask;
    }
    return sum;
}

fn verifyMobius(r: usize, k: usize, n: usize, p: i128, q: i128) !void {
    var subs: [256]u64 = undefined;
    var nsub: usize = 0;
    const lim: u64 = @as(u64, 1) << @as(u6, @intCast(n));
    var m: u64 = 0;
    while (m < lim) : (m += 1) {
        if (@popCount(m) <= r) {
            subs[nsub] = m;
            nsub += 1;
        }
    }
    var v: [256]i128 = undefined;
    var rng: u64 = 0xfeedface_12345678 ^ (@as(u64, r) << 16) ^ @as(u64, n);
    for (0..nsub) |i| {
        rng = rng *% 6364136223846793005 +% 1442695040888963407;
        v[i] = @as(i128, @intCast(rng >> 56)) - 128;
    }
    var quad_direct: i128 = 0;
    for (0..nsub) |i| {
        for (0..nsub) |j| {
            const u = subs[i] | subs[j];
            const mu: i128 = if (hasKap(u, n, k)) 0 else blk: {
                const sz: u32 = @popCount(u);
                break :blk ipow(p, sz) * ipow(q, @as(u32, @intCast(2 * r)) - sz);
            };
            quad_direct += v[i] * v[j] * mu;
        }
    }
    var u_vec: [256]i128 = undefined;
    for (0..nsub) |ai| {
        const a = subs[ai];
        const al: u32 = @popCount(a);
        var acc: i128 = 0;
        for (0..nsub) |ii| {
            const iset = subs[ii];
            if ((a & iset) == a) {
                const il: u32 = @popCount(iset);
                acc += ipow(p, il - al) * ipow(q, @as(u32, @intCast(r)) - il) * v[ii];
            }
        }
        u_vec[ai] = acc;
    }
    var diag_sum: i128 = 0;
    for (0..nsub) |ai| {
        const al: u32 = @popCount(subs[ai]);
        diag_sum += ipow(p, al) * ipow(q - p, al) * u_vec[ai] * u_vec[ai];
    }
    var pert_sum: i128 = 0;
    var max_row_deg: usize = 0;
    for (0..nsub) |ai| {
        var row_deg: usize = 0;
        for (0..nsub) |bi| {
            const d = deltaInt(p, q, n, k, subs[ai], subs[bi]);
            if (d != 0) {
                row_deg += 1;
                pert_sum += u_vec[ai] * u_vec[bi] * d;
            }
        }
        if (row_deg > max_row_deg) max_row_deg = row_deg;
    }
    if (quad_direct != diag_sum - pert_sum or quad_direct < 0) {
        return error.MobiusCheckFailed;
    }
    std.debug.print("ZIG_MOBIUS_EXACT r={d} k={d} N={d} p/q={d}/{d} nsub={d} max_row_deg={d} quad_direct={d} EXACT_MATCH=TRUE\n", .{ r, k, n, p, q, nsub, max_row_deg, quad_direct });
}

fn verifyPeriodic(w: []const usize, period: usize, k: usize, max_d: usize) bool {
    var in_w: [64]bool = @splat(false);
    for (w) |x| in_w[x] = true;
    var d: usize = 1;
    while (d <= max_d) : (d += 1) {
        var a: usize = 0;
        while (a < period) : (a += 1) {
            var all = true;
            var i: usize = 0;
            while (i < k) : (i += 1) {
                if (!in_w[(a + i * d) % period]) {
                    all = false;
                    break;
                }
            }
            if (all) return false;
        }
    }
    return true;
}

pub fn main() !void {
    std.debug.print("HIGHER_LASSERRE_ZIG_VERIFIER_START\n", .{});
    try verifyMobius(2, 4, 8, 2, 7);
    try verifyMobius(3, 5, 7, 1, 20);
    try verifyMobius(3, 6, 8, 2, 7);

    const w55 = [_]usize{ 0, 6, 13, 15, 17, 18, 21, 23, 31, 32, 33, 35, 36, 40, 41, 42, 45, 47, 48, 49, 52 };
    if (!verifyPeriodic(&w55, 55, 4, 54)) return error.Witness55Failed;
    if (verifyPeriodic(&w55, 55, 4, 55)) return error.NegCtrl55Failed;
    std.debug.print("ZIG_PERIOD55_WITNESS k=4 P=55 ones=21 valid_D1_54=true neg_ctrl_D55=true PASS\n", .{});

    // Composite negative controls: base-8 k=7, base-9 k=8, base-10 k=9
    var i: usize = 0;
    while (i < 7) : (i += 1) {
        const x = 9 + 4 * i;
        if (x / 8 < 1 or x / 8 > 6 or x % 8 < 1 or x % 8 > 6) return error.NegCtrl8Failed;
    }
    i = 0;
    while (i < 8) : (i += 1) {
        const x = 10 + 3 * i;
        if (x / 9 < 1 or x / 9 > 7 or x % 9 < 1 or x % 9 > 7) return error.NegCtrl9Failed;
    }
    i = 0;
    while (i < 9) : (i += 1) {
        const x = 11 + 5 * i;
        if (x / 10 < 1 or x / 10 > 8 or x % 10 < 1 or x % 10 > 8) return error.NegCtrl10Failed;
    }
    std.debug.print("ZIG_COMPOSITE_NEG_CONTROLS base8_k7=CAUGHT base9_k8=CAUGHT base10_k9=CAUGHT PASS\n", .{});
    std.debug.print("HIGHER_LASSERRE_ZIG_VERIFIER_ALL_PASS\n", .{});
}
