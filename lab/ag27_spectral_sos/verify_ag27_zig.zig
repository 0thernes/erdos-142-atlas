// SPDX-License-Identifier: Apache-2.0
// Clean-room Zig 0.17 (-OReleaseSafe) + Inline x86-64 `popcntq` ASM Cross-Verifier
// for Erdős #142 Atlas AG27 / Paper 19 Four-Link Spectral & Super-Critical SoS Chain
// Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)

const std = @import("std");

fn asmPopcnt64(x: u64) u64 {
    return asm ("popcntq %[x], %[res]"
        : [res] "=r" (-> u64),
        : [x] "r" (x),
    );
}

const FiberSpec = struct { p1: u8, p2: u8, p3: u8, b1: bool };

const FIBER_SPEC_428 = [32]FiberSpec{
    .{ .p1 = 21, .p2 = 0, .p3 = 0, .b1 = true },
    .{ .p1 = 2, .p2 = 24, .p3 = 0, .b1 = false },
    .{ .p1 = 7, .p2 = 25, .p3 = 0, .b1 = false },
    .{ .p1 = 28, .p2 = 0, .p3 = 0, .b1 = true },
    .{ .p1 = 11, .p2 = 0, .p3 = 0, .b1 = true },
    .{ .p1 = 30, .p2 = 0, .p3 = 0, .b1 = true },
    .{ .p1 = 15, .p2 = 0, .p3 = 0, .b1 = true },
    .{ .p1 = 26, .p2 = 0, .p3 = 0, .b1 = true },
    .{ .p1 = 13, .p2 = 0, .p3 = 0, .b1 = true },
    .{ .p1 = 2, .p2 = 4, .p3 = 16, .b1 = false },
    .{ .p1 = 7, .p2 = 8, .p3 = 16, .b1 = false },
    .{ .p1 = 16, .p2 = 0, .p3 = 0, .b1 = true },
    .{ .p1 = 2, .p2 = 0, .p3 = 0, .b1 = true },
    .{ .p1 = 3, .p2 = 0, .p3 = 0, .b1 = true },
    .{ .p1 = 6, .p2 = 0, .p3 = 0, .b1 = true },
    .{ .p1 = 3, .p2 = 4, .p3 = 0, .b1 = false },
    .{ .p1 = 4, .p2 = 0, .p3 = 0, .b1 = true },
    .{ .p1 = 3, .p2 = 4, .p3 = 24, .b1 = false },
    .{ .p1 = 2, .p2 = 0, .p3 = 0, .b1 = true },
    .{ .p1 = 1, .p2 = 0, .p3 = 0, .b1 = true },
    .{ .p1 = 19, .p2 = 0, .p3 = 0, .b1 = true },
    .{ .p1 = 10, .p2 = 0, .p3 = 0, .b1 = true },
    .{ .p1 = 23, .p2 = 0, .p3 = 0, .b1 = true },
    .{ .p1 = 14, .p2 = 0, .p3 = 0, .b1 = true },
    .{ .p1 = 25, .p2 = 0, .p3 = 0, .b1 = true },
    .{ .p1 = 7, .p2 = 18, .p3 = 0, .b1 = false },
    .{ .p1 = 7, .p2 = 8, .p3 = 0, .b1 = false },
    .{ .p1 = 8, .p2 = 0, .p3 = 0, .b1 = true },
    .{ .p1 = 4, .p2 = 27, .p3 = 0, .b1 = false },
    .{ .p1 = 18, .p2 = 0, .p3 = 0, .b1 = true },
    .{ .p1 = 27, .p2 = 0, .p3 = 0, .b1 = true },
    .{ .p1 = 22, .p2 = 0, .p3 = 0, .b1 = true },
};

fn parityDot(x: u8, y: u8) bool {
    return (asmPopcnt64(@as(u64, x & y)) & 1) == 1;
}

fn z4Add5(a: usize, b: usize) usize {
    const c1 = a >> 5;
    const v1 = a & 31;
    const c2 = b >> 5;
    const v2 = b & 31;
    return ((c1 ^ c2) << 5) | ((v1 ^ v2) ^ (c1 & c2));
}

fn ceilKthRoot(k: u32, n: u64) u64 {
    var t: u64 = 1;
    while (std.math.pow(u64, t, k) < n) : (t += 1) {}
    return t;
}

pub fn main(init: std.process.Init) !void {
    var out_buf: [8192]u8 = undefined;
    var out_w = std.Io.File.stdout().writer(init.io, &out_buf);
    const out = &out_w.interface;

    // 1. Exhaustive 1024 x 1023 4-AP-free verification of the 428 witness
    var mem: [1024]bool = @splat(false);
    var card: usize = 0;
    var n16: usize = 0;
    var n8: usize = 0;
    var n4: usize = 0;
    for (0..32) |c| {
        const sp = FIBER_SPEC_428[c];
        var fc: usize = 0;
        for (0..32) |v_u| {
            const v: u8 = @intCast(v_u);
            const ok = (parityDot(sp.p1, v) == sp.b1) and !parityDot(sp.p2, v) and !parityDot(sp.p3, v);
            mem[(c << 5) | v_u] = ok;
            if (ok) {
                fc += 1;
                card += 1;
            }
        }
        if (fc == 16) n16 += 1 else if (fc == 8) n8 += 1 else if (fc == 4) n4 += 1 else unreachable;
    }
    std.debug.assert(card == 428 and n16 == 23 and n8 == 6 and n4 == 3);
    for (0..1024) |a| {
        if (!mem[a]) continue;
        for (1..1024) |g| {
            const a1 = z4Add5(a, g);
            if (!mem[a1]) continue;
            const a2 = z4Add5(a1, g);
            if (a2 == a or !mem[a2]) continue;
            const a3 = z4Add5(a2, g);
            std.debug.assert(!mem[a3]);
        }
    }

    // 2. Folded 7-cube Q_7 exact Walsh-Hoffman Parseval spectrum (using asmPopcnt64)
    const gens = [7]u8{ 1, 2, 4, 8, 16, 32, 63 };
    var w_ind: [64]bool = @splat(false);
    var w_card: usize = 0;
    for (0..64) |x_u| {
        const pc = asmPopcnt64(@as(u64, x_u));
        if (pc == 0 or pc == 2 or pc == 5) {
            w_ind[x_u] = true;
            w_card += 1;
        }
    }
    std.debug.assert(w_card == 22);
    for (0..64) |x_u| {
        if (w_ind[x_u]) {
            for (gens) |d| std.debug.assert(!w_ind[x_u ^ @as(usize, d)]);
        }
    }
    var parseval: i128 = 0;
    var weighted: i128 = 0;
    var min_eig: i128 = 100;
    for (0..64) |chi_u| {
        const chi: u8 = @intCast(chi_u);
        var hat: i128 = 0;
        for (0..64) |x_u| {
            if (w_ind[x_u]) {
                hat += if (parityDot(chi, @intCast(x_u))) @as(i128, -1) else @as(i128, 1);
            }
        }
        var s_chi: i128 = 0;
        for (gens) |d| {
            s_chi += if (parityDot(chi, d)) @as(i128, -1) else @as(i128, 1);
        }
        if (s_chi < min_eig) min_eig = s_chi;
        parseval += hat * hat;
        weighted += s_chi * hat * hat;
    }
    std.debug.assert(parseval == 64 * 22 and weighted == 0 and min_eig == -5);

    // 3. Projective incidence + macroscopic collapse + ceilKthRoot
    for (1..32) |x_u| {
        var inc: usize = 0;
        for (1..32) |psi_u| {
            if (!parityDot(@intCast(psi_u), @intCast(x_u))) inc += 1;
        }
        std.debug.assert(inc == 15);
    }
    const ub6: u64 = 49 * 32 + (64 - 49) * ((5 * 64) / 12);
    const ub7: u64 = 64 * 64 + (128 - 64) * ((5 * 128) / 12);
    const ub10: u64 = 121 * 512 + (1024 - 121) * ((9 * 1024) / 20);
    std.debug.assert(ub6 == 1958 and ub7 == 7488 and ub10 == 477332);

    for (3..8) |k_u| {
        const k: u32 = @intCast(k_u);
        for (0..501) |n_u| {
            const n: u64 = @intCast(n_u);
            const t = ceilKthRoot(k, n);
            std.debug.assert(t >= 1 and n <= std.math.pow(u64, t, k));
            if (n >= 1) std.debug.assert(std.math.pow(u64, t - 1, k) < n);
        }
    }

    try out.print("=== ZIG 0.17 (-OReleaseSafe) + x86-64 popcntq ASM AG27 AUDIT: PASS ===\n", .{});
    try out.print("  (Z/4Z)^5 428 witness: card={d}, fibers=({d}x16, {d}x8, {d}x4), 0 4-APs\n", .{ card, n16, n8, n4 });
    try out.print("  Folded 7-cube Q_7: card={d}, Parseval={d}, weighted={d}, min_eig={d}, Hoffman<=26\n", .{ w_card, parseval, weighted, min_eig });
    try out.print("  Macroscopic collapse: n=6->{d}, n=7->{d}, n=10->{d}; ceilKthRoot 2505/2505 PASS\n", .{ ub6, ub7, ub10 });
    try out.flush();
}
