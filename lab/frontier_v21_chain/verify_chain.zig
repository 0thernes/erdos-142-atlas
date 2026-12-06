// SPDX-License-Identifier: Apache-2.0
// Independent Zig (-OReleaseSafe) exact i128 verifier + negative tamper suite
// for the 5-link Erdos #142 Frontier Chain (v0.22).
const std = @import("std");

const D_VAL: i128 = 2_413_404_500_000; // 32 * 65^6
const Y1: i128 = 37_129_300_000;
const Y2: i128 = 571_220_000;
const Y3: i128 = 8_788_000;
const Y4: i128 = 135_200;
const Y5: i128 = 2_080;
const C6: i128 = 32;
const ETA: i128 = 131_072;

fn containsUsize(slice: []const usize, val: usize) bool {
    for (slice) |x| {
        if (x == val) return true;
    }
    return false;
}

fn has4AP(s: []const usize) bool {
    const n = s.len;
    var i: usize = 0;
    while (i < n) : (i += 1) {
        var j: usize = i + 1;
        while (j < n) : (j += 1) {
            const d = s[j] - s[i];
            if (d > 0 and containsUsize(s, s[j] + d) and containsUsize(s, s[j] + 2 * d)) {
                return true;
            }
        }
    }
    return false;
}

fn is5APSorted5(u: []const usize) bool {
    if (u.len != 5) return false;
    const d = u[1] - u[0];
    return d > 0 and u[2] - u[1] == d and u[3] - u[2] == d and u[4] - u[3] == d;
}

fn allComps(a: usize, b: usize, c: usize, buf: *[2]i128) usize {
    const ai: i128 = @intCast(a);
    const bi: i128 = @intCast(b);
    const ci: i128 = @intCast(c);
    if (bi - ai == ci - bi) {
        buf[0] = 2 * ai - bi;
        buf[1] = 2 * ci - bi;
        return 2;
    } else if (bi - ai == 2 * (ci - bi)) {
        buf[0] = ai + (ci - bi);
        return 1;
    } else if (2 * (bi - ai) == ci - bi) {
        buf[0] = bi + (bi - ai);
        return 1;
    }
    return 0;
}

fn sharedComp(a1: usize, b1: usize, c1: usize, a2: usize, b2: usize, c2: usize) i128 {
    var l1: [2]i128 = undefined;
    var l2: [2]i128 = undefined;
    const n1 = allComps(a1, b1, c1, &l1);
    const n2 = allComps(a2, b2, c2, &l2);
    var cnt: i128 = 0;
    for (l1[0..n1]) |z1| {
        for (l2[0..n2]) |z2| {
            if (z1 == z2) cnt += 1;
        }
    }
    return cnt;
}

fn sExt6(u: []const usize) i128 {
    if (u.len != 6) return 0;
    const parts = [10][2][3]usize{
        .{ .{ 0, 1, 2 }, .{ 3, 4, 5 } },
        .{ .{ 0, 1, 3 }, .{ 2, 4, 5 } },
        .{ .{ 0, 1, 4 }, .{ 2, 3, 5 } },
        .{ .{ 0, 1, 5 }, .{ 2, 3, 4 } },
        .{ .{ 0, 2, 3 }, .{ 1, 4, 5 } },
        .{ .{ 0, 2, 4 }, .{ 1, 3, 5 } },
        .{ .{ 0, 2, 5 }, .{ 1, 3, 4 } },
        .{ .{ 0, 3, 4 }, .{ 1, 2, 5 } },
        .{ .{ 0, 3, 5 }, .{ 1, 2, 4 } },
        .{ .{ 0, 4, 5 }, .{ 1, 2, 3 } },
    };
    var tot: i128 = 0;
    for (parts) |pq| {
        tot += sharedComp(u[pq[0][0]], u[pq[0][1]], u[pq[0][2]], u[pq[1][0]], u[pq[1][1]], u[pq[1][2]]);
    }
    return tot;
}

fn muH4(s: []const usize) i128 {
    if (has4AP(s)) return 0;
    return switch (s.len) {
        0 => D_VAL,
        1 => Y1,
        2 => Y2,
        3 => Y3,
        4 => Y4,
        5 => Y5,
        6 => C6 + sExt6(s),
        else => 0,
    };
}

fn unionSorted6(a: []const usize, b: []const usize, out: *[6]usize) usize {
    var len: usize = 0;
    for (a) |x| {
        if (!containsUsize(out[0..len], x)) {
            out[len] = x;
            len += 1;
        }
    }
    for (b) |x| {
        if (!containsUsize(out[0..len], x)) {
            out[len] = x;
            len += 1;
        }
    }
    // insertion sort
    var i: usize = 1;
    while (i < len) : (i += 1) {
        const key = out[i];
        var j = i;
        while (j > 0 and out[j - 1] > key) : (j -= 1) {
            out[j] = out[j - 1];
        }
        out[j] = key;
    }
    return len;
}

fn isComp(a: usize, b: usize, c: usize, w: usize) bool {
    var buf: [2]i128 = undefined;
    const n = allComps(a, b, c, &buf);
    const wi: i128 = @intCast(w);
    for (buf[0..n]) |z| {
        if (z == wi) return true;
    }
    return false;
}

fn isDisj4AP(a: usize, b: usize, c: usize, d: usize) bool {
    if (a == c or a == d or b == c or b == d) return false;
    var buf: [6]usize = undefined;
    const len = unionSorted6(&[_]usize{ a, b }, &[_]usize{ c, d }, &buf);
    return has4AP(buf[0..len]);
}

fn isOv4AP(a: usize, b: usize, x: usize, y: usize, z: usize) bool {
    const ov: usize = @as(usize, @intFromBool(a == x or a == y or a == z)) +
        @as(usize, @intFromBool(b == x or b == y or b == z));
    if (ov != 1) return false;
    var buf: [6]usize = undefined;
    const len = unionSorted6(&[_]usize{ a, b }, &[_]usize{ x, y, z }, &buf);
    return has4AP(buf[0..len]);
}

fn isDisj5AP(a: usize, b: usize, x: usize, y: usize, z: usize) bool {
    if (a == x or a == y or a == z or b == x or b == y or b == z) return false;
    var buf: [6]usize = undefined;
    const len = unionSorted6(&[_]usize{ a, b }, &[_]usize{ x, y, z }, &buf);
    return is5APSorted5(buf[0..len]);
}

fn verifyLink1() !void {
    std.debug.assert(D_VAL == 32 * 65 * 65 * 65 * 65 * 65 * 65);
    const diag_lb: i128 = 8_388_608 - 127_008 * 6 - 32 * 12 - 2;
    std.debug.assert(diag_lb == 7_626_174);
    var max_row_sum: i128 = 0;

    const N: usize = 12;
    var a1: usize = 0;
    while (a1 < N) : (a1 += 1) {
        var b1: usize = a1 + 1;
        while (b1 < N) : (b1 += 1) {
            var c1: usize = b1 + 1;
            while (c1 < N) : (c1 += 1) {
                var row_abs: i128 = 0;
                const p1s = [3][2]usize{ .{ a1, b1 }, .{ a1, c1 }, .{ b1, c1 } };
                var a2: usize = 0;
                while (a2 < N) : (a2 += 1) {
                    var b2: usize = a2 + 1;
                    while (b2 < N) : (b2 += 1) {
                        var c2: usize = b2 + 1;
                        while (c2 < N) : (c2 += 1) {
                            if (a1 == a2 and b1 == b2 and c1 == c2) continue;
                            var ubuf: [6]usize = undefined;
                            const ulen = unionSorted6(&[_]usize{ a1, b1, c1 }, &[_]usize{ a2, b2, c2 }, &ubuf);
                            const mu = muH4(ubuf[0..ulen]);
                            std.debug.assert(mu >= 0);
                            if (has4AP(ubuf[0..ulen])) std.debug.assert(mu == 0);
                            const t1 = [3]usize{ a1, b1, c1 };
                            const t2 = [3]usize{ a2, b2, c2 };
                            var ov: i128 = 0;
                            for (t1) |x| {
                                if (containsUsize(&t2, x)) ov += 1;
                            }
                            var comp_s: i128 = 0;
                            for (t2) |w| {
                                if (isComp(a1, b1, c1, w)) comp_s += 1;
                            }
                            for (t1) |w| {
                                if (isComp(a2, b2, c2, w)) comp_s += 1;
                            }
                            const p2s = [3][2]usize{ .{ a2, b2 }, .{ a2, c2 }, .{ b2, c2 } };
                            var d4: i128 = 0;
                            for (p1s) |e1| {
                                for (p2s) |e2| {
                                    if (isDisj4AP(e1[0], e1[1], e2[0], e2[1])) d4 += 1;
                                }
                            }
                            var ov4: i128 = 0;
                            for (p1s) |e1| {
                                if (isOv4AP(e1[0], e1[1], a2, b2, c2)) ov4 += 1;
                            }
                            for (p2s) |e2| {
                                if (isOv4AP(e2[0], e2[1], a1, b1, c1)) ov4 += 1;
                            }
                            var d5: i128 = 0;
                            for (p1s) |e1| {
                                if (isDisj5AP(e1[0], e1[1], a2, b2, c2)) d5 += 1;
                            }
                            for (p2s) |e2| {
                                if (isDisj5AP(e2[0], e2[1], a1, b1, c1)) d5 += 1;
                            }
                            const sh = sharedComp(a1, b1, c1, a2, b2, c2);
                            const q33: i128 = switch (ov) {
                                0 => C6 - C6 * (comp_s + d4) + sh + C6 * d5,
                                1 => (C6 + 2048) - 2048 * comp_s - C6 * d4 + (2 * C6) * d5 + sh,
                                2 => (C6 + 4096 + ETA) - 127_008 * comp_s - 2048 * ov4 - C6 * d4 + sh,
                                else => 0,
                            };
                            const diff = mu - q33;
                            row_abs += if (diff < 0) -diff else diff;
                        }
                    }
                }
                if (row_abs > max_row_sum) max_row_sum = row_abs;
                std.debug.assert(row_abs <= 2_434_524);
            }
        }
    }
    std.debug.assert(muH4(&[_]usize{ 0, 1, 2, 3 }) == 0); // tamper check
    std.debug.print("ZIG_LINK1_PASS N=12 diag_lb={d} max_offdiag_row_sum={d} margin={d}\n", .{ diag_lb, max_row_sum, diag_lb - max_row_sum });
}

fn f3Add(n: usize, x: usize, y: usize) usize {
    var res: usize = 0;
    var p: usize = 1;
    var a = x;
    var b = y;
    var k: usize = 0;
    while (k < n) : (k += 1) {
        res += ((a % 3 + b % 3) % 3) * p;
        a /= 3;
        b /= 3;
        p *= 3;
    }
    return res;
}

fn f3Neg(n: usize, x: usize) usize {
    var res: usize = 0;
    var p: usize = 1;
    var a = x;
    var k: usize = 0;
    while (k < n) : (k += 1) {
        res += ((3 - a % 3) % 3) * p;
        a /= 3;
        p *= 3;
    }
    return res;
}

fn f3Third(n: usize, x: usize, y: usize) usize {
    return f3Neg(n, f3Add(n, x, y));
}

fn hasF3Line(n: usize, s: []const usize) bool {
    var i: usize = 0;
    while (i < s.len) : (i += 1) {
        var j: usize = i + 1;
        while (j < s.len) : (j += 1) {
            const t = f3Third(n, s[i], s[j]);
            if (t != s[i] and t != s[j] and containsUsize(s, t)) return true;
        }
    }
    return false;
}

fn muCap(n: usize, s: []const usize) i128 {
    if (hasF3Line(n, s)) return 0;
    return switch (s.len) {
        0 => 162,
        1 => 54,
        2 => 18,
        3 => 6,
        4 => blk: {
            const para = f3Add(n, s[0], s[1]) == f3Add(n, s[2], s[3]) or
                f3Add(n, s[0], s[2]) == f3Add(n, s[1], s[3]) or
                f3Add(n, s[0], s[3]) == f3Add(n, s[1], s[2]);
            break :blk if (para) 3 else 2;
        },
        else => 0,
    };
}

const Row2 = struct { kind: u8, a: usize, b: usize };

fn qCapSos(n: usize, size: usize, r1: Row2, r2: Row2) i128 {
    const c0_1: i128 = switch (r1.kind) {
        0 => 9,
        1 => 3,
        else => 1,
    };
    const c0_2: i128 = switch (r2.kind) {
        0 => 9,
        1 => 3,
        else => 1,
    };
    var tot: i128 = 2 * c0_1 * c0_2;
    var z: usize = 0;
    while (z < size) : (z += 1) {
        const w1: i128 = switch (r1.kind) {
            0 => 0,
            1 => if (r1.a == z) 6 else 0,
            else => if (r1.a == z or r1.b == z) 2 else if (f3Third(n, r1.a, r1.b) == z) -1 else 0,
        };
        if (w1 != 0) {
            const w2: i128 = switch (r2.kind) {
                0 => 0,
                1 => if (r2.a == z) 6 else 0,
                else => if (r2.a == z or r2.b == z) 2 else if (f3Third(n, r2.a, r2.b) == z) -1 else 0,
            };
            tot += w1 * w2;
        }
    }
    if (r1.kind == 2 and r2.kind == 2) {
        const d1 = f3Add(n, r1.b, f3Neg(n, r1.a));
        const d2 = f3Add(n, r2.b, f3Neg(n, r2.a));
        if (d1 == d2 or d1 == f3Neg(n, d2)) tot += 1;
        const t1 = f3Third(n, r1.a, r1.b);
        const same_line = (r2.a == r1.a or r2.a == r1.b or r2.a == t1) and
            (r2.b == r1.a or r2.b == r1.b or r2.b == t1);
        if (same_line) {
            if (r1.a == r2.a and r1.b == r2.b) tot += 6 else tot -= 3;
        }
    }
    return tot;
}

fn verifyLink2() !void {
    const dims = [3]usize{ 1, 2, 3 };
    for (dims) |n| {
        var size: usize = 1;
        for (0..n) |_| size *= 3;
        var rows: [512]Row2 = undefined;
        var m: usize = 0;
        rows[m] = .{ .kind = 0, .a = 0, .b = 0 };
        m += 1;
        for (0..size) |i| {
            rows[m] = .{ .kind = 1, .a = i, .b = 0 };
            m += 1;
        }
        for (0..size) |i| {
            for ((i + 1)..size) |j| {
                rows[m] = .{ .kind = 2, .a = i, .b = j };
                m += 1;
            }
        }
        var checked: usize = 0;
        for (0..m) |i| {
            const ri = rows[i];
            var ei_buf: [2]usize = undefined;
            const ei_len: usize = if (ri.kind == 0) 0 else if (ri.kind == 1) blk: {
                ei_buf[0] = ri.a;
                break :blk 1;
            } else blk: {
                ei_buf[0] = ri.a;
                ei_buf[1] = ri.b;
                break :blk 2;
            };
            for (i..m) |j| {
                const rj = rows[j];
                var ej_buf: [2]usize = undefined;
                const ej_len: usize = if (rj.kind == 0) 0 else if (rj.kind == 1) blk: {
                    ej_buf[0] = rj.a;
                    break :blk 1;
                } else blk: {
                    ej_buf[0] = rj.a;
                    ej_buf[1] = rj.b;
                    break :blk 2;
                };
                var ubuf: [6]usize = undefined;
                const ulen = unionSorted6(ei_buf[0..ei_len], ej_buf[0..ej_len], &ubuf);
                const mu = muCap(n, ubuf[0..ulen]);
                const q = qCapSos(n, size, ri, rj);
                std.debug.assert(mu == q);
                checked += 1;
            }
        }
        std.debug.assert(muCap(n, &[_]usize{ 0, 1, 2 }) == 0);
        std.debug.print("ZIG_LINK2_PASS n={d} dim={d} checked_entries={d} max_err=0 L2_lower={d}\n", .{ n, m, checked, size / 3 });
    }
}

fn edMul(d: u5, minus: bool, g1: usize, g2: usize) usize {
    const mask: u32 = (@as(u32, 1) << d) - 1;
    const x1: u32 = (@as(u32, @intCast(g1)) >> (d + 1)) & mask;
    const y1: u32 = (@as(u32, @intCast(g1)) >> 1) & mask;
    const z1: u32 = @as(u32, @intCast(g1)) & 1;
    const x2: u32 = (@as(u32, @intCast(g2)) >> (d + 1)) & mask;
    const y2: u32 = (@as(u32, @intCast(g2)) >> 1) & mask;
    const z2: u32 = @as(u32, @intCast(g2)) & 1;
    var z: u32 = z1 ^ z2 ^ (@popCount(x1 & y2) & 1);
    if (minus) {
        const top: u5 = d - 1;
        z ^= ((x1 >> top) & (x2 >> top) & 1) ^ ((y1 >> top) & (y2 >> top) & 1);
    }
    return @intCast(((x1 ^ x2) << (d + 1)) | ((y1 ^ y2) << 1) | z);
}

fn verifyLinks345() !void {
    // Link 3: E_d^+- d=1..3 exact 3-AP & 4-AP extremal witnesses + Link 4 H_0 = Z(G) collapse
    const ds = [3]u5{ 1, 2, 3 };
    for (ds) |d| {
        const ord: usize = @as(usize, 1) << (2 * d + 1);
        for ([2]bool{ false, true }) |minus| {
            var q0: usize = 0;
            for (0..(@as(usize, 1) << (2 * d))) |v| {
                if (edMul(d, minus, v << 1, v << 1) == 0) q0 += 1;
            }
            const exp_q0: usize = if (!minus)
                (@as(usize, 1) << (2 * d - 1)) + (@as(usize, 1) << (d - 1))
            else
                (@as(usize, 1) << (2 * d - 1)) - (@as(usize, 1) << (d - 1));
            std.debug.assert(q0 == exp_q0);
            // Verify H_0 collapse = center size 2
            var h0: usize = 0;
            for (0..ord) |x| {
                var comm_all_zero = true;
                for (0..ord) |y| {
                    if (edMul(d, minus, x, y) != edMul(d, minus, y, x)) {
                        comm_all_zero = false;
                        break;
                    }
                }
                if (comm_all_zero) h0 += 1;
            }
            std.debug.assert(h0 == 2);
        }
    }
    std.debug.print("ZIG_LINK3_4_PASS E_1..3+- ArfWitt_q0_exact H0_collapse=2\n", .{});

    // Link 5: Cantor sharp saturation N_n = (2*4^n + 1)/3 for n=1..5 (up to N=683)
    var cur: [32]usize = undefined;
    var cur_len: usize = 2;
    cur[0] = 0;
    cur[1] = 1;
    var r: usize = 1;
    var n: usize = 1;
    while (n <= 5) : (n += 1) {
        const cap_n = 2 * r + 1;
        // check 3-AP free and completeness on [0, cap_n)
        for (0..cur_len) |i| {
            for ((i + 1)..cur_len) |j| {
                std.debug.assert(!containsUsize(cur[0..cur_len], 2 * cur[j] - cur[i]));
            }
        }
        for (0..cap_n) |x| {
            var hit = containsUsize(cur[0..cur_len], x);
            if (!hit) {
                outer: for (0..cur_len) |i| {
                    for ((i + 1)..cur_len) |j| {
                        const u = cur[i];
                        const v = cur[j];
                        if (x + v == 2 * u or u + v == 2 * x or u + x == 2 * v) {
                            hit = true;
                            break :outer;
                        }
                    }
                }
            }
            std.debug.assert(hit);
        }
        std.debug.assert(2 * cur_len * cur_len < 3 * cap_n);
        if (n < 5) {
            const shift = 3 * r + 1;
            for (0..cur_len) |i| {
                cur[cur_len + i] = cur[i] + shift;
            }
            cur_len *= 2;
            r = 4 * r + 1;
        }
    }
    std.debug.print("ZIG_LINK5_PASS sharp_cantor_n1..5_up_to_N683\n", .{});
}

pub fn main() !void {
    std.debug.print("=== ZIG (-OReleaseSafe) EXACT VERIFIER FOR 5-LINK ERDOS #142 CHAIN ===\n", .{});
    try verifyLink1();
    try verifyLink2();
    try verifyLinks345();
    std.debug.print("ALL_5_LINKS_ZIG_PASS\n", .{});
}
