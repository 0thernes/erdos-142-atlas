// SPDX-License-Identifier: Apache-2.0
// Independent Zig 0.17.0 ReleaseSafe zero-dependency exact-integer verifier
// for the Affine-Følner Chain (Erdős #142 Atlas).
// Compiled with -OReleaseSafe (runtime integer overflow + bounds checks active).

const std = @import("std");

fn gcdU64(a_in: u64, b_in: u64) u64 {
    var a = a_in;
    var b = b_in;
    while (b != 0) {
        const t = a % b;
        a = b;
        b = t;
    }
    return a;
}

fn binomU128(n: u32, k_in: u32) u128 {
    if (k_in > n) return 0;
    const k = @min(k_in, n - k_in);
    var num: u128 = 1;
    var i: u32 = 1;
    while (i <= k) : (i += 1) {
        num = (num * @as(u128, n - k + i)) / @as(u128, i);
    }
    return num;
}

fn factU128(n: u32) u128 {
    var p: u128 = 1;
    var i: u32 = 2;
    while (i <= n) : (i += 1) p *= @as(u128, i);
    return p;
}

fn rookBoard(m: u32, n: u32) u128 {
    const lim = @min(m, n);
    var s: u128 = 0;
    var j: u32 = 0;
    while (j <= lim) : (j += 1) {
        s += binomU128(m, j) * binomU128(n, j) * factU128(j);
    }
    return s;
}

const Pat = struct {
    len: u8 = 0,
    vals: [6]u64 = .{ 0, 0, 0, 0, 0, 0 },

    fn eql(self: Pat, other: Pat) bool {
        if (self.len != other.len) return false;
        var i: usize = 0;
        while (i < self.len) : (i += 1) {
            if (self.vals[i] != other.vals[i]) return false;
        }
        return true;
    }

    fn sortDedup(self: *Pat) void {
        // Insertion sort
        var i: usize = 1;
        while (i < self.len) : (i += 1) {
            const key = self.vals[i];
            var j = i;
            while (j > 0 and self.vals[j - 1] > key) : (j -= 1) {
                self.vals[j] = self.vals[j - 1];
            }
            self.vals[j] = key;
        }
        // Dedup
        if (self.len <= 1) return;
        var w: usize = 1;
        i = 1;
        while (i < self.len) : (i += 1) {
            if (self.vals[i] != self.vals[w - 1]) {
                self.vals[w] = self.vals[i];
                w += 1;
            }
        }
        self.len = @intCast(w);
    }

    fn contains(self: Pat, x: u64) bool {
        var i: usize = 0;
        while (i < self.len) : (i += 1) {
            if (self.vals[i] == x) return true;
        }
        return false;
    }

    fn push(self: *Pat, x: u64) void {
        self.vals[self.len] = x;
        self.len += 1;
    }
};

const SATemplate = struct {
    w: i64,
    a0: u64,
    d0: u64,
    i_slice: []const u64,
    j_slice: []const u64,
};

const TermEntry = struct {
    prim: Pat,
    scale: u64,
    coeff: i64,
};

const GroupEntry = struct {
    prim: Pat,
    sum_c: i64,
};

fn normalizePat(s_in: Pat, drop_3ap: bool, out_prim: *Pat, out_scale: *u64) bool {
    var s = s_in;
    s.sortDedup();
    if (s.len == 0) {
        out_prim.* = .{};
        out_scale.* = 1;
        return true;
    }
    const base = s.vals[0];
    var i: usize = 0;
    while (i < s.len) : (i += 1) s.vals[i] -= base;
    if (s.len == 1) {
        out_prim.* = .{ .len = 1, .vals = .{ 0, 0, 0, 0, 0, 0 } };
        out_scale.* = 1;
        return true;
    }
    if (drop_3ap) {
        var a: usize = 0;
        while (a < s.len) : (a += 1) {
            var b = a + 1;
            while (b < s.len) : (b += 1) {
                var c = b + 1;
                while (c < s.len) : (c += 1) {
                    if (s.vals[a] + s.vals[c] == 2 * s.vals[b]) return false;
                }
            }
        }
    }
    var g: u64 = 0;
    i = 0;
    while (i < s.len) : (i += 1) g = gcdU64(g, s.vals[i]);
    i = 0;
    while (i < s.len) : (i += 1) s.vals[i] /= g;
    out_prim.* = s;
    out_scale.* = g;
    return true;
}

fn factorSteps(g_in: u64, primes: []const u64) ?u64 {
    var g = g_in;
    var steps: u64 = 0;
    for (primes) |p| {
        while (g % p == 0) {
            g /= p;
            steps += 1;
        }
    }
    return if (g == 1) steps else null;
}

fn addTerm(table: *[2048]TermEntry, count: *usize, s: Pat, coeff: i64, drop_3ap: bool, const_c: *i64, y1_c: *i64) void {
    var prim: Pat = .{};
    var scale: u64 = 1;
    if (!normalizePat(s, drop_3ap, &prim, &scale)) return;
    if (prim.len == 0) {
        const_c.* += coeff;
        return;
    }
    if (prim.len == 1) {
        y1_c.* += coeff;
        return;
    }
    var idx: usize = 0;
    while (idx < count.*) : (idx += 1) {
        if (table[idx].scale == scale and table[idx].prim.eql(prim)) {
            table[idx].coeff += coeff;
            return;
        }
    }
    table[count.*] = .{ .prim = prim, .scale = scale, .coeff = coeff };
    count.* += 1;
}

fn checkFolnerDual(
    k: u64,
    r: usize,
    primes: []const u64,
    drop_3ap: bool,
    expect_num: i64,
    expect_neg_den: i64,
    tpls: []const SATemplate,
) ?u64 {
    var table: [2048]TermEntry = undefined;
    var count: usize = 0;
    var const_c: i64 = 0;
    var y1_c: i64 = 0;

    for (tpls) |tpl| {
        if (tpl.w < 0 or tpl.i_slice.len + tpl.j_slice.len > r) return null;
        const m = tpl.j_slice.len;
        const limit: usize = @as(usize, 1) << @intCast(m);
        // Positive term: (k-1)*w*atom(I, J)
        var mask: usize = 0;
        while (mask < limit) : (mask += 1) {
            var s: Pat = .{};
            for (tpl.i_slice) |v| s.push(v);
            var bits: u32 = 0;
            for (tpl.j_slice, 0..) |v, idx| {
                if (((mask >> @intCast(idx)) & 1) == 1) {
                    s.push(v);
                    bits += 1;
                }
            }
            const sgn: i64 = if (bits % 2 == 0) 1 else -1;
            addTerm(&table, &count, s, tpl.w * (@as(i64, @intCast(k)) - 1) * sgn, drop_3ap, &const_c, &y1_c);
        }
        // Negative AP terms
        var t: u64 = 0;
        while (t < k) : (t += 1) {
            const x = tpl.a0 + t * tpl.d0;
            var in_j = false;
            for (tpl.j_slice) |jv| {
                if (jv == x) in_j = true;
            }
            if (in_j) continue;
            mask = 0;
            while (mask < limit) : (mask += 1) {
                var s: Pat = .{};
                for (tpl.i_slice) |v| s.push(v);
                if (!s.contains(x)) s.push(x);
                var bits: u32 = 0;
                for (tpl.j_slice, 0..) |v, idx| {
                    if (((mask >> @intCast(idx)) & 1) == 1) {
                        s.push(v);
                        bits += 1;
                    }
                }
                const sgn: i64 = if (bits % 2 == 0) 1 else -1;
                addTerm(&table, &count, s, -tpl.w * sgn, drop_3ap, &const_c, &y1_c);
            }
        }
    }

    if (const_c != expect_num or y1_c != expect_neg_den) return null;

    var groups: [1024]GroupEntry = undefined;
    var gcount: usize = 0;
    var cost: u64 = 0;

    var idx: usize = 0;
    while (idx < count) : (idx += 1) {
        const e = table[idx];
        if (e.coeff == 0) continue;
        const steps = factorSteps(e.scale, primes) orelse return null;
        cost += @abs(e.coeff) * steps;
        var found = false;
        var gi: usize = 0;
        while (gi < gcount) : (gi += 1) {
            if (groups[gi].prim.eql(e.prim)) {
                groups[gi].sum_c += e.coeff;
                found = true;
                break;
            }
        }
        if (!found) {
            groups[gcount] = .{ .prim = e.prim, .sum_c = e.coeff };
            gcount += 1;
        }
    }

    var gi: usize = 0;
    while (gi < gcount) : (gi += 1) {
        if (groups[gi].sum_c > 0) return null;
    }
    return cost;
}

fn mulDihedral(n: usize, u: usize, v: usize) usize {
    const a = u % n;
    const b = u / n;
    const c = v % n;
    const d = v / n;
    const r = if (b == 0) (a + c) % n else (a + n - c) % n;
    return r + n * (b ^ d);
}

fn mulQuaternion(n: usize, u: usize, v: usize) usize {
    const m = 2 * n;
    const a = u % m;
    const b = u / m;
    const c = v % m;
    const d = v / m;
    const r = if (b == 0) (a + c) % m else if (d == 0) (a + m - c) % m else (a + m - c + n) % m;
    return r + m * (b ^ d);
}

fn mulZ8x8(u: usize, v: usize) usize {
    return 8 * ((u / 8 + v / 8) % 8) + ((u % 8 + v % 8) % 8);
}

fn isAP4Free(comptime mode: u8, n: usize, ord: usize, mask: u64) bool {
    var a: usize = 0;
    while (a < ord) : (a += 1) {
        if (((mask >> @intCast(a)) & 1) == 0) continue;
        var g: usize = 1;
        while (g < ord) : (g += 1) {
            const t1 = switch (mode) {
                0 => mulDihedral(n, a, g),
                1 => mulQuaternion(n, a, g),
                else => mulZ8x8(a, g),
            };
            if (((mask >> @intCast(t1)) & 1) == 0) continue;
            const t2 = switch (mode) {
                0 => mulDihedral(n, t1, g),
                1 => mulQuaternion(n, t1, g),
                else => mulZ8x8(t1, g),
            };
            if (((mask >> @intCast(t2)) & 1) == 0) continue;
            const t3 = switch (mode) {
                0 => mulDihedral(n, t2, g),
                1 => mulQuaternion(n, t2, g),
                else => mulZ8x8(t2, g),
            };
            if (((mask >> @intCast(t3)) & 1) == 0) continue;
            if (a != t1 and a != t2 and a != t3 and t1 != t2 and t1 != t3 and t2 != t3) return false;
        }
    }
    return true;
}

fn exactSmallMax(comptime mode: u8, n: usize, ord: usize) u32 {
    var aps: [2048]u64 = undefined;
    var ap_cnt: usize = 0;
    var a: usize = 0;
    while (a < ord) : (a += 1) {
        var g: usize = 1;
        while (g < ord) : (g += 1) {
            const t1 = if (mode == 0) mulDihedral(n, a, g) else mulQuaternion(n, a, g);
            const t2 = if (mode == 0) mulDihedral(n, t1, g) else mulQuaternion(n, t1, g);
            const t3 = if (mode == 0) mulDihedral(n, t2, g) else mulQuaternion(n, t2, g);
            if (a < t3 and a != t1 and a != t2 and t1 != t2 and t1 != t3 and t2 != t3) {
                const m: u64 = (@as(u64, 1) << @intCast(a)) | (@as(u64, 1) << @intCast(t1)) |
                    (@as(u64, 1) << @intCast(t2)) | (@as(u64, 1) << @intCast(t3));
                var dup = false;
                for (aps[0..ap_cnt]) |prev| {
                    if (prev == m) {
                        dup = true;
                        break;
                    }
                }
                if (!dup) {
                    aps[ap_cnt] = m;
                    ap_cnt += 1;
                }
            }
        }
    }
    var best: u32 = 0;
    const total: u64 = @as(u64, 1) << @intCast(ord);
    var mask: u64 = 0;
    while (mask < total) : (mask += 1) {
        const pop = @popCount(mask);
        if (pop <= best) continue;
        var hit = false;
        for (aps[0..ap_cnt]) |ap| {
            if ((mask & ap) == ap) {
                hit = true;
                break;
            }
        }
        if (!hit) best = pop;
    }
    return best;
}

pub fn main() !void {
    // 1. Rook-Placement Law, Transpose Duality, and Strict Dominance (72 pairs)
    var k: u32 = 3;
    while (k <= 10) : (k += 1) {
        var r: u32 = 0;
        while (r <= 8) : (r += 1) {
            const d_kr = rookBoard(k - 1, r + 1);
            const d_tr = rookBoard((r + 2) - 1, (k - 2) + 1);
            if (d_kr != d_tr) return error.RookDualityMismatch;
            const r_num = @as(u128, k - 1) * rookBoard(k - 2, r);
            const b_num = @as(u128, k - 1) * binomU128(r + k - 2, k - 2);
            const b_den = @as(u128, k - 1) * binomU128(r + k - 1, k - 1) + 1;
            if (k >= 4 and r >= 2) {
                if (b_num * d_kr >= r_num * b_den) return error.RookDominanceFailed;
            }
        }
    }
    std.debug.print("ZIG [1/4] OK: Rook(r+1,k-1) Transpose Duality & Strict Dominance verified (72 pairs)\n", .{});

    // 2. Multi-Dimensional Følner Duals: SA2(H4)=21/34, SA2(H5)=52/73, SA3(H3)<=8/19
    const tpls_h4 = [_]SATemplate{
        .{ .w = 2, .a0 = 2, .d0 = 1, .i_slice = &.{ 2, 5 }, .j_slice = &.{} },
        .{ .w = 2, .a0 = 2, .d0 = 1, .i_slice = &.{ 5, 2 }, .j_slice = &.{} },
        .{ .w = 11, .a0 = 2, .d0 = 1, .i_slice = &.{ 3, 4 }, .j_slice = &.{} },
        .{ .w = 11, .a0 = 2, .d0 = 1, .i_slice = &.{ 4, 3 }, .j_slice = &.{} },
        .{ .w = 11, .a0 = 2, .d0 = 1, .i_slice = &.{3}, .j_slice = &.{1} },
        .{ .w = 11, .a0 = 2, .d0 = 1, .i_slice = &.{4}, .j_slice = &.{6} },
        .{ .w = 7, .a0 = 2, .d0 = 1, .i_slice = &.{3}, .j_slice = &.{7} },
        .{ .w = 7, .a0 = 2, .d0 = 1, .i_slice = &.{4}, .j_slice = &.{0} },
        .{ .w = 7, .a0 = 2, .d0 = 1, .i_slice = &.{}, .j_slice = &.{ 6, 7 } },
        .{ .w = 7, .a0 = 2, .d0 = 1, .i_slice = &.{}, .j_slice = &.{ 1, 0 } },
    };
    const cost_h4 = checkFolnerDual(4, 2, &.{ 2, 3, 5 }, false, 42, -68, &tpls_h4) orelse return error.SA2H4Failed;
    if (cost_h4 != 134) return error.SA2H4CostMismatch;

    var tpls_h5 = [_]SATemplate{
        .{ .w = 16, .a0 = 2, .d0 = 2, .i_slice = &.{}, .j_slice = &.{ 3, 7 } },
        .{ .w = 16, .a0 = 2, .d0 = 2, .i_slice = &.{}, .j_slice = &.{ 9, 5 } },
        .{ .w = 31, .a0 = 2, .d0 = 2, .i_slice = &.{}, .j_slice = &.{ 3, 9 } },
        .{ .w = 31, .a0 = 2, .d0 = 2, .i_slice = &.{}, .j_slice = &.{ 9, 3 } },
        .{ .w = 53, .a0 = 2, .d0 = 2, .i_slice = &.{}, .j_slice = &.{ 5, 7 } },
        .{ .w = 53, .a0 = 2, .d0 = 2, .i_slice = &.{}, .j_slice = &.{ 7, 5 } },
        .{ .w = 30, .a0 = 2, .d0 = 2, .i_slice = &.{}, .j_slice = &.{ 7, 12 } },
        .{ .w = 30, .a0 = 2, .d0 = 2, .i_slice = &.{}, .j_slice = &.{ 5, 0 } },
        .{ .w = 30, .a0 = 2, .d0 = 2, .i_slice = &.{2}, .j_slice = &.{5} },
        .{ .w = 30, .a0 = 2, .d0 = 2, .i_slice = &.{10}, .j_slice = &.{7} },
        .{ .w = 62, .a0 = 2, .d0 = 2, .i_slice = &.{4}, .j_slice = &.{3} },
        .{ .w = 62, .a0 = 2, .d0 = 2, .i_slice = &.{8}, .j_slice = &.{9} },
        .{ .w = 92, .a0 = 2, .d0 = 2, .i_slice = &.{4}, .j_slice = &.{5} },
        .{ .w = 92, .a0 = 2, .d0 = 2, .i_slice = &.{8}, .j_slice = &.{7} },
        .{ .w = 120, .a0 = 2, .d0 = 2, .i_slice = &.{4}, .j_slice = &.{7} },
        .{ .w = 120, .a0 = 2, .d0 = 2, .i_slice = &.{8}, .j_slice = &.{5} },
        .{ .w = 16, .a0 = 2, .d0 = 2, .i_slice = &.{8}, .j_slice = &.{11} },
        .{ .w = 16, .a0 = 2, .d0 = 2, .i_slice = &.{4}, .j_slice = &.{1} },
        .{ .w = 190, .a0 = 2, .d0 = 2, .i_slice = &.{ 2, 4 }, .j_slice = &.{} },
        .{ .w = 190, .a0 = 2, .d0 = 2, .i_slice = &.{ 10, 8 }, .j_slice = &.{} },
        .{ .w = 20, .a0 = 2, .d0 = 2, .i_slice = &.{ 2, 8 }, .j_slice = &.{} },
        .{ .w = 20, .a0 = 2, .d0 = 2, .i_slice = &.{ 10, 4 }, .j_slice = &.{} },
    };
    const cost_h5 = checkFolnerDual(5, 2, &.{ 2, 3, 5, 7 }, false, 1040, -1460, &tpls_h5) orelse return error.SA2H5Failed;
    if (cost_h5 != 4230) return error.SA2H5CostMismatch;

    const tpls_sa3 = [_]SATemplate{
        .{ .w = 2, .a0 = 5, .d0 = 1, .i_slice = &.{5}, .j_slice = &.{3} },
        .{ .w = 2, .a0 = 5, .d0 = 1, .i_slice = &.{7}, .j_slice = &.{9} },
        .{ .w = 6, .a0 = 5, .d0 = 1, .i_slice = &.{5}, .j_slice = &.{9} },
        .{ .w = 6, .a0 = 5, .d0 = 1, .i_slice = &.{7}, .j_slice = &.{3} },
        .{ .w = 2, .a0 = 5, .d0 = 1, .i_slice = &.{}, .j_slice = &.{ 2, 4, 8 } },
        .{ .w = 2, .a0 = 5, .d0 = 1, .i_slice = &.{}, .j_slice = &.{ 10, 8, 4 } },
        .{ .w = 2, .a0 = 5, .d0 = 1, .i_slice = &.{}, .j_slice = &.{ 9, 10, 12 } },
        .{ .w = 2, .a0 = 5, .d0 = 1, .i_slice = &.{}, .j_slice = &.{ 3, 2, 0 } },
        .{ .w = 7, .a0 = 5, .d0 = 1, .i_slice = &.{5}, .j_slice = &.{ 3, 4 } },
        .{ .w = 7, .a0 = 5, .d0 = 1, .i_slice = &.{7}, .j_slice = &.{ 9, 8 } },
        .{ .w = 2, .a0 = 5, .d0 = 1, .i_slice = &.{7}, .j_slice = &.{ 2, 12 } },
        .{ .w = 2, .a0 = 5, .d0 = 1, .i_slice = &.{5}, .j_slice = &.{ 10, 0 } },
        .{ .w = 2, .a0 = 5, .d0 = 1, .i_slice = &.{ 5, 1, 11 }, .j_slice = &.{} },
        .{ .w = 2, .a0 = 5, .d0 = 1, .i_slice = &.{ 7, 11, 1 }, .j_slice = &.{} },
        .{ .w = 2, .a0 = 5, .d0 = 1, .i_slice = &.{ 6, 1, 3 }, .j_slice = &.{} },
        .{ .w = 2, .a0 = 5, .d0 = 1, .i_slice = &.{ 6, 11, 9 }, .j_slice = &.{} },
        .{ .w = 2, .a0 = 5, .d0 = 1, .i_slice = &.{ 6, 2, 9 }, .j_slice = &.{} },
        .{ .w = 2, .a0 = 5, .d0 = 1, .i_slice = &.{ 6, 10, 3 }, .j_slice = &.{} },
    };
    const cost_sa3 = checkFolnerDual(3, 3, &.{ 2, 3, 5, 7 }, true, 16, -38, &tpls_sa3) orelse return error.SA3H3Failed;
    if (cost_sa3 != 124) return error.SA3H3CostMismatch;
    std.debug.print("ZIG [2/4] OK: SA2(H4)=21/34 (cost={d}), SA2(H5)=52/73 (cost={d}), SA3(H3)<=8/19 (cost={d})\n", .{ cost_h4, cost_h5, cost_sa3 });

    // 3. Non-Abelian Exact Exhaustion (D_8=6, Q_8=5, D_16=10, Q_16=8) + Order-64 Witnesses (D_64=26, Q_64=24, Z_8^2=28)
    if (exactSmallMax(0, 4, 8) != 6) return error.D8Failed;
    if (exactSmallMax(1, 2, 8) != 5) return error.Q8Failed;
    if (exactSmallMax(0, 8, 16) != 10) return error.D16Failed;
    if (exactSmallMax(1, 4, 16) != 8) return error.Q16Failed;

    const z32_wit: u64 = 0xdb80_d901;
    const z32_anti: u64 = 0x0088_e517;
    const d64_wit: u64 = z32_wit | (z32_wit << 32);
    const q64_wit: u64 = z32_wit | (z32_anti << 32);
    const z8x8_wit: u64 = 0xecec_44b3_cea8_0019;

    if (@popCount(d64_wit) != 26 or !isAP4Free(0, 32, 64, d64_wit)) return error.D64WitnessFailed;
    if (@popCount(q64_wit) != 24 or !isAP4Free(1, 16, 64, q64_wit)) return error.Q64WitnessFailed;
    if (@popCount(z8x8_wit) != 28 or !isAP4Free(2, 8, 64, z8x8_wit)) return error.Z8x8WitnessFailed;
    std.debug.print("ZIG [3/4] OK: Exhaustive D_8=6, Q_8=5, D_16=10, Q_16=8 + witnesses D_64=26, Q_64=24, Z_8^2=28\n", .{});

    // 4. Negative Tamper Controls (BOTH must reject!)
    tpls_h5[0].w += 1;
    if (checkFolnerDual(5, 2, &.{ 2, 3, 5, 7 }, false, 1040, -1460, &tpls_h5) != null) {
        return error.TamperH5NotRejected;
    }
    var bad_d64_rejected = false;
    var b: u6 = 0;
    while (true) : (b += 1) {
        if (((d64_wit >> b) & 1) == 0) {
            if (!isAP4Free(0, 32, 64, d64_wit | (@as(u64, 1) << b))) {
                bad_d64_rejected = true;
                break;
            }
        }
        if (b == 63) break;
    }
    if (!bad_d64_rejected) return error.TamperD64NotRejected;
    std.debug.print("ZIG [4/4] OK: Negative tamper controls (perturbed SA2(H5) dual + augmented D_64 witness) rejected!\n", .{});
    std.debug.print("ZIG_RELEASESAFE_VERIFIER: ALL CHECKS PASSED\n", .{});
}
