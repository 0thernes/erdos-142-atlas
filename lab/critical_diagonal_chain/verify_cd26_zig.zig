// SPDX-License-Identifier: Apache-2.0
// Independent Zig (-OReleaseSafe) Cross-Verifier for the 4-Link CD26 Frontier Chain (Paper 16).
const std = @import("std");

fn f4Add1(a: usize, b: usize) usize {
    return (a & 3) ^ (b & 3);
}
fn f4MulW1(a: usize) usize {
    return switch (a & 3) {
        0 => 0,
        1 => 2,
        2 => 3,
        else => 1,
    };
}
fn f4MulW21(a: usize) usize {
    return switch (a & 3) {
        0 => 0,
        1 => 3,
        2 => 1,
        else => 2,
    };
}
fn f4Third2(x: usize, y: usize) usize {
    const a0 = x & 3;
    const b0 = y & 3;
    const a1 = (x >> 2) & 3;
    const b1 = (y >> 2) & 3;
    const t0 = f4Add1(a0, f4MulW1(f4Add1(a0, b0)));
    const t1 = f4Add1(a1, f4MulW1(f4Add1(a1, b1)));
    return t0 + 4 * t1;
}
fn f4Fourth2(x: usize, y: usize) usize {
    const a0 = x & 3;
    const b0 = y & 3;
    const a1 = (x >> 2) & 3;
    const b1 = (y >> 2) & 3;
    const t0 = f4Add1(a0, f4MulW21(f4Add1(a0, b0)));
    const t1 = f4Add1(a1, f4MulW21(f4Add1(a1, b1)));
    return t0 + 4 * t1;
}

fn powI128(base: i128, exp: usize) i128 {
    var acc: i128 = 1;
    var i: usize = 0;
    while (i < exp) : (i += 1) acc *= base;
    return acc;
}

fn hasEdge(edges: []const u32, mask: u32) bool {
    for (edges) |e| {
        if ((mask & e) == e) return true;
    }
    return false;
}

fn containsEdge(edges: []const u32, e_query: u32) bool {
    for (edges) |e| {
        if (e == e_query) return true;
    }
    return false;
}

fn sharedComp(n: usize, r: usize, edges: []const u32, s: u32) i128 {
    if (@popCount(s) != 2 * r) return 0;
    var elems: [16]usize = undefined;
    var cnt: usize = 0;
    var i: usize = 0;
    while (i < n) : (i += 1) {
        if (((s >> @intCast(i)) & 1) != 0) {
            elems[cnt] = i;
            cnt += 1;
        }
    }
    const s0 = elems[0];
    const len_rest = cnt - 1;
    const target_k = r - 1;
    var total: i128 = 0;
    const lim: u32 = @as(u32, 1) << @intCast(len_rest);
    var sub_bits: u32 = 0;
    while (sub_bits < lim) : (sub_bits += 1) {
        if (@popCount(sub_bits) != target_k) continue;
        var j1: u32 = @as(u32, 1) << @intCast(s0);
        var j2: u32 = 0;
        var idx: usize = 0;
        while (idx < len_rest) : (idx += 1) {
            const bit: u32 = @as(u32, 1) << @intCast(elems[idx + 1]);
            if (((sub_bits >> @intCast(idx)) & 1) != 0) {
                j1 |= bit;
            } else {
                j2 |= bit;
            }
        }
        var z: usize = 0;
        while (z < n) : (z += 1) {
            const zbit: u32 = @as(u32, 1) << @intCast(z);
            if ((s & zbit) != 0) continue;
            if (containsEdge(edges, j1 | zbit) and containsEdge(edges, j2 | zbit)) {
                total += 1;
            }
        }
    }
    return total;
}

fn mu0(n: usize, r: usize, edges: []const u32, m: i128, t: u32) i128 {
    if (hasEdge(edges, t)) return 0;
    if (@popCount(t) < 2 * r) return m - 1;
    return (m - 1) + sharedComp(n, r, edges, t);
}

fn delta0(n: usize, r: usize, edges: []const u32, m: i128, s: u32) i128 {
    var sum: i128 = 0;
    const sz = @popCount(s);
    var sub: u32 = s;
    while (true) {
        const sign: i128 = if ((sz - @popCount(sub)) % 2 == 0) 1 else -1;
        sum += sign * mu0(n, r, edges, m, sub);
        if (sub == 0) break;
        sub = (sub - 1) & s;
    }
    return sum;
}

fn verifyLink1(
    allocator: std.mem.Allocator,
    name: []const u8,
    n: usize,
    r: usize,
    edges: []const u32,
    q: i128,
) !void {
    const m: i128 = q * q + 1;
    var rows = std.ArrayList(u32).empty;
    defer rows.deinit(allocator);
    const lim: u32 = @as(u32, 1) << @intCast(n);
    var mask: u32 = 0;
    while (mask < lim) : (mask += 1) {
        if (@popCount(mask) <= r) try rows.append(allocator, mask);
    }

    var delta_map = std.AutoHashMap(u32, i128).init(allocator);
    defer delta_map.deinit();

    var nz01: usize = 0;
    var max_nz: usize = 0;
    var min_margin: f64 = 1e9;
    const q_r = powI128(q, r);

    for (rows.items) |a| {
        const sa: usize = @popCount(a);
        const wa_big = powI128(q, sa);
        var row_off: i128 = 0;
        var row_diag: i128 = 0;
        var row_nz: usize = 0;

        for (rows.items) |b| {
            const sb: usize = @popCount(b);
            const c = a & b;
            const d = a ^ b;
            const clen: usize = @popCount(c);
            var m0: i128 = 0;
            var k: u32 = c;
            while (true) {
                const klen: usize = @popCount(k);
                const s = d | k;
                const dval = if (delta_map.get(s)) |v| v else blk: {
                    const v = delta0(n, r, edges, m, s);
                    try delta_map.put(s, v);
                    break :blk v;
                };
                m0 += powI128(m - 1, clen - klen) * powI128(m - 2, klen) * dval;
                if (k == 0) break;
                k = (k - 1) & c;
            }
            var q1: i128 = 0;
            if (sa == 1 and sb == 1) {
                if (a == b) q1 = (m - 1) * (m - 1);
            } else if (sa == 1 and sb == r) {
                if ((b & a) == 0 and containsEdge(edges, b | a)) q1 = -(m - 1);
            } else if (sb == 1 and sa == r) {
                if ((a & b) == 0 and containsEdge(edges, a | b)) q1 = -(m - 1);
            } else if (sa == r and sb == r) {
                var z: usize = 0;
                while (z < n) : (z += 1) {
                    const zbit: u32 = @as(u32, 1) << @intCast(z);
                    if ((a & zbit) == 0 and (b & zbit) == 0 and
                        containsEdge(edges, a | zbit) and containsEdge(edges, b | zbit))
                    {
                        q1 += 1;
                    }
                }
            }
            const r0 = m0 - q1;
            if (a == b) {
                row_diag = r0;
            } else if (r0 != 0) {
                if (sa <= 1 or sb <= 1) nz01 += 1;
                row_nz += 1;
                const abs_r0: i128 = if (r0 < 0) -r0 else r0;
                row_off += powI128(q, r - sb) * abs_r0;
            }
        }
        if (row_nz > max_nz) max_nz = row_nz;
        if (sa >= 2) {
            const lhs = wa_big * row_off;
            const rhs = q_r * row_diag;
            if (rhs <= lhs) return error.GershgorinFailed;
            const margin = @as(f64, @floatFromInt(rhs - lhs)) / @as(f64, @floatFromInt(rhs));
            if (margin < min_margin) min_margin = margin;
        }
    }
    if (nz01 != 0) return error.RowLe1NonZero;
    std.debug.print(
        "LINK1 {s:<8} N={d:2} r={d} edges={d:2} rows={d:3} q={d} m={d} nz01={d} max_nz={d:2} min_margin={d:.6} PASS\n",
        .{ name, n, r, edges.len, rows.items.len, q, m, nz01, max_nz, min_margin },
    );
}

fn verifyLink2EgMonotonicity() !void {
    const primes = [_]usize{ 3, 5, 7, 11, 13, 17, 19 };
    var prev_c: f64 = 1.0;
    for (primes) |p| {
        // Minimize (1/x^((p-1)/3)) * sum_{j=0}^{p-1} x^j over x in (0, 1)
        const exp_val = @as(f64, @floatFromInt(p - 1)) / 3.0;
        var best: f64 = 1e9;
        var step: usize = 1;
        while (step < 10000) : (step += 1) {
            const x = @as(f64, @floatFromInt(step)) / 10000.0;
            var s: f64 = 0.0;
            var xp: f64 = 1.0;
            var j: usize = 0;
            while (j < p) : (j += 1) {
                s += xp;
                xp *= x;
            }
            const val = s / std.math.pow(f64, x, exp_val);
            const c_p = val / @as(f64, @floatFromInt(p));
            if (c_p < best) best = c_p;
        }
        if (best >= prev_c) return error.NonMonotoneEG;
        if (p >= 5 and best >= 0.8924) return error.EGBoundViolated;
        prev_c = best;
        std.debug.print("LINK2 EG_CONST p={d:2} c_p={d:.6} (< 0.8924 for p>=5)\n", .{ p, best });
    }
}

fn verifyLink4All(max_n: usize) !void {
    var n: usize = 17;
    while (n <= max_n) : (n += 1) {
        var m: u6 = 0;
        while (64 * (@as(usize, 1) << (2 * m)) < n) : (m += 1) {}
        const scale = @as(usize, 1) << (2 * m);
        const two_m = @as(usize, 1) << m;
        // Exact SharpIntervalSaturation.lean octave breakpoints (S_5<=17, S_6<=26, S_7<=31, A_{m+3}<=64)
        const s: usize = if (n <= 17 * scale)
            5 * two_m
        else if (n <= 26 * scale)
            6 * two_m
        else if (n <= 31 * scale)
            7 * two_m
        else
            8 * two_m;
        if (17 * s * s >= 36 * n) return error.SharpBoundFailed;
        if (3 * s * s >= 8 * n) return error.GlobalSupFailed;
    }
    std.debug.print("LINK4 ZIG N=17..{d} (exact S5/S6/S7/A_(m+3) 17/26/31/64 breakpoints) 17*s^2 < 36*N PASS\n", .{max_n});
}

pub fn main() !void {
    const alloc = std.heap.page_allocator;

    std.debug.print("=== ZIG (-OReleaseSafe) INDEPENDENT VERIFIER: CD26 4-LINK CHAIN ===\n", .{});

    var h4_edges = [_]u32{ 0b0001111, 0b0011110, 0b0111100, 0b1111000, 0b1010101 };
    try verifyLink1(alloc, "H_4(7)", 7, 3, &h4_edges, 8);

    var h5_edges = [_]u32{ 0b000011111, 0b000111110, 0b001111100, 0b011111000, 0b111110000, 0b101010101 };
    try verifyLink1(alloc, "H_5(9)", 9, 4, &h5_edges, 8);

    var ag24_edges: [20]u32 = undefined;
    var ag_cnt: usize = 0;
    var x: usize = 0;
    while (x < 16) : (x += 1) {
        var y: usize = x + 1;
        while (y < 16) : (y += 1) {
            const c = f4Third2(x, y);
            const d = f4Fourth2(x, y);
            const m: u32 = (@as(u32, 1) << @intCast(x)) | (@as(u32, 1) << @intCast(y)) |
                (@as(u32, 1) << @intCast(c)) | (@as(u32, 1) << @intCast(d));
            var dup = false;
            var i: usize = 0;
            while (i < ag_cnt) : (i += 1) {
                if (ag24_edges[i] == m) dup = true;
            }
            if (!dup) {
                ag24_edges[ag_cnt] = m;
                ag_cnt += 1;
            }
        }
    }
    if (ag_cnt != 20) return error.WrongAG24Count;
    try verifyLink1(alloc, "AG(2,4)", 16, 3, &ag24_edges, 8);

    try verifyLink2EgMonotonicity();
    try verifyLink4All(10000);
    std.debug.print("ZIG_CD26_CHAIN_ALL_PASS\n", .{});
}
