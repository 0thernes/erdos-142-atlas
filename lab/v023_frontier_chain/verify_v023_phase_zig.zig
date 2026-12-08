// SPDX-License-Identifier: Apache-2.0
// Independent Zig 0.17.1 (-OReleaseSafe) Full Verifier for Erdos #142 Atlas v0.23.0
// Degree-6 Cap-Set Phase Transition, Sub-Boundary Localizing Lasserre & Exact Cutoffs:
//   1. Full direct F_3^3 10-orbit census (B7, BF3), 44-square shifted-Cholesky PSD,
//      exact zero cancellation of orbits 2..9, t1Dual=760,267,170, t2Dual=-2,339,838,423,
//      strict n=4 separation (margin 14,425,398), and Lasserre3LocH4 D17=193,100,552.
//   2. Triple-language independent Myhill-Nerode dead-bit-pruned automaton proving
//      beta_7(8) = 31/42 (19,163,421 states, 30,809,329 verified edges, max_surplus=241)
//      and beta_9(9) = 50/63 (15,042,903 states, 24,339,451 verified edges, max_surplus=300),
//      plus independent periodic lower-bound witness verification!
//
// Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)

const std = @import("std");

inline fn third3(x: usize, y: usize) usize {
    const c0 = (6 - (x % 3) - (y % 3)) % 3;
    const c1 = (6 - ((x / 3) % 3) - ((y / 3) % 3)) % 3;
    const c2 = (6 - ((x / 9) % 3) - ((y / 9) % 3)) % 3;
    return c0 + 3 * c1 + 9 * c2;
}

inline fn isLine3(x: usize, y: usize, z: usize) bool {
    return third3(x, y) == z;
}

fn hasLine3(s: []const usize) bool {
    for (0..s.len) |i| {
        for ((i + 1)..s.len) |j| {
            const t = third3(s[i], s[j]);
            for ((j + 1)..s.len) |k| {
                if (s[k] == t) return true;
            }
        }
    }
    return false;
}

inline fn det3Zero(a: usize, b: usize, c: usize, d: usize) bool {
    const ax = a % 3;
    const ay = (a / 3) % 3;
    const az = (a / 9) % 3;
    const x1 = (b % 3 + 3 - ax) % 3;
    const y1 = ((b / 3) % 3 + 3 - ay) % 3;
    const z1 = ((b / 9) % 3 + 3 - az) % 3;
    const x2 = (c % 3 + 3 - ax) % 3;
    const y2 = ((c / 3) % 3 + 3 - ay) % 3;
    const z2 = ((c / 9) % 3 + 3 - az) % 3;
    const x3 = (d % 3 + 3 - ax) % 3;
    const y3 = ((d / 3) % 3 + 3 - ay) % 3;
    const z3 = ((d / 9) % 3 + 3 - az) % 3;
    const d1 = (x1 * ((y2 * z3 + 9 - y3 * z2) % 3)) % 3;
    const d2 = (y1 * ((x2 * z3 + 9 - x3 * z2) % 3)) % 3;
    const d3 = (z1 * ((x2 * y3 + 9 - x3 * y2) % 3)) % 3;
    return (d1 + 3 - d2 + d3) % 3 == 0;
}

fn capOrb10(u: []const usize) usize {
    if (hasLine3(u)) return 99;
    return switch (u.len) {
        1 => 0,
        2 => 1,
        3 => 2,
        4 => if (det3Zero(u[0], u[1], u[2], u[3])) 3 else 4,
        5 => blk: {
            var cnt: usize = 0;
            for (0..5) |i| {
                var q: [4]usize = undefined;
                var idx: usize = 0;
                for (0..5) |j| {
                    if (j != i) {
                        q[idx] = u[j];
                        idx += 1;
                    }
                }
                if (det3Zero(q[0], q[1], q[2], q[3])) cnt += 1;
            }
            break :blk if (cnt == 1) 5 else 6;
        },
        6 => blk: {
            var cnt: usize = 0;
            for (0..6) |a| {
                for ((a + 1)..6) |b| {
                    for ((b + 1)..6) |c| {
                        for ((c + 1)..6) |d| {
                            if (det3Zero(u[a], u[b], u[c], u[d])) cnt += 1;
                        }
                    }
                }
            }
            if (cnt == 2) break :blk 7;
            var sec: [27]usize = @splat(0);
            var triple = false;
            for (0..6) |a| {
                for ((a + 1)..6) |b| {
                    const t = third3(u[a], u[b]);
                    sec[t] += 1;
                    if (sec[t] == 3) triple = true;
                }
            }
            break :blk if (triple) 9 else 8;
        },
        else => 99,
    };
}

const Row3 = struct {
    len: usize,
    pts: [3]usize,
};

fn unionRows(r1: Row3, r2: Row3, buf: *[6]usize) usize {
    var mask: u32 = 0;
    for (0..r1.len) |i| mask |= @as(u32, 1) << @intCast(r1.pts[i]);
    for (0..r2.len) |i| mask |= @as(u32, 1) << @intCast(r2.pts[i]);
    var n: usize = 0;
    while (mask != 0) {
        const bit: usize = @ctz(mask);
        buf[n] = bit;
        n += 1;
        mask &= mask - 1;
    }
    return n;
}

fn verifyCapSetPhase(alloc: std.mem.Allocator, out: anytype) !void {
    // 1. Verify every 5-subset of F_3^2 has a line
    for (0..9) |i| {
        for ((i + 1)..9) |j| {
            for ((j + 1)..9) |k| {
                for ((k + 1)..9) |l| {
                    for ((l + 1)..9) |m| {
                        const s = [_]usize{ i, j, k, l, m };
                        std.debug.assert(hasLine3(&s));
                    }
                }
            }
        }
    }

    // 2. Build rowsO[0..7] and rowsP[0..3]
    var rows_o: [7]std.ArrayList(Row3) = undefined;
    for (0..7) |i| rows_o[i] = .empty;
    defer for (0..7) |i| rows_o[i].deinit(alloc);

    try rows_o[0].append(alloc, .{ .len = 1, .pts = .{ 0, 0, 0 } });
    for (1..27) |i| {
        try rows_o[1].append(alloc, .{ .len = 1, .pts = .{ i, 0, 0 } });
        try rows_o[2].append(alloc, .{ .len = 2, .pts = .{ 0, i, 0 } });
    }
    for (1..27) |y| {
        for (1..y) |x| {
            if (isLine3(0, x, y)) {
                try rows_o[3].append(alloc, .{ .len = 2, .pts = .{ x, y, 0 } });
            } else {
                try rows_o[4].append(alloc, .{ .len = 2, .pts = .{ x, y, 0 } });
                try rows_o[5].append(alloc, .{ .len = 3, .pts = .{ 0, x, y } });
            }
        }
    }
    for (1..27) |z| {
        for (1..z) |y| {
            for (1..y) |x| {
                if (!isLine3(x, y, z)) {
                    try rows_o[6].append(alloc, .{ .len = 3, .pts = .{ x, y, z } });
                }
            }
        }
    }

    var rows_p: [3]std.ArrayList(Row3) = undefined;
    for (0..3) |i| rows_p[i] = .empty;
    defer for (0..3) |i| rows_p[i].deinit(alloc);
    for (0..9) |i| try rows_p[0].append(alloc, .{ .len = 1, .pts = .{ i, 0, 0 } });
    for (0..9) |j| {
        for (0..j) |i| try rows_p[1].append(alloc, .{ .len = 2, .pts = .{ i, j, 0 } });
    }
    for (0..9) |k| {
        for (0..k) |j| {
            for (0..j) |i| {
                if (!isLine3(i, j, k)) try rows_p[2].append(alloc, .{ .len = 3, .pts = .{ i, j, k } });
            }
        }
    }

    var b7: [10][7][7]i128 = @splat(@splat(@splat(0)));
    var buf: [6]usize = undefined;
    for (0..7) |a| {
        for (a..7) |b| {
            for (rows_o[a].items) |r1| {
                for (rows_o[b].items) |r2| {
                    const n = unionRows(r1, r2, &buf);
                    const orb = capOrb10(buf[0..n]);
                    if (orb < 10) b7[orb][a][b] += 1;
                }
            }
            if (a != b) {
                for (0..10) |k| b7[k][b][a] = b7[k][a][b];
            }
        }
    }

    var bf3: [10][3][3]i128 = @splat(@splat(@splat(0)));
    for (0..3) |a| {
        for (0..3) |b| {
            for (rows_p[a].items) |r1| {
                for (rows_p[b].items) |r2| {
                    const n = unionRows(r1, r2, &buf);
                    const orb = capOrb10(buf[0..n]);
                    if (orb < 10) bf3[orb][a][b] += 1;
                }
            }
        }
    }

    const Sq7 = struct { w: i128, v: [7]i128 };
    const sq7 = [_]Sq7{
        .{ .w = 1, .v = .{ 5153664, -441168, -663552, 202016, 153464, 26392, -21482 } },
        .{ .w = 1, .v = .{ 0, 552368, -238064, -856128, -117804, 6808, 12327 } },
        .{ .w = 1, .v = .{ 0, 0, 771520, -628704, 21040, -243120, 6357 } },
        .{ .w = 1, .v = .{ 0, 0, 0, 1506432, -60680, 88152, -11475 } },
        .{ .w = 1, .v = .{ 0, 0, 0, 0, 22880, -2648, -8349 } },
        .{ .w = 1, .v = .{ 0, 0, 0, 0, 0, 8624, 1423 } },
        .{ .w = 1, .v = .{ 0, 0, 0, 0, 0, 0, 1144 } },
        .{ .w = 1638, .v = .{ 64, 16, 0, 0, 0, 0, 0 } },
        .{ .w = 13824, .v = .{ 64, 0, -16, 0, 0, 0, 0 } },
        .{ .w = 29316, .v = .{ 64, 0, 0, 16, 0, 0, 0 } },
        .{ .w = 28380, .v = .{ 64, 0, 0, 0, 4, 0, 0 } },
        .{ .w = 37932, .v = .{ 64, 0, 0, 0, 0, 4, 0 } },
        .{ .w = 48180, .v = .{ 64, 0, 0, 0, 0, 0, -1 } },
        .{ .w = 9083, .v = .{ 0, 16, -16, 0, 0, 0, 0 } },
        .{ .w = 28314, .v = .{ 0, 16, 0, -16, 0, 0, 0 } },
        .{ .w = 7263, .v = .{ 0, 16, 0, 0, 4, 0, 0 } },
        .{ .w = 5884, .v = .{ 0, 16, 0, 0, 0, 4, 0 } },
        .{ .w = 561, .v = .{ 0, 16, 0, 0, 0, 0, 1 } },
        .{ .w = 23604, .v = .{ 0, 0, 16, -16, 0, 0, 0 } },
        .{ .w = 2725, .v = .{ 0, 0, 16, 0, -4, 0, 0 } },
        .{ .w = 16150, .v = .{ 0, 0, 16, 0, 0, -4, 0 } },
        .{ .w = 32301, .v = .{ 0, 0, 16, 0, 0, 0, 1 } },
        .{ .w = 17456, .v = .{ 0, 0, 0, 16, 4, 0, 0 } },
        .{ .w = 26924, .v = .{ 0, 0, 0, 16, 0, -4, 0 } },
        .{ .w = 5570, .v = .{ 0, 0, 0, 16, 0, 0, -1 } },
        .{ .w = 1466, .v = .{ 0, 0, 0, 0, 4, 4, 0 } },
        .{ .w = 9809, .v = .{ 0, 0, 0, 0, 4, 0, -1 } },
        .{ .w = 8610, .v = .{ 0, 0, 0, 0, 0, 4, -1 } },
        .{ .w = 124374, .v = .{ 64, 0, 0, 0, 0, 0, 0 } },
        .{ .w = 170663, .v = .{ 0, 16, 0, 0, 0, 0, 0 } },
        .{ .w = 84888, .v = .{ 0, 0, 16, 0, 0, 0, 0 } },
        .{ .w = 185336, .v = .{ 0, 0, 0, 16, 0, 0, 0 } },
        .{ .w = 131860, .v = .{ 0, 0, 0, 0, 4, 0, 0 } },
        .{ .w = 122762, .v = .{ 0, 0, 0, 0, 0, 4, 0 } },
        .{ .w = 120920, .v = .{ 0, 0, 0, 0, 0, 0, 1 } },
    };
    const SqF = struct { w: i128, v: [3]i128 };
    const sq_f = [_]SqF{
        .{ .w = 1, .v = .{ 66748, -137106, 138883 } },
        .{ .w = 1, .v = .{ 0, 3706, -3806 } },
        .{ .w = 1, .v = .{ 0, 0, 746 } },
        .{ .w = 12825, .v = .{ 4, -2, 0 } },
        .{ .w = 10355, .v = .{ 4, 0, 1 } },
        .{ .w = 71999, .v = .{ 0, 2, -1 } },
        .{ .w = 78195, .v = .{ 4, 0, 0 } },
        .{ .w = 81550, .v = .{ 0, 2, 0 } },
        .{ .w = 32477, .v = .{ 0, 0, 1 } },
    };

    var y7: [7][7]i128 = @splat(@splat(0));
    for (sq7) |sq| {
        std.debug.assert(sq.w >= 0);
        for (0..7) |i| for (0..7) |j| {
            y7[i][j] += sq.w * sq.v[i] * sq.v[j];
        };
    }
    for (0..7) |i| for (0..7) |j| {
        std.debug.assert(@mod(y7[i][j], 65536) == 0);
        y7[i][j] = @divExact(y7[i][j], 65536);
    };

    var yf: [3][3]i128 = @splat(@splat(0));
    for (sq_f) |sq| {
        std.debug.assert(sq.w >= 0);
        for (0..3) |i| for (0..3) |j| {
            yf[i][j] += sq.w * sq.v[i] * sq.v[j];
        };
    }
    for (0..3) |i| for (0..3) |j| {
        std.debug.assert(@mod(yf[i][j], 256) == 0);
        yf[i][j] = @divExact(yf[i][j], 256);
    };

    var tr: [10]i128 = @splat(0);
    for (0..10) |k| {
        var s: i128 = 0;
        for (0..7) |a| for (0..7) |b| {
            s += y7[a][b] * b7[k][a][b];
        };
        for (0..3) |a| for (0..3) |b| {
            s += yf[a][b] * bf3[k][a][b];
        };
        tr[k] = s;
    }
    std.debug.assert(tr[0] == 760_267_170);
    std.debug.assert(tr[1] == -2_339_838_423);
    for (2..10) |k| std.debug.assert(tr[k] == 0);
    const t1 = tr[0];
    const nt2 = -tr[1];
    std.debug.assert(40 * t1 <= 13 * nt2);
    const margin_n4 = 27 * nt2 - (80 * t1 + nt2);
    std.debug.assert(margin_n4 == 14_425_398);
    try out.print("[ZIG PART 1 PASS] Direct F_3^3 10-orbit census + 44-sq PSD + exact trace cancellation: t1={}, -t2={}, n=4 margin={}\n", .{ t1, nt2, margin_n4 });
}

inline fn hash64(x_in: u64) u64 {
    var x = x_in;
    x ^= x >> 30;
    x *%= 0xbf58476d1ce4e5b9;
    x ^= x >> 27;
    x *%= 0x94d049bb133111eb;
    return x ^ (x >> 31);
}

inline fn hash128(x: u128) u64 {
    const lo: u64 = @truncate(x);
    const hi: u64 = @truncate(x >> 64);
    return hash64(lo ^ (hi *% 0x9e3779b97f4a7c15));
}

const MNAut = struct {
    k: usize,
    d_max: usize,
    w: usize,
    full_mask: u128,
    req_mask: [16]u128,
    dead_mask: [16]u128,

    fn init(k: usize, d_max: usize) MNAut {
        const w = (k - 1) * d_max;
        const full_mask: u128 = if (w == 128) ~@as(u128, 0) else (@as(u128, 1) << @intCast(w)) - 1;
        var req: [16]u128 = @splat(0);
        var dead: [16]u128 = @splat(0);
        for (1..(d_max + 1)) |d| {
            var rm: u128 = 0;
            for (1..k) |j| rm |= @as(u128, 1) << @intCast(j * d - 1);
            req[d] = rm;
            var dm: u128 = 0;
            for (0..((k - 1) * d)) |bit| dm |= @as(u128, 1) << @intCast(bit);
            dead[d] = dm;
        }
        return .{ .k = k, .d_max = d_max, .w = w, .full_mask = full_mask, .req_mask = req, .dead_mask = dead };
    }

    inline fn canAppend1(self: *const MNAut, mask: u128) bool {
        for (1..(self.d_max + 1)) |d| {
            const rm = self.req_mask[d];
            if ((mask & rm) == rm) return false;
        }
        return true;
    }

    inline fn canon(self: *const MNAut, mask: u128) u128 {
        var live: u128 = 0;
        for (1..(self.d_max + 1)) |d| {
            var m = mask & self.dead_mask[d];
            var s: usize = 1;
            while (s < self.k - 1) : (s <<= 1) {
                const shift: u7 = @intCast(s * d);
                const low_mask = (@as(u128, 1) << shift) - 1;
                m &= (m << shift) | low_mask;
            }
            live |= m & self.dead_mask[d];
        }
        return live & self.full_mask;
    }
};

fn verifyPeriodic(k: usize, d_max: usize, pat: []const u8, exp_p: usize, exp_q: usize) void {
    var ones: usize = 0;
    for (pat) |c| {
        if (c == '1') ones += 1;
    }
    std.debug.assert(ones * exp_q == pat.len * exp_p);
    for (1..(d_max + 1)) |d| {
        for (0..pat.len) |a| {
            var all1 = true;
            for (0..k) |j| {
                if (pat[(a + j * d) % pat.len] != '1') {
                    all1 = false;
                    break;
                }
            }
            std.debug.assert(!all1);
        }
    }
}

fn verifyMN64(alloc: std.mem.Allocator, out: anytype, k: usize, d_max: usize, p: i32, q: i32, pow2: u6, exp_states: usize, exp_edges: u64, exp_max: i32) !void {
    const aut = MNAut.init(k, d_max);
    std.debug.assert(aut.w <= 48);
    const key_mask: u64 = (@as(u64, 1) << 48) - 1;
    const phi_mask: u64 = 0x3FFF;
    const inq_bit: u64 = @as(u64, 1) << 62;
    const used_bit: u64 = @as(u64, 1) << 63;

    const cap: usize = @as(usize, 1) << pow2;
    const cap_mask = cap - 1;
    var tab = try alloc.alloc(u64, cap);
    defer alloc.free(tab);
    @memset(tab, 0);

    const q_cap: usize = 1 << 24;
    const q_mask = q_cap - 1;
    var queue = try alloc.alloc(u32, q_cap);
    defer alloc.free(queue);

    var n_states: usize = 0;
    var q_head: usize = 0;
    var q_tail: usize = 0;

    const r_idx = @as(usize, @intCast(hash64(0))) & cap_mask;
    tab[r_idx] = used_bit | inq_bit;
    n_states = 1;
    queue[q_tail] = @intCast(r_idx);
    q_tail = (q_tail + 1) & q_mask;

    const w0: i32 = -p;
    const w1: i32 = q - p;
    var max_phi: i32 = 0;

    while (q_head != q_tail) {
        const u_idx: usize = queue[q_head];
        q_head = (q_head + 1) & q_mask;
        const uv = tab[u_idx];
        tab[u_idx] = uv & ~inq_bit;
        const u_key = uv & key_mask;
        const u_phi: i32 = @intCast((uv >> 48) & phi_mask);

        const n_phi0 = u_phi + w0;
        if (n_phi0 > 0) {
            const next0: u64 = @truncate(aut.canon((@as(u128, u_key) << 1) & aut.full_mask));
            var idx = @as(usize, @intCast(hash64(next0))) & cap_mask;
            while (true) : (idx = (idx + 1) & cap_mask) {
                const v = tab[idx];
                if ((v & used_bit) == 0) {
                    tab[idx] = used_bit | next0;
                    n_states += 1;
                    break;
                }
                if ((v & key_mask) == next0) break;
            }
            const vv = tab[idx];
            const old_phi: i32 = @intCast((vv >> 48) & phi_mask);
            if (n_phi0 > old_phi) {
                if (n_phi0 > max_phi) max_phi = n_phi0;
                const nv = (vv & ~(phi_mask << 48)) | (@as(u64, @intCast(n_phi0)) << 48);
                if ((nv & inq_bit) == 0) {
                    tab[idx] = nv | inq_bit;
                    queue[q_tail] = @intCast(idx);
                    q_tail = (q_tail + 1) & q_mask;
                } else tab[idx] = nv;
            }
        }
        if (aut.canAppend1(@as(u128, u_key))) {
            const n_phi1 = u_phi + w1;
            const next1: u64 = @truncate(aut.canon(((@as(u128, u_key) << 1) | 1) & aut.full_mask));
            var idx = @as(usize, @intCast(hash64(next1))) & cap_mask;
            while (true) : (idx = (idx + 1) & cap_mask) {
                const v = tab[idx];
                if ((v & used_bit) == 0) {
                    tab[idx] = used_bit | next1;
                    n_states += 1;
                    break;
                }
                if ((v & key_mask) == next1) break;
            }
            const vv = tab[idx];
            const old_phi: i32 = @intCast((vv >> 48) & phi_mask);
            if (n_phi1 > old_phi) {
                if (n_phi1 > max_phi) max_phi = n_phi1;
                const nv = (vv & ~(phi_mask << 48)) | (@as(u64, @intCast(n_phi1)) << 48);
                if ((nv & inq_bit) == 0) {
                    tab[idx] = nv | inq_bit;
                    queue[q_tail] = @intCast(idx);
                    q_tail = (q_tail + 1) & q_mask;
                } else tab[idx] = nv;
            }
        }
    }

    var verified_edges: u64 = 0;
    for (tab) |uv| {
        if ((uv & used_bit) == 0) continue;
        const u_key = uv & key_mask;
        const u_phi: i32 = @intCast((uv >> 48) & phi_mask);
        if (u_phi + w0 > 0) {
            const next0: u64 = @truncate(aut.canon((@as(u128, u_key) << 1) & aut.full_mask));
            var idx = @as(usize, @intCast(hash64(next0))) & cap_mask;
            while (true) : (idx = (idx + 1) & cap_mask) {
                const v = tab[idx];
                std.debug.assert((v & used_bit) != 0);
                if ((v & key_mask) == next0) {
                    const p0: i32 = @intCast((v >> 48) & phi_mask);
                    std.debug.assert(p0 >= u_phi + w0);
                    break;
                }
            }
        }
        verified_edges += 1;
        if (aut.canAppend1(@as(u128, u_key))) {
            const next1: u64 = @truncate(aut.canon(((@as(u128, u_key) << 1) | 1) & aut.full_mask));
            var idx = @as(usize, @intCast(hash64(next1))) & cap_mask;
            while (true) : (idx = (idx + 1) & cap_mask) {
                const v = tab[idx];
                std.debug.assert((v & used_bit) != 0);
                if ((v & key_mask) == next1) {
                    const p1: i32 = @intCast((v >> 48) & phi_mask);
                    std.debug.assert(p1 >= u_phi + w1);
                    break;
                }
            }
            verified_edges += 1;
        }
    }
    std.debug.assert(n_states == exp_states);
    std.debug.assert(verified_edges == exp_edges);
    std.debug.assert(max_phi == exp_max);
    try out.print("[ZIG MN64 PASS] k={} D={} frac={}/{} states={} verified_edges={} max_surplus={}\n", .{ k, d_max, p, q, n_states, verified_edges, max_phi });
}

fn verifyMN128(alloc: std.mem.Allocator, out: anytype, k: usize, d_max: usize, p: i32, q: i32, pow2: u6, exp_states: usize, exp_edges: u64, exp_max: i32) !void {
    const aut = MNAut.init(k, d_max);
    std.debug.assert(aut.w <= 112);
    const key_mask: u128 = (@as(u128, 1) << 112) - 1;
    const phi_mask: u128 = 0x3FFF;
    const inq_bit: u128 = @as(u128, 1) << 126;
    const used_bit: u128 = @as(u128, 1) << 127;

    const cap: usize = @as(usize, 1) << pow2;
    const cap_mask = cap - 1;
    var tab = try alloc.alloc(u128, cap);
    defer alloc.free(tab);
    @memset(tab, 0);

    const q_cap: usize = 1 << 24;
    const q_mask = q_cap - 1;
    var queue = try alloc.alloc(u32, q_cap);
    defer alloc.free(queue);

    var n_states: usize = 0;
    var q_head: usize = 0;
    var q_tail: usize = 0;

    const r_idx = @as(usize, @intCast(hash128(0))) & cap_mask;
    tab[r_idx] = used_bit | inq_bit;
    n_states = 1;
    queue[q_tail] = @intCast(r_idx);
    q_tail = (q_tail + 1) & q_mask;

    const w0: i32 = -p;
    const w1: i32 = q - p;
    var max_phi: i32 = 0;

    while (q_head != q_tail) {
        const u_idx: usize = queue[q_head];
        q_head = (q_head + 1) & q_mask;
        const uv = tab[u_idx];
        tab[u_idx] = uv & ~inq_bit;
        const u_key = uv & key_mask;
        const u_phi: i32 = @intCast((uv >> 112) & phi_mask);

        const n_phi0 = u_phi + w0;
        if (n_phi0 > 0) {
            const next0 = aut.canon((u_key << 1) & aut.full_mask);
            var idx = @as(usize, @intCast(hash128(next0))) & cap_mask;
            while (true) : (idx = (idx + 1) & cap_mask) {
                const v = tab[idx];
                if ((v & used_bit) == 0) {
                    tab[idx] = used_bit | next0;
                    n_states += 1;
                    break;
                }
                if ((v & key_mask) == next0) break;
            }
            const vv = tab[idx];
            const old_phi: i32 = @intCast((vv >> 112) & phi_mask);
            if (n_phi0 > old_phi) {
                if (n_phi0 > max_phi) max_phi = n_phi0;
                const nv = (vv & ~(phi_mask << 112)) | (@as(u128, @intCast(n_phi0)) << 112);
                if ((nv & inq_bit) == 0) {
                    tab[idx] = nv | inq_bit;
                    queue[q_tail] = @intCast(idx);
                    q_tail = (q_tail + 1) & q_mask;
                } else tab[idx] = nv;
            }
        }
        if (aut.canAppend1(u_key)) {
            const n_phi1 = u_phi + w1;
            const next1 = aut.canon(((u_key << 1) | 1) & aut.full_mask);
            var idx = @as(usize, @intCast(hash128(next1))) & cap_mask;
            while (true) : (idx = (idx + 1) & cap_mask) {
                const v = tab[idx];
                if ((v & used_bit) == 0) {
                    tab[idx] = used_bit | next1;
                    n_states += 1;
                    break;
                }
                if ((v & key_mask) == next1) break;
            }
            const vv = tab[idx];
            const old_phi: i32 = @intCast((vv >> 112) & phi_mask);
            if (n_phi1 > old_phi) {
                if (n_phi1 > max_phi) max_phi = n_phi1;
                const nv = (vv & ~(phi_mask << 112)) | (@as(u128, @intCast(n_phi1)) << 112);
                if ((nv & inq_bit) == 0) {
                    tab[idx] = nv | inq_bit;
                    queue[q_tail] = @intCast(idx);
                    q_tail = (q_tail + 1) & q_mask;
                } else tab[idx] = nv;
            }
        }
    }

    var verified_edges: u64 = 0;
    for (tab) |uv| {
        if ((uv & used_bit) == 0) continue;
        const u_key = uv & key_mask;
        const u_phi: i32 = @intCast((uv >> 112) & phi_mask);
        if (u_phi + w0 > 0) {
            const next0 = aut.canon((u_key << 1) & aut.full_mask);
            var idx = @as(usize, @intCast(hash128(next0))) & cap_mask;
            while (true) : (idx = (idx + 1) & cap_mask) {
                const v = tab[idx];
                std.debug.assert((v & used_bit) != 0);
                if ((v & key_mask) == next0) {
                    const p0: i32 = @intCast((v >> 112) & phi_mask);
                    std.debug.assert(p0 >= u_phi + w0);
                    break;
                }
            }
        }
        verified_edges += 1;
        if (aut.canAppend1(u_key)) {
            const next1 = aut.canon(((u_key << 1) | 1) & aut.full_mask);
            var idx = @as(usize, @intCast(hash128(next1))) & cap_mask;
            while (true) : (idx = (idx + 1) & cap_mask) {
                const v = tab[idx];
                std.debug.assert((v & used_bit) != 0);
                if ((v & key_mask) == next1) {
                    const p1: i32 = @intCast((v >> 112) & phi_mask);
                    std.debug.assert(p1 >= u_phi + w1);
                    break;
                }
            }
            verified_edges += 1;
        }
    }
    std.debug.assert(n_states == exp_states);
    std.debug.assert(verified_edges == exp_edges);
    std.debug.assert(max_phi == exp_max);
    try out.print("[ZIG MN128 PASS] k={} D={} frac={}/{} states={} verified_edges={} max_surplus={}\n", .{ k, d_max, p, q, n_states, verified_edges, max_phi });
}

pub fn main(init: std.process.Init) !void {
    const alloc = std.heap.page_allocator;
    var out_buf: [8192]u8 = undefined;
    var out_w = std.Io.File.stdout().writer(init.io, &out_buf);
    const out = &out_w.interface;

    try out.print("=== ZIG 0.17.1 (-OReleaseSafe) v0.23.0 FRONTIER CHAIN INDEPENDENT VERIFIER ===\n", .{});
    try verifyCapSetPhase(alloc, out);

    const pat84 = "101110011111011111001110111101111011010100111110111111011101101111100101111011110111";
    const pat63 = "111111110000011111111011011111101111110111111011111101111110110";
    verifyPeriodic(7, 8, pat84, 31, 42);
    verifyPeriodic(9, 9, pat63, 50, 63);
    try verifyMN64(alloc, out, 7, 8, 31, 42, 25, 19_163_421, 30_809_329, 241);
    try verifyMN128(alloc, out, 9, 9, 50, 63, 25, 15_042_903, 24_339_451, 300);

    try out.print("ALL_V023_PHASE_ZIG_CHECKS_PASS\n", .{});
    try out.flush();
}
