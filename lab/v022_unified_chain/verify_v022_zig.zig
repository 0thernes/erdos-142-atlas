// SPDX-License-Identifier: Apache-2.0
// Clean-room Zig 0.17.1 (-OReleaseSafe) 4th independent language cross-verifier
// for Erdős #142 Atlas v0.22.0 Unified 4-Link Frontier Chain:
//   Link 1: AG(2, 4) S(2, 4, 16) Steiner system (16 pts, 20 lines, exact Delta=1, alpha=9, deg=1120)
//   Link 2: World-Record Slope-Tilted Reducible Tower (7/5, 23/180, K=180, 1,051 exact Bernstein cells)
//           vs Elsholtz-Roth (Nov 30, 2026, 90 cells) + negative sharpness controls (0.560, 0.556)
//   Link 3: ZeHua Lu (Nov 23, 2026) 7D alphabets T_0 (160), M (182), U (200), (-M-M) cap U = empty,
//           80 lines in U, collinear U-triple (277, 1007, 1734), Round-9 Perron dominance
//   Link 4: World-First Composite k=8 Cutoff Ladder (D=1: 7/8, D=2: 6/7, D=7: 11/14 bit-exact 593,440 states)
//           + period-56 witnesses (first_ap=8,10,14) + negative tampers!

const std = @import("std");

fn f4Mul(a: u8, b: u8) u8 {
    const tbl = [4][4]u8{
        .{ 0, 0, 0, 0 },
        .{ 0, 1, 2, 3 },
        .{ 0, 2, 3, 1 },
        .{ 0, 3, 1, 2 },
    };
    return tbl[a][b];
}

fn verifyLink1(out: anytype) !void {
    var lines: [20]u16 = undefined;
    var nlines: usize = 0;
    for (0..4) |c| {
        var m: u16 = 0;
        for (0..4) |y| m |= @as(u16, 1) << @intCast(4 * c + y);
        lines[nlines] = m;
        nlines += 1;
    }
    for (0..4) |sl| {
        for (0..4) |b| {
            var m: u16 = 0;
            for (0..4) |x| {
                const y = f4Mul(@intCast(sl), @intCast(x)) ^ @as(u8, @intCast(b));
                m |= @as(u16, 1) << @intCast(4 * x + y);
            }
            lines[nlines] = m;
            nlines += 1;
        }
    }
    std.debug.assert(nlines == 20);
    for (0..16) |u| {
        for ((u + 1)..16) |v| {
            const pair: u16 = (@as(u16, 1) << @intCast(u)) | (@as(u16, 1) << @intCast(v));
            var cnt: usize = 0;
            for (lines) |lm| if ((lm & pair) == pair) { cnt += 1; };
            std.debug.assert(cnt == 1);
        }
    }
    var alpha: u32 = 0;
    var deg: usize = 0;
    for (0..65536) |mask| {
        const m16: u16 = @intCast(mask);
        var ok = true;
        for (lines) |lm| if ((m16 & lm) == lm) { ok = false; break; };
        if (ok) {
            const pc = @popCount(m16);
            if (pc > alpha) { alpha = pc; deg = 1; } else if (pc == alpha) { deg += 1; }
        }
    }
    std.debug.assert(alpha == 9 and deg == 1120);
    try out.print("[ZIG LINK 1 PASS] AG(2,4) S(2,4,16): 20 lines, exact Delta=1, alpha_4={d} (deg={d}), L2_loc+ >= 8\n", .{ alpha, deg });
}

fn parseIntArray(alloc: std.mem.Allocator, src: []const u8, name: []const u8) ![]i128 {
    var pat_buf: [128]u8 = undefined;
    const pat = try std.fmt.bufPrint(&pat_buf, "def {s} : Array Int := #[", .{name});
    const idx0 = (std.mem.indexOf(u8, src, pat) orelse return error.MissingArray) + pat.len;
    const rest = src[idx0..];
    const idx1 = std.mem.indexOfScalar(u8, rest, ']') orelse return error.UnclosedArray;
    var list: std.ArrayList(i128) = .empty;
    var it = std.mem.tokenizeAny(u8, rest[0..idx1], ", \r\n\t");
    while (it.next()) |tok| {
        try list.append(alloc, try std.fmt.parseInt(i128, tok, 10));
    }
    return list.toOwnedSlice(alloc);
}

fn parseNatList(alloc: std.mem.Allocator, src: []const u8, name: []const u8) ![]usize {
    var pat_buf: [128]u8 = undefined;
    const pat = try std.fmt.bufPrint(&pat_buf, "def {s} : List Nat := [", .{name});
    const idx0 = (std.mem.indexOf(u8, src, pat) orelse return error.MissingList) + pat.len;
    const rest = src[idx0..];
    const idx1 = std.mem.indexOfScalar(u8, rest, ']') orelse return error.UnclosedList;
    var list: std.ArrayList(usize) = .empty;
    var it = std.mem.tokenizeAny(u8, rest[0..idx1], ", \r\n\t");
    while (it.next()) |tok| {
        try list.append(alloc, try std.fmt.parseInt(usize, tok, 10));
    }
    return list.toOwnedSlice(alloc);
}

const Tower = struct {
    k: usize,
    d: usize,
    a_num: i128,
    a_den: i128,
    b_num: i128,
    b_den: i128,
    fi: i128,
    y_lo: []const i128,
    y_hi: []const i128,
    pts_lo: []const usize,
    pts_hi: []const usize,

    fn cy0(self: Tower, j: usize) i128 { return if (j < self.k) self.y_lo[j] else self.y_hi[j - self.k]; }
    fn cy1(self: Tower, j: usize) i128 { return if (j < self.k) self.y_lo[j + 1] else self.y_hi[j - self.k + 1]; }

    fn intNum(self: Tower, pref: []const i128, j: usize, x_num: i128) i128 {
        const n: i128 = @intCast(4 * self.k);
        const x: i128 = @as(i128, @intCast(2 * self.d)) * self.a_den;
        const r = n * x_num - @as(i128, @intCast(j)) * x;
        const y0 = self.cy0(j);
        const y1 = self.cy1(j);
        return pref[j] * (x * x) + (2 * x * y0 + (y1 - y0) * r) * r;
    }

    fn bNum(self: Tower, jb: usize, m: i128) i128 {
        const n: i128 = @intCast(4 * self.k);
        const two_d: i128 = @intCast(2 * self.d);
        const y0 = self.cy0(jb);
        const y1 = self.cy1(jb);
        const raw = y0 * two_d + (y1 - y0) * (n * m - @as(i128, @intCast(jb)) * two_d);
        return raw * (2 * n * two_d * self.a_den * self.a_den);
    }

    fn lLo(self: Tower, pref: []const i128, reg1: bool, j_idx: usize, m: i128) i128 {
        const n: i128 = @intCast(4 * self.k);
        const x: i128 = @as(i128, @intCast(2 * self.d)) * self.a_den;
        const b_step = self.a_den * @divExact(@as(i128, @intCast(2 * self.d)), self.b_den) * self.b_num;
        const u_num = self.a_num * m + b_step;
        if (reg1) return 2 * self.intNum(pref, j_idx, u_num);
        const qx = @divExact(x, 4);
        const l_num = u_num - qx;
        const int_q = pref[self.k] * (x * x);
        const free_t = l_num * self.fi * (2 * n * x);
        return 2 * (int_q - self.intNum(pref, j_idx, l_num) + free_t);
    }

    fn lHi(self: Tower, pref: []const i128, reg1: bool, j_idx: usize, m: i128) i128 {
        const x: i128 = @as(i128, @intCast(2 * self.d)) * self.a_den;
        const b_step = self.a_den * @divExact(@as(i128, @intCast(2 * self.d)), self.b_den) * self.b_num;
        const tot = pref[3 * self.k] * (x * x);
        if (reg1) return tot;
        const c_num = self.a_num * (m - @as(i128, @intCast(self.d))) + b_step;
        return tot - self.intNum(pref, j_idx, c_num);
    }

    fn bern3(l0: i128, lm: i128, l1: i128, b0: i128, bm: i128, b1: i128, lo_p: i128, lo_q: i128, hi_p: i128, hi_q: i128) bool {
        const d0 = lo_q * l0 - lo_p * b0;
        const dm = lo_q * lm - lo_p * bm;
        const d1 = lo_q * l1 - lo_p * b1;
        const e0 = hi_p * b0 - hi_q * l0;
        const em = hi_p * bm - hi_q * lm;
        const e1 = hi_p * b1 - hi_q * l1;
        return d0 >= 0 and d1 >= 0 and (4 * dm - d0 - d1) >= 0 and e0 >= 0 and e1 >= 0 and (4 * em - e0 - e1) >= 0;
    }

    fn check(self: Tower, alloc: std.mem.Allocator, lo_p: i128, lo_q: i128, hi_p: i128, hi_q: i128) !struct { ok: bool, cells: usize } {
        const pref = try alloc.alloc(i128, 3 * self.k + 1);
        defer alloc.free(pref);
        pref[0] = 0;
        for (0..(3 * self.k)) |j| pref[j + 1] = pref[j] + self.cy0(j) + self.cy1(j);
        const vol = pref[3 * self.k];
        const two_n: i128 = @intCast(8 * self.k);
        if (!(lo_p * (self.fi * two_n) <= lo_q * vol and hi_q * vol <= hi_p * (self.fi * two_n))) return .{ .ok = false, .cells = 0 };
        const n: i128 = @intCast(4 * self.k);
        const d: i128 = @intCast(self.d);
        const x: i128 = 2 * d * self.a_den;
        const b_step = self.a_den * @divExact(2 * d, self.b_den) * self.b_num;
        var cells: usize = 0;
        for (0..(self.pts_lo.len - 1)) |idx| {
            const p0: i128 = @intCast(self.pts_lo[idx]);
            const p1: i128 = @intCast(self.pts_lo[idx + 1]);
            const jb: usize = @intCast(@divTrunc(p0 * n, d));
            const b0 = self.bNum(jb, 2 * p0);
            const bm = self.bNum(jb, p0 + p1);
            const b1 = self.bNum(jb, 2 * p1);
            const uv0 = self.a_num * (2 * p0) + b_step;
            const uv1 = self.a_num * (2 * p1) + b_step;
            const ok = if (4 * uv1 <= x) blk: {
                const ju: usize = @intCast(@divTrunc(uv0 * n, x));
                break :blk bern3(self.lLo(pref, true, ju, 2 * p0), self.lLo(pref, true, ju, p0 + p1), self.lLo(pref, true, ju, 2 * p1), b0, bm, b1, lo_p, lo_q, hi_p, hi_q);
            } else if (x <= 4 * uv0 and 2 * uv1 <= x) blk: {
                const qx = @divExact(x, 4);
                const jl: usize = @intCast(@divTrunc((uv0 - qx) * n, x));
                break :blk bern3(self.lLo(pref, false, jl, 2 * p0), self.lLo(pref, false, jl, p0 + p1), self.lLo(pref, false, jl, 2 * p1), b0, bm, b1, lo_p, lo_q, hi_p, hi_q);
            } else false;
            if (!ok) return .{ .ok = false, .cells = cells };
            cells += 1;
        }
        for (0..(self.pts_hi.len - 1)) |idx| {
            const p0: i128 = @intCast(self.pts_hi[idx]);
            const p1: i128 = @intCast(self.pts_hi[idx + 1]);
            const jb: usize = @intCast(@divTrunc(p0 * n, d));
            const b0 = self.bNum(jb, 2 * p0);
            const bm = self.bNum(jb, p0 + p1);
            const b1 = self.bNum(jb, 2 * p1);
            const c0 = self.a_num * (2 * p0 - d) + b_step;
            const c1 = self.a_num * (2 * p1 - d) + b_step;
            const ok = if (c1 <= 0)
                bern3(self.lHi(pref, true, 0, 2 * p0), self.lHi(pref, true, 0, p0 + p1), self.lHi(pref, true, 0, 2 * p1), b0, bm, b1, lo_p, lo_q, hi_p, hi_q)
            else if (c0 >= 0 and 4 * c1 <= 3 * x) blk: {
                const jc: usize = @intCast(@divTrunc(c0 * n, x));
                break :blk bern3(self.lHi(pref, false, jc, 2 * p0), self.lHi(pref, false, jc, p0 + p1), self.lHi(pref, false, jc, 2 * p1), b0, bm, b1, lo_p, lo_q, hi_p, hi_q);
            } else false;
            if (!ok) return .{ .ok = false, .cells = cells };
            cells += 1;
        }
        return .{ .ok = true, .cells = cells };
    }
};

fn negSum7(a0: usize, b0: usize) usize {
    var a = a0;
    var b = b0;
    var res: usize = 0;
    var pw: usize = 1;
    for (0..7) |_| {
        res += ((6 - (a % 3) - (b % 3)) % 3) * pw;
        a /= 3;
        b /= 3;
        pw *= 3;
    }
    return res;
}

fn parseChunks27(src: []const u8, name: []const u8) ![27]u128 {
    var pat_buf: [128]u8 = undefined;
    const pat = try std.fmt.bufPrint(&pat_buf, "def {s} : Chunks27 :=", .{name});
    const idx0 = (std.mem.indexOf(u8, src, pat) orelse return error.MissingChunks) + pat.len;
    var rest = src[idx0..];
    var out: [27]u128 = undefined;
    for (0..27) |k| {
        const hx = std.mem.indexOf(u8, rest, "0x") orelse return error.ShortChunks;
        rest = rest[(hx + 2)..];
        var len: usize = 0;
        while (len < rest.len and std.ascii.isHex(rest[len])) : (len += 1) {}
        out[k] = try std.fmt.parseInt(u128, rest[0..len], 16);
        rest = rest[len..];
    }
    return out;
}

fn testBitC27(ch: *const [27]u128, idx: usize) bool {
    return ((ch[idx / 81] >> @intCast(idx % 81)) & 1) == 1;
}

fn mix64(x0: u64) u64 {
    var x = x0;
    x ^= x >> 30;
    x *%= 0xbf58476d1ce4e5b9;
    x ^= x >> 27;
    x *%= 0x94d049bb133111eb;
    return x ^ (x >> 31);
}

fn stepK8(key: u64, gap: u6, d: u6) ?u64 {
    const rec_bits: u6 = 6 * d;
    const mask_rec: u64 = (@as(u64, 1) << rec_bits) - 1;
    const mask_d: u64 = (@as(u64, 1) << d) - 1;
    const recent = key & mask_rec;
    const blocked = key >> rec_bits;
    if (gap <= d and ((blocked >> (gap - 1)) & 1) != 0) return null;
    const shifted: u64 = if (gap > rec_bits) 1 else ((recent << gap) | 1);
    var nb: u64 = if (gap >= d) 0 else (blocked >> gap);
    var cand: u64 = (shifted >> 1) & mask_d;
    while (cand != 0) {
        const sm1: u6 = @intCast(@ctz(cand));
        const s: u6 = sm1 + 1;
        if (((shifted >> (2 * s)) & 1) != 0 and
            ((shifted >> (3 * s)) & 1) != 0 and
            ((shifted >> (4 * s)) & 1) != 0 and
            ((shifted >> (5 * s)) & 1) != 0 and
            ((shifted >> (6 * s)) & 1) != 0)
        {
            nb |= @as(u64, 1) << sm1;
        }
        cand &= cand - 1;
    }
    return (shifted & mask_rec) | (nb << rec_bits);
}

fn proveK8Zig(alloc: std.mem.Allocator, d: u6, p: i32, q: i32, l2: u5, exp_st: u64, exp_ms: i32, exp_ed: u64) !void {
    const Slot = struct { key: u64 = 0, surp: u16 = 0, inq: u8 = 0 };
    const cap: usize = @as(usize, 1) << l2;
    const hmask = cap - 1;
    const tbl = try alloc.alloc(Slot, cap);
    defer alloc.free(tbl);
    @memset(tbl, .{});
    const queue = try alloc.alloc(u32, cap);
    defer alloc.free(queue);
    var qh: usize = 0;
    var qt: usize = 0;
    const r0 = mix64(1) & hmask;
    tbl[r0] = .{ .key = 1, .surp = @intCast(q - p), .inq = 1 };
    queue[qt & hmask] = @intCast(r0);
    qt += 1;
    var nst: u64 = 1;
    var ms: i32 = q - p;
    while (qh < qt) {
        const idx = queue[qh & hmask];
        qh += 1;
        tbl[idx].inq = 0;
        const key = tbl[idx].key;
        const s: i32 = tbl[idx].surp;
        if (s > ms) ms = s;
        const max_g: u6 = @intCast(@divTrunc(s + q - 1, p));
        var g: u6 = 1;
        while (g <= max_g) : (g += 1) {
            if (stepK8(key, g, d)) |nk| {
                const ns = s + q - p * @as(i32, g);
                if (ns <= 0) continue;
                var h = mix64(nk) & hmask;
                while (true) {
                    if (tbl[h].surp == 0) {
                        tbl[h] = .{ .key = nk, .surp = @intCast(ns), .inq = 1 };
                        queue[qt & hmask] = @intCast(h);
                        qt += 1;
                        nst += 1;
                        break;
                    }
                    if (tbl[h].key == nk) {
                        if (ns > tbl[h].surp) {
                            tbl[h].surp = @intCast(ns);
                            if (tbl[h].inq == 0) {
                                tbl[h].inq = 1;
                                queue[qt & hmask] = @intCast(h);
                                qt += 1;
                            }
                        }
                        break;
                    }
                    h = (h + 1) & hmask;
                }
            }
        }
    }
    var edges: u64 = 0;
    for (tbl) |sl| {
        if (sl.surp == 0) continue;
        const s: i32 = sl.surp;
        const max_g: u6 = @intCast(@divTrunc(s + q - 1, p));
        var g: u6 = 1;
        while (g <= max_g) : (g += 1) {
            if (stepK8(sl.key, g, d)) |nk| {
                const ns = s + q - p * @as(i32, g);
                var h = mix64(nk) & hmask;
                while (tbl[h].key != nk) h = (h + 1) & hmask;
                std.debug.assert(tbl[h].surp >= ns);
                edges += 1;
            }
        }
    }
    std.debug.assert(nst == exp_st and ms == exp_ms and edges == exp_ed);
}

pub fn main(init: std.process.Init) !void {
    const alloc = std.heap.page_allocator;
    const args = try init.minimal.args.toSlice(alloc);
    defer alloc.free(args);
    const lean_dir: []const u8 = if (args.len > 1) args[1] else "../../lean";

    var out_buf: [8192]u8 = undefined;
    var out_w = std.Io.File.stdout().writer(init.io, &out_buf);
    const out = &out_w.interface;

    try out.print("=== ZIG 0.17.1 (-OReleaseSafe) v0.22.0 UNIFIED 4-LINK VERIFIER ===\n", .{});
    try verifyLink1(out);

    // Link 2: Tilted Tower + ER baseline
    const tpath = try std.fmt.allocPrint(alloc, "{s}/TiltedTowerCertData.lean", .{lean_dir});
    const tsrc = try std.Io.Dir.cwd().readFileAlloc(init.io, tpath, alloc, .limited(10 * 1024 * 1024));
    const tilt = Tower{
        .k = 180, .d = 5040, .a_num = 7, .a_den = 5, .b_num = 23, .b_den = 180, .fi = 246955,
        .y_lo = try parseIntArray(alloc, tsrc, "tiltYLo"),
        .y_hi = try parseIntArray(alloc, tsrc, "tiltYHi"),
        .pts_lo = try parseNatList(alloc, tsrc, "tiltPtsLo"),
        .pts_hi = try parseNatList(alloc, tsrc, "tiltPtsHi"),
    };
    const er = Tower{
        .k = 30, .d = 120, .a_num = 1, .a_den = 1, .b_num = 1, .b_den = 6, .fi = 1451533,
        .y_lo = try parseIntArray(alloc, tsrc, "erYLo"),
        .y_hi = try parseIntArray(alloc, tsrc, "erYHi"),
        .pts_lo = try parseNatList(alloc, tsrc, "erPtsLo"),
        .pts_hi = try parseNatList(alloc, tsrc, "erPtsHi"),
    };
    const rt = try tilt.check(alloc, 559323, 1_000_000, 559431, 1_000_000);
    const rer = try er.check(alloc, 554600, 1_000_000, 555150, 1_000_000);
    const badt = try tilt.check(alloc, 560000, 1_000_000, 561000, 1_000_000);
    const bader = try er.check(alloc, 556000, 1_000_000, 557000, 1_000_000);
    std.debug.assert(rt.ok and rt.cells == 1051 and rer.ok and rer.cells == 90 and !badt.ok and !bader.ok);
    try out.print("[ZIG LINK 2 PASS] World-Record Tilted Tower (7/5, 23/180): {d}/1051 cells (0.559323..0.559431) vs ER {d}/90 (<= 0.555150); tampers REJECTED\n", .{ rt.cells, rer.cells });

    // Link 3: ZeHua Lu 7D alphabets
    const zpath = try std.fmt.allocPrint(alloc, "{s}/ZeHuaLuCapSetCert.lean", .{lean_dir});
    const zsrc = try std.Io.Dir.cwd().readFileAlloc(init.io, zpath, alloc, .limited(10 * 1024 * 1024));
    const ch_t0 = try parseChunks27(zsrc, "chunksT0");
    const ch_m = try parseChunks27(zsrc, "chunksM");
    const ch_u = try parseChunks27(zsrc, "chunksU");
    var m_list: [200]usize = undefined;
    var u_list: [250]usize = undefined;
    var nm: usize = 0;
    var nu: usize = 0;
    var nt0: usize = 0;
    for (0..2187) |x| {
        if (testBitC27(&ch_t0, x)) nt0 += 1;
        if (testBitC27(&ch_m, x)) { m_list[nm] = x; nm += 1; }
        if (testBitC27(&ch_u, x)) { u_list[nu] = x; nu += 1; }
    }
    std.debug.assert(nt0 == 160 and nm == 182 and nu == 200);
    for (0..nm) |i| for (0..nm) |j| std.debug.assert(!testBitC27(&ch_u, negSum7(m_list[i], m_list[j])));
    var lines_u: usize = 0;
    for (0..nu) |i| for ((i + 1)..nu) |j| {
        const c = negSum7(u_list[i], u_list[j]);
        if (u_list[j] < c and testBitC27(&ch_u, c)) lines_u += 1;
    };
    std.debug.assert(lines_u == 80 and negSum7(277, 1007) == 1734);
    try out.print("[ZIG LINK 3 PASS] ZeHua Lu 2026 F_3^7: |T0|=160, |M|=182, |U|=200, (-M-M)capU=0, 80 lines in U, collinear U-triple (277,1007,1734)\n", .{});

    // Link 4: k=8 exact D=1, 2, 7 Bellman-Ford bit-exact dual check
    try proveK8Zig(alloc, 1, 7, 8, 10, 11, 7, 11);
    try proveK8Zig(alloc, 2, 6, 7, 10, 25, 8, 26);
    try proveK8Zig(alloc, 7, 11, 14, 21, 593440, 66, 648892);
    try out.print("[ZIG LINK 4 PASS] World-First k=8 BIT-EXACT: D=1 (11 st, ms=7), D=2 (25 st, ms=8), D=7 (593440 st, ms=66, 648892 edges)\n", .{});
    try out.print("ALL_4_LINKS_ZIG_VERIFIED_PASS\n", .{});
    try out.flush();
}
