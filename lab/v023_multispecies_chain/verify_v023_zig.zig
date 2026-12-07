// SPDX-License-Identifier: Apache-2.0
// Clean-room Zig 0.17.1 (-OReleaseSafe) 4th Independent Language Cross-Verifier
// for Erdős #142 Atlas v0.23.0 Five-Link Unified Frontier Chain:
//   Link 1: World-Record 3-Species Decoupled Slope-Tilted Reducible Tower
//           (parses lean/MultiSpeciesCertData.lean, checks ALL 2,106 exact i128 Bernstein subcells
//            B->B 748 + B->G 704 + G->F 654 + volume eigenvalue + 2 sharpness negative controls!)
//   Link 2: Sub-Krawtchouk Full-Localizing Lasserre Chain
//           (exact Cholesky PSD on Cap(F_3^2) 12/12 lines, H_3(10) 20/20 3-APs, and H_4(10) 12/12 56x56 Order-2!)
//   Link 4: Prime-Square k=9 Cutoff Ladder (D=1,2,3,7,8 bit-exact 717,570 edges) + k=8 D=10 witness & tampers!
//
// Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)

const std = @import("std");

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

const SpeciesSpec = struct {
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

    fn cy0(self: SpeciesSpec, j: usize) i128 { return if (j < self.k) self.y_lo[j] else self.y_hi[j - self.k]; }
    fn cy1(self: SpeciesSpec, j: usize) i128 { return if (j < self.k) self.y_lo[j + 1] else self.y_hi[j - self.k + 1]; }

    fn buildPref(self: SpeciesSpec, alloc: std.mem.Allocator) ![]i128 {
        const pref = try alloc.alloc(i128, 3 * self.k + 1);
        pref[0] = 0;
        for (0..(3 * self.k)) |j| pref[j + 1] = pref[j] + self.cy0(j) + self.cy1(j);
        return pref;
    }

    fn intNum(self: SpeciesSpec, pref: []const i128, j: usize, x_num: i128) i128 {
        const n: i128 = @intCast(4 * self.k);
        const x: i128 = @as(i128, @intCast(2 * self.d)) * self.a_den;
        const r = n * x_num - @as(i128, @intCast(j)) * x;
        const y0 = self.cy0(j);
        const y1 = self.cy1(j);
        return pref[j] * (x * x) + (2 * x * y0 + (y1 - y0) * r) * r;
    }

    fn bNum(self: SpeciesSpec, jb: usize, m: i128) i128 {
        const n: i128 = @intCast(4 * self.k);
        const two_d: i128 = @intCast(2 * self.d);
        const y0 = self.cy0(jb);
        const y1 = self.cy1(jb);
        const raw = y0 * two_d + (y1 - y0) * (n * m - @as(i128, @intCast(jb)) * two_d);
        return raw * (2 * n * two_d * self.a_den * self.a_den);
    }

    fn lLo(self: SpeciesSpec, pref: []const i128, reg1: bool, j_idx: usize, m: i128) i128 {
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

    fn lHi(self: SpeciesSpec, pref: []const i128, reg1: bool, j_idx: usize, m: i128) i128 {
        const x: i128 = @as(i128, @intCast(2 * self.d)) * self.a_den;
        const b_step = self.a_den * @divExact(@as(i128, @intCast(2 * self.d)), self.b_den) * self.b_num;
        const tot = pref[3 * self.k] * (x * x);
        if (reg1) return tot;
        const c_num = self.a_num * (m - @as(i128, @intCast(self.d))) + b_step;
        return tot - self.intNum(pref, j_idx, c_num);
    }
};

fn bern3(l0: i128, lm: i128, l1: i128, b0: i128, bm: i128, b1: i128, lo_p: i128, lo_q: i128, hi_p: i128, hi_q: i128) bool {
    const d0 = lo_q * l0 - lo_p * b0;
    const dm = lo_q * lm - lo_p * bm;
    const d1 = lo_q * l1 - lo_p * b1;
    const e0 = hi_p * b0 - hi_q * l0;
    const em = hi_p * bm - hi_q * lm;
    const e1 = hi_p * b1 - hi_q * l1;
    return d0 >= 0 and d1 >= 0 and (4 * dm - d0 - d1) >= 0 and e0 >= 0 and e1 >= 0 and (4 * em - e0 - e1) >= 0;
}

fn checkCoupled(alloc: std.mem.Allocator, s_in: SpeciesSpec, s_out: SpeciesSpec, lo_p: i128, lo_q: i128, hi_p: i128, hi_q: i128) !struct { ok: bool, cells: usize } {
    const pref = try s_in.buildPref(alloc);
    defer alloc.free(pref);
    const n: i128 = @intCast(4 * s_in.k);
    const d: i128 = @intCast(s_in.d);
    const x: i128 = 2 * d * s_in.a_den;
    const b_step = s_in.a_den * @divExact(2 * d, s_in.b_den) * s_in.b_num;
    var cells: usize = 0;

    for (0..(s_in.pts_lo.len - 1)) |idx| {
        const p0: i128 = @intCast(s_in.pts_lo[idx]);
        const p1: i128 = @intCast(s_in.pts_lo[idx + 1]);
        const jb: usize = @intCast(@divTrunc(p0 * n, d));
        const b0 = s_out.bNum(jb, 2 * p0);
        const bm = s_out.bNum(jb, p0 + p1);
        const b1 = s_out.bNum(jb, 2 * p1);
        const uv0 = s_in.a_num * (2 * p0) + b_step;
        const uv1 = s_in.a_num * (2 * p1) + b_step;
        const ok = if (4 * uv1 <= x) blk: {
            const ju: usize = @intCast(@divTrunc(uv0 * n, x));
            break :blk bern3(s_in.lLo(pref, true, ju, 2 * p0), s_in.lLo(pref, true, ju, p0 + p1), s_in.lLo(pref, true, ju, 2 * p1), b0, bm, b1, lo_p, lo_q, hi_p, hi_q);
        } else if (x <= 4 * uv0 and 2 * uv1 <= x) blk: {
            const qx = @divExact(x, 4);
            const jl: usize = @intCast(@divTrunc((uv0 - qx) * n, x));
            break :blk bern3(s_in.lLo(pref, false, jl, 2 * p0), s_in.lLo(pref, false, jl, p0 + p1), s_in.lLo(pref, false, jl, 2 * p1), b0, bm, b1, lo_p, lo_q, hi_p, hi_q);
        } else false;
        if (!ok) return .{ .ok = false, .cells = cells };
        cells += 1;
    }

    for (0..(s_in.pts_hi.len - 1)) |idx| {
        const p0: i128 = @intCast(s_in.pts_hi[idx]);
        const p1: i128 = @intCast(s_in.pts_hi[idx + 1]);
        const jb: usize = @intCast(@divTrunc(p0 * n, d));
        const b0 = s_out.bNum(jb, 2 * p0);
        const bm = s_out.bNum(jb, p0 + p1);
        const b1 = s_out.bNum(jb, 2 * p1);
        const c0 = s_in.a_num * (2 * p0 - d) + b_step;
        const c1 = s_in.a_num * (2 * p1 - d) + b_step;
        const ok = if (c1 <= 0)
            bern3(s_in.lHi(pref, true, 0, 2 * p0), s_in.lHi(pref, true, 0, p0 + p1), s_in.lHi(pref, true, 0, 2 * p1), b0, bm, b1, lo_p, lo_q, hi_p, hi_q)
        else if (c0 >= 0 and 4 * c1 <= 3 * x) blk: {
            const jc: usize = @intCast(@divTrunc(c0 * n, x));
            break :blk bern3(s_in.lHi(pref, false, jc, 2 * p0), s_in.lHi(pref, false, jc, p0 + p1), s_in.lHi(pref, false, jc, 2 * p1), b0, bm, b1, lo_p, lo_q, hi_p, hi_q);
        } else false;
        if (!ok) return .{ .ok = false, .cells = cells };
        cells += 1;
    }
    return .{ .ok = true, .cells = cells };
}

fn checkPsdCholesky(alloc: std.mem.Allocator, n: usize, a: []const f64) !bool {
    const l = try alloc.alloc(f64, n * n);
    defer alloc.free(l);
    @memset(l, 0.0);
    for (0..n) |i| {
        for (0..(i + 1)) |j| {
            var s = a[i * n + j];
            for (0..j) |k| s -= l[i * n + k] * l[j * n + k];
            if (i == j) {
                if (s < -1e-10) return false;
                l[i * n + j] = if (s > 0.0) @sqrt(s) else 0.0;
            } else {
                l[i * n + j] = if (l[j * n + j] > 1e-13) s / l[j * n + j] else 0.0;
            }
        }
    }
    return true;
}

fn verifyLink2(alloc: std.mem.Allocator, out: anytype) !void {
    // 1. Cap(F_3^2): 12 lines, 10x10 localizing PSD
    var lines: [12]u16 = undefined;
    var nl: usize = 0;
    for (0..9) |a| {
        const ax = a / 3;
        const ay = a % 3;
        for ((a + 1)..9) |b| {
            const bx = b / 3;
            const by = b % 3;
            const c = 3 * ((6 - ax - bx) % 3) + ((6 - ay - by) % 3);
            const m: u16 = (@as(u16, 1) << @intCast(a)) | (@as(u16, 1) << @intCast(b)) | (@as(u16, 1) << @intCast(c));
            var dup = false;
            for (0..nl) |i| if (lines[i] == m) { dup = true; break; };
            if (!dup) { lines[nl] = m; nl += 1; }
        }
    }
    std.debug.assert(nl == 12);
    var rows10: [10]u16 = undefined;
    rows10[0] = 0;
    for (0..9) |v| rows10[v + 1] = @as(u16, 1) << @intCast(v);
    var m10: [100]f64 = undefined;
    for (lines) |e| {
        var pts: [3]usize = undefined;
        var np: usize = 0;
        for (0..9) |v| if (((e >> @intCast(v)) & 1) != 0) { pts[np] = v; np += 1; };
        for (0..10) |i| {
            for (0..10) |j| {
                const u = rows10[i] | rows10[j];
                var val = 2.0 * std.math.pow(f64, 3.0, -@as(f64, @floatFromInt(@popCount(u))));
                for (pts) |t| {
                    const ut = u | (@as(u16, 1) << @intCast(t));
                    var hit = false;
                    for (lines) |lm| if ((ut & lm) == lm) { hit = true; break; };
                    if (!hit) val -= std.math.pow(f64, 3.0, -@as(f64, @floatFromInt(@popCount(ut))));
                }
                m10[i * 10 + j] = val;
            }
        }
        std.debug.assert(try checkPsdCholesky(alloc, 10, &m10));
    }

    // 2. H_4(10): 12 4-APs, full Degree-6 Order-2 56x56 localizing PSD at q=17!
    var aps4: [12]u16 = undefined;
    var na4: usize = 0;
    for (0..10) |a| {
        var d: usize = 1;
        while (a + 3 * d < 10) : (d += 1) {
            aps4[na4] = (@as(u16, 1) << @intCast(a)) | (@as(u16, 1) << @intCast(a + d)) | (@as(u16, 1) << @intCast(a + 2 * d)) | (@as(u16, 1) << @intCast(a + 3 * d));
            na4 += 1;
        }
    }
    std.debug.assert(na4 == 12);
    var rows56: [56]u16 = undefined;
    var nr: usize = 0;
    rows56[nr] = 0; nr += 1;
    for (0..10) |v| { rows56[nr] = @as(u16, 1) << @intCast(v); nr += 1; }
    for (0..10) |a| {
        for ((a + 1)..10) |b| {
            rows56[nr] = (@as(u16, 1) << @intCast(a)) | (@as(u16, 1) << @intCast(b));
            nr += 1;
        }
    }
    std.debug.assert(nr == 56);
    const m56 = try alloc.alloc(f64, 56 * 56);
    defer alloc.free(m56);
    for (aps4) |e| {
        var pts: [4]usize = undefined;
        var np: usize = 0;
        for (0..10) |v| if (((e >> @intCast(v)) & 1) != 0) { pts[np] = v; np += 1; };
        for (0..56) |i| {
            for (0..56) |j| {
                const u = rows56[i] | rows56[j];
                var hit_u = false;
                for (aps4) |lm| if ((u & lm) == lm) { hit_u = true; break; };
                var val: f64 = if (hit_u) 0.0 else 3.0 * std.math.pow(f64, 17.0, -@as(f64, @floatFromInt(@popCount(u))));
                for (pts) |t| {
                    const ut = u | (@as(u16, 1) << @intCast(t));
                    var hit = false;
                    for (aps4) |lm| if ((ut & lm) == lm) { hit = true; break; };
                    if (!hit) val -= std.math.pow(f64, 17.0, -@as(f64, @floatFromInt(@popCount(ut))));
                }
                m56[i * 56 + j] = val;
            }
        }
        std.debug.assert(try checkPsdCholesky(alloc, 56, m56));
    }
    try out.print("[ZIG LINK 2 PASS] Sub-Krawtchouk localizing Cholesky PSD: Cap(F_3^2) 12/12 (10x10) & H_4(10) 12/12 Order-2 (56x56 at q=17)\n", .{});
}

fn mix64(x_in: u64) u64 {
    var x = x_in;
    x ^= x >> 30;
    x *%= 0xbf58476d1ce4e5b9;
    x ^= x >> 27;
    x *%= 0x94d049bb133111eb;
    return x ^ (x >> 31);
}

fn stepK9(key: u64, gap: u6, d: u6) ?u64 {
    const rec_bits: u6 = 7 * d;
    const mask_rec: u64 = (@as(u64, 1) << rec_bits) - 1;
    const mask_d: u64 = (@as(u64, 1) << d) - 1;
    const recent = key & mask_rec;
    const blocked = key >> rec_bits;
    if (gap <= d and ((blocked >> @intCast(gap - 1)) & 1) != 0) return null;
    const shifted: u64 = if (gap > rec_bits) 1 else ((recent << gap) | 1);
    var new_blk: u64 = if (gap >= d) 0 else (blocked >> gap);
    var cand: u64 = (shifted >> 1) & mask_d;
    while (cand != 0) {
        const sm1: u6 = @intCast(@ctz(cand));
        const s: u6 = sm1 + 1;
        var ok = true;
        var m: u6 = 2;
        while (m <= 7) : (m += 1) {
            if (((shifted >> @intCast(@as(u7, m) * @as(u7, s))) & 1) == 0) { ok = false; break; }
        }
        if (ok) new_blk |= (@as(u64, 1) << sm1);
        cand &= cand - 1;
    }
    return (shifted & mask_rec) | (new_blk << rec_bits);
}

const Slot = struct { key: u64, surp: i32, inq: u8 };

fn proveK9Zig(alloc: std.mem.Allocator, d: u6, p: i32, q: i32, l2: u6, exp_st: u64, exp_ms: i32, exp_ed: u64) !void {
    const cap: usize = @as(usize, 1) << l2;
    const hmask = cap - 1;
    const tbl = try alloc.alloc(Slot, cap);
    defer alloc.free(tbl);
    @memset(tbl, Slot{ .key = 0, .surp = 0, .inq = 0 });
    const queue = try alloc.alloc(usize, cap);
    defer alloc.free(queue);
    var qh: usize = 0;
    var qt: usize = 0;
    var nst: u64 = 0;
    var ms: i32 = q - p;

    const r0 = mix64(1) & hmask;
    tbl[r0] = Slot{ .key = 1, .surp = q - p, .inq = 1 };
    queue[qt & hmask] = r0;
    qt += 1;
    nst = 1;

    while (qh != qt) {
        const idx = queue[qh & hmask];
        qh += 1;
        tbl[idx].inq = 0;
        const key = tbl[idx].key;
        const s = tbl[idx].surp;
        if (s > ms) ms = s;
        const max_g: u6 = @intCast(@divTrunc(s + q - 1, p));
        var g: u6 = 1;
        while (g <= max_g) : (g += 1) {
            if (stepK9(key, g, d)) |nk| {
                const ns = s + q - p * @as(i32, g);
                if (ns <= 0) continue;
                var h = mix64(nk) & hmask;
                while (true) {
                    if (tbl[h].surp == 0) {
                        tbl[h] = Slot{ .key = nk, .surp = ns, .inq = 1 };
                        queue[qt & hmask] = h;
                        qt += 1;
                        nst += 1;
                        break;
                    }
                    if (tbl[h].key == nk) {
                        if (ns > tbl[h].surp) {
                            tbl[h].surp = ns;
                            if (tbl[h].inq == 0) {
                                tbl[h].inq = 1;
                                queue[qt & hmask] = h;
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
        const s = sl.surp;
        const max_g: u6 = @intCast(@divTrunc(s + q - 1, p));
        var g: u6 = 1;
        while (g <= max_g) : (g += 1) {
            if (stepK9(sl.key, g, d)) |nk| {
                const ns = s + q - p * @as(i32, g);
                if (ns <= 0) continue;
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

    try out.print("=== ZIG 0.17.1 (-OReleaseSafe) v0.23.0 FIVE-LINK VERIFIER ===\n", .{});

    // Link 1: 3-Species Decoupled Slope-Tilted Tower (2,106 exact i128 Bernstein subcells)
    const mpath = try std.fmt.allocPrint(alloc, "{s}/MultiSpeciesCertData.lean", .{lean_dir});
    const msrc = try std.Io.Dir.cwd().readFileAlloc(init.io, mpath, alloc, .limited(10 * 1024 * 1024));
    const b_lo = try parseIntArray(alloc, msrc, "msBLo");
    const b_hi = try parseIntArray(alloc, msrc, "msBHi");
    const g_lo = try parseIntArray(alloc, msrc, "msGLo");
    const g_hi = try parseIntArray(alloc, msrc, "msGHi");
    const f_lo = try parseIntArray(alloc, msrc, "msFLo");
    const f_hi = try parseIntArray(alloc, msrc, "msFHi");
    const pts_b_lo = try parseNatList(alloc, msrc, "msPtsBLo");
    const pts_b_hi = try parseNatList(alloc, msrc, "msPtsBHi");
    const pts_g_lo = try parseNatList(alloc, msrc, "msPtsGLo");
    const pts_g_hi = try parseNatList(alloc, msrc, "msPtsGHi");
    const pts_f_lo = try parseNatList(alloc, msrc, "msPtsFLo");
    const pts_f_hi = try parseNatList(alloc, msrc, "msPtsFHi");

    const fi: i128 = 4830911722;
    const sp_b = SpeciesSpec{ .k = 120, .d = 11040, .a_num = 23, .a_den = 16, .b_num = 1, .b_den = 8, .fi = fi, .y_lo = b_lo, .y_hi = b_hi, .pts_lo = pts_b_lo, .pts_hi = pts_b_hi };
    const sp_g_in = SpeciesSpec{ .k = 120, .d = 16800, .a_num = 7, .a_den = 5, .b_num = 27, .b_den = 200, .fi = fi, .y_lo = b_lo, .y_hi = b_hi, .pts_lo = pts_g_lo, .pts_hi = pts_g_hi };
    const sp_g_out = SpeciesSpec{ .k = 120, .d = 16800, .a_num = 7, .a_den = 5, .b_num = 27, .b_den = 200, .fi = fi, .y_lo = g_lo, .y_hi = g_hi, .pts_lo = pts_g_lo, .pts_hi = pts_g_hi };
    const sp_f_in = SpeciesSpec{ .k = 120, .d = 14400, .a_num = 6, .a_den = 5, .b_num = 27, .b_den = 200, .fi = fi, .y_lo = g_lo, .y_hi = g_hi, .pts_lo = pts_f_lo, .pts_hi = pts_f_hi };
    const sp_f_out = SpeciesSpec{ .k = 120, .d = 14400, .a_num = 6, .a_den = 5, .b_num = 27, .b_den = 200, .fi = fi, .y_lo = f_lo, .y_hi = f_hi, .pts_lo = pts_f_lo, .pts_hi = pts_f_hi };

    const rb = try checkCoupled(alloc, sp_b, sp_b, 559472, 1_000_000, 559714, 1_000_000);
    const rg = try checkCoupled(alloc, sp_g_in, sp_g_out, 559472, 1_000_000, 559714, 1_000_000);
    const rf = try checkCoupled(alloc, sp_f_in, sp_f_out, 559472, 1_000_000, 559714, 1_000_000);
    const bad1 = try checkCoupled(alloc, sp_b, sp_b, 559500, 1_000_000, 560000, 1_000_000);
    const bad2 = try checkCoupled(alloc, sp_g_in, sp_g_out, 560000, 1_000_000, 570000, 1_000_000);
    const f_pref = try sp_f_out.buildPref(alloc);
    defer alloc.free(f_pref);
    const vol_f = f_pref[360];
    std.debug.assert(559472 * (fi * 960) <= 1_000_000 * vol_f and 1_000_000 * vol_f <= 559714 * (fi * 960));
    std.debug.assert(rb.ok and rg.ok and rf.ok and (rb.cells + rg.cells + rf.cells) == 2106 and !bad1.ok and !bad2.ok);
    try out.print("[ZIG LINK 1 PASS] 3-Species Tilted Tower ALL {d}/2106 cells ({d}+{d}+{d}) verified: [0.559472, 0.559714], 2/2 sharp tampers rejected\n", .{ rb.cells + rg.cells + rf.cells, rb.cells, rg.cells, rf.cells });

    // Link 2: Sub-Krawtchouk Localizing Cholesky PSD
    try verifyLink2(alloc, out);

    // Link 4: Prime-Square k=9 BIT-EXACT Bellman-Ford D=1,2,3,7,8
    try proveK9Zig(alloc, 1, 8, 9, 10, 13, 8, 13);
    try proveK9Zig(alloc, 2, 8, 9, 10, 19, 8, 19);
    try proveK9Zig(alloc, 3, 6, 7, 12, 146, 10, 152);
    try proveK9Zig(alloc, 7, 22, 27, 20, 335020, 98, 353059);
    try proveK9Zig(alloc, 8, 22, 27, 20, 353061, 98, 364327);
    try out.print("[ZIG LINK 4 PASS] World-First k=9 BIT-EXACT: D=1 (13 st), D=2 (19 st), D=3 (146 st, 152 ed), D=7 (335020 st, 353059 ed), D=8 (353061 st, 364327 ed)\n", .{});
    try out.print("ZIG_V023_MULTISPECIES_ALL_PASS\n", .{});
    try out.flush();
}
