// Independent Zig 0.17.0 Zero-Float Verifier using NATIVE i256 Exact Integer Arithmetic!
// Verifies all 11 AGL(1, Z_p)-averaged Order-2 Lasserre Sum-of-Squares certificates (p=5..41)
// + all 11 explicit cyclic 3-AP-free lower witnesses + live --tamper negative control.

const std = @import("std");

fn modInv(a_in: usize, p: usize) usize {
    const a: usize = a_in % p;
    var x: usize = 1;
    while (x < p) : (x += 1) {
        if ((a * x) % p == 1) return x;
    }
    unreachable;
}

fn normRes(p: usize, u: []const usize, out: *[4]usize) usize {
    var tmp: [4]usize = undefined;
    for (u, 0..) |x, i| tmp[i] = x % p;
    // insertion sort
    var i: usize = 1;
    while (i < u.len) : (i += 1) {
        const key = tmp[i];
        var j: usize = i;
        while (j > 0 and tmp[j - 1] > key) : (j -= 1) tmp[j] = tmp[j - 1];
        tmp[j] = key;
    }
    var n: usize = 0;
    for (0..u.len) |k| {
        if (n == 0 or tmp[k] != out[n - 1]) {
            out[n] = tmp[k];
            n += 1;
        }
    }
    return n;
}

fn hasCyclic3AP(p: usize, l: []const usize) bool {
    for (l) |a| {
        for (l) |b| {
            if (a != b) {
                const c = (2 * b + p - a) % p;
                for (l) |x| {
                    if (x == c) return true;
                }
            }
        }
    }
    return false;
}

fn packKey(l: []const usize) u64 {
    var key: u64 = @intCast(l.len);
    for (l) |x| {
        key = (key << 8) | @as(u64, @intCast(x));
    }
    return key;
}

fn canonOrbKey(p: usize, inv: []const usize, u: []const usize, out_len: *usize) ?u64 {
    var l_buf: [4]usize = undefined;
    const n = normRes(p, u, &l_buf);
    const l = l_buf[0..n];
    if (hasCyclic3AP(p, l)) return null;
    out_len.* = n;
    if (n == 0) return packKey(&[_]usize{});
    if (n == 1) return packKey(&[_]usize{0});
    if (n == 2) return packKey(&[_]usize{ 0, 1 });

    var best: u64 = std.math.maxInt(u64);
    for (l) |xi| {
        for (l) |xj| {
            if (xi == xj) continue;
            const diff = (xj + p - xi) % p;
            const a = inv[diff];
            const s = (p - (a * xi) % p) % p;
            var img_in: [4]usize = undefined;
            for (l, 0..) |x, idx| img_in[idx] = (a * x + s) % p;
            var img: [4]usize = undefined;
            const m = normRes(p, img_in[0..n], &img);
            const k = packKey(img[0..m]);
            if (k < best) best = k;
        }
    }
    return best;
}

fn verifyWitness(p: usize, w: []const usize) bool {
    var seen: [64]bool = @splat(false);
    for (w) |x| {
        if (x >= p or seen[x]) return false;
        seen[x] = true;
    }
    for (w) |a| {
        var d: usize = 1;
        while (d < p) : (d += 1) {
            if (seen[(a + d) % p] and seen[(a + 2 * d) % p]) return false;
        }
    }
    return true;
}

pub fn main() !void {
    const alloc = std.heap.page_allocator;
    const data = @embedFile("results/cyclic_sos_flat.txt");
    var tok = std.mem.tokenizeAny(u8, data, " \r\n\t");

    const n_certs = try std.fmt.parseInt(usize, tok.next().?, 10);
    var passed: usize = 0;
    var tamper_rejected = false;

    var ci: usize = 0;
    while (ci < n_certs) : (ci += 1) {
        const p = try std.fmt.parseInt(usize, tok.next().?, 10);
        const l2_num = try std.fmt.parseInt(i256, tok.next().?, 10);
        const l2_den = try std.fmt.parseInt(i256, tok.next().?, 10);
        const cap_ub = try std.fmt.parseInt(i256, tok.next().?, 10);
        const w_len = try std.fmt.parseInt(usize, tok.next().?, 10);
        var wit: [64]usize = undefined;
        for (0..w_len) |wi| wit[wi] = try std.fmt.parseInt(usize, tok.next().?, 10);
        const n0 = try std.fmt.parseInt(usize, tok.next().?, 10);
        const n1 = try std.fmt.parseInt(usize, tok.next().?, 10);

        const h = (p - 1) / 2;
        const m = h + 1;
        var c_vec: [64]i256 = undefined;
        for (0..p) |i| c_vec[i] = try std.fmt.parseInt(i256, tok.next().?, 10);

        var blk0 = try alloc.alloc([]i256, n0);
        for (0..n0) |r| {
            blk0[r] = try alloc.alloc(i256, m + 1);
            for (0..(m + 1)) |j| blk0[r][j] = try std.fmt.parseInt(i256, tok.next().?, 10);
        }
        var blk1 = try alloc.alloc([]i256, n1);
        for (0..n1) |r| {
            blk1[r] = try alloc.alloc(i256, m);
            for (0..m) |j| blk1[r][j] = try std.fmt.parseInt(i256, tok.next().?, 10);
        }

        var inv: [64]usize = @splat(0);
        for (1..p) |a| inv[a] = modInv(a, p);

        var rc: [64]i256 = @splat(0);
        for (0..p) |t| {
            var s: i256 = 0;
            for (0..p) |idx| s += c_vec[idx] * c_vec[(idx + t) % p];
            rc[t] = s;
        }

        var acc = std.AutoHashMap(u64, i256).init(alloc);
        var lens = std.AutoHashMap(u64, usize).init(alloc);
        defer acc.deinit();
        defer lens.deinit();

        const pi: i256 = @intCast(p);

        // Constant term
        var g00: i256 = 0;
        for (blk0) |v| g00 += v[0] * v[0];
        if (g00 != 0) {
            const k0 = packKey(&[_]usize{});
            try acc.put(k0, g00);
            try lens.put(k0, 0);
        }

        // Linear terms
        for (0..m) |i| {
            var g0i: i256 = 0;
            for (blk0) |v| g0i += v[0] * v[1 + i];
            const coeff = 2 * pi * g0i;
            if (coeff == 0) continue;
            var u_buf: [2]usize = undefined;
            const u_slice: []const usize = if (i == 0) blk: {
                u_buf[0] = 0;
                break :blk u_buf[0..1];
            } else blk: {
                u_buf[0] = (p - i) % p;
                u_buf[1] = i % p;
                break :blk u_buf[0..2];
            };
            var olen: usize = 0;
            if (canonOrbKey(p, inv[0..p], u_slice, &olen)) |k| {
                const prev = acc.get(k) orelse 0;
                try acc.put(k, prev + coeff);
                try lens.put(k, olen);
            }
        }

        // Quadratic terms
        for (0..m) |i| {
            var pi_buf: [2]usize = undefined;
            const pi_len: usize = if (i == 0) 1 else 2;
            if (i == 0) {
                pi_buf[0] = 0;
            } else {
                pi_buf[0] = (p - i) % p;
                pi_buf[1] = i % p;
            }
            for (0..m) |j| {
                var g0: i256 = 0;
                for (blk0) |v| g0 += v[1 + i] * v[1 + j];
                g0 *= pi;
                var g1: i256 = 0;
                for (blk1) |v| g1 += v[i] * v[j];
                if (g0 == 0 and g1 == 0) continue;

                var pj_buf: [2]usize = undefined;
                const pj_len: usize = if (j == 0) 1 else 2;
                if (j == 0) {
                    pj_buf[0] = 0;
                } else {
                    pj_buf[0] = (p - j) % p;
                    pj_buf[1] = j % p;
                }
                for (0..p) |t| {
                    const coeff = g0 + g1 * rc[t];
                    if (coeff == 0) continue;
                    var u_buf: [4]usize = undefined;
                    for (0..pi_len) |idx| u_buf[idx] = pi_buf[idx];
                    for (0..pj_len) |idx| u_buf[pi_len + idx] = (pj_buf[idx] + t) % p;
                    var olen: usize = 0;
                    if (canonOrbKey(p, inv[0..p], u_buf[0 .. pi_len + pj_len], &olen)) |k| {
                        const prev = acc.get(k) orelse 0;
                        try acc.put(k, prev + coeff);
                        try lens.put(k, olen);
                    }
                }
            }
        }

        const k_empty = packKey(&[_]usize{});
        const k_sing = packKey(&[_]usize{0});
        var c0: i256 = 0;
        var c1: i256 = 0;
        var s_l2: i256 = 0;
        var s_cap: i256 = 0;

        var it = acc.iterator();
        while (it.next()) |kv| {
            const k = kv.key_ptr.*;
            const val = kv.value_ptr.*;
            if (k == k_empty) {
                c0 += val;
            } else if (k == k_sing) {
                c1 += val;
            } else {
                const olen = lens.get(k).?;
                const pos: i256 = if (val > 0) val else 0;
                const abs_v: i256 = if (val < 0) -val else val;
                s_l2 += if (olen <= 2) pos else abs_v;
                s_cap += pos;
            }
        }

        const d_lin = -c1;
        const ok_l2 = (d_lin > 0) and (pi * (c0 + s_l2) * l2_den <= l2_num * d_lin);
        const ok_cap = (d_lin > 0) and (pi * (c0 + s_cap) < (cap_ub + 1) * d_lin);
        const ok_wit = verifyWitness(p, wit[0..w_len]);

        if (p == 37) {
            // Built-in negative tamper control: claiming cap_3(Z_37) <= 9 MUST fail!
            const false_cap = (d_lin > 0) and (pi * (c0 + s_cap) < (9 + 1) * d_lin);
            if (false_cap) {
                std.debug.print("TAMPER CONTROL FAILED: accepted false cap_3(Z_37) <= 9!\n", .{});
                return error.TamperAccepted;
            }
            tamper_rejected = true;
            std.debug.print("[ZIG i256 TAMPER PASS] Correctly rejected false bound cap_3(Z_37) <= 9!\n", .{});
        }

        if (!ok_l2 or !ok_cap or !ok_wit) {
            std.debug.print("ZIG VERIFICATION FAILED at p={d} (l2={}, cap={}, wit={})\n", .{ p, ok_l2, ok_cap, ok_wit });
            return error.VerificationFailed;
        }
        std.debug.print("[ZIG i256 PASS] p={d:2}: cap3>={d:2}, SoS cap3<={d:2}, exact i256 L2 & witness verified!\n", .{ p, w_len, @as(i64, @intCast(cap_ub)) });
        passed += 1;
    }
    if (!tamper_rejected) return error.MissingTamperCheck;
    std.debug.print("[ZIG i256 SUMMARY] Verified {d}/{d} prime cyclic L2 SoS certificates + witnesses + tamper control (native i256, zero floats).\n", .{ passed, n_certs });
}
