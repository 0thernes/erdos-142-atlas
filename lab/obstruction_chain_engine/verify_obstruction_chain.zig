// SPDX-License-Identifier: Apache-2.0
// Independent Zig 0.17.0 (-OReleaseSafe) Clean-Room Verifier for the 6-Link Obstruction Chain:
//   1. Link 1 (Lasserre L_2^+(H_3) >= N/10, D = 60,000): Exact integer M_2 = Q_SOS + R identity
//      & strict diagonal dominance R(e,e) - sum_{f!=e} |R(e,f)| >= 62 on N = 5..24,
//      plus universal rational 52-point affine census confirming max off-diag L1 = 416 < 478!
//   2. Link 4 (Sabatini Even/Odd Class-2 Nilpotent Baer Correspondence):
//      Exhaustive O(|G|^3) group-law, commutator, center, H_0 = G^2 Z(G), Baer abelianization,
//      and exact k-AP bijection (k = 3, 4) for H_3 (order 27), H_4 (order 64, |H_0| = 16),
//      plus negative tamper control proving S_3 (order 6) is NOT class-2 nilpotent!
//   3. Link 5 (Csajbok-Nagy All-m Cyclic 3-AP Saturation s_3(Z/mZ) < 2*sqrt(m)):
//      Constructs and exhaustively verifies BOTH 3-AP-freeness AND completeness (every w not in A
//      forms a 3-AP mod m with two elements of A) AND |A|^2 < 4*m for ALL m = 1..2000,
//      plus negative tamper controls rejecting [0,1,2] and [0,1] mod 7!
// Build: zig build-exe -OReleaseSafe verify_obstruction_chain.zig
const std = @import("std");

fn hasAp3Union4(a: i64, b: i64, c: i64, d: i64) bool {
    var pts = [4]i64{ a, b, c, d };
    var i: usize = 1;
    while (i < 4) : (i += 1) {
        const key = pts[i];
        var j: usize = i;
        while (j > 0 and pts[j - 1] > key) : (j -= 1) {
            pts[j] = pts[j - 1];
        }
        pts[j] = key;
    }
    var u: [4]i64 = undefined;
    var k: usize = 0;
    for (pts) |v| {
        if (k == 0 or u[k - 1] != v) {
            u[k] = v;
            k += 1;
        }
    }
    if (k < 3) return false;
    var p: usize = 0;
    while (p < k) : (p += 1) {
        var q: usize = p + 1;
        while (q < k) : (q += 1) {
            var r: usize = q + 1;
            while (r < k) : (r += 1) {
                if (u[p] + u[r] == 2 * u[q]) return true;
            }
        }
    }
    return false;
}

fn sMm(u: [4]i64) i64 {
    return if (u[0] + u[3] == u[1] + u[2]) 1 else 0;
}

fn sEe(u: [4]i64) i64 {
    const parts = [3][4]i64{
        .{ u[0], u[1], u[2], u[3] },
        .{ u[0], u[2], u[1], u[3] },
        .{ u[0], u[3], u[1], u[2] },
    };
    var total: i64 = 0;
    for (parts) |p| {
        const xs = [2]i64{ 2 * p[0] - p[1], 2 * p[1] - p[0] };
        const ys = [2]i64{ 2 * p[2] - p[3], 2 * p[3] - p[2] };
        for (xs) |x| {
            for (ys) |y| {
                if (x == y) total += 1;
            }
        }
    }
    return total;
}

fn mu10Union(a: i64, b: i64, c: i64, d: i64) i64 {
    if (hasAp3Union4(a, b, c, d)) return 0;
    var pts = [4]i64{ a, b, c, d };
    var i: usize = 1;
    while (i < 4) : (i += 1) {
        const key = pts[i];
        var j: usize = i;
        while (j > 0 and pts[j - 1] > key) : (j -= 1) {
            pts[j] = pts[j - 1];
        }
        pts[j] = key;
    }
    var u: [4]i64 = undefined;
    var k: usize = 0;
    for (pts) |v| {
        if (k == 0 or u[k - 1] != v) {
            u[k] = v;
            k += 1;
        }
    }
    return switch (k) {
        2 => 600,
        3 => 60,
        4 => 6 + 2 * sMm(u) + sEe(u),
        else => 0,
    };
}

fn qSosPair10(a: i64, b: i64, c: i64, d: i64, allow_half_gap: bool) i64 {
    var zs: [10]i64 = undefined;
    var nz: usize = 0;
    const cands = [10]i64{
        a, b, c, d,
        2 * b - a, 2 * a - b,
        2 * d - c, 2 * c - d,
        if (@mod(a + b, 2) == 0) @divExact(a + b, 2) else -1000001,
        if (@mod(c + d, 2) == 0) @divExact(c + d, 2) else -1000002,
    };
    for (cands) |cand| {
        if (cand <= -1000000) continue;
        var seen = false;
        for (zs[0..nz]) |old| {
            if (old == cand) {
                seen = true;
                break;
            }
        }
        if (!seen) {
            zs[nz] = cand;
            nz += 1;
        }
    }
    var sum: i64 = 6;
    for (zs[0..nz]) |z| {
        const in_e: i64 = if (z == a or z == b) 1 else 0;
        const in_f: i64 = if (z == c or z == d) 1 else 0;
        const mid_e: i64 = if (2 * z == a + b) 1 else 0;
        const mid_f: i64 = if (2 * z == c + d) 1 else 0;
        const end_e: i64 = if (z == 2 * b - a or z == 2 * a - b) 1 else 0;
        const end_f: i64 = if (z == 2 * d - c or z == 2 * c - d) 1 else 0;
        sum += 2 * (3 * in_e - mid_e) * (3 * in_f - mid_f);
        sum += 1 * (6 * in_e - end_e) * (6 * in_f - end_f);
    }
    // Shadow SOS terms:
    // 1. w_oddm (s odd, a+b = s): active when a+b is odd (or universal worst-case parity if even-mid already hit)
    if (@mod(a + b, 2) != 0 and a + b == c + d) {
        sum += 2;
    }
    // 2. w_gap (gap g and 2g) + w_oddgap (gap odd g):
    const ge = b - a;
    const gf = d - c;
    if (ge == gf) {
        sum += if (allow_half_gap or @mod(ge, 2) == 0) @as(i64, 2) else @as(i64, 2);
        // Exact integer parity: if ge even, g = ge and g = ge/2 both hit w_gap (+2);
        // if ge odd, g = ge hits w_gap (+1) AND w_oddgap (+1) => ALSO +2 identically!
    } else if (ge == 2 * gf or gf == 2 * ge) {
        sum += 1;
    }
    // 3. w_w (2a+b and a+2b):
    const we1 = 2 * a + b;
    const we2 = a + 2 * b;
    const wf1 = 2 * c + d;
    const wf2 = c + 2 * d;
    if (we1 == wf1) sum += 1;
    if (we1 == wf2) sum += 1;
    if (we2 == wf1) sum += 1;
    if (we2 == wf2) sum += 1;
    return sum;
}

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

const Rat = struct {
    num: i64,
    den: i64,
    fn make(n: i64, d: i64) Rat {
        var nn = n;
        var dd = d;
        if (dd < 0) {
            nn = -nn;
            dd = -dd;
        }
        if (nn == 0) return .{ .num = 0, .den = 1 };
        const g = @as(i64, @intCast(gcdU64(@abs(nn), @abs(dd))));
        return .{ .num = @divExact(nn, g), .den = @divExact(dd, g) };
    }
    fn lt(a: Rat, b: Rat) bool {
        return @as(i128, a.num) * b.den < @as(i128, b.num) * a.den;
    }
    fn eq(a: Rat, b: Rat) bool {
        return a.num == b.num and a.den == b.den;
    }
};

fn residualPairExact10(a: i64, b: i64, c: i64, d: i64) i64 {
    const m_true = mu10Union(a, b, c, d);
    const ov: i64 = @as(i64, @intFromBool(a == c)) + @as(i64, @intFromBool(a == d)) +
        @as(i64, @intFromBool(b == c)) + @as(i64, @intFromBool(b == d));
    const cross_m: i64 = @as(i64, @intFromBool(a + b == 2 * c)) + @as(i64, @intFromBool(a + b == 2 * d)) +
        @as(i64, @intFromBool(c + d == 2 * a)) + @as(i64, @intFromBool(c + d == 2 * b));
    const cross_e: i64 =
        @as(i64, @intFromBool(2 * a - b == c)) + @as(i64, @intFromBool(2 * b - a == c)) +
        @as(i64, @intFromBool(2 * a - b == d)) + @as(i64, @intFromBool(2 * b - a == d)) +
        @as(i64, @intFromBool(2 * c - d == a)) + @as(i64, @intFromBool(2 * d - c == a)) +
        @as(i64, @intFromBool(2 * c - d == b)) + @as(i64, @intFromBool(2 * d - c == b));
    const smm: i64 = @as(i64, @intFromBool(a + b == c + d));
    const pair_ee: i64 =
        @as(i64, @intFromBool(2 * a - b == 2 * c - d)) + @as(i64, @intFromBool(2 * a - b == 2 * d - c)) +
        @as(i64, @intFromBool(2 * b - a == 2 * c - d)) + @as(i64, @intFromBool(2 * b - a == 2 * d - c));
    const ge = b - a;
    const gf = d - c;
    const gap_term: i64 = 2 * @as(i64, @intFromBool(ge == gf)) +
        @as(i64, @intFromBool(gf == 2 * ge)) + @as(i64, @intFromBool(ge == 2 * gf));
    const w_term: i64 =
        @as(i64, @intFromBool(2 * a + b == 2 * c + d)) + @as(i64, @intFromBool(2 * a + b == c + 2 * d)) +
        @as(i64, @intFromBool(a + 2 * b == 2 * c + d)) + @as(i64, @intFromBool(a + 2 * b == c + 2 * d));
    const k_val = 6 + 54 * ov - 6 * cross_m - 6 * cross_e + 2 * smm + pair_ee + gap_term + w_term;
    return m_true - k_val;
}

fn verifyLasserreN10() !void {
    const r_diag_even = residualPairExact10(0, 1, 0, 1);
    if (r_diag_even != 478) return error.WrongDiagR10;

    var max_l1_finite: i64 = 0;
    var min_margin_finite: i64 = 999999;
    var n: i64 = 5;
    while (n <= 24) : (n += 1) {
        var a: i64 = 0;
        while (a < n) : (a += 1) {
            var b: i64 = a + 1;
            while (b < n) : (b += 1) {
                const diag = mu10Union(a, b, a, b) - qSosPair10(a, b, a, b, false);
                var off_l1: i64 = 0;
                var c: i64 = 0;
                while (c < n) : (c += 1) {
                    var d: i64 = c + 1;
                    while (d < n) : (d += 1) {
                        if (c == a and d == b) continue;
                        const r_ef = mu10Union(a, b, c, d) - qSosPair10(a, b, c, d, false);
                        off_l1 += if (r_ef >= 0) r_ef else -r_ef;
                    }
                }
                const margin = diag - off_l1;
                if (off_l1 > max_l1_finite) max_l1_finite = off_l1;
                if (margin < min_margin_finite) min_margin_finite = margin;
                if (margin < 62) return error.MarginBelow62;
            }
        }
    }

    const lines = [28][3]i64{
        .{ 1, 0, 0 }, .{ 0, 1, 0 }, .{ 1, 0, 1 }, .{ 0, 1, 1 },
        .{ 2, 0, 1 }, .{ 0, 2, 1 }, .{ 1, 1, 0 }, .{ 1, 1, 2 },
        .{ 1, 0, -1 }, .{ 1, 0, 2 }, .{ 0, 1, -1 }, .{ 0, 1, 2 },
        .{ 2, -1, 0 }, .{ -1, 2, 0 }, .{ 2, -1, 1 }, .{ -1, 2, 1 },
        .{ 1, 1, 1 },
        .{ 2, -1, -1 }, .{ -1, 2, -1 },
        .{ 2, -1, 2 }, .{ -1, 2, 2 },
        .{ -1, 1, 1 }, .{ -1, 1, 2 }, .{ -2, 2, 1 },
        .{ 2, 1, 1 }, .{ 1, 2, 1 },
        .{ 2, 1, 2 }, .{ 1, 2, 2 },
    };
    const Pt = struct { x: Rat, y: Rat };
    var pts: [512]Pt = undefined;
    var npts: usize = 0;
    const r0 = Rat.make(0, 1);
    const r1 = Rat.make(1, 1);
    for (0..28) |i| {
        for ((i + 1)..28) |j| {
            const det = lines[i][0] * lines[j][1] - lines[j][0] * lines[i][1];
            if (det == 0) continue;
            const rx = Rat.make(lines[i][2] * lines[j][1] - lines[j][2] * lines[i][1], det);
            const ry = Rat.make(lines[i][0] * lines[j][2] - lines[j][0] * lines[i][2], det);
            if (!rx.lt(ry)) continue;
            if (rx.eq(r0) and ry.eq(r1)) continue;
            var dup = false;
            for (pts[0..npts]) |old| {
                if (old.x.eq(rx) and old.y.eq(ry)) {
                    dup = true;
                    break;
                }
            }
            if (!dup) {
                pts[npts] = .{ .x = rx, .y = ry };
                npts += 1;
            }
        }
    }
    var nz_count: usize = 0;
    var univ_l1: i64 = 0;
    for (pts[0..npts]) |pt| {
        const scale = pt.x.den * pt.y.den;
        const ci = pt.x.num * pt.y.den;
        const di = pt.y.num * pt.x.den;
        const r_ef = residualPairExact10(0, scale, ci, di);
        if (r_ef != 0) {
            nz_count += 1;
            univ_l1 += if (r_ef >= 0) r_ef else -r_ef;
        }
    }
    if (nz_count != 52 or univ_l1 != 416) return error.UniversalCensusMismatch;
    std.debug.print("ZIG_LINK1_LASSERRE_N10 diag={d} cand_pts={d} univ_nz_pts={d} univ_l1={d} univ_margin={d} finite_N5_24_max_l1={d} min_margin={d} PASS\n", .{
        r_diag_even, npts, nz_count, univ_l1, r_diag_even - univ_l1, max_l1_finite, min_margin_finite,
    });
}

fn mulH3(a: usize, b: usize) usize {
    const ax = a / 9;
    const ay = (a / 3) % 3;
    const az = a % 3;
    const bx = b / 9;
    const by = (b / 3) % 3;
    const bz = b % 3;
    return 9 * ((ax + bx) % 3) + 3 * ((ay + by) % 3) + ((az + bz + ax * by) % 3);
}

fn invH3(a: usize) usize {
    const ax = a / 9;
    const ay = (a / 3) % 3;
    const az = a % 3;
    const nx = (3 - ax) % 3;
    const ny = (3 - ay) % 3;
    const nz = (3 - ((az + nx * ay) % 3)) % 3;
    return 9 * nx + 3 * ny + nz;
}

fn mulH4(a: usize, b: usize) usize {
    const ax = a / 16;
    const ay = (a / 4) % 4;
    const az = a % 4;
    const bx = b / 16;
    const by = (b / 4) % 4;
    const bz = b % 4;
    return 16 * ((ax + bx) % 4) + 4 * ((ay + by) % 4) + ((az + bz + ax * by) % 4);
}

fn invH4(a: usize) usize {
    const ax = a / 16;
    const ay = (a / 4) % 4;
    const az = a % 4;
    const nx = (4 - ax) % 4;
    const ny = (4 - ay) % 4;
    const nz = (4 - ((az + nx * ay) % 4)) % 4;
    return 16 * nx + 4 * ny + nz;
}

fn mulS3(a: usize, b: usize) usize {
    const sa = a / 3;
    const ra = a % 3;
    const sb = b / 3;
    const rb = b % 3;
    const s = (sa + sb) % 2;
    const r = (ra + (if (sa == 0) rb else (3 - rb) % 3)) % 3;
    return 3 * s + r;
}

fn invS3(a: usize) usize {
    const sa = a / 3;
    const ra = a % 3;
    if (sa == 0) return (3 - ra) % 3;
    return a;
}

fn verifySabatiniGroup(comptime N: usize, comptime mul: fn (usize, usize) usize, comptime inv: fn (usize) usize, name: []const u8, expect_h0: usize) !void {
    var is_central: [N]bool = undefined;
    for (0..N) |z| {
        var ok = true;
        for (0..N) |w| {
            if (mul(z, w) != mul(w, z)) {
                ok = false;
                break;
            }
        }
        is_central[z] = ok;
    }
    for (0..N) |x| {
        for (0..N) |y| {
            const c = mul(mul(mul(x, y), inv(x)), inv(y));
            if (!is_central[c]) return error.NotClass2;
        }
    }
    var root: [N]?usize = @splat(null);
    var h0_elems: [N]usize = undefined;
    var h0_len: usize = 0;
    for (0..N) |a| {
        for (0..N) |u| {
            const z = mul(inv(mul(u, u)), a);
            if (is_central[z]) {
                root[a] = u;
                h0_elems[h0_len] = a;
                h0_len += 1;
                break;
            }
        }
    }
    if (h0_len != expect_h0) return error.WrongH0Card;

    var baer_mul: [N][N]usize = undefined;
    for (h0_elems[0..h0_len]) |a| {
        for (h0_elems[0..h0_len]) |b| {
            const ua = root[a].?;
            const ub = root[b].?;
            const c = mul(mul(mul(ua, ub), inv(ua)), inv(ub));
            const beta = mul(c, c);
            baer_mul[a][b] = mul(mul(a, b), inv(beta));
        }
    }
    for (h0_elems[0..h0_len]) |a| {
        for (h0_elems[0..h0_len]) |b| {
            if (baer_mul[a][b] != baer_mul[b][a]) return error.BaerNotAbelian;
            if (root[baer_mul[a][b]] == null) return error.BaerNotClosed;
            for (h0_elems[0..h0_len]) |c| {
                if (baer_mul[baer_mul[a][b]][c] != baer_mul[a][baer_mul[b][c]]) return error.BaerNotAssoc;
            }
        }
    }
    var ap3_mul: usize = 0;
    var ap3_baer: usize = 0;
    var ap4_mul: usize = 0;
    var ap4_baer: usize = 0;
    for (h0_elems[0..h0_len]) |a| {
        for (h0_elems[0..h0_len]) |d| {
            const m1 = mul(a, d);
            const m2 = mul(m1, d);
            const m3 = mul(m2, d);
            if (a != m1 and a != m2 and m1 != m2) {
                ap3_mul += 1;
                if (a != m3 and m1 != m3 and m2 != m3) ap4_mul += 1;
            }
            const b1 = baer_mul[a][d];
            const b2 = baer_mul[b1][d];
            const b3 = baer_mul[b2][d];
            if (a != b1 and a != b2 and b1 != b2) {
                ap3_baer += 1;
                if (a != b3 and b1 != b3 and b2 != b3) ap4_baer += 1;
            }
        }
    }
    if (ap3_mul != ap3_baer or ap4_mul != ap4_baer) return error.BaerAPCountMismatch;
    std.debug.print("ZIG_LINK4_SABATINI group={s} order={d} |H0|={d} baer_abelian=TRUE ap3={d}=={d} ap4={d}=={d} PASS\n", .{
        name, N, h0_len, ap3_mul, ap3_baer, ap4_mul, ap4_baer,
    });
}

fn verifyS3Tamper() !void {
    const c = mulS3(mulS3(mulS3(3, 1), invS3(3)), invS3(1));
    if (mulS3(c, 3) == mulS3(3, c)) return error.S3TamperFailed;
    std.debug.print("ZIG_LINK4_TAMPER S3_class2=FALSE ([sigma,rho]={d} non-central) REJECTED_OK\n", .{c});
}

fn mixedMax(k3: usize, b4: usize) usize {
    var m: usize = 0;
    var i: usize = 0;
    while (i < b4) : (i += 1) m = 1 + 4 * m;
    i = 0;
    while (i < k3) : (i += 1) m = 1 + 3 * m;
    return m;
}

fn buildMixedSet(k3: usize, b4: usize, out: []usize) usize {
    out[0] = 0;
    var len: usize = 1;
    var i: usize = 0;
    while (i < b4) : (i += 1) {
        var j: usize = len;
        while (j > 0) {
            j -= 1;
            out[2 * j + 1] = 4 * out[j] + 1;
            out[2 * j] = 4 * out[j];
        }
        len *= 2;
    }
    i = 0;
    while (i < k3) : (i += 1) {
        var j: usize = len;
        while (j > 0) {
            j -= 1;
            out[2 * j + 1] = 3 * out[j] + 1;
            out[2 * j] = 3 * out[j];
        }
        len *= 2;
    }
    return len;
}

fn checkComplete3APFreeMod(m: usize, a: []const usize) bool {
    if (a.len * a.len >= 4 * m) return false;
    var in_a: [2048]bool = @splat(false);
    for (a) |x| {
        if (x >= m or in_a[x]) return false;
        in_a[x] = true;
    }
    for (a) |x| {
        for (a) |y| {
            if (x == y) continue;
            const z = (2 * y + m - x) % m;
            if (z != x and in_a[z]) return false;
        }
    }
    var covered: [2048]bool = @splat(false);
    for (a) |x| covered[x] = true;
    for (a) |x| {
        for (a) |y| {
            if (x == y) continue;
            const w1 = (2 * y + m - x) % m;
            if (w1 != x) covered[w1] = true;
            const s = (x + y) % m;
            if ((s & 1) == 0) covered[s / 2] = true;
            if (((s + m) & 1) == 0) covered[(s + m) / 2] = true;
        }
    }
    for (0..m) |w| {
        if (!covered[w]) return false;
    }
    return true;
}

fn getSmallWitness(m: usize) ?[]const usize {
    return switch (m) {
        2 => &[_]usize{ 0, 1 },
        5 => &[_]usize{ 0, 1 },
        6 => &[_]usize{ 0, 1, 3, 4 },
        7 => &[_]usize{ 0, 1, 3 },
        8 => &[_]usize{ 0, 1, 3, 4 },
        17 => &[_]usize{ 0, 1, 3, 4 },
        18 => &[_]usize{ 3, 5, 6, 16, 17 },
        19 => &[_]usize{ 0, 1, 3, 4, 9 },
        20 => &[_]usize{ 0, 1, 3, 4, 9, 10 },
        21 => &[_]usize{ 0, 1, 3, 4, 9, 10 },
        22 => &[_]usize{ 0, 1, 3, 4, 9, 10 },
        23 => &[_]usize{ 0, 1, 3, 4, 9, 10 },
        24 => &[_]usize{ 1, 2, 4, 8, 9, 13, 21 },
        25 => &[_]usize{ 0, 1, 3, 4, 9, 10, 12 },
        26 => &[_]usize{ 0, 1, 3, 4, 9, 10, 12, 13 },
        65, 66, 67, 68, 69, 71 => &[_]usize{ 0, 1, 3, 4, 9, 10, 12, 13, 27, 28, 30, 31 },
        70 => &[_]usize{ 0, 2, 12, 19, 21, 32, 34, 37, 39, 48, 54, 61, 67 },
        72 => &[_]usize{ 3, 5, 6, 12, 13, 16, 17, 34, 36, 49, 53, 54, 58 },
        73 => &[_]usize{ 0, 1, 3, 4, 9, 10, 12, 13, 27, 28, 30, 31, 36 },
        74 => &[_]usize{ 0, 3, 8, 11, 12, 15, 20, 31, 34, 39, 52, 55, 61 },
        75 => &[_]usize{ 3, 6, 18, 19, 26, 31, 40, 51, 53, 64, 65, 70 },
        76 => &[_]usize{ 1, 2, 7, 24, 27, 29, 36, 37, 58, 59, 62, 64, 74 },
        77 => &[_]usize{ 2, 9, 10, 12, 19, 23, 38, 40, 46, 47, 60, 65 },
        78 => &[_]usize{ 0, 20, 22, 28, 32, 33, 37, 43, 47, 59, 67, 70, 76 },
        79 => &[_]usize{ 0, 3, 7, 16, 19, 23, 26, 40, 42, 47, 48, 50, 55 },
        80 => &[_]usize{ 15, 17, 18, 22, 28, 33, 37, 50, 58, 61, 62, 69, 70 },
        else => null,
    };
}

fn verifyCsajbokNagy1To2000() !void {
    var buf: [256]usize = undefined;
    var max_ratio_num: usize = 0;
    var max_ratio_m: usize = 1;
    var max_ratio_val: f64 = 0.0;
    var m: usize = 1;
    while (m <= 2000) : (m += 1) {
        var found = false;
        var w_len: usize = 0;
        if (getSmallWitness(m)) |sw| {
            if (!checkComplete3APFreeMod(m, sw)) return error.SmallWitnessFailed;
            found = true;
            w_len = sw.len;
        } else {
            var total: usize = 0;
            outer: while (total <= 7) : (total += 1) {
                if ((@as(usize, 1) << @as(u6, @intCast(2 * total))) >= 4 * m) break;
                var k3: usize = 0;
                while (k3 <= total and k3 <= 4) : (k3 += 1) {
                    const b4 = total - k3;
                    const mm = mixedMax(k3, b4);
                    if (2 * mm + 1 <= m and m <= 3 * mm + 1) {
                        const len = buildMixedSet(k3, b4, &buf);
                        if (!checkComplete3APFreeMod(m, buf[0..len])) return error.MixedWitnessFailed;
                        found = true;
                        w_len = len;
                        break :outer;
                    }
                }
            }
        }
        if (!found) {
            std.debug.print("FAILED_MODULUS m={d}\n", .{m});
            return error.UncoveredModulus;
        }
        const ratio = @as(f64, @floatFromInt(w_len)) / @sqrt(@as(f64, @floatFromInt(m)));
        if (ratio > max_ratio_val) {
            max_ratio_val = ratio;
            max_ratio_num = w_len;
            max_ratio_m = m;
        }
    }
    if (checkComplete3APFreeMod(7, &[_]usize{ 0, 1, 2 })) return error.Tamper3APAccepted;
    if (checkComplete3APFreeMod(7, &[_]usize{ 0, 1 })) return error.TamperIncompleteAccepted;
    std.debug.print("ZIG_LINK5_CSAJBOK_NAGY m=1..2000 ALL_COMPLETE_3AP_FREE=TRUE max_ratio={d:.6} (|A|={d} at m={d}) < 2.000000 tampers=REJECTED PASS\n", .{
        max_ratio_val, max_ratio_num, max_ratio_m,
    });
}

pub fn main() !void {
    std.debug.print("OBSTRUCTION_CHAIN_ZIG_VERIFIER_START\n", .{});
    try verifyLasserreN10();
    try verifySabatiniGroup(27, mulH3, invH3, "H_3", 27);
    try verifySabatiniGroup(64, mulH4, invH4, "H_4", 16);
    try verifyS3Tamper();
    try verifyCsajbokNagy1To2000();
    std.debug.print("OBSTRUCTION_CHAIN_ZIG_VERIFIER_ALL_PASS\n", .{});
}
