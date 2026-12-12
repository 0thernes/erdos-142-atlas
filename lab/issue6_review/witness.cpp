// Independent reconstruction of the seven normalized power steps of
// 555tery/quandle-orbit-series, 091d255, behrend-constant-2505367.
// C++17, little-endian uint64 output. The separate Python verifier uses
// arbitrary-precision integers, not these operations as proof premises.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <stdexcept>
#include <vector>
using Z = __int128;
using i64 = std::int64_t;
constexpr int n = 32768, m = 128, width = n+1, size = width*(m+1);
constexpr i64 Q = 1LL<<22, U = n*Q, norm = 10000000000LL;
struct Pair { i64 left, right; };
struct Chart { Pair first, second; };

Chart chart(int i, int j) {
    // x and y measure s and t in units of 1/n and 1/64.
    Z x = i-12288, y = j-80;
    Z v; // displacement times 10^6 * 4679 * U
    if (x <= 8192) v = -1166*673114*x*Q - 1711*y*(U/64)*4679;
    else if (x <= 9358) v = (8192*x*Q - Z(4679)*(U/2))*673114 - 1711*y*(U/64)*4679;
    else if (x <= 9486) {
        Z h = 1723*y*512 + 916*9486 - 26*n;
        v = (-1711*y*(U/64) + (x-9358)*256*(Q/n)*h)*4679;
    } else v = (12*y*(U/64) + 916*x*Q - Z(26)*U)*4679;
    Z unit = Z(3000000)*4679, shift = unit*(3*U/8);
    Z a = Z(673114)*4679, w = 3*v - a*U;
    auto inner = [&](Z l, Z r) {
        if (l > r || l < 0 || r > U*unit) throw std::runtime_error("range");
        return Pair{i64((l+unit-1)/unit),i64(r/unit)};
    };
    return {inner(w+shift,w+shift+6*a*(U/2+std::min<Z>(x,0)*Q)),
            inner(shift-2*w-12*a*Q*std::clamp<Z>(x,0,8192),shift-2*w)};
}

int main() {
    std::vector<Chart> charts(size);
    for (int z=0; z<size; ++z) charts[z] = chart(z%width,z/width);
    std::vector<i64> f(size,norm), area(size), next(size);
    for (int step=1; step<=7; ++step) {
        for (int z=0; z<size; ++z)
            area[z] = z%width ? area[z-1]+f[z-1]+f[z] : 0;
        auto slice = [&](int row, Pair p) {
            auto correction = [&](i64 u) -> Z {
                Z rem = u%Q;
                if (!rem) return 0;
                int l = row*width+int(u/Q);
                return rem*((2*Q-rem)*f[l]+rem*f[l+1]);
            };
            int left = row*width+int(p.left/Q), right = row*width+int(p.right/Q);
            return Z(area[right]-area[left])*Q*Q+correction(p.right)-correction(p.left);
        };
        auto branch = [&](Pair p, int y, int weight) -> i64 {
            if (p.right <= p.left) return 0;
            int row = y/512, r = y%512;
            Z s = (512-r)*slice(row,p);
            if (r) s += r*slice(row+1,p);
            return i64(s*500000/(Z(2)*n*Q*Q*512*weight*336557));
        };
        for (int z=0; z<size; ++z) {
            int i=z%width;
            next[z] = branch(charts[z].first,56*512+i,2) +
                      branch(charts[z].second,128*512-2*i,4);
        }
        auto top = *std::max_element(next.begin(),next.end());
        if (top<=0) throw std::runtime_error("normalization");
        for (int z=0; z<size; ++z) f[z] = i64(Z(next[z])*norm/top);
    }
    std::ofstream out("witness.bin",std::ios::binary);
    out.write(reinterpret_cast<const char*>(f.data()),size*sizeof(i64));
    out.close();
    return out ? 0 : 1;
}
