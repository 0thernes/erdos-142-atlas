// SPDX-License-Identifier: Apache-2.0
// Untrusted search adapter. Appended to the guarded CP20F2 worker by generate.py.
// The standalone checker does not use this code or the searcher's terminal rules.
#include <unordered_set>
#include <string>

struct Export {
    StrictWorker &w;
    std::unordered_set<uint64_t> done;
    std::string bytes;
    bool shortWin(uint64_t m, uint64_t b) {
        uint64_t adj[32] = {};
        for(auto edge : w.G.lines) if(!(edge & b)) {
            auto r = edge & ~m;
            if (std::popcount(r) <= 1) return true;
            if (std::popcount(r) != 2) continue;
            for(auto q=r; q; q&=q-1) {
                int i = std::countr_zero(q);
                if (adj[i] && adj[i] != r) return true;
                adj[i]=r;
            }
        }
        return false;
    }
    void visit(uint64_t m, uint64_t b, int fixed=-1) {
        if(shortWin(m,b) || !done.insert((m<<32)|b).second) return;
        auto available=w.G.fullMask & ~(m|b);
        int x=fixed;
        for(int attempt=0; x<0 && attempt<2; ++attempt) {
            if(attempt && w.solve(m,b,true)!=1) throw "missing win";
            for(auto q=available; q; q&=q-1) {
                uint64_t a,c;
                w.G.canonical(m|(q&-q),b,a,c);
                uint32_t p,d;
                if(w.tt.probe(a,c,0,p,d) && d==0) {
                    x=std::countr_zero(q);
                    break;
                }
            }
        }
        if(x<0 || !(available&(1ULL<<x))) throw "missing move";
        bytes += "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdef"[x];
        m |= 1ULL<<x;
        available &= ~(1ULL<<x);
        if(!available) throw "missing reply";
        for(auto q=available; q; q&=q-1) visit(m,b|(q&-q));
    }
};

int maker32() {
    Game game(5,32);
    for(int b=0;b<16;++b) {
        StrictWorker w(game,b<13 ? 23 : 25,150000000ULL);
        int m=b==13?20:b==14?13:b==10?18:-1;
        uint64_t B=1ULL<<b;
        int verdict=m<0?w.solve(0,B,true):-w.solve(1ULL<<m,B,false);
        if(verdict!=1) return 2;
        Export e{w,{},{}};
        try { e.visit(0,B,m); } catch(const char *s) {
            std::fprintf(stderr,"b=%d %s after %zu moves\n",b,s,e.bytes.size());
            return 3;
        }
        std::puts(e.bytes.c_str());
        std::fflush(stdout);
    }
    return 0;
}

int counter31() {
    Game game(5,31);
    int failures=0;
    for (int x : {7,11,9}) for (int y=1;y<=31;++y) {
        if (x==7 && y!=15 && y!=17 && y!=21) continue;
        if (x==11 && y!=21) continue;
        if (x==9 && (y==9 || y==16 || y==11 || y==15)) continue;
        StrictWorker w(game,24,28000000ULL);
        auto m=1ULL<<(x-1), b=(1ULL<<15)|(1ULL<<(y-1));
        if(w.solve(m,b,true)!=1) {
            std::printf("FAILED %d %d\n",x,y);
            ++failures;
        } else {
            Export e{w,{},{}};
            try {e.visit(m,b); std::puts(e.bytes.c_str());}
            catch(const char *) {std::printf("FAILED %d %d\n",x,y); ++failures;}
        }
        std::fflush(stdout);
    }
    return failures ? 1 : 0;
}

int main(int argc,char**argv) {
    if(argc==1) return maker32();
    if(argc==2 && std::string(argv[1])=="--counter") return counter31();
    return 2;
}
