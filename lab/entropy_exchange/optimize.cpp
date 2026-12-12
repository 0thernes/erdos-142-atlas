// C++17 (GCC/Clang). Exact finite stress test of the corrected AP score.
// Each row counts all optimal hosts, reporting the least bit mask (bit i = i+1).
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>
using namespace std;
using Mask = uint64_t;
constexpr int N = 48, M = 5 * N / 3;
Mask bit(int i) { return Mask(1) << i; }
int first(Mask x) { return __builtin_ctzll(x); }
int pop(Mask x) { return __builtin_popcountll(x); }

// The denominator exposed by 2^s (7/8)^m (50/49)^t is a power of 2
// since 2t <= m. Scale by 2^(3M). Every candidate fits in 3M+N+1 bits.
using Value = array<uint32_t,(3*M+N)/32+1>;
Value value(int s, int m, int t) {
    if (m>M || 2*t>m) throw logic_error("inconsistent edge data");
    Value x{};
    int shift = 3*M+s-3*m+t;
    x[x.size()-1-shift/32] = uint32_t(1) << (shift%32);
    auto mul = [&](uint64_t factor) {
        uint64_t carry=0;
        for (int j=int(x.size())-1; j>=0; --j) {
            uint64_t y = x[j]*factor+carry;
            x[j]=uint32_t(y);
            carry=y>>32;
        }
        if (carry) throw overflow_error("score overflow");
    };
    for (int j=0;j<m-2*t;++j) mul(7);
    for (int j=0;j<t;++j) mul(25);
    return x;
}

struct Search {
    int n;
    Mask all;
    vector<pair<int,int>> links[N];
    int low[N]{}, high[N]{}, limit[N+1]{};
    Value best{};
    int bestM=0, bestT=0, rank=0;
    Mask witness=0;
    uint64_t count=0;
    unordered_map<Mask,int> memo;

    explicit Search(int k) : n(k), all(bit(k)-1) {
        for (int a=0;a<n;++a) for(int d=1;a+2*d<n;++d) {
            int b=a+d, c=a+2*d;
            links[a].emplace_back(b,c);
            links[b].emplace_back(a,c);
            links[c].emplace_back(a,b);
        }
        for (int i=0;i<n;++i) high[i]=int(links[i].size());
        fill(limit,limit+n+1,M);
    }

    // Separate maximum AP-free search. A and remaining R are disjoint.
    // Each new point forbids exactly the completions with a point of A.
    void freeSearch(Mask A, Mask R) {
        rank=max(rank,pop(A));
        while (pop(A)+pop(R)>rank) {
            int v=first(R);
            R &= R-1;
            Mask next=R;
            for (auto [x,y]:links[v]) {
                if (A&bit(x)) next &= ~bit(y);
                if (A&bit(y)) next &= ~bit(x);
            }
            freeSearch(A|bit(v),next);
        }
    }

    // Any deletion leaving maximum degree <=1 must hit the union
    // of any two incident triples. When there is no such pair, t=0.
    int distance(Mask S) {
        auto it=memo.find(S);
        if(it!=memo.end()) return it->second;
        int result=0;
        for(Mask r=S;r;r&=r-1) {
            int v=first(r);
            Mask seen=0;
            for(auto [x,y]:links[v]) {
                Mask p=bit(x)|bit(y);
                if ((S&p)!=p) continue;
                if(!seen) { seen=p; continue; }
                result=1+distance(S^bit(v));
                for(Mask h=p|seen;h && result>1;h&=h-1)
                    result=min(result,1+distance(S^bit(first(h))));
                break;
            }
            if(result) break;
        }
        if(memo.size()<500000) memo.emplace(S,result);
        return result;
    }

    void leaf(Mask S,int m) {
        int s=pop(S), t=distance(S);
        auto v=value(s,m,t);
        if (v<best) return;
        if (v>best) {
            best=v; bestM=m; bestT=t; witness=S; count=0;
            // t <= floor(m/2), and this upper score decreases with m.
            for (int j=0;j<=n;++j)
                while(limit[j]>=0 && value(j,limit[j],limit[j]/2)<best) --limit[j];
        }
        witness=min(witness,S);
        ++count;
    }

    // Maintain degrees in the selected set A and possible set C, for
    // inside and outside points alike. S is either endpoint of the toggle.
    void adjust(int v, Mask S, int deg[], int delta) {
        for(auto [x,y]:links[v]) {
            if (S&bit(x)) deg[y]+=delta;
            if (S&bit(y)) deg[x]+=delta;
        }
    }

    void search(Mask A, Mask C, int m) {
        if (m>limit[pop(C)]) return;
        int branch=-1, weight=-1, lower=m;
        bool take=true, drop=true;
        for(int i=0;i<n;++i) {
            bool yes=(A&bit(i))!=0, no=(C&bit(i))==0;
            if ((yes && low[i]>=6) || (no && high[i]<=5)) return;
            if (yes || no) continue;
            if (low[i]>=6 || high[i]<=5) {
                branch=i; take=low[i]<=5; drop=!take;
                break;
            }
            lower+=low[i];
            int key=2*low[i]+high[i];
            if(key>weight) { weight=key; branch=i; }
        }
        // If no point is forced then all optional costs low[i] <= 5.
        // m + sum of optional costs on the chosen extensions is a lower
        // bound on their edge count. Replacing t by floor(m/2) and adding
        // every optional point at that price raises the bound at each step.
        // The hypothetical all-optional host may have more than M edges.
        // Clamp the bound, since the table ends at M (all real optima fit).
        if(take && drop && min(lower,M)>limit[pop(C)]) return;
        if(branch<0) { leaf(A,m); return; }
        if(take) {
            adjust(branch,A,low,1);
            search(A|bit(branch),C,m+low[branch]);
            adjust(branch,A,low,-1);
        }
        if(drop) {
            adjust(branch,C,high,-1);
            search(A,C^bit(branch),m);
            adjust(branch,C,high,1);
        }
    }

    void report() {
        search(0,all,0);
        if (!count) throw logic_error("no maximum found");
        freeSearch(0,all);
        cout<<n<<' '<<rank<<' '<<pop(witness)<<' '<<bestM<<' '<<bestT<<' '
            <<count<<' '<<witness<<endl;
    }
};

int main(int argc,char** argv) {
    int last=argc==2 ? stoi(argv[1]) : 32;
    if(argc>2 || last<1 || last>N) return 2;
    cout<<"n r3 size edges distance optima least_mask"<<endl;
    for(int n=1;n<=last;++n) Search(n).report();
}
