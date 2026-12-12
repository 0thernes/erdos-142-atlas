// Independent 54-blocker cross-check. C++17, GCC or Clang.
// g++ -O3 -std=c++17 -mpopcnt cross.cpp -o cross
// ./cross 0   (three nines)      ./cross 1   (two nines and two tens)
// No affine-pencils reducer is assumed inside the search: it checks that none
// of the four listed layer sizes can occur, up to affine layer relabeling.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
using Mask = uint32_t;
using Table = array<Mask,25>;
constexpr Mask universe = (1U<<25)-1;
int countBits(Mask m) { return __builtin_popcount(m); }
void check(bool ok) { if(!ok) { cerr << "invariant failed\n"; exit(2); } }
int pos(int x, int y) { return (x%5+5)%5 + 5*((y%5+5)%5); }
Mask bit(int i) { return 1u << i; }
Mask transform(Mask m, const Table& t) {
    Mask out=0;
    for(int i=0; i<25; i++) if(m & bit(i)) out |= t[i];
    return out;
}
vector<Mask> nine, ten, norm9;
vector<pair<int,int>> reps;
vector<bool> useReversed;
Mask planar[6][5];
bool blocker(Mask m) {
    for(auto& dir : planar) for(Mask l : dir) if((m&l)==0) return false;
    return true;
}

void enumerate() {
    // Construct lines from level sets of nonzero functionals.
    for(int p=0;p<25;p++) {
        for(int a=0;a<5;a++) planar[a][(p/5+a*(p%5))%5] |= bit(p);
        planar[5][p%5] |= bit(p);
    }
    for(auto& dir : planar) for(Mask l : dir) check(countBits(l)==5);
    // Fixed weight enumeration using successive combinations.
    for(int w : {9,10}) {
        for(Mask m=bit(w)-1; m<=universe; ) {
            if(blocker(m)) (w==9 ? nine : ten).push_back(m);
            Mask u=m & (0u-m), v=m+u;
            m=v | (((v^m)/u)>>2);
        }
    }
    // Maximal bit string over translations. Normalization fixes both
    // q=0 and q=2 independently by a z-affine translation in the plane.
    Table shift[25];
    for(int i=0;i<25;i++) for(int p=0;p<25;p++)
        shift[i][p]=bit(pos(i%5+p%5,i/5+p/5));
    map<Mask,int> orbit;
    for(auto it=nine.rbegin();it!=nine.rend();++it) if(!orbit.count(*it)) {
        int j=int(norm9.size());
        for(auto& t:shift) check(orbit.emplace(transform(*it,t),j).second);
        norm9.push_back(*it);
    }
    const int n=int(norm9.size());
    check(n==1135 && nine.size()==28375 && ten.size()==252600 && orbit.size()==nine.size());
    // Explicit action on the translation quotient. Mark the entire ordered
    // pair grid by simultaneous GL(2,5) action, no stabilizer computation.
    vector<vector<int>> actions;
    for(int a=0;a<5;a++) for(int b=0;b<5;b++)
    for(int c=0;c<5;c++) for(int d=0;d<5;d++) if((a*d-b*c)%5) {
        Table M;
        for(int p=0;p<25;p++) M[p]=bit(pos(a*(p%5)+b*(p/5),c*(p%5)+d*(p/5)));
        vector<int> perm;
        for(auto x:norm9) perm.push_back(orbit.at(transform(x,M)));
        actions.push_back(move(perm));
    }
    check(actions.size()==480);
    vector<int> owner(n*n,-1);
    uint64_t covered=0;
    for(int i=0;i<n;i++) for(int j=0;j<n;j++) if(owner[n*i+j]<0) {
        int id=int(reps.size());
        reps.emplace_back(i,j);
        for(auto& perm:actions) {
            int& target=owner[n*perm[i]+perm[j]];
            if(target==-1) { covered++; target=id; }
            check(target==id);
        }
        useReversed.push_back(owner[n*j+i]<0 || owner[n*j+i]==id);
    }
    check(covered==uint64_t(n)*n && reps.size()==2759);
    cout << "planar " << nine.size() << ' ' << ten.size()
         << " translation reps " << n << " ordered " << reps.size()
         << " unordered " << count(useReversed.begin(),useReversed.end(),true)
         << " covered " << covered << endl;
}

// For each pair of endpoint points on layers heavy h and light l,
// compute the point of their transversal on every other layer by
// direct forward stepping. Link labels are one-bit masks.
struct Lines {
    Mask at[5][25][25]{};
    Lines(int h,int l) {
        for(int u=0;u<25;u++) for(int v=0;v<25;v++) {
            int path[5];
            for(int z=0;z<5;z++) path[z]=pos(u%5+z*(v%5),u/5+z*(v/5));
            for(int z=0;z<5;z++) {
                auto& t=at[z][path[h]][path[l]];
                check(t==0);
                t=bit(path[z]);
            }
        }
    }
    Table table(int z,Mask block) const {
        Table ans{};
        for(int i=0;i<25;i++) for(int j=0;j<25;j++)
            if(!(at[z][i][j]&block)) ans[i]|=bit(j);
        return ans;
    }
};

// For every heavy hole the corresponding row lists all light points
// forced into the blocker by uncovered transversals. A feasible set of k
// holes has row union size <= d. We deliberately relax horizontal blocking
// in both remaining slices. The search below tests the relaxed condition.
template<int D>
bool complete(const Mask* rows, Mask forced, int need, Mask allowed) {
    // Rows adding no new column are always affordable. Prune rows that
    // exceed the budget even on their own.
    Mask pool=0;
    while(allowed) {
        int i=__builtin_ctz(allowed);
        allowed&=allowed-1;
        Mask t=forced | rows[i];
        if(t==forced) { if(--need==0) return true; }
        else if(countBits(t)<=D) pool|=bit(i);
    }
    while(countBits(pool)>=need) {
        int i=__builtin_ctz(pool);
        pool&=pool-1;
        if(need==1 || complete<D>(rows,forced|rows[i],need-1,pool)) return true;
    }
    return false;
}

template<int K,int D>
bool scan(const Table& init,const Table& third) {
    // Order the 25 rows on a cycle. The K consecutive gap lengths between
    // selected rows sum to 25, hence some three selected rows lie in a
    // forward arc of length <= floor(50/K). Enumerate all such triples.
    constexpr int R=50/K;
    Mask rows[25+R];
    for(int i=0;i<25;i++) rows[i]=init[i]&third[i];
    for(int i=0;i<R;i++) rows[25+i]=rows[i];
    for(int i=0;i<25;i++) {
        for(int j=1;j<R;j++) {
            Mask two=rows[i]|rows[i+j];
            if(countBits(two)>D) continue;
            for(int k=j+1;k<=R;k++) {
                Mask merged=two|rows[i+k];
                if(countBits(merged)>D) continue;
                int avail=0;
                for(int p=0;p<25;p++) avail += countBits(merged|rows[p])<=D;
                if(avail<K) continue;
                Mask rest=universe ^ (bit(i)|bit((i+j)%25)|bit((i+k)%25));
                if(complete<D>(rows,merged,K-3,rest)) return true;
            }
        }
    }
    return false;
}

template<int K,int D>
uint64_t audit(int z,int h,int l,int stop) {
    const Lines lines(h,l);
    auto& third=z==1 && D-K==2 ? nine : ten;
    check(25-K + D + (third.size()==nine.size()?9:10) + 18==54);
    vector<Table> tables;
    tables.reserve(third.size());
    for(auto mask:third) tables.push_back(lines.table(z,mask));
    uint64_t checked=0, hits=0;
    for(int n=0;n<stop;n++) {
        // If the heavy layer is the midpoint, exchanging 0 and 2 swaps
        // the two equal-size ten layers. Both have the same allowed domain.
        if(h==1 && !useReversed[n]) continue;
        auto [i,j]=reps[n];
        Table a=lines.table(0,norm9[i]), b=lines.table(2,norm9[j]);
        for(int r=0;r<25;r++) a[r]&=b[r];
        for(size_t t=0;t<tables.size();t++) if(scan<K,D>(a,tables[t])) {
            if(hits<5) cout << "review " << norm9[i] << ' ' << norm9[j] << ' ' << third[t] << endl;
            hits++;
        }
        checked+=third.size();
        if((n+1)%100==0) cout << "step " << z << ' ' << h << ' ' << l << " K=" << K << " D=" << D << " pair " << n+1 << " count " << checked << " relaxed hits " << hits << endl;
    }
    cout << "done " << z << ' ' << h << ' ' << l << " K=" << K << " D=" << D
         << " cases " << checked << " relaxed hits " << hits << endl;
    return hits;
}
int main(int argc,char** argv) {
    enumerate();
    int task=argc>1 ? atoi(argv[1]) : -1;
    int stop=argc>2 ? atoi(argv[2]) : int(reps.size());
    check(stop>0 && stop<=int(reps.size()) && -1<=task && task<=1);
    uint64_t hits=0;
    if(task!=1) {
        // Any three-element subset of F5 is an affine image of {0,1,2}.
        // Reversing the endpoints exchanges 3 and 4, so put the largest at 4.
        hits+=audit<9,11>(1,4,3,stop);
        hits+=audit<8,10>(1,4,3,stop);
        hits+=audit<7,9>(1,4,3,stop);
    }
    if(task!=0) {
        // The largest layer is either opposite the two endpoints or at the midpoint.
        hits+=audit<9,10>(1,4,3,stop);
        hits+=audit<9,10>(3,1,4,stop);
    }
    cout << (stop==int(reps.size()) ? "full" : "partial") << " task " << task
         << " relaxed hits " << hits << endl;
    return hits ? 1 : 0;
}
