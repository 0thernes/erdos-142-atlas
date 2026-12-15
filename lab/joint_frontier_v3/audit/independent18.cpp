// Independent replay of the angle 18 exclusion. C++20, no external libraries.
// Build with g++ -std=c++20 -O3 -march=native independent18.cpp -o independent18
// Run independent18 12. Exit 0 means exhausted, 7 means witness, 2 means bad input.
// The search chooses outsiders in a fixed order, keeping a partial vertex
// cover of seed pairs. Branching on an uncovered edge uv gives the disjoint
// options "delete u" or "retain u and delete v". A retained endpoint forces
// deletion of its partner. Outside-outside-seed progressions force a deletion
// immediately. Three outsiders are tested directly. No other triples remain.
//
// At any node with r outsiders and d deletions we need at least d+1-r more
// outsiders to reach 44. A candidate can be discarded permanently if its
// forced deletions conflict with a retained site, if it completes an outsider
// triple, or if disjoint uncovered edges require more than the remaining budget.
// In the last test only a strict excess over the budget is disqualifying.
// If r>d then some d+1 of these outsiders and all undeleted sites suffice.
// Every solution follows the path given by its ordered outsider list and its
// actual decisions for seed vertices. Unneeded omissions can only lower r's
// target. Thus there is no requirement to generate all supersets of covers.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>

using Mask=std::uint64_t;
constexpr int N=215, L=43, M=N-L;
constexpr int S[L]={3,4,9,11,12,16,22,24,25,27,31,48,52,54,55,57,63,67,68,70,75,76,91,142,145,150,152,156,161,164,165,168,181,182,187,189,190,195,202,204,205,207,211};
int T[L],limit;
constexpr Mask bit(int i) { return Mask(1)<<i; }
bool ap(int a,int b,int c) {
    return (a+b==2*c || a+c==2*b || b+c==2*a);
}
struct Data {
    Mask edges[L*2]{}, vertices=0;
    int total=0, matching=0;
    void init(int x) {
        for(int i=0;i<L;i++) for(int j=0;j<i;j++)
            if(ap(x,T[i],T[j])) {
                Mask uv=bit(i)|bit(j);
                if(total==L*2) std::abort();
                edges[total++]=uv;
                if(!(vertices&uv)) {
                    std::swap(edges[matching++],edges[total-1]);
                    vertices|=uv;
                }
            }
    }
    bool exceeds(Mask gone,int slack) const {
        // Each deletion can hit at most one member of the matching.
        if(matching-std::popcount(vertices&gone)>slack) return true;
        if(total<=slack) return false;
        Mask used=gone;
        for(int i=0;i<total;++i)
            if(!(edges[i]&used)) {
                if(--slack<0) return true;
                used |= edges[i];
            }
        return false;
    }
} dataX[N+1];
Mask forced[N+1][N+1]{};
int picked[14];
struct Option { int x; Mask cost; };
std::uint64_t nodes[14]{}, tests[14]{}, cuts[14]{};
[[noreturn]] void witness(int r,Mask gone) {
    std::vector<int> A;
    for(int j=0;j<L;++j) if(!(gone&bit(j))) A.push_back(T[j]);
    for(int j=0;j<r && A.size()<44;++j) A.push_back(picked[j]);
    std::sort(A.begin(),A.end());
    if(A.size()!=44) std::abort();
    for(int i=0;i<44;i++) for(int j=0;j<i;j++) {
        if(A[i]==A[j]) std::abort();
        for(int k=0;k<j;k++) if(ap(A[k],A[j],A[i])) std::abort();
    }
    std::cout<<"WITNESS";
    for(int x:A) std::cout<<" "<<x;
    std::cout<<std::endl;
    std::exit(7);
}
void extend(int r, Mask gone, Mask keep, const Option* list,int n);
void cover(int r, Mask gone, Mask keep,const Option* list,int n,int edge) {
    const Data &a=dataX[picked[r-1]];
    for(;edge<a.total;edge++){
        Mask uv=a.edges[edge];
        if(uv&gone) continue;
        Mask available=uv&~keep;
        if(!available || std::popcount(gone)>=limit) return;
        Mask u=available&(-available);
        if(available==uv) {
            cover(r,gone|u,keep,list,n,edge+1);
            keep |= u;
            u=uv^u;
        }
        gone |= u;
    }
    extend(r,gone,keep,list,n);
}
void extend(int r, Mask gone, Mask keep, const Option* list,int n) {
    ++nodes[r];
    int d=std::popcount(gone);
    if(r>d) witness(r,gone);
    int need=d+1-r;
    Option next[M];
    int m=0;
    int last=picked[r-1];
    for(int i=0;i<n;i++) {
        if(n-i+m<need) { ++cuts[r]; return; }
        ++tests[r];
        int x=list[i].x;
        Mask cost=list[i].cost | forced[last][x];
        if(cost&keep) continue;
        Mask pay=gone|cost;
        int slack=limit-std::popcount(pay);
        if(slack<0 || dataX[x].exceeds(pay,slack)) continue;
        bool ok=true;
        for(int j=0;j<r-1;j++) if(ap(picked[j],last,x)) { ok=false; break; }
        if(ok) next[m++]={x,cost};
    }
    if(m<need) { ++cuts[r]; return; }
    for(int i=0;i<=m-need;i++) {
        picked[r]=next[i].x;
        cover(r+1,gone|next[i].cost,keep,next+i+1,m-i-1,0);
    }
}
int main(int argc,char **argv) {
    if(argc!=2) return 2;
    std::string arg=argv[1];
    for(limit=0;limit<=12 && std::to_string(limit)!=arg;limit++) {}
    if(limit>12) return 2;
    for(int i=0;i<L;i++) {
        T[i]=S[i]+1;
        if(T[i]<1||T[i]>N||(i>0&&T[i]<=T[i-1])) return 2;
        for(int j=0;j<i;j++) for(int k=0;k<j;k++)
            if(ap(T[i],T[j],T[k])) return 2;
    }
    Option outside[M];
    int n=0;
    for(int x=1;x<=N;x++) if(!std::binary_search(T,T+L,x)) {
        outside[n++]={x,0};
        dataX[x].init(x);
        for(int y=1;y<=N;y++) for(int j=0;j<L;j++)
            if(ap(x,y,T[j])) forced[x][y]|=bit(j);
    }
    if(n!=M) return 2;
    // Sort by increasing matching size, breaking ties by coordinate.
    std::sort(outside,outside+n,[](Option a,Option b) {
        int u=dataX[a.x].matching, v=dataX[b.x].matching;
        return u!=v ? u<v : a.x<b.x;
    });
    std::cout<<"[1,215] T=S+1 size=43 outsiders=172 target=44 max_deletions="<<limit<<std::endl;
    for(int i=0;i<n;i++) {
        picked[0]=outside[i].x;
        cover(1,0,0,outside+i+1,n-i-1,0);
        if((i+1)%20==0) std::cerr<<"first choices completed "<<i+1<<std::endl;
    }
    std::cout<<"picked cover_nodes candidate_tests insufficient_options\n";
    for(int i=1;i<=limit+1;i++)
        std::cout<<i<<" "<<nodes[i]<<" "<<tests[i]<<" "<<cuts[i]<<"\n";
    std::cout<<"EXHAUSTED: no qualifying set.\n";
}
