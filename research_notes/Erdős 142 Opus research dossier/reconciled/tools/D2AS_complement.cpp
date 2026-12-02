// AI-assisted working document, not peer-reviewed.
// Prepared for the user by claude-sonnet-5-5 (delta update, delta reader astra), 2026-12-01 PT.
// Own exhaustive recount for lab/astra_complement: for N, enumerate every maximum 3-AP-free subset of [1..N]
// and report how many maximizers there are and the min/max number of 3-APs lying entirely in the complement.
// Bound used: size + r3(remaining sites) < best prunes (r3 table computed bottom-up by the same search).
#include <cstdio>
#include <cstdint>
#include <vector>
#include <cstdlib>
using namespace std;
typedef uint64_t u64;
static int n;
static vector<vector<u64>> byLast;
static vector<int> r3tab;
static int best; static long long cnt; static int minc, maxc;
static vector<u64> apm; static u64 fullm;
static int compCost(u64 m){ u64 c=fullm^m; int k=0; for(u64 t:apm) if((c&t)==t) k++; return k; }
static void go(int v,u64 mask,int size,bool countMode){
    if(size + r3tab[n-v] < best) return;
    if(v==n){
        if(size>best){best=size;cnt=0;minc=1<<30;maxc=-1;}
        if(countMode){cnt++; int c=compCost(mask); if(c<minc)minc=c; if(c>maxc)maxc=c;}
        return;
    }
    u64 nm=mask|(1ULL<<v); bool ok=true;
    for(u64 t:byLast[v]) if((nm&t)==t){ok=false;break;}
    if(ok) go(v+1,nm,size+1,countMode);
    go(v+1,mask,size,countMode);
}
int main(int argc,char**argv){
    int N=atoi(argv[1]);
    r3tab.assign(N+2,0);
    for(n=1;n<=N;n++){
        byLast.assign(n,{}); apm.clear();
        for(int d=1;2*d<n;d++) for(int a=0;a+2*d<n;a++){ u64 m=(1ULL<<a)|(1ULL<<(a+d))|(1ULL<<(a+2*d)); byLast[a+2*d].push_back(m); apm.push_back(m);}
        fullm=(n==64)?~0ULL:((1ULL<<n)-1);
        best=r3tab[n-1]; // r3(n)>=r3(n-1); start search with best=r3(n-1)
        cnt=0; minc=1<<30; maxc=-1;
        // r3tab[0..n-1] valid; need r3tab[n] for pruning inside: use r3tab[k] for k<n only (k=n-v<=n; v=0 uses r3tab[n]=INF)
        r3tab[n]=1000;
        go(0,0,0,n==N);
        r3tab[n]=best;
        if(n==N) printf("N=%d r3=%d maximizers=%lld complement_APs min=%d max=%d\n",N,best,cnt,minc,maxc);
    }
    return 0;
}
