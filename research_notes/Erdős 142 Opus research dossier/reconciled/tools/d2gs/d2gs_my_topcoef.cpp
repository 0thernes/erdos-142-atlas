// AI-assisted working document, not peer-reviewed.
// Prepared for the user by claude-sonnet-5-5 (delta update, reader grok-seat-tsotchke-google, file prefix D2GS), 2026-12-01 PT. Own check script; reads only data and reads no other team's code.
// Own count of 3-AP-free subsets of [0,N) with size >= tmin, by size (top coefficients of the independence polynomial).
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include "r3tab.h"
typedef unsigned __int128 u128;
typedef unsigned long long u64;
int N, tmin; u64 cnt[64]; int S[64];
static inline int popc128(u128 x){ return __builtin_popcountll((u64)x)+__builtin_popcountll((u64)(x>>64)); }
void dfs(int k, int last, u128 blk){
    if(k>=tmin) cnt[k]++;
    for(int p=last+1;p<N;p++){
        if((blk>>p)&1) continue;
        // bound: after choosing p, at most R3[N-1-p] more
        if(k+1+R3[N-1-p] < tmin) { /* positions further right only worse */ break; }
        u128 nb=blk;
        for(int i=0;i<k;i++){ int r=2*p-S[i]; if(r<N) nb|=((u128)1)<<r; }
        S[k]=p;
        dfs(k+1,p,nb);
    }
}
int main(int argc,char**argv){
    N=atoi(argv[1]); tmin=atoi(argv[2]);
    dfs(0,-1,0);
    int r=R3[N];
    printf("N=%d r3=%d",N,r);
    for(int t=tmin;t<=r;t++) printf(" c%d=%llu",t,cnt[t]);
    if(r-tmin>=2){ double a=(double)cnt[r-1]*cnt[r-1], b=(double)cnt[r]*cnt[r-2]; printf(" rho=%.4f",a/b);} 
    printf("\n");
}
