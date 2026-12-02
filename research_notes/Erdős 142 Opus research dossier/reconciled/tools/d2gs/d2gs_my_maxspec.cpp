// AI-assisted working document, not peer-reviewed.
// Prepared for the user by claude-sonnet-5-5 (delta update, reader grok-seat-tsotchke-google, file prefix D2GS), 2026-12-01 PT. Own check script; reads only data and reads no other team's code.
// Own independent count of inclusion-maximal 3-AP-free subsets of [0,n), n<=40, by size.
// DFS over binary words; every prefix (length L) is a 3-AP-free subset of [0,L).
#include <cstdio>
#include <cstdint>
#include <cstring>
typedef unsigned long long u64;
static u64 hist[41][42];     // hist[L][size] = number of maximal sets
static u64 total[41];        // number of 3-AP-free subsets of [0,L)
int S[64]; 
void dfs(int L, int k, u64 occ, u64 blk){
    // current word has length L, k elements
    total[L]++;
    u64 full = (L==64)?~0ULL:((1ULL<<L)-1);
    if(((occ|blk)&full)==full) hist[L][k]++;
    if(L==40) return;
    // append 0
    dfs(L+1,k,occ,blk);
    // append 1 if site L free
    if(!((blk>>L)&1)){
        u64 nb=blk; int q=L;
        for(int i=0;i<k;i++){
            int p=S[i];
            int r1=2*p-q; if(r1>=0) nb|=1ULL<<r1;
            int r2=2*q-p; if(r2<64) nb|=1ULL<<r2;
            if(((p+q)&1)==0) nb|=1ULL<<((p+q)/2);
        }
        S[k]=q;
        dfs(L+1,k+1,occ|(1ULL<<q),nb);
    }
}
int main(){
    dfs(0,0,0,0);
    printf("n\tsize\tmaximal_sets\n");
    for(int n=1;n<=40;n++) for(int s=0;s<=n;s++) if(hist[n][s]) printf("%d\t%d\t%llu\n",n,s,hist[n][s]);
    for(int n=0;n<=40;n++) fprintf(stderr,"total[%d]=%llu\n",n,total[n]);
    return 0;
}
