// g++ -O3 -std=c++20 -march=native -o halves halves.cpp
// Usage: halves MAX_DELETIONS [START END [KEEP_LOW5]]. Budgets 0..14.
// KEEP_LOW5 in 0..31 requires START >= 7. Partial tables end in PARTIAL.
// Exit 7 with a witness, 2 on bad arguments, 0 after the selected range.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using U=uint64_t; using M=uint32_t;
constexpr int H=32,W=182,N=365;
int L[H], R[H], idx[N], lim,k,b;
constexpr M bit(int i){return M(1)<<i;}
bool ap(int a,int b,int c){return a+b==2*c || a+c==2*b || b+c==2*a;}
struct Set {
    U a=0,b=0,c=0;
    void add(int i){if(i<64)a|=U(1)<<i;else if(i<128)b|=U(1)<<(i-64);else c|=U(1)<<(i-128);}
    int size() const {return popcount(a)+popcount(b)+popcount(c);}
    int pop(){
        if(a){int i=countr_zero(a);a&=a-1;return i;}
        if(b){int i=countr_zero(b);b&=b-1;return 64+i;}
        int i=countr_zero(c);c&=c-1;return 128+i;
    }
    Set operator|(Set o)const{return {a|o.a,b|o.b,c|o.c};}
    void drop(Set o){a&=~o.a;b&=~o.b;c&=~o.c;}
};
Set table[32][4][256],leftBan[W][4][256],triple[W][W];
M rightCost[W][W], crossCost[W][4][256];
vector<M> edges[W];
int matchCost[W],chosen[32];
U halves,subsets,assignments,finishes;
Set ban(Set row[4][256],M m){
    return row[0][m&255]|row[1][(m>>8)&255]|row[2][(m>>16)&255]|row[3][m>>24];
}
M crossMask(int x,M m){
    auto &row=crossCost[x];
    return row[0][m&255]|row[1][(m>>8)&255]|row[2][(m>>16)&255]|row[3][m>>24];
}

// Singletons in 122..181 can be midpoints of left-right pairs.
// For fixed x the required right sites 2*x-L[i] are distinct.
U atMost[2][9][65536];
void buildBounds(){
    for(int side=0;side<2;side++){
        U hit[16]{};
        for(int i=0;i<16;i++)for(int x=122;x<W;x++)
            if(crossMask(x,bit(side*16+i)))hit[i]|=U(1)<<(x-122);
        for(int j=0;j<=8;j++)atMost[side][j][0]=~U(0);
        for(int m=1;m<65536;m++){
            int i=countr_zero((M)m), t=m&(m-1);
            for(int j=0;j<=8;j++){
                U prior=j?atMost[side][j-1][t]:0;
                atMost[side][j][m]=(atMost[side][j][t]&~hit[i])|prior;
            }
            if(atMost[side][8][m]!=~U(0))abort();
        }
    }
    // Check all hypotheses before using the two-way convolution.
    for(int x=0;x<W;x++){
        M seen=0;
        for(int i=0;i<32;i++){
            M w=crossMask(x,bit(i));
            if((x<122 && w) || popcount(w)>1 || (w&seen))abort();
            seen|=w;
        }
        if(popcount(seen)>8)abort();
    }
}
inline void filterCross(Set& v,M keep){
    if(b>=8)return;
    U ok=0;
    for(int j=0;j<=b;j++)
        ok|=atMost[0][j][keep&65535]&atMost[1][b-j][keep>>16];
    v.b&=(ok<<58)|((U(1)<<58)-1);
    v.c&=ok>>6;
}
// Partition a remaining list into cliques of mutually incompatible
// newcomers. Stop once enough vertices have been lost to rule out 33.
bool canFit(M keep,Set v,int slack){
    while((v.a||v.b||v.c)){
        int x=v.pop();
        Set neighbors=ban(leftBan[x],keep);
        for(;;){
            Set q{neighbors.a&v.a,neighbors.b&v.b,neighbors.c&v.c};
            if(!(q.a||q.b||q.c))break;
            if(--slack<0)return false;
            int y=q.pop();
            if(y<64)v.a&=~(U(1)<<y);else if(y<128)v.b&=~(U(1)<<(y-64));else v.c&=~(U(1)<<(y-128));
            Set fresh=ban(leftBan[y],keep);
            neighbors={q.a&fresh.a,q.b&fresh.b,q.c&fresh.c};
        }
    }
    return true;
}
void init(){
    fill(idx,idx+N,-1);
    for(int i=0;i<H;i++){
        for(int p=1,t=i;t;t>>=1,p*=3)L[i]+=(t&1)*p;
        R[i]=L[i]+243;idx[L[i]]=i;idx[R[i]]=i+H;
    }
    for(int x=0;x<N;x++)if(idx[x]>=0)for(int y=x+1;y<N;y++)if(idx[y]>=0 && 2*y-x<N && idx[2*y-x]>=0)abort();
    for(int x=0;x<W;x++){
        M used=0;
        for(int i=0;i<H;i++){
            for(int j=0;j<i;j++){
                if(ap(x,L[i],L[j]))table[i][j/8][1<<(j%8)].add(x);
                if(ap(x,R[i],R[j])){
                    M e=bit(i)|bit(j);edges[x].push_back(e);
                    if(!(used&e)){used|=e;matchCost[x]++;}
                }
            }
            for(int j=0;j<H;j++)if(ap(x,L[i],R[j]))crossCost[x][i/8][1<<(i%8)]|=bit(j);
            for(int y=0;y<W;y++)if(y!=x){
                if(ap(x,y,L[i]))leftBan[x][i/8][1<<(i%8)].add(y);
                if(ap(x,y,R[i]))rightCost[x][y]|=bit(i);
            }
        }
        for(int y=0;y<W;y++)if(y!=x)for(int z=0;z<W;z++)if(ap(x,y,z))triple[x][y].add(z);
    }
    auto build=[](auto& tab){for(auto &row:tab)for(auto &r:row)for(int t=1;t<256;t++)r[t]=r[t&(t-1)]|r[t&-t];};
    build(table);build(leftBan);build(crossCost);
    // Centre 182 is the midpoint of 32 disjoint seed pairs.
    for(int i=0;i<H;i++)if(L[i]+R[H-1-i]!=364)abort();
}
void complete(vector<int>& a, const vector<int>& avail){
    finishes++;
    if(a.size()==65){
        sort(a.begin(),a.end());
        for(int i=0;i<65;i++)for(int j=0;j<i;j++){
            if(a[i]==a[j])abort();
            for(int t=0;t<j;t++)if(ap(a[i],a[j],a[t]))abort();
        }
        cout<<"WITNESS";for(int x:a)cout<<' '<<x+1;cout<<endl;exit(7);
    }
    for(size_t i=0;i<avail.size() && a.size()+avail.size()-i>=65;i++){
        int x=avail[i];vector<int> next;
        for(size_t j=i+1;j<avail.size();j++){
            bool ok=true;
            for(int y:a)if(ap(x,y,avail[j])){ok=false;break;}
            if(ok)next.push_back(avail[j]);
        }
        a.push_back(x);complete(a,next);a.pop_back();
    }
}
void ready(M keep,M gone){
    assignments++;
    vector<int> a,v;bool bad[N]{};
    for(int i=0;i<H;i++){
        if(keep&bit(i))a.push_back(L[i]);
        if(!(gone&bit(i)))a.push_back(R[i]);
    }
    for(int i=0;i<=k;i++)a.push_back(chosen[i]);
    for(int x:a){bad[x]=true;for(int y:a)if(y!=x){
        if(0<=2*x-y && 2*x-y<N)bad[2*x-y]=true;
        if((x+y)%2==0)bad[(x+y)/2]=true;
    }}
    // Exclude the omitted seed sites but allow both left and right extras.
    for(int x=0;x<N;x++)if(idx[x]<0 && !bad[x])v.push_back(x);
    if(a.size()+v.size()>=65)complete(a,v);
}
void freeChoices(M keep,M gone,M optional){
    ready(keep,gone);
    if(popcount(gone)==b)return;
    while(optional){M m=optional&-optional;optional^=m;freeChoices(keep,gone|m,optional);}
}
void cover(M keep,M gone,M fixed){
    if(popcount(gone)>b)return;
    for(int i=0;i<=k;i++)for(M e:edges[chosen[i]])if(!(e&gone)){
        M opt=e&~fixed;
        if(!opt)return;
        M u=opt&-opt;
        cover(keep,gone|u,fixed);
        if(opt!=u)cover(keep,gone|(opt^u),fixed|u);
        return;
    }
    freeChoices(keep,gone,~(gone|fixed));
}
void addLeft(M keep,Set v,int n,M forced){
    if(n==k+1){subsets++;cover(keep,forced,0);return;}
    while(v.size()+n>=k+1){
        int x=v.pop();
        M req=forced|crossMask(x,keep);
        for(int i=0;i<n;i++)req|=rightCost[x][chosen[i]];
        if(popcount(req)>b)continue;
        Set rem=v;rem.drop(ban(leftBan[x],keep));
        for(int i=0;i<n;i++)rem.drop(triple[x][chosen[i]]);
        chosen[n]=x;addLeft(keep,rem,n+1,req);
    }
}
int shard=-1;
void selectLeft(int pos,int d,M keep,Set v){
    if(pos==5 && shard>=0 && int(keep & 31)!=shard)return;
    if(v.size()<=k)return;
    if(pos==H){
        halves++;
        filterCross(v,keep);
        int slack=v.size()-k-1;
        if(slack<0)return;
        if(k>=5 && !canFit(keep,v,slack))return;
        addLeft(keep,v,0,0);
        return;
    }
    if(d<k)selectLeft(pos+1,d+1,keep,v);
    if(k-d<H-pos){
        v.drop(ban(table[pos],keep));selectLeft(pos+1,d,keep|bit(pos),v);
    }
}
int main(int argc,char**argv){
    if(argc!=2 && argc!=4 && argc!=5)return 2;
    for(lim=0;lim<=14 && to_string(lim)!=argv[1];lim++){}
    if(lim>14)return 2;
    init();buildBounds();
    cout<<"max_deletions "<<lim<<"\nleft_del viable_masks forced_fit_33 right_completions tail_nodes"<<endl;
    auto parse=[](const string& s) {
        for(int i=0;i<32;i++)if(s==to_string(i))return i;
        return -1;
    };
    int start=argc>=4?parse(argv[2]):0,finish=argc>=4?parse(argv[3]):lim;
    if(argc==5) {
        shard=parse(argv[4]);
        if(shard<0 || start<7)return 2;
        cout<<"keep_low5 "<<shard<<endl;
    }
    if(start<0 || finish>lim || start>finish)return 2;
    for(k=start;k<=finish;k++){
        b=lim-k;halves=subsets=assignments=finishes=0;
        Set v;
        for(int x=0;x<W;x++)if(idx[x]<0 && matchCost[x]<=b)v.add(x);
        selectLeft(0,0,0,v);
        cout<<k<<' '<<halves<<' '<<subsets<<' '<<assignments<<' '<<finishes<<endl;
    }
    cout<<(shard<0&&start==0&&finish==lim?"EXHAUSTED":"PARTIAL")<<endl;
}