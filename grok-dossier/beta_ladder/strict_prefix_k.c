/* Grok: strict-prefix upper certificate with score-label dominance (one label per history window).
   label[h] = largest score with which a positive-prefix word reaches history h (last min(len,2D) bits, len cap 2D).
   A higher score dominates a lower one at the same history (same legal continuations, positivity monotone).
   If the label closure terminates, every positive-prefix word has score <= max label = M, so beta_3([D]) <= p/q. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef unsigned __int128 u128;
typedef struct {u128 m; int32_t len, s;} E;
static E *tab; static uint64_t cap_t, used=0; static uint64_t *q; static uint64_t qcap, qh=0, qt=0; static char *inq;
static uint64_t h(u128 m,int len){uint64_t x=((uint64_t)m ^ (uint64_t)(m>>64)*0xD6E8FEB86659FD93ULL ^ (uint64_t)len*0x9E3779B97F4A7C15ULL); x^=x>>31; x*=0xBF58476D1CE4E5B9ULL; x^=x>>29; return x;}
static int64_t find(u128 m,int len,int create){ uint64_t i=h(m,len)&(cap_t-1); while(tab[i].len>=0){ if(tab[i].m==m&&tab[i].len==len) return (int64_t)i; i=(i+1)&(cap_t-1);} if(!create) return -1; if(used*10>cap_t*7) return -2; tab[i].m=m;tab[i].len=len;tab[i].s=-1; used++; return (int64_t)i; }
static int push(uint64_t i){ if(inq[i]) return 0; if(((qt+1)%qcap)==qh) return -1; q[qt]=i; qt=(qt+1)%qcap; inq[i]=1; return 0; }
int main(int c,char**v){
  int K=atoi(v[1]); int D=atoi(v[2]); long p=atol(v[3]),qq=atol(v[4]); int lg=c>5?atoi(v[5]):24; long CAP=c>6?atol(v[6]):1000000;
  cap_t=1ULL<<lg; qcap=cap_t; tab=malloc(sizeof(E)*cap_t); q=malloc(8*qcap); inq=calloc(cap_t,1);
  if(!tab||!q||!inq){fprintf(stderr,"alloc\n");return 3;}
  for(uint64_t i=0;i<cap_t;i++)tab[i].len=-1;
  int W=(K-1)*D; if(W>127){fprintf(stderr,"window too large\n");return 2;} u128 wm=(((u128)1)<<W)-1; int ab=0; long maxs=0; uint64_t relax=0;
  int64_t r=find(0,0,1); tab[r].s=0; push(r);
  while(qh!=qt){ uint64_t i=q[qh]; qh=(qh+1)%qcap; inq[i]=0; E a=tab[i];
    for(int b=0;b<2;b++){ long ns=a.s+(b?(qq-p):-p); if(ns<=0) continue;
      if(b){int ok=1; for(int d=1;d<=D&&(K-1)*d<=a.len;d++){ int all=1; for(int j=1;j<K;j++){ if(!(int)((a.m>>(j*d-1))&1)){all=0;break;} } if(all){ok=0;break;} } if(!ok) continue;}
      u128 nm=((a.m<<1)|b)&wm; int nl=a.len<W?a.len+1:W;
      int64_t j=find(nm,nl,1); if(j==-2){ab=2;break;}
      if(ns>tab[j].s){ tab[j].s=ns; relax++; if(ns>maxs)maxs=ns; if(ns>CAP){ab=1;break;} if(push(j)<0){ab=3;break;} }
    }
    if(ab)break; }
  /* independent final invariant check */
  long bad=0; if(!ab){ for(uint64_t i=0;i<cap_t;i++){ if(tab[i].len<0||tab[i].s<0) continue; E a=tab[i];
      for(int b=0;b<2;b++){ long ns=a.s+(b?(qq-p):-p); if(ns<=0) continue;
        if(b){int ok=1; for(int d=1;d<=D&&(K-1)*d<=a.len;d++){ int all=1; for(int j=1;j<K;j++){ if(!(int)((a.m>>(j*d-1))&1)){all=0;break;} } if(all){ok=0;break;} } if(!ok) continue;}
        u128 nm=((a.m<<1)|b)&wm; int nl=a.len<W?a.len+1:W; int64_t j=find(nm,nl,0); if(j<0||tab[j].s<ns) bad++; } } }
  printf("{\"k\":%d,\"D\":%d,\"p\":%ld,\"q\":%ld,\"bounded\":%s,\"abort\":%d,\"histories\":%llu,\"relaxations\":%llu,\"max_label\":%ld,\"invariant_failures\":%ld}\n",K,D,p,qq,(ab||bad)?"false":"true",ab,(unsigned long long)used,(unsigned long long)relax,maxs,bad);
  return (ab||bad)?1:0; }
