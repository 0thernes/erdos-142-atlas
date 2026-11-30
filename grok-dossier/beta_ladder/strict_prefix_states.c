/* Grok strict-prefix upper certificate with state merging (works when the positive language is infinite).
   Claim: if every legal word whose nonempty prefixes all have score q*ones-p*len > 0 has score <= M,
   then every legal word has score <= M, so beta_3([D]) <= p/q.  The positive language is explored as a
   graph on states (last min(len,2D) bits, len capped at 2D, score); legality of the next bit depends only
   on the last 2D bits, so this graph is exact.  Aborts (exit 1) if a score exceeds CAP or states exceed MAXS. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
typedef unsigned __int128 u128; typedef struct {u128 m; int32_t len, s;} St;
static int D; static long p,q;
static St *tab; static uint64_t cap_t; static uint64_t used=0;
static St *queue; static uint64_t qh=0,qt=0, MAXS;
static uint64_t h(St a){uint64_t x=((uint64_t)a.m ^ (uint64_t)(a.m>>64)*0xD6E8FEB86659FD93ULL)*0x9E3779B97F4A7C15ULL ^ ((uint64_t)a.len<<40) ^ (uint64_t)(uint32_t)a.s*0xC2B2AE3D27D4EB4FULL; x^=x>>29; x*=0xBF58476D1CE4E5B9ULL; x^=x>>32; return x;}
static int insert(St a){ uint64_t i=h(a)&(cap_t-1); while(tab[i].len>=0){ if(tab[i].m==a.m&&tab[i].len==a.len&&tab[i].s==a.s) return 0; i=(i+1)&(cap_t-1);} tab[i]=a; used++; return 1; }
int main(int c,char**v){
  if(c<4){fprintf(stderr,"usage: upper2 D p q [CAP] [log2tab]\n");return 2;}
  D=atoi(v[1]);p=atol(v[2]);q=atol(v[3]); long CAP=c>4?atol(v[4]):100000; int lg=c>5?atoi(v[5]):24;
  if(2*D>127){fprintf(stderr,"D too large for 64-bit window\n");return 2;}
  cap_t=1ULL<<lg; MAXS=cap_t/2; tab=malloc(sizeof(St)*cap_t); queue=malloc(sizeof(St)*MAXS);
  for(uint64_t i=0;i<cap_t;i++)tab[i].len=-1;
  int W=2*D; u128 wmask=(((u128)1)<<W)-1;
  St s0={0,0,0}; insert(s0); queue[qt++]=s0; long maxs=0; St best=s0; int aborted=0;
  while(qh<qt){ St a=queue[qh++];
    for(int b=0;b<2;b++){
      St n; long ns = a.s + (b? (q-p) : -p);
      if(ns<=0) continue;
      if(b){ int ok=1; for(int d=1;d<=D && 2*d<=a.len; d++){ if(((int)((a.m>>(d-1))&1)) && ((int)((a.m>>(2*d-1))&1))){ok=0;break;} } if(!ok) continue; }
      n.m=((a.m<<1)|b)&wmask; n.len=a.len<W?a.len+1:W; n.s=ns;
      if(ns>CAP){aborted=1;break;}
      if(insert(n)){ if(qt>=MAXS){aborted=2;break;} queue[qt++]=n; if(ns>maxs){maxs=ns;best=n;} }
    }
    if(aborted)break;
  }
  printf("{\"D\":%d,\"p\":%ld,\"q\":%ld,\"bounded\":%s,\"abort\":%d,\"states\":%llu,\"max_score\":%ld}\n",D,p,q,aborted?"false":"true",aborted,(unsigned long long)qt,maxs);
  return aborted?1:0; }
