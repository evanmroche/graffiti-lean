// Independent verification of crystal uniqueness for m=n+1 <= 10^E (E<=37), via the family parametrisation
//   m(w,i) = w*T*(T-1),  T = t_{i+1}(w-2),  t_0=0, t_1=2, t_{k+1} = (w-2) t_k - t_{k-1} + 2,   w>=3, i>=1.
// i=1 gives m = 2w(w-1)(2w-3), strictly increasing in w, so a collision needs an i>=2 member.
// Store all i>=2 members, sort, report duplicates; test each against the i=1 family by exact integer cube-root search.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef unsigned __int128 u128;
typedef struct { u128 m; uint64_t w; uint64_t i; } E;
static int cmp(const void*a,const void*b){ u128 x=((const E*)a)->m,y=((const E*)b)->m; return x<y?-1:(x>y); }
static void pr(u128 x){ char s[64]; int k=0; if(!x){printf("0");return;} while(x){s[k++]='0'+(int)(x%10);x/=10;} while(k) putchar(s[--k]); }
static u128 f1(u128 w){ return 2*w*(w-1)*(2*w-3); }
// WARNING: the w=4 family has polynomial growth (about (LIM/4)^(1/4) entries). E=30 already uses 1.1 GB.
// E>=32 exhausts the machine. The guard below refuses E>26. Do not remove it.
int main(int argc,char**argv){ if(argc<2 || atoi(argv[1])>26){fprintf(stderr,"refusing: exponent too large\n"); return 1;}
  int ex=atoi(argv[1]); u128 LIM=1; for(int k=0;k<ex;k++) LIM*=10;
  size_t cap=1<<20,cnt=0; E*v=malloc(cap*sizeof(E)); if(!v) return 1;
  for(uint64_t w=4;;w++){
    u128 j=w-2, tp=2, t=2*(u128)w-2;          // (t_1,t_2)
    u128 tn=j*t-tp+2; tp=t; t=tn;              // t = t_3: first i>=2 member has T=t_3
    if((u128)w*t*(t-1)>LIM) break;
    for(uint64_t i=2;;i++){
      u128 m=(u128)w*t*(t-1); if(m>LIM) break;
      if(cnt==cap){cap*=2; v=realloc(v,cap*sizeof(E)); if(!v) return 1;}
      v[cnt].m=m; v[cnt].w=w; v[cnt].i=i; cnt++;
      tn=j*t-tp+2; tp=t; t=tn;
      if(t > ((u128)1<<100)) break;  // m would exceed any LIM anyway
    }
  }
  qsort(v,cnt,sizeof(E),cmp);
  long dup=0,hit=0;
  for(size_t k=0;k<cnt;k++){
    if(k && v[k].m==v[k-1].m){dup++; printf("DUP m="); pr(v[k].m); printf(" (w=%lu,i=%lu) (w=%lu,i=%lu)\n",v[k].w,v[k].i,v[k-1].w,v[k-1].i);}
    // exact search for w1 with f1(w1)=m: f1 increasing for w1>=2
    u128 lo=2,hi=2; while(f1(hi)<v[k].m) hi*=2;
    while(lo<hi){ u128 mid=(lo+hi)/2; if(f1(mid)<v[k].m) lo=mid+1; else hi=mid; }
    if(f1(lo)==v[k].m){hit++; printf("HIT i=1 w="); pr(lo); printf(" vs (w=%lu,i=%lu)\n",v[k].w,v[k].i);}
  }
  printf("LIMIT 1e%d: i>=2 members %zu, duplicates %ld, collisions with i=1 family %ld\n",ex,cnt,dup,hit);
  return 0;
}
