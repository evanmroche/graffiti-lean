// Crystal uniqueness check for all m = n+1 <= 10^EX via families (see famcheck.c), memory-lean:
// pass 1 counts the i>=2 members, pass 2 stores only m (16 bytes each), then sort and scan.
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
typedef unsigned __int128 u128;
static u128 LIM;
static int cmp(const void*a,const void*b){ u128 x=*(u128*)a,y=*(u128*)b; return x<y?-1:x>y; }
static void pr(u128 x){ char s[64]; int k=0; if(!x){printf("0");return;} while(x){s[k++]='0'+(int)(x%10);x/=10;} while(k) putchar(s[--k]); }
static u128 f1(u128 w){ return 2*w*(w-1)*(2*w-3); }
// m = w*t*(t-1) <= LIM, computed without overflow: requires t <= LIM/(w*(t-1)) style check
static int fits(unsigned long w, u128 t){ if(t<2) return 1; u128 q=LIM/w; if(t-1==0) return 1; q/=(t-1); return t<=q; }
static u128 isqrt(u128 x){ if(!x) return 0; u128 r=(u128)sqrtl((long double)x); while(r*r>x) r--; while((r+1)*(r+1)<=x) r++; return r; }
// w=4 family: m = 4T(T-1), T = k(k+1), k>=2
static int in_w4(u128 m){ if(m%4) return 0; u128 q=m/4; u128 s=isqrt(1+4*q); if(s*s!=1+4*q) return 0; u128 T=(1+s)/2;
  u128 r=isqrt(1+4*T); if(r*r!=1+4*T) return 0; u128 k=(r-1)/2; return k>=2; }
static int in_i1(u128 m){ long double c=cbrtl((long double)m/4.0L); u128 w0=(u128)c;
  for(u128 w=(w0>3?w0-3:3); w<=w0+3; w++) if(f1(w)==m) return 1; return 0; }
static size_t walk(u128*out){
  size_t cnt=0;
  for(unsigned long w=5;;w++){
    u128 tp=2, t=2*(u128)w-2, tn;
    tn=(u128)(w-2)*t - tp + 2; tp=t; t=tn;           // t = t_3
    if(!fits(w,t)) break;                              // i=2 member exceeds limit: done (increasing in w)
    for(int i=2;;i++){
      if(!fits(w,t)) break;
      if(out) out[cnt]=(u128)w*t*(t-1);
      cnt++;
      tn=(u128)(w-2)*t - tp + 2; tp=t; t=tn;
    }
  }
  return cnt;
}
int main(int argc,char**argv){
  int ex=atoi(argv[1]); LIM=1; for(int k=0;k<ex;k++) LIM*=10;
  size_t cnt=walk(NULL);
  fprintf(stderr,"members with i>=2: %zu (%.1f MB)\n",cnt,cnt*16.0/1e6);
  u128*v=malloc(cnt*sizeof(u128)); if(!v){fprintf(stderr,"alloc failed\n");return 1;}
  walk(v); qsort(v,cnt,sizeof(u128),cmp);
  long dup=0,hit1=0;
  for(size_t k=0;k<cnt;k++){
    if(k && v[k]==v[k-1]){ dup++; printf("DUP m="); pr(v[k]); printf("\n"); }
    if(in_i1(v[k])){ hit1++; printf("HIT i=1 m="); pr(v[k]); printf("\n"); }
    if(in_w4(v[k])){ hit1++; printf("HIT w=4 m="); pr(v[k]); printf("\n"); }
  }
  // stream the w=4 family (T = k(k+1)) for k>=3 (k=2 is its i=1 member) against the i=1 family
  long w4=0;
  for(u128 k=3;;k++){ u128 T=k*(k+1); if(!fits(4,T)) break; u128 m=4*T*(T-1); w4++;
    if(in_i1(m)){ hit1++; printf("HIT w4 vs i=1 m="); pr(m); printf("\n"); } }
  fprintf(stderr,"w=4 members with i>=2 streamed: %ld\n",w4);
  printf("LIMIT n+1 <= 1e%d: members with i>=2: %zu, duplicates among them: %ld, equal to an i=1 or w=4 member (incl. w=4 vs i=1): %ld\n",ex,cnt,dup,hit1);
  return 0;
}
