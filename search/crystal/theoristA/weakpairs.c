// Enumerate weak pairs (a<b odd, (a+b)|(ab+1)) for odd a<A, record n=ab, strong flag ((u+1)|(a+b)).
// Sort by n, report n with >=2 weak pairs and classify which are strong.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef unsigned __int128 u128;
typedef struct { uint64_t n; uint32_t a; uint64_t b; int strong; } E;
static int cmp(const void*x,const void*y){ uint64_t p=((E*)x)->n,q=((E*)y)->n; if(p!=q) return p<q?-1:1; return ((E*)x)->a < ((E*)y)->a ? -1 : 1; }
int *spf;
int fac(uint64_t v, uint64_t *pr, int *ex){ int k=0; while(v>1){ uint64_t p=spf[v]; int e=0; while(v%p==0){v/=p;e++;} pr[k]=p; ex[k]=e; k++; } return k; }
int main(int argc,char**argv){
  long A=atol(argv[1]);
  spf=malloc(sizeof(int)*(A+2)); for(long i=0;i<A+2;i++) spf[i]=0;
  for(long i=2;i<A+2;i++) if(!spf[i]) for(long j=i;j<A+2;j+=i) if(!spf[j]) spf[j]=i;
  size_t cap=1<<22,cnt=0; E*v=malloc(cap*sizeof(E));
  for(long a=3;a<A;a+=2){
    uint64_t pr[64]; int ex[64]; int k=0;
    uint64_t p1[32]; int e1[32]; int k1=fac(a-1,p1,e1);
    uint64_t p2[32]; int e2[32]; int k2=fac(a+1,p2,e2);
    // merge
    for(int i=0;i<k1;i++){pr[k]=p1[i];ex[k]=e1[i];k++;}
    for(int i=0;i<k2;i++){ int f=0; for(int j=0;j<k;j++) if(pr[j]==p2[i]){ex[j]+=e2[i];f=1;} if(!f){pr[k]=p2[i];ex[k]=e2[i];k++;} }
    uint64_t N=(uint64_t)a*a-1;
    // enumerate divisors
    static uint64_t ds[200000]; int nd=1; ds[0]=1;
    for(int i=0;i<k;i++){ int cur=nd; uint64_t pp=1; for(int e=1;e<=ex[i];e++){ pp*=pr[i]; for(int j=0;j<cur;j++) ds[nd++]=ds[j]*pp; } }
    for(int i=0;i<nd;i++){ uint64_t P=ds[i]; if(P<=2*(uint64_t)a) continue; uint64_t b=P-a; uint64_t n=(uint64_t)a*b; uint64_t m=n+1; uint64_t u=m/P; // P|m guaranteed
      int strong = (P%(u+1)==0);
      if(cnt==cap){cap*=2; v=realloc(v,cap*sizeof(E));}
      v[cnt].n=n; v[cnt].a=a; v[cnt].b=b; v[cnt].strong=strong; cnt++; }
  }
  qsort(v,cnt,sizeof(E),cmp);
  long ndup=0, nss=0, nsw=0, nws=0, nww=0, nstrong=0;
  for(size_t i=0;i<cnt;i++) if(v[i].strong) nstrong++;
  for(size_t i=0;i+1<cnt;i++){
    size_t j=i; while(j+1<cnt && v[j+1].n==v[i].n) j++;
    if(j>i){ ndup++;
      for(size_t p=i;p<=j;p++) for(size_t q=p+1;q<=j;q++){ // v[p].a < v[q].a
        int s1=v[p].strong, s2=v[q].strong;
        if(s1&&s2){nss++; printf("STRONG-STRONG n=%lu a=%u c=%u\n",v[i].n,v[p].a,v[q].a);} else if(s1){nsw++; printf("smaller-a strong: n=%lu (a=%u,b=%lu) (c=%u,d=%lu)\n",v[i].n,v[p].a,v[p].b,v[q].a,v[q].b);} else if(s2){nws++; printf("larger-a strong: n=%lu (a=%u,b=%lu) (c=%u,d=%lu)\n",v[i].n,v[p].a,v[p].b,v[q].a,v[q].b);} else {nww++; printf("WW n=%lu (a=%u,b=%lu) (c=%u,d=%lu)\n",v[i].n,v[p].a,v[p].b,v[q].a,v[q].b);} }
      i=j; }
  }
  printf("A=%ld weak pairs=%zu strong=%ld  n with >=2 weak=%ld  pairs: SS=%ld S(smaller a)W=%ld WS=%ld WW=%ld\n",A,cnt,nstrong,ndup,nss,nsw,nws,nww);
  return 0;
}
