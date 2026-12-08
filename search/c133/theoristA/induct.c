#include "common.h"
// For each G: exists non-cut x with  drop(x) <= k(G) + (n-1)*(k(G)-k(G-x)) ?  drop = SumL(G)-SumL(G-x)
static int sumL(const Graph*g){ int s=0; for(int v=0;v<g->n;v++) s+=lloc(g,v); return s; }
static void delv(const Graph*g,int x,Graph*h){ memset(h,0,sizeof *h); h->n=g->n-1; for(int a=0;a<g->n;a++){ if(a==x) continue; int A=a<x?a:a-1; u64 t=g->adj[a]&~(1ULL<<x); while(t){int b=ctz(t);t&=t-1; int B=b<x?b:b-1; h->adj[A]|=1ULL<<B;} } }
int main(int argc,char**argv){
  long cnt=0,bad=0;
  FORG(argv[1])
    int n=G.n; int ecc[64]; int r=eccs(&G,ecc); int P=pathnum(&G); int k=P-r; int S=sumL(&G);
    int ok=0;
    for(int x=0;x<n && !ok;x++){ Graph H; delv(&G,x,&H); int e2[64]; int r2=eccs(&H,e2); if(radius(&H)<0) continue; int P2=pathnum(&H); int k2=P2-r2;
      int drop=S-sumL(&H); if(drop <= k + (n-1)*(k-k2)) ok=1; }
    cnt++; if(!ok){ bad++; if(bad<=12){ printf("NOGOOD n=%d k=%d P=%d r=%d S=%d: ",n,k,P,r,S); printg(&G);} }
  ENDG
  printf("graphs=%ld nogood=%ld\n",cnt,bad);
}
