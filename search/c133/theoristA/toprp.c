#include "common.h"
// print graphs with given (r,P) and S >= thresh
int main(int argc,char**argv){
  int R=atoi(argv[2]), PP=atoi(argv[3]); int th=atoi(argv[4]); long cnt=0;
  FORG(argv[1])
    int n=G.n; int ecc[64]; int r=eccs(&G,ecc); if(r!=R) continue; 
    int S=0; for(int v=0;v<n;v++) S+=lloc(&G,v); if(S<th) continue;
    int P=pathnum(&G); if(P!=PP) continue;
    cnt++; if(cnt<=8){ printf("n=%d S=%d nk=%d degs:",n,S,n*(P-r)); for(int v=0;v<n;v++) printf("%d",popc(G.adj[v])); printf(" : "); printg(&G);} 
  ENDG
  printf("count=%ld\n",cnt);
}
