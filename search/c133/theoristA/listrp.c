#include "common.h"
// list graphs with given r,P ; print sumL vs n*k and edges (limit)
int main(int argc,char**argv){
  int R=atoi(argv[2]), PP=atoi(argv[3]); int lim=argc>4?atoi(argv[4]):5; long cnt=0; int mx=-1000;
  FORG(argv[1])
    int n=G.n; int ecc[64]; int r=eccs(&G,ecc); if(r!=R) continue; int P=pathnum(&G); if(P!=PP) continue;
    int S=0; for(int v=0;v<n;v++) S+=lloc(&G,v); int k=P-r;
    cnt++; if(S-n*k>mx) mx=S-n*k; if(cnt<=lim){ printf("n=%d S=%d nk=%d : ",n,S,n*k); printg(&G);} 
  ENDG
  printf("count=%ld max(S-nk)=%d\n",cnt,mx);
}
