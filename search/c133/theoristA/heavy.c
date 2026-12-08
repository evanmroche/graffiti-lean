#include "common.h"
// stats on heavy vertices: for heavy v, count neighbours with l(u)<k, = k, >k
int main(int argc,char**argv){
  long cnt=0; long hist[20][20]; memset(hist,0,sizeof hist);
  int shown=0;
  FORG(argv[1])
    int n=G.n; int ecc[64]; int r=eccs(&G,ecc); int P=pathnum(&G); int k=P-r;
    int l[64]; for(int v=0;v<n;v++) l[v]=lloc(&G,v);
    for(int v=0;v<n;v++) if(l[v]>k){
      int lo=0,eq=0,hi=0; double sl=0; u64 t=G.adj[v]; while(t){int u=ctz(t);t&=t-1; if(l[u]<k){lo++; sl+=k-l[u];} else if(l[u]==k) eq++; else hi++;}
      int ex=l[v]-k;
      if(lo<ex && shown<10){ shown++; printf("v=%d l=%d k=%d P=%d r=%d ecc=%d lo=%d eq=%d hi=%d : ",v,l[v],k,P,r,ecc[v],lo,eq,hi); printg(&G);} 
      if(lo-ex+5>=0 && lo-ex+5<20) hist[k][lo-ex+5]++;
    }
  ENDG
  for(int k=0;k<20;k++){ int any=0; for(int j=0;j<20;j++) if(hist[k][j]) any=1; if(!any) continue; printf("k=%d: ",k); for(int j=0;j<20;j++) if(hist[k][j]) printf("[lo-ex=%d]%ld ",j-5,hist[k][j]); printf("\n"); }
}
