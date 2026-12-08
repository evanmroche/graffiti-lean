#include "common.h"
// averaged BFS orientation over roots in R. mode 0: R=all vertices; mode 1: R=centers
// received(u) = (1/|R|) sum_{v in N(u)} w(uv) * (#roots closer to v + #equidistant/2)
int D[64][64];
int main(int argc,char**argv){
  int mode=atoi(argv[2]); long cnt=0,bad=0; double worst=-1e9;
  FORG(argv[1])
    int n=G.n; int ecc[64]; int r=eccs(&G,ecc); int P=pathnum(&G); int k=P-r;
    for(int v=0;v<n;v++) distrow(&G,v,D[v]);
    int R[64],nr=0; for(int v=0;v<n;v++) if(mode==0 || ecc[v]==r) R[nr++]=v;
    int fail=0; double mx=-1e9;
    for(int u=0;u<n;u++){ double rec=0; u64 t=G.adj[u]; while(t){int v=ctz(t);t&=t-1; double w=popc(G.adj[u]&G.adj[v])?1:2;
        double c=0; for(int i=0;i<nr;i++){int q=R[i]; if(D[q][v]<D[q][u]) c+=1; else if(D[q][v]==D[q][u]) c+=0.5;} rec+=w*c/nr; }
      if(rec-k>mx) mx=rec-k; if(rec>k+1e-9) fail=1; }
    if(mx>worst) worst=mx;
    cnt++; if(fail){ bad++; if(bad<=3){ printf("FAIL k=%d P=%d r=%d excess=%.3f: ",k,P,r,mx); printg(&G);} }
  ENDG
  printf("graphs=%ld fail=%ld worst(rec-k)=%.4f\n",cnt,bad,worst);
}
