#include "common.h"
// weighted roots. mode: 0 all equal; 1 weight ecc; 2 weight 1/ecc; 3 peripheral only; 4 weight deg; 5 weight 1/deg; 6 weight ecc^2; 7 weight (ecc-r+1)
int D[64][64];
int main(int argc,char**argv){
  int mode=atoi(argv[2]); long cnt=0,bad=0; double worst=-1e9;
  FORG(argv[1])
    int n=G.n; int ecc[64]; int r=eccs(&G,ecc); int P=pathnum(&G); int k=P-r; int dm=0; for(int v=0;v<n;v++) if(ecc[v]>dm) dm=ecc[v];
    for(int v=0;v<n;v++) distrow(&G,v,D[v]);
    double wt[64], tw=0; for(int q=0;q<n;q++){ int d=popc(G.adj[q]); double x;
      switch(mode){case 0:x=1;break;case 1:x=ecc[q];break;case 2:x=1.0/ecc[q];break;case 3:x=(ecc[q]==dm);break;case 4:x=d;break;case 5:x=1.0/d;break;case 6:x=ecc[q]*ecc[q];break;default:x=ecc[q]-r+1;}
      wt[q]=x; tw+=x; }
    int fail=0; double mx=-1e9;
    for(int u=0;u<n;u++){ double rec=0; u64 t=G.adj[u]; while(t){int v=ctz(t);t&=t-1; double w=popc(G.adj[u]&G.adj[v])?1:2;
        double c=0; for(int q=0;q<n;q++){ if(D[q][v]<D[q][u]) c+=wt[q]; else if(D[q][v]==D[q][u]) c+=0.5*wt[q];} rec+=w*c/tw; }
      if(rec-k>mx) mx=rec-k; if(rec>k+1e-9) fail=1; }
    if(mx>worst) worst=mx;
    cnt++; if(fail){ bad++; }
  ENDG
  printf("mode %d graphs=%ld fail=%ld worst(rec-k)=%.4f\n",mode,cnt,bad,worst);
}
