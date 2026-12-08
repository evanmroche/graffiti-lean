#include "common.h"
// max avg l for each (k, r, P)
int main(int argc,char**argv){
  static double best[20][20]; static long c[20][20]; memset(best,0,sizeof best);
  int n0=0;
  FORG(argv[1])
    int n=G.n; n0=n; int ecc[64]; int r=eccs(&G,ecc); int P=pathnum(&G);
    int S=0; for(int v=0;v<n;v++) S+=lloc(&G,v);
    double a=(double)S/n; if(a>best[r][P]) best[r][P]=a; c[r][P]++;
  ENDG
  for(int r=1;r<20;r++) for(int P=1;P<20;P++) if(c[r][P]) printf("n=%d r=%d P=%d k=%d count=%ld max_lavg=%.4f  (k-max=%.3f)\n",n0,r,P,P-r,c[r][P],best[r][P],P-r-best[r][P]);
}
