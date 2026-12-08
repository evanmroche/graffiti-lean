#include "common.h"
int main(int argc,char**argv){
  int mins[20]; for(int i=0;i<20;i++) mins[i]=1<<20; char ex[20][300]; int n0=0;
  FORG(argv[1])
    int n=G.n; n0=n; int ecc[64]; int r=eccs(&G,ecc); int P=pathnum(&G); int k=P-r;
    int S=0; for(int v=0;v<n;v++) S+=lloc(&G,v); int sl=n*k-S;
    if(sl>0 && sl<mins[k]){ mins[k]=sl; snprintf(ex[k],300,"%s",line); }
  ENDG
  for(int k=0;k<20;k++) if(mins[k]<(1<<20)) printf("n=%d k=%d min positive slack=%d  ex=%s\n",n0,k,mins[k],ex[k]);
}
