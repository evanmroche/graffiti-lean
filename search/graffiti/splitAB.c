#include "g6.h"
int main(){ char line[256]; long cnt=0,failA=0; double worstA=-1e9, worstB=-1e9; char wa[256]="",wb[256]=""; long nB=0;
  while(fgets(line,256,stdin)){ line[strcspn(line,"\n")]=0; Graph g; readg6(line,&g); int n=g.n; int P=pathnum(&g), r=radius(&g); long L=0; for(int v=0;v<n;v++) L+=mis(&g,g.adj[v]); cnt++;
    double exA = 2.0*L - (double)n*(P+1); if(exA>worstA){worstA=exA; strcpy(wa,line);} if(exA>0) failA++;
    if(P<=2*r){ nB++; double exB=(double)L - (double)n*(P-r); exB/=n; if(exB>worstB){worstB=exB; sprintf(wb,"%s P=%d r=%d lavg=%.3f",line,P,r,(double)L/n);} } }
  printf("graphs=%ld  (A) 2*sum l <= n(P+1): failures=%ld worst=%.0f [%s]   (B) regime P<=2r: %ld graphs, max (lavg-(P-r))=%.4f [%s]\n",cnt,failA,worstA,wa,nB,worstB,wb); }
