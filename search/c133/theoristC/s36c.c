#include "lib.h"
int main(int argc,char**argv){ char line[256]; long hist[20][20]={{0}}; long cnt=0;
  while(fgets(line,256,stdin)){ line[strcspn(line,"\n")]=0; Graph g; readg6(line,&g); int n=g.n; Info I; info(&g,&I,1); if(I.rad!=3||I.p>6) continue; cnt++;
    int best=-1; for(int c=0;c<n;c++) if(I.ecc[c]==3 && (best<0 || I.deg[c]>I.deg[best])) best=c;
    int l3=0; for(int v=0;v<n;v++) if(I.d[best][v]==3) l3++; int L3=l3>19?19:l3; int dg=I.deg[best]>19?19:I.deg[best]; hist[dg][L3]++; 
    if(argc>1 && I.deg[best]>=4 && l3>=3) printf("%s deg=%d |L3|=%d L=%ld n=%d\n",line,I.deg[best],l3,I.L,n);
  }
  printf("r=3,p<=6: %ld graphs. rows: deg of best centre; cols |L3|\n",cnt); for(int d=0;d<20;d++){ int any=0; for(int k=0;k<20;k++) if(hist[d][k]) any=1; if(!any) continue; printf("deg %2d:",d); for(int k=0;k<12;k++) printf(" %6ld",hist[d][k]); printf("\n"); }
}
