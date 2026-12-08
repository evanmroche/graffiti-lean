#include "lib.h"
int main(){ char line[256]; long cnt=0; long hh[20]={0}; long nl3[20]={0}; long hn[20]={0}; long lowhigh[10]={0}; int maxh=0; char wh[256];
  while(fgets(line,256,stdin)){ line[strcspn(line,"\n")]=0; Graph g; readg6(line,&g); int n=g.n; Info I; info(&g,&I,1); if(I.rad!=3||I.p>6) continue; cnt++;
    int nh=0; for(int v=0;v<n;v++) if(I.l[v]>=4){ nh++; int k=0; u64 t=g.adj[v]; while(t){int u=ctz(t); t&=t-1; if(I.l[u]>=3) k++;} nl3[k]++; }
    if(nh>maxh){maxh=nh; strcpy(wh,line);} hh[nh>19?19:nh]++;
    for(int u=0;u<n;u++) if(I.l[u]<=2){ int k=0; u64 t=g.adj[u]; while(t){int v=ctz(t); t&=t-1; if(I.l[v]>=4) k++;} lowhigh[k]++; }
    // high vertices with l(v)>=3 nbrs >=? 
  }
  printf("graphs %ld\n#high(l>=4) per graph:",cnt); for(int i=0;i<20;i++) if(hh[i]) printf(" %d:%ld",i,hh[i]); printf("  (max %d at %s)\n",maxh,wh);
  printf("#nbrs with l>=3 of a high vertex:"); for(int i=0;i<20;i++) if(nl3[i]) printf(" %d:%ld",i,nl3[i]); printf("\n");
  printf("#high nbrs of a low vertex (l<=2):"); for(int i=0;i<10;i++) if(lowhigh[i]) printf(" %d:%ld",i,lowhigh[i]); printf("\n");
}
