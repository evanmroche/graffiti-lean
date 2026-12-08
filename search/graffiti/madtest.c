#include "g6.h"
// For each graph: k = path - rad; check for all S: sum_{e in S} w(e) <= |S| k, w(e)=2-[e in triangle of G]
int main(int argc,char**argv){ char line[256]; long cnt=0,fail=0; double worst=-1e9; char wl[256]="";
  while(fgets(line,256,stdin)){ line[strcspn(line,"\n")]=0; Graph g; readg6(line,&g); int n=g.n; int k=pathnum(&g)-radius(&g);
    // triangle edges
    u64 tri[64]; for(int a=0;a<n;a++){ tri[a]=0; u64 t=g.adj[a]; while(t){int b=ctz(t); t&=t-1; if(g.adj[a]&g.adj[b]) tri[a]|=1ULL<<b; } }
    cnt++; int bad=0;
    for(u64 S=1;S<(1ULL<<n);S++){ int s=popc(S); long W=0; u64 t=S; while(t){int a=ctz(t); t&=t-1; W+= 2*popc(g.adj[a]&S) - popc(tri[a]&S); } // counts each edge twice
      W/=2; double ex=(double)W - (double)s*k; if(ex>worst){worst=ex; strcpy(wl,line);} if(ex>0){bad=1;} }
    if(bad){ fail++; if(fail<=5) printf("FAIL %s k=%d\n",line,k); }
  }
  printf("graphs=%ld failing=%ld worst excess=%.1f (%s)\n",cnt,fail,worst,wl);
}
