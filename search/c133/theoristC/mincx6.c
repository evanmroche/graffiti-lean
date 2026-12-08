// graphs satisfying the proven structure of a minimal counterexample to Q(6,3): 3-core (c>=4), no two adjacent degree-2 vertices,
// every vertex v of degree>=3 has d2(v) <= 2l(v)-t(v)-4 ; list those with p<=6 (and with p<=7 for curiosity)
#include "lib.h"
int main(int argc,char**argv){ char line[256]; int P=atoi(argv[1]); long cnt=0;
  while(fgets(line,256,stdin)){ line[strcspn(line,"\n")]=0; Graph g; readg6(line,&g); int n=g.n; Info I; info(&g,&I,0); int ok=1;
    for(int v=0;v<n&&ok;v++){ if(2*I.l[v]-I.t[v]<4) ok=0; }
    for(int v=0;v<n&&ok;v++){ int d2=0; u64 t=g.adj[v]; while(t){int u=ctz(t); t&=t-1; if(I.deg[u]==2) d2++;} if(I.deg[v]==2 && d2>0) ok=0; if(I.deg[v]>=3 && d2>2*I.l[v]-I.t[v]-4) ok=0; }
    if(!ok) continue; int p=pathnum(&g); if(p>P) continue; cnt++;
    printf("%s n=%d L=%ld L-3n=%ld p=%d r=%d degs:",line,n,I.L,I.L-3*n,p,I.rad); for(int v=0;v<n;v++) printf("%d",I.deg[v]); printf("\n"); }
  printf("count %ld\n",cnt); }
