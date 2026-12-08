// trees with gt == A+1; then add one or two edges creating C4 (distance-3 pairs) and test 298
#include "big.h"
static int dist[BMAX][BMAX];
static void apsp(const BG*g){ int n=g->n; for(int s=0;s<n;s++){ for(int t=0;t<n;t++) dist[s][t]=99; dist[s][s]=0; u32 seen=1u<<s, fr=seen; int d=0; while(fr){ u32 nx=0; u32 f=fr; while(f){int v=bctz(f); f&=f-1; nx|=g->adj[v];} nx&=~seen; if(!nx) break; d++; seen|=nx; fr=nx; u32 t=nx; while(t){int v=bctz(t); t&=t-1; dist[s][v]=d;} } } }
int main(int argc,char**argv){ char line[256]; long ext=0, tight=0, hits=0, near=0;
 while(fgets(line,sizeof line,stdin)){ line[strcspn(line,"\n")]=0; BG g; breadg6(line,&g); int n=g.n; int t=totalDom(&g), A=annihilationB(&g);
  if(t!=A+1) continue; ext++; apsp(&g);
  for(int a=0;a<n;a++) for(int b=a+1;b<n;b++) if(dist[a][b]==3){ BG h=g; h.adj[a]|=1u<<b; h.adj[b]|=1u<<a; int t2=totalDom(&h), A2=annihilationB(&h); int c=hasC4B(&h);
    if(t2>=A2+1 && c){ hits++; printf("HIT %s + (%d,%d) -> ",line,a,b); bwriteg6(stdout,&h); printf(" gt=%d A=%d\n",t2,A2); fflush(stdout);} if(t2==A2) near++; }
 }
 fprintf(stderr,"extremal trees=%ld hits=%ld near(gt=A)=%ld\n",ext,hits,near); }
