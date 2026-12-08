#include "ginv.h"
static int eccSet(const G_t*g,u32 S){ int mx=0; for(int v=0;v<g->n;v++){ if(S>>v&1) continue; int d=INF; u32 t=S; while(t){int u=ctz(t); t&=t-1; if(g->dist[u][v]<d) d=g->dist[u][v];} if(d>mx) mx=d; } return mx; }
int main(){ char line[128]; while(fgets(line,sizeof line,stdin)){ line[strcspn(line,"\n")]=0; G_t g,H; readg6(line,&g); basic(&g); int n=g.n; memset(&H,0,sizeof H); H.n=n; for(int v=0;v<n;v++) for(int w=0;w<n;w++) if(w!=v&&g.dist[v][w]<=2) H.adj[v]|=1u<<w; basic(&H);
 SubInv si; subsetInv(&g,&si); subsetInv2(&g,&si); int Ls=n-si.gammac; u32 C2=H.C;
 printf("%s n=%d Ls=%d b=%d LHS=%d | C(G2)=%x |N_G2(C2)|=%d ecc_G2(C2)=%d RHS_G2=%d | |N_G(C2)|=%d ecc_G(C2)=%d RHS_G=%d | rad=%d diam=%d radG2=%d\n",line,n,Ls,si.b,Ls+si.b,C2,popc(Nset(&H,C2)),eccSet(&H,C2),popc(Nset(&H,C2))+2*eccSet(&H,C2),popc(Nset(&g,C2)),eccSet(&g,C2),popc(Nset(&g,C2))+2*eccSet(&g,C2),g.rad,g.diam,H.rad); } }
