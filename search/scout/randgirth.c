// random greedy C4-free graphs with max degree D (optionally triangle-free); report rad+lavg-path
#include "../graffiti/inv.h"
static unsigned long long rs=88172645463325252ULL;
static inline unsigned long long xr(){ rs^=rs<<13; rs^=rs>>7; rs^=rs<<17; return rs; }
static int canAdd(const Graph*g,int u,int v,int tri){ if(u==v||(g->adj[u]>>v&1)) return 0; if(!tri && (g->adj[u]&g->adj[v])) return 0;
  u64 Nu=g->adj[u]&~(1ULL<<v), Nv=g->adj[v]&~(1ULL<<u); u64 t=Nu; while(t){int x=ctz(t); t&=t-1; if(g->adj[x]&Nv&~(1ULL<<x)) return 0;} return 1; }
int main(int argc,char**argv){ int n=atoi(argv[1]), D=atoi(argv[2]), tri=atoi(argv[3]), reps=atoi(argv[4]); rs^=atoll(argv[5])*0x9E3779B97F4A7C15ULL;
  double best=-1e9;
  for(int r=0;r<reps;r++){ Graph g; memset(&g,0,sizeof g); g.n=n;
    int pairs[64*64][2], np=0; for(int a=0;a<n;a++) for(int b=a+1;b<n;b++){ pairs[np][0]=a; pairs[np][1]=b; np++; }
    for(int i=np-1;i>0;i--){ int j=xr()%(i+1); int t0=pairs[i][0],t1=pairs[i][1]; pairs[i][0]=pairs[j][0]; pairs[i][1]=pairs[j][1]; pairs[j][0]=t0; pairs[j][1]=t1; }
    for(int i=0;i<np;i++){ int u=pairs[i][0], v=pairs[i][1]; if(popc(g.adj[u])>=D||popc(g.adj[v])>=D) continue; if(canAdd(&g,u,v,tri)) addE(&g,u,v); }
    int rad=radius(&g); if(rad<0) continue; if(hasC4(&g)){ printf("BUG\n"); continue; }
    double l=lavg(&g); int p=pathnum(&g); double sc=rad+l-p;
    if(sc>best){ best=sc; printf("n=%d D=%d tri=%d rad=%d lavg=%.3f path=%d score=%.3f m=",n,D,tri,rad,l,p,sc); int m=0; for(int v=0;v<n;v++) m+=popc(g.adj[v]); printf("%d\n",m/2); fflush(stdout); }
  } }
