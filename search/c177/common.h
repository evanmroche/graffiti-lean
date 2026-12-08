#include "../graffiti/g6.h"
static int conn(const Graph*g,u64 S){ if(!S) return 0; u64 seen=S&(-S),fr=seen; while(fr){u64 nx=0,t=fr; while(t){int v=ctz(t); t&=t-1; nx|=g->adj[v]&S;} nx&=~seen; seen|=nx; fr=nx;} return seen==S; }
static int bip(const Graph*g,u64 S){ int col[64]; for(int i=0;i<64;i++) col[i]=-1; u64 rem=S; while(rem){ int s=ctz(rem); col[s]=0; u64 fr=1ULL<<s, seen=fr; while(fr){ u64 nx=0,t=fr; while(t){int v=ctz(t); t&=t-1; u64 nb=g->adj[v]&S; u64 q=nb; while(q){int w=ctz(q); q&=q-1; if(col[w]<0){col[w]=1-col[v]; nx|=1ULL<<w;} else if(col[w]==col[v]) return 0;}} fr=nx&~seen; seen|=nx; } rem&=~seen; } return 1; }
static int indep(const Graph*g,u64 S){ u64 t=S; while(t){int v=ctz(t); t&=t-1; if(g->adj[v]&S) return 0;} return 1; }
static u64 dom(const Graph*g,u64 S){ u64 d=S,t=S; while(t){int v=ctz(t); t&=t-1; d|=g->adj[v];} return d; }
static int ncomp(const Graph*g,u64 S){ int c=0; while(S){ u64 seen=S&(-S),fr=seen; while(fr){u64 nx=0,t=fr; while(t){int v=ctz(t); t&=t-1; nx|=g->adj[v]&S;} nx&=~seen; seen|=nx; fr=nx;} S&=~seen; c++; } return c; }
static int sigma2(const Graph*g){ int n=g->n; int d[64]; for(int v=0;v<n;v++) d[v]=popc(g->adj[v]); for(int i=1;i<n;i++){int x=d[i],j=i-1; while(j>=0&&d[j]>x){d[j+1]=d[j];j--;} d[j+1]=x;} return d[1]; }
/* per-graph tables */
static char isInd[1<<16], isBip[1<<16], isCD[1<<16];
static void tables(const Graph*g){ int n=g->n; u64 all=(1ULL<<n)-1; for(u64 S=0;S<=all;S++){ isInd[S]=indep(g,S); isBip[S]=bip(g,S); isCD[S]= (S && dom(g,S)==all && conn(g,S)); } }
