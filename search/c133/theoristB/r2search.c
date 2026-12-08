#include "lib.h"
#include <time.h>
// random radius-2 C4-free graphs: centre 0, k children a_i, each with s_i grandchildren; random C4-free cross edges in B,
// optional sibling edges and A-matching. Report min of (p - r - lavg).
static u64 rs=88172645463325252ULL; static inline u64 rnd(){ rs^=rs<<13; rs^=rs>>7; rs^=rs<<17; return rs; }
static int canAdd(const Graph*g,int a,int b){ if(a==b||(g->adj[a]>>b&1)) return 0; u64 Nb=g->adj[b], Na=g->adj[a];
  if(popc(Na&Nb)>=1) { /* would create triangle; allowed only if no C4: common nbrs must be <=... */ }
  // adding ab creates C4 iff exists c in N(b)\{a}, d in N(a)\{b}, c~d, c!=d ; or a,b already have >=2 common nbrs? (C4 a-x-b-y not using edge ab exists already)
  u64 t=Nb; while(t){int c=ctz(t); t&=t-1; if(g->adj[c]&Na&~(1ULL<<c)) return 0;} return 1; }
int main(int argc,char**argv){ int iters=atoi(argv[1]); int nmax=atoi(argv[2]); rs^=(u64)time(NULL)*2654435761ULL; double best=1e9;
  for(int it=0;it<iters;it++){ Graph g; memset(&g,0,sizeof g); int k=3+rnd()%6; int n=1+k; int par[64];
    for(int i=1;i<=k;i++) addE(&g,0,i);
    for(int i=1;i<=k && n<nmax;i++){ int s=1+rnd()%5; for(int j=0;j<s && n<nmax;j++){ addE(&g,i,n); par[n]=i; n++; } }
    g.n=n; int tries=rnd()%(4*n*n+1); int sib=rnd()%2;
    for(int t=0;t<tries;t++){ int x=1+k+rnd()%(n-1-k), y=1+k+rnd()%(n-1-k); if(x==y) continue; if(par[x]==par[y] && !sib) continue; if(canAdd(&g,x,y)) addE(&g,x,y); }
    if(hasC4(&g)) continue; int r=radius(&g); if(r!=2) continue;
    Info I; info(&g,&I,1); double la=(double)I.L/n; double s=I.p-r-la;
    if(s<best || s<0.3){ if(s<best) best=s; printf("n=%d k=%d p=%d r=%d lavg=%.3f slack=%.3f\n",n,k,I.p,r,la,s); if(s<0.0) printg(&g); fflush(stdout);} }
}
