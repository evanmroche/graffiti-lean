// SA: find C4-free connected graphs with p<=6 satisfying the minimal-counterexample structure (i)-(iii) of Q(6,3), for given n.
// energy = 10*max(0,p-6) + structure violations ; report energy-0 graphs (with p==6 and p<=5 separately)
#include "lib.h"
#include <math.h>
static u64 rs; static inline u64 rnd(){ rs^=rs<<13; rs^=rs>>7; rs^=rs<<17; return rs; }
static inline double urand(){ return (rnd()>>11)*(1.0/9007199254740992.0); }
static int canAdd(const Graph*g,int a,int b){ if(g->adj[a]>>b&1) return 0; u64 Nb=g->adj[b]&~(1ULL<<a), Na=g->adj[a]&~(1ULL<<b); u64 t=Nb; while(t){int c=ctz(t); t&=t-1; if(g->adj[c]&Na&~(1ULL<<c)) return 0;} return 1; }
static int viol(const Graph*g){ int n=g->n; int deg[64],l[64],t[64]; for(int v=0;v<n;v++){ deg[v]=popc(g->adj[v]); int tt=0; u64 a=g->adj[v]; while(a){int u=ctz(a); a&=a-1; tt+=popc(g->adj[u]&g->adj[v]);} t[v]=tt/2; l[v]=deg[v]-t[v]; }
  int V=0; for(int v=0;v<n;v++){ int c=2*l[v]-t[v]; if(c<4) V+=4-c; int d2=0; u64 a=g->adj[v]; while(a){int u=ctz(a); a&=a-1; if(deg[u]==2) d2++;} if(deg[v]==2) V+=d2; else if(d2>c-4) V+=d2-(c-4); } return V; }
int main(int argc,char**argv){ int n=atoi(argv[1]); long steps=atol(argv[2]); rs=atol(argv[3])*2654435761ULL|1; int reps=atoi(argv[4]); int found6=0, found5=0;
  for(int rep=0;rep<reps;rep++){ Graph g; memset(&g,0,sizeof g); g.n=n; for(int v=1;v<n;v++){ int u=rnd()%v; addE(&g,u,v);} for(int k=0;k<2*n;k++){int a=rnd()%n,b=rnd()%n; if(a!=b&&canAdd(&g,a,b)) addE(&g,a,b);} 
    int p=pathnum(&g); double E = 10.0*(p>7?p-7:0) + viol(&g); if(radius(&g)<0) E+=100;
    for(long st=0;st<steps && E>0;st++){ double T=2.0*(1-(double)st/steps)+0.05; int a=rnd()%n,b=rnd()%n; if(a==b) continue; Graph h=g; if(h.adj[a]>>b&1){h.adj[a]&=~(1ULL<<b); h.adj[b]&=~(1ULL<<a);} else { if(!canAdd(&h,a,b)) continue; addE(&h,a,b);} 
      if(radius(&h)<0) continue; int V=viol(&h); double E2=V; if(E2<E+20){ int p2=pathnum(&h); E2+=10.0*(p2>7?p2-7:0);} else E2+=100; if(E2<=E||urand()<exp((E-E2)/T)){ g=h; E=E2; } }
    if(E==0){ Info I; info(&g,&I,1); if(I.p==6) found6++; else found5++; printf("n=%d FOUND p=%d r=%d L=%ld L-3n=%ld :",n,I.p,I.rad,I.L,I.L-3*n); for(int x=0;x<n;x++) for(int y=x+1;y<n;y++) if(g.adj[x]>>y&1) printf(" %d-%d",x,y); printf("\n"); fflush(stdout);} }
  printf("n=%d done: found p=6: %d, p<=5: %d\n",n,found6,found5); }
