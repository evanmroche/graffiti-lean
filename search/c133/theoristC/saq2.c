// SA: maximize L - f*n subject to path <= P (any radius, connected), report best; then peel to core (c(v)=2l-t <= f) and report D2 discharging on core
#include "lib.h"
#include <math.h>
static u64 rs; static inline u64 rnd(){ rs^=rs<<13; rs^=rs>>7; rs^=rs<<17; return rs; }
static inline double urand(){ return (rnd()>>11)*(1.0/9007199254740992.0); }
static int canAdd(const Graph*g,int a,int b){ if(g->adj[a]>>b&1) return 0; u64 Nb=g->adj[b]&~(1ULL<<a), Na=g->adj[a]&~(1ULL<<b); u64 t=Nb; while(t){int c=ctz(t); t&=t-1; if(g->adj[c]&Na&~(1ULL<<c)) return 0;} return 1; }
static int P; static double F;
static long Lof(const Graph*g){ long L=0; for(int v=0;v<g->n;v++){ int d=popc(g->adj[v]); int t=0; u64 a=g->adj[v]; while(a){int u=ctz(a); a&=a-1; t+=popc(g->adj[u]&g->adj[v]);} L+=d-t/2;} return L; }
static double obj(Graph*g){ if(radius(g)<0) return -1e9; double val=Lof(g)-F*g->n; int p=pathnum(g); if(p>P) val-=1000*(p-P); return val; }
int main(int argc,char**argv){ int nmin=atoi(argv[1]),nmax=atoi(argv[2]); long steps=atol(argv[3]); rs=atol(argv[4])*2654435761ULL|1; P=atoi(argv[5]); F=atof(argv[6]); int reps=atoi(argv[7]);
  double gbest=-1e9;
  for(int rep=0;rep<reps;rep++){ int n=nmin+rnd()%(nmax-nmin+1); Graph g; memset(&g,0,sizeof g); g.n=n; for(int v=1;v<n;v++){ int u=rnd()%v; addE(&g,u,v);} 
    double s=obj(&g);
    for(long st=0;st<steps;st++){ double T=1.0*(1-(double)st/steps)+0.02; int a=rnd()%n,b=rnd()%n; if(a==b) continue; Graph h=g; if(h.adj[a]>>b&1){h.adj[a]&=~(1ULL<<b); h.adj[b]&=~(1ULL<<a);} else { if(!canAdd(&h,a,b)) continue; addE(&h,a,b);} 
      double s2=obj(&h); if(s2<-1e8) continue; if(s2>=s||urand()<exp((s2-s)/T)){ g=h; s=s2; } }
    if(s>gbest-0.5){ if(s>gbest) gbest=s; Info I; info(&g,&I,1); printf("rep=%d n=%d L=%ld L-%.1fn=%.2f p=%d r=%d :",rep,n,I.L,F,I.L-F*n,I.p,I.rad); for(int x=0;x<n;x++) for(int y=x+1;y<n;y++) if(g.adj[x]>>y&1) printf(" %d-%d",x,y); printf("\n"); fflush(stdout);} }
}
