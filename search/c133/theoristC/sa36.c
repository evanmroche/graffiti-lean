// SA over C4-free connected graphs with rad=R and path<=P; objective: mode0 = lavg ; mode1 = max D2 final charge
#include "lib.h"
#include <math.h>
static u64 rs; static inline u64 rnd(){ rs^=rs<<13; rs^=rs>>7; rs^=rs<<17; return rs; }
static inline double urand(){ return (rnd()>>11)*(1.0/9007199254740992.0); }
static int canAdd(const Graph*g,int a,int b){ if(g->adj[a]>>b&1) return 0; u64 Nb=g->adj[b]&~(1ULL<<a), Na=g->adj[a]&~(1ULL<<b); u64 t=Nb; while(t){int c=ctz(t); t&=t-1; if(g->adj[c]&Na&~(1ULL<<c)) return 0;} return 1; }
static int R,P,mode;
static double obj(Graph*g){ int r=radius(g); if(r<0) return -1e9; int n=g->n; int l[64]; long L=0; for(int v=0;v<n;v++){ int d=popc(g->adj[v]); int t=0; u64 a=g->adj[v]; while(a){int u=ctz(a); a&=a-1; t+=popc(g->adj[u]&g->adj[v]);} l[v]=d-t/2; L+=l[v]; }
  double pen=0; if(r!=R) pen+=10*abs(r-R);
  double val;
  if(mode==0) val=(double)L/n; else { double fin[64]; for(int v=0;v<n;v++) fin[v]=l[v]; for(int v=0;v<n;v++){ if(l[v]<4) continue; int low=0; u64 t=g->adj[v]; while(t){int u=ctz(t); t&=t-1; if(l[u]<=2) low++;} if(low==0){ fin[v]+=0; val=100; } t=g->adj[v]; while(t){int u=ctz(t); t&=t-1; if(l[u]<=2&&low>0){ fin[u]+=(double)(l[v]-3)/low; fin[v]-=(double)(l[v]-3)/low; }} if(low==0) fin[v]+=5; }
    double mx=0; for(int v=0;v<n;v++) if(fin[v]>mx) mx=fin[v]; val=mx; }
  if(pen==0){ int p=pathnum(g); if(p>P) pen+=10*(p-P); }
  return val-pen; }
int main(int argc,char**argv){ int nmin=atoi(argv[1]),nmax=atoi(argv[2]); long steps=atol(argv[3]); rs=atol(argv[4])*2654435761ULL|1; R=atoi(argv[5]); P=atoi(argv[6]); mode=atoi(argv[7]); int reps=atoi(argv[8]);
  double gbest=-1e9;
  for(int rep=0;rep<reps;rep++){ int n=nmin+rnd()%(nmax-nmin+1); Graph g; memset(&g,0,sizeof g); g.n=n; for(int v=1;v<n;v++){ int u=rnd()%v; addE(&g,u,v);} 
    double s=obj(&g);
    for(long st=0;st<steps;st++){ double T=0.5*(1-(double)st/steps)+0.01; int a=rnd()%n,b=rnd()%n; if(a==b) continue; Graph h=g; if(h.adj[a]>>b&1){h.adj[a]&=~(1ULL<<b); h.adj[b]&=~(1ULL<<a);} else { if(!canAdd(&h,a,b)) continue; addE(&h,a,b);} 
      double s2=obj(&h); if(s2<-1e8) continue; if(s2>=s||urand()<exp((s2-s)/T)){ g=h; s=s2; }
      if(s>gbest+1e-9 && s>-1){ gbest=s; printf("rep=%d n=%d obj=%.4f :",rep,n,s); for(int x=0;x<n;x++) for(int y=x+1;y<n;y++) if(g.adj[x]>>y&1) printf(" %d-%d",x,y); printf("\n"); fflush(stdout);} } }
}
