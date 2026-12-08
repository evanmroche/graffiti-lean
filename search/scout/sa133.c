// SA for WOWII 133 dense regime: maximise lavg over connected C4-free graphs with path <= P and rad >= R.
// Objective: rad + lavg - path (counterexample iff > 0). Usage: sa133 n avgdeg_init unused iters seed [T0]
#include "../graffiti/inv.h"
#include <math.h>
static unsigned long long rs=88172645463325252ULL;
static inline unsigned long long xr(){ rs^=rs<<13; rs^=rs>>7; rs^=rs<<17; return rs; }
static double ur(){ return (xr()>>11)*(1.0/9007199254740992.0); }
static int n, P, R;
// does an induced path with >= k vertices exist? (early exit)
static int found;
static void extk(const Graph*g,int end,u64 inpath,u64 forb,int len,int k){
  if(found) return; if(len>=k){ found=1; return; }
  u64 all=(g->n==64)?~0ULL:((1ULL<<g->n)-1);
  if(len+popc(all&~inpath&~forb)<k) return;
  u64 cand=g->adj[end]&~inpath&~forb;
  while(cand && !found){ int v=ctz(cand); cand&=cand-1; extk(g,v,inpath|(1ULL<<v),forb|(g->adj[end]&~(1ULL<<v)),len+1,k); }
}
static int pathAtLeast(const Graph*g,int k){ found=0; for(int s=0;s<g->n && !found;s++) extk(g,s,1ULL<<s,0,1,k); return found; }
static int pathCapped(const Graph*g,int cap){ int p=P; if(!pathAtLeast(g,P+1)){ // exact below P+1
    while(p>1 && !pathAtLeast(g,p)) p--; return p; }
  p=P+1; while(p<cap && pathAtLeast(g,p+1)) p++; return p; }
static int connectedG(const Graph*g){ u64 all=(1ULL<<g->n)-1; if(g->n==64) all=~0ULL; u64 seen=1, fr=1; while(fr){ u64 nx=0, f=fr; while(f){int v=ctz(f); f&=f-1; nx|=g->adj[v];} nx&=~seen; seen|=nx; fr=nx; } return seen==all; }
static double lavgC4free(const Graph*g){ long s=0; for(int v=0;v<g->n;v++){ int d=popc(g->adj[v]); int t=0; u64 a=g->adj[v]; while(a){int x=ctz(a); a&=a-1; t+=popc(g->adj[x]&g->adj[v]);} s+=d-t/2; } return (double)s/g->n; }
static int canAdd(const Graph*g,int u,int v){ if(u==v || (g->adj[u]>>v&1)) return 0;
  // C4 through new edge: x in N(u)\{v}, y in N(v)\{u}, x~y or x==y? x==y is a triangle (fine). x~y -> C4 u-x-y-v.
  u64 Nu=g->adj[u]&~(1ULL<<v), Nv=g->adj[v]&~(1ULL<<u); u64 t=Nu; while(t){int x=ctz(t); t&=t-1; if(g->adj[x]&Nv&~(1ULL<<x)) return 0;}
  // also: two common neighbours of u and v would give C4 u-a-v-b already existing? no, that is a C4 without edge uv: impossible in C4-free g.
  return 1; }
typedef struct { double f, lavg; int rad, path; } Sc;
static int diamG(const Graph*g){ int best=0; for(int s=0;s<g->n;s++){ u64 seen=1ULL<<s, fr=seen; int d=0; while(1){ u64 nx=0,f=fr; while(f){int v=ctz(f); f&=f-1; nx|=g->adj[v];} nx&=~seen; if(!nx) break; seen|=nx; fr=nx; d++; } if(d>best) best=d; } return best; }
static int pathExact(const Graph*g){ int p=diamG(g)+1; while(pathAtLeast(g,p+1)) p++; return p; }
static Sc score(const Graph*g){ Sc s; s.lavg=lavgC4free(g); s.rad=radius(g); s.path=pathExact(g);
  s.f = s.rad + s.lavg - s.path; return s; }
static void printG(const Graph*g){ for(int a=0;a<g->n;a++) for(int b=a+1;b<g->n;b++) if(g->adj[a]>>b&1) printf(" %d-%d",a,b); }
int main(int argc,char**argv){
  n=atoi(argv[1]); P=atoi(argv[2]); R=atoi(argv[3]); long iters=atol(argv[4]); rs^=atoll(argv[5])*0x9E3779B97F4A7C15ULL; double T0=argc>6?atof(argv[6]):0.3;
  Graph g; memset(&g,0,sizeof g); g.n=n;
  for(int v=1;v<n;v++){ int u=xr()%v; addE(&g,u,v); } // random tree (C4-free)
  { int target=P*n/2, m=n-1, tries=0; while(m<target && tries<200000){ tries++; int u=xr()%n, v=xr()%n; if(canAdd(&g,u,v)){ addE(&g,u,v); m++; } } }
  Sc cur=score(&g), best=cur; Graph bestg=g; double bestScore=-1e9;
  for(long it=0;it<iters;it++){
    double T=T0*(1.0-(double)it/iters)+0.01;
    Graph h=g; int mv=xr()%10;
    if(mv<5){ int u=xr()%n, v=xr()%n; if(!canAdd(&h,u,v)) continue; addE(&h,u,v); }
    else if(mv<8){ int u=xr()%n; if(!h.adj[u]) continue; u64 a=h.adj[u]; int k=xr()%popc(a); int v=-1; while(k-->=0){ v=ctz(a); a&=a-1; } h.adj[u]&=~(1ULL<<v); h.adj[v]&=~(1ULL<<u); if(!connectedG(&h)) continue; }
    else { int u=xr()%n; if(!h.adj[u]) continue; u64 a=h.adj[u]; int k=xr()%popc(a); int v=-1; while(k-->=0){ v=ctz(a); a&=a-1; } h.adj[u]&=~(1ULL<<v); h.adj[v]&=~(1ULL<<u); int w=xr()%n; if(!canAdd(&h,u,w)){ continue; } addE(&h,u,w); if(!connectedG(&h)) continue; }
    Sc s=score(&h);
    if(s.f>=cur.f || ur()<exp((s.f-cur.f)/T)){ g=h; cur=s;
      double sc = s.rad + s.lavg - s.path; // true conjecture score
      if(sc>bestScore){ bestScore=sc; best=s; bestg=h; }
      if(sc>1e-9){ printf("COUNTEREXAMPLE n=%d rad=%d lavg=%.4f path=%d :",n,s.rad,s.lavg,s.path); printG(&h); printf("\n"); fflush(stdout); }
    }
  }
  printf("END n=%d P=%d R=%d best(rad+lavg-path)=%.4f rad=%d lavg=%.4f path=%d edges:",n,P,R,bestScore,best.rad,best.lavg,best.path); printG(&bestg); printf("\n");
}
