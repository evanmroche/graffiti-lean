// Simulated annealing / local search for counterexamples. Usage: sa CONJ n iters seed [T0]
// CONJ: 298 | 190 | 401b
#include "big.h"
#include <time.h>
static unsigned long long rs=88172645463325252ULL;
static inline unsigned long long xr(){ rs^=rs<<13; rs^=rs>>7; rs^=rs<<17; return rs; }
static double ur(){ return (xr()>>11)*(1.0/9007199254740992.0); }
static int conj=298;
// score: lower is better; < 0 means counterexample
static double score(const BG*g, int verbose){
  int n=g->n;
  if(conj==298){ int t=totalDom(g), A=annihilationB(g), c=!hasC4B(g); if(verbose) printf("gt=%d A=%d cC4=%d ",t,A,c);
    // tie-break: prefer graphs with small max degree & many deg<=2 (heuristic) -> tiny weight
    return (double)(A+c-t); }
  if(conj==190){ int s=secondSmallestDeg(g); int L=leafNumber(g); int tr=traceableB(g); if(verbose) printf("sigma=%d Ls=%d tr=%d ",s,L,tr);
    double h=(L+1)/2.0 - s; // need h<=0
    return (tr? 2.0:0.0) + (h>0? h: h*0.01) - 0.001; }
  return 0;
}
int main(int argc,char**argv){
  conj=atoi(argv[1]); int n=atoi(argv[2]); long iters=atol(argv[3]); rs^=atoll(argv[4])*0x9E3779B97F4A7C15ULL; double T0=argc>5?atof(argv[5]):0.6;
  BG g; memset(&g,0,sizeof g); g.n=n;
  // start: random tree + few edges
  for(int v=1;v<n;v++){ int u=xr()%v; g.adj[u]|=1u<<v; g.adj[v]|=1u<<u; }
  int extra = argc>6? atoi(argv[6]) : n/3; for(int i=0;i<extra;i++){ int a=xr()%n,b=xr()%n; if(a!=b){ g.adj[a]|=1u<<b; g.adj[b]|=1u<<a; } }
  double cur=score(&g,0), best=cur; BG bestg=g;
  for(long it=0; it<iters; it++){
    double T=T0*(1.0-(double)it/iters)+0.02;
    BG h=g; int a=xr()%n, b=xr()%n; if(a==b) continue;
    int mv=xr()%3;
    if(mv==0){ h.adj[a]^=1u<<b; h.adj[b]^=1u<<a; }
    else { // move an edge endpoint: remove edge a-x, add a-b
      u32 na=h.adj[a]; if(!na) continue; int k=xr()%bpopc(na); int x=-1; while(k-->=0){ x=bctz(na); na&=na-1; }
      if(x==b || (h.adj[a]>>b&1)) continue; h.adj[a]&=~(1u<<x); h.adj[x]&=~(1u<<a); h.adj[a]|=1u<<b; h.adj[b]|=1u<<a; }
    if(!bconnected(&h)) continue;
    double s=score(&h,0);
    if(s<=cur || ur()<exp(-(s-cur)/T)){ g=h; cur=s; if(s<best){ best=s; bestg=h; if(best< -1e-9){ printf("FOUND n=%d score=%.3f ",n,best); score(&bestg,1); bwriteg6(stdout,&bestg); printf("\n"); fflush(stdout); } } }
  }
  printf("END n=%d best=%.3f ",n,best); score(&bestg,1); bwriteg6(stdout,&bestg); printf("\n");
}
