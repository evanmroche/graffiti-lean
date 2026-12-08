// Graph invariants for WOWII conjecture 133. n <= 64, adjacency as uint64 bitsets.
#include <stdint.h>
#include <string.h>
#include <stdio.h>
#include <stdlib.h>
typedef uint64_t u64;
typedef struct { int n; u64 adj[64]; } Graph;
static inline int popc(u64 x){ return __builtin_popcountll(x); }
static inline int ctz(u64 x){ return __builtin_ctzll(x); }

// eccentricities via BFS; returns -1 if disconnected
static int radius(const Graph*g){
  int best=1<<30; u64 all = (g->n==64)?~0ULL:((1ULL<<g->n)-1);
  for(int s=0;s<g->n;s++){
    u64 seen=1ULL<<s, fr=seen; int d=0;
    while(1){ u64 nx=0; u64 f=fr; while(f){int v=ctz(f); f&=f-1; nx|=g->adj[v];} nx&=~seen; if(!nx)break; seen|=nx; fr=nx; d++; }
    if(seen!=all) return -1;
    if(d<best) best=d;
  }
  return best;
}
// max independent set within vertex set S (simple branch)
static int mis(const Graph*g, u64 S){
  if(!S) return 0;
  // pick vertex of max degree within S
  int bv=-1,bd=-1; u64 t=S;
  while(t){int v=ctz(t); t&=t-1; int d=popc(g->adj[v]&S); if(d>bd){bd=d;bv=v;}}
  if(bd==0) return popc(S);
  if(bd<=1){ // matching + isolated: count components
    int c=0; u64 r=S; while(r){int v=ctz(r); r&=r-1; r&=~g->adj[v]; c++;} return c; }
  int a = 1+mis(g, S & ~(1ULL<<bv) & ~g->adj[bv]);
  int b = mis(g, S & ~(1ULL<<bv));
  return a>b?a:b;
}
static int hasC4(const Graph*g){
  for(int a=0;a<g->n;a++) for(int b=a+1;b<g->n;b++){ u64 c=g->adj[a]&g->adj[b]; if(popc(c)>=2) return 1; }
  return 0;
}
// longest induced path (number of vertices); DFS extending at one end, with both-end trick:
static int best_path;
static void ext(const Graph*g, int end, u64 inpath, u64 forbidden, int len){
  if(len>best_path) best_path=len;
  // candidates: neighbors of end not in path and not forbidden (forbidden = adjacent to some earlier path vertex)
  u64 cand = g->adj[end] & ~inpath & ~forbidden;
  // upper bound prune: len + number of available vertices
  u64 all = (g->n==64)?~0ULL:((1ULL<<g->n)-1);
  if(len + popc(all & ~inpath & ~forbidden) <= best_path) return;
  while(cand){ int v=ctz(cand); cand&=cand-1;
    // new forbidden: neighbors of end (other than v) become forbidden for future
    u64 nf = forbidden | (g->adj[end] & ~(1ULL<<v));
    ext(g, v, inpath|(1ULL<<v), nf, len+1);
  }
}
static int pathnum(const Graph*g){
  best_path = g->n>0?1:0;
  for(int s=0;s<g->n;s++){
    // start path at s; to avoid double counting require nothing (fine for small n)
    ext(g, s, 1ULL<<s, 0, 1);
  }
  return best_path;
}
static double lavg(const Graph*g){
  double s=0; for(int v=0;v<g->n;v++) s+=mis(g,g->adj[v]); return s/g->n;
}
static void addE(Graph*g,int a,int b){ g->adj[a]|=1ULL<<b; g->adj[b]|=1ULL<<a; }
