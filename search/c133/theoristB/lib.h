// theoristB helper library on top of inv.h / g6.h
#include "../../graffiti/g6.h"
typedef struct { int n; int d[64][64]; int ecc[64]; int rad, diam; int deg[64]; int l[64]; int t[64]; int m, T; int p; long L; } Info;
static void bfs_all(const Graph*g, Info*I){
  int n=g->n; I->rad=1<<30; I->diam=0;
  for(int s=0;s<n;s++){ for(int v=0;v<n;v++) I->d[s][v]=-1; I->d[s][s]=0; u64 seen=1ULL<<s, fr=seen; int dd=0;
    while(fr){ u64 nx=0,f=fr; while(f){int v=ctz(f); f&=f-1; nx|=g->adj[v];} nx&=~seen; if(!nx)break; dd++; seen|=nx; fr=nx; u64 q=nx; while(q){int v=ctz(q); q&=q-1; I->d[s][v]=dd;} }
    I->ecc[s]=dd; if(dd<I->rad)I->rad=dd; if(dd>I->diam)I->diam=dd; }
}
static void info(const Graph*g, Info*I, int dopath){
  int n=g->n; I->n=n; bfs_all(g,I); I->m=0; I->T=0; I->L=0;
  for(int v=0;v<n;v++){ I->deg[v]=popc(g->adj[v]); int t=0; u64 a=g->adj[v]; while(a){int u=ctz(a); a&=a-1; t+=popc(g->adj[u]&g->adj[v]);} t/=2; I->t[v]=t; I->l[v]=I->deg[v]-t; I->m+=I->deg[v]; I->T+=t; I->L+=I->l[v]; }
  I->m/=2; I->T/=3; I->p = dopath? pathnum(g) : -1;
}
// longest induced path with one endpoint fixed at s
static int bp_end;
static void ext2(const Graph*g, int end, u64 inpath, u64 forbidden, int len){
  if(len>bp_end) bp_end=len;
  u64 all = (g->n==64)?~0ULL:((1ULL<<g->n)-1);
  if(len + popc(all & ~inpath & ~forbidden) <= bp_end) return;
  u64 cand = g->adj[end] & ~inpath & ~forbidden;
  while(cand){ int v=ctz(cand); cand&=cand-1; u64 nf = forbidden | (g->adj[end] & ~(1ULL<<v)); ext2(g, v, inpath|(1ULL<<v), nf, len+1); }
}
static int endpath(const Graph*g, int s){ bp_end=1; ext2(g,s,1ULL<<s,0,1); return bp_end; }
static int nextline(FILE*f, Graph*g){ char line[256]; if(!fgets(line,256,f)) return 0; line[strcspn(line,"\n")]=0; readg6(line,g); return 1; }
static void printg(const Graph*g){ printf("n=%d:",g->n); for(int a=0;a<g->n;a++) for(int b=a+1;b<g->n;b++) if(g->adj[a]>>b&1) printf(" %d-%d",a,b); printf("\n"); }
