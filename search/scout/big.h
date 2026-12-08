// Invariants for larger graphs (n <= 32) via branch and bound. Implementation A2.
#include <stdint.h>
#include <string.h>
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
typedef uint32_t u32;
#define BMAX 32
#define BINF 1000000
static inline int bpopc(u32 x){ return __builtin_popcount(x); }
static inline int bctz(u32 x){ return __builtin_ctz(x); }
typedef struct { int n; u32 adj[BMAX]; } BG;
static int breadg6(const char*s, BG*g){ memset(g,0,sizeof *g); int n=s[0]-63; g->n=n; int k=1,bit=6,cur=0;
  for(int j=1;j<n;j++) for(int a=0;a<j;a++){ if(bit==6){ cur=s[k++]-63; bit=0; } if((cur>>(5-bit))&1){ g->adj[a]|=1u<<j; g->adj[j]|=1u<<a; } bit++; } return n; }
static void bwriteg6(FILE*f,const BG*g){ int n=g->n; char s[256]; int k=0; s[k++]=63+n; int cur=0,bit=0; for(int j=1;j<n;j++) for(int i=0;i<j;i++){ cur=(cur<<1)|((g->adj[i]>>j)&1); bit++; if(bit==6){ s[k++]=63+cur; cur=0; bit=0; } } if(bit){ cur<<=(6-bit); s[k++]=63+cur; } s[k]=0; fputs(s,f); }
static u32 ball(const BG*g){ return g->n==32?~0u:((1u<<g->n)-1); }
static int bconnected(const BG*g){ u32 all=ball(g); u32 seen=1, fr=1; while(fr){ u32 nx=0; u32 f=fr; while(f){int v=bctz(f); f&=f-1; nx|=g->adj[v];} nx&=~seen; seen|=nx; fr=nx; } return seen==all; }
// ---- total domination: B&B. state: D (chosen), undominated U = all - N(D)
static int tdBest; static const BG*tdG;
static void tdRec(u32 D, u32 U, int k){
  if(!U){ if(k<tdBest) tdBest=k; return; }
  if(k+1>=tdBest) return;
  // lower bound: each added vertex dominates at most maxdeg vertices of U
  int md=0; for(int v=0;v<tdG->n;v++){ int c=bpopc(tdG->adj[v]&U); if(c>md) md=c; }
  if(k+(bpopc(U)+md-1)/md>=tdBest) return;
  // choose undominated vertex with fewest neighbours (candidates)
  int bv=-1,bc=99; u32 t=U; while(t){int v=bctz(t); t&=t-1; int c=bpopc(tdG->adj[v]&~D); if(c<bc){bc=c;bv=v;}}
  if(bc==0) return; // impossible (all its neighbours already in D yet undominated?)
  u32 cand=tdG->adj[bv]&~D;
  // order candidates by coverage
  int cs[BMAX], cc=0; while(cand){ cs[cc++]=bctz(cand); cand&=cand-1; }
  for(int i=0;i<cc;i++) for(int j=i+1;j<cc;j++) if(bpopc(tdG->adj[cs[j]]&U)>bpopc(tdG->adj[cs[i]]&U)){ int x=cs[i]; cs[i]=cs[j]; cs[j]=x; }
  for(int i=0;i<cc;i++){ int u=cs[i]; tdRec(D|(1u<<u), U&~tdG->adj[u], k+1); }
}
static int totalDom(const BG*g){ tdG=g; tdBest=g->n+1; tdRec(0,ball(g),0); return tdBest; }
// ---- 2-domination: B&B. Decide vertices; state D, Out (decided not in D). Need: every v not in D has >=2 nbrs in D.
static int t2Best; static const BG*t2G;
static void t2Rec(u32 D, u32 Out, int k){
  if(k>=t2Best) return;
  u32 all=ball(t2G);
  // find violated / at-risk vertex: v not in D with <2 nbrs in D
  int bv=-1, bslack=99;
  u32 notD=all&~D; u32 t=notD;
  while(t){ int v=bctz(t); t&=t-1; int have=bpopc(t2G->adj[v]&D); if(have>=2) continue; int avail=bpopc(t2G->adj[v]&~D&~Out); int need=2-have;
    if(Out>>v&1){ if(avail<need) return; int sl=avail-need; if(sl<bslack){bslack=sl;bv=v;} }
    else { int sl=avail-need+1; if(sl<bslack){bslack=sl;bv=v;} } }
  if(bv<0){ if(k<t2Best) t2Best=k; return; }
  // branch: if bv undecided: put bv in D, or mark Out. if Out: add one of its available nbrs.
  if(!(Out>>bv&1)){ t2Rec(D|(1u<<bv),Out,k+1); t2Rec(D,Out|(1u<<bv),k); }
  else { u32 c=t2G->adj[bv]&~D&~Out; u32 excl=0; while(c){ int u=bctz(c); c&=c-1; t2Rec(D|(1u<<u),Out|excl,k+1); excl|=1u<<u; } }
}
static int twoDom(const BG*g){ t2G=g; t2Best=g->n+1; t2Rec(0,0,0); return t2Best; }
// ---- connected domination number -> Ls
static int cdBest; static const BG*cdG;
static void cdRec(u32 S, u32 frontier, u32 banned, int k){ // S connected; extend by frontier vertices
  u32 all=ball(cdG); u32 dom=S; u32 t=S; while(t){int v=bctz(t); t&=t-1; dom|=cdG->adj[v];}
  if(dom==all){ if(k<cdBest) cdBest=k; return; }
  if(k+1>=cdBest) return;
  u32 f=frontier&~banned; u32 b=banned;
  while(f){ int u=bctz(f); f&=f-1; cdRec(S|(1u<<u), (frontier|cdG->adj[u])&~S&~(1u<<u), b, k+1); b|=1u<<u; }
}
static int connDom(const BG*g){ cdG=g; cdBest=g->n; u32 banned=0; for(int s=0;s<g->n;s++){ cdRec(1u<<s, g->adj[s], banned|(1u<<s), 1); banned|=1u<<s; } return cdBest; }
static int leafNumber(const BG*g){ return g->n>=3 ? g->n-connDom(g) : 2; }
// ---- traceability via DP (n <= 24)
static u32*trReach=0; static int trCap=0;
static int traceableB(const BG*g){ int n=g->n; if(n>24) return -1; u32 NSB=1u<<n; if(trCap<(int)NSB){ free(trReach); trReach=malloc(sizeof(u32)*NSB); trCap=NSB; }
  trReach[0]=0; for(u32 S=1;S<NSB;S++){ if(!(S&(S-1))){ trReach[S]=S; continue; } u32 r=0; u32 t=S; while(t){int v=bctz(t); t&=t-1; if(g->adj[v]&trReach[S&~(1u<<v)]) r|=1u<<v;} trReach[S]=r; }
  return trReach[NSB-1]!=0; }
static int cmpintB(const void*a,const void*b){ return *(int*)a-*(int*)b; }
static int annihilationB(const BG*g){ int d[BMAX]; int m=0; for(int v=0;v<g->n;v++){ d[v]=bpopc(g->adj[v]); m+=d[v]; } m/=2; qsort(d,g->n,sizeof(int),cmpintB); int s=0,k=0; for(int i=0;i<g->n;i++){ s+=d[i]; if(s<=m) k=i+1; else break; } return k; }
static int hasC4B(const BG*g){ for(int a=0;a<g->n;a++) for(int b=a+1;b<g->n;b++) if(bpopc(g->adj[a]&g->adj[b])>=2) return 1; return 0; }
static int secondSmallestDeg(const BG*g){ int d[BMAX]; for(int v=0;v<g->n;v++) d[v]=bpopc(g->adj[v]); qsort(d,g->n,sizeof(int),cmpintB); return d[1]; }
