// General graph invariants for WOWII screening, n <= 12 (subset enumeration based).
// Implementation A (bitset / subset enumeration).
#include <stdint.h>
#include <string.h>
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
typedef uint64_t u64;
typedef uint32_t u32;
#define MAXN 12
#define NS (1<<MAXN)
#define INF 1000000
static inline int popc(u64 x){ return __builtin_popcountll(x); }
static inline int ctz(u64 x){ return __builtin_ctzll(x); }

typedef struct {
  int n, m; u32 adj[MAXN]; u32 all;
  int deg[MAXN];
  int dist[MAXN][MAXN];
  int ecc[MAXN], rad, diam; u32 C, B; // centers, periphery
  int girth; // INF if acyclic
} G_t;

static int readg6(const char*s, G_t*g){
  memset(g,0,sizeof *g); int n=s[0]-63; g->n=n; int k=1,bit=6,cur=0;
  for(int j=1;j<n;j++) for(int a=0;a<j;a++){ if(bit==6){ cur=s[k++]-63; bit=0; } if((cur>>(5-bit))&1){ g->adj[a]|=1u<<j; g->adj[j]|=1u<<a; } bit++; }
  return n;
}
static void basic(G_t*g){
  int n=g->n; g->all=(n==32)?~0u:((1u<<n)-1); g->m=0;
  for(int v=0;v<n;v++){ g->deg[v]=popc(g->adj[v]); g->m+=g->deg[v]; } g->m/=2;
  g->rad=INF; g->diam=0; g->C=0; g->B=0;
  for(int s=0;s<n;s++){
    for(int t=0;t<n;t++) g->dist[s][t]=INF;
    u32 seen=1u<<s, fr=seen; int d=0; g->dist[s][s]=0;
    while(1){ u32 nx=0, f=fr; while(f){int v=ctz(f); f&=f-1; nx|=g->adj[v];} nx&=~seen; if(!nx)break; d++; seen|=nx; fr=nx; u32 t=nx; while(t){int v=ctz(t); t&=t-1; g->dist[s][v]=d;} }
    g->ecc[s]=d;
  }
  for(int v=0;v<n;v++){ if(g->ecc[v]<g->rad) g->rad=g->ecc[v]; if(g->ecc[v]>g->diam) g->diam=g->ecc[v]; }
  for(int v=0;v<n;v++){ if(g->ecc[v]==g->rad) g->C|=1u<<v; if(g->ecc[v]==g->diam) g->B|=1u<<v; }
  // girth via BFS from each vertex
  int best=INF;
  for(int s=0;s<n;s++){
    int par[MAXN], dd[MAXN]; for(int v=0;v<n;v++){dd[v]=-1;} int q[MAXN],h=0,t=0; q[t++]=s; dd[s]=0; par[s]=-1;
    while(h<t){ int v=q[h++]; u32 a=g->adj[v]; while(a){ int w=ctz(a); a&=a-1; if(dd[w]<0){ dd[w]=dd[v]+1; par[w]=v; q[t++]=w; } else if(par[v]!=w){ int L=dd[v]+dd[w]+1; if(L<best) best=L; } } }
  }
  g->girth=best;
}
static int connectedMask(const G_t*g, u32 S){ if(!S) return 1; u32 seen=S&-S, fr=seen; while(fr){ u32 nx=0; u32 f=fr; while(f){int v=ctz(f); f&=f-1; nx|=g->adj[v];} nx&=S&~seen; seen|=nx; fr=nx; } return seen==S; }
static int ncomp(const G_t*g, u32 S){ int c=0; while(S){ u32 seen=S&-S, fr=seen; while(fr){ u32 nx=0; u32 f=fr; while(f){int v=ctz(f); f&=f-1; nx|=g->adj[v];} nx&=S&~seen; seen|=nx; fr=nx; } S&=~seen; c++; } return c; }
static int nisol(const G_t*g, u32 S){ int c=0; u32 t=S; while(t){ int v=ctz(t); t&=t-1; if(!(g->adj[v]&S)) c++; } return c; }
static int edgesIn(const G_t*g, u32 S){ int e=0; u32 t=S; while(t){int v=ctz(t); t&=t-1; e+=popc(g->adj[v]&S);} return e/2; }
static int edgesBetween(const G_t*g, u32 S, u32 T){ int e=0; u32 t=S; while(t){int v=ctz(t); t&=t-1; e+=popc(g->adj[v]&T);} return e; }
static u32 Nset(const G_t*g, u32 S){ u32 r=0; u32 t=S; while(t){int v=ctz(t); t&=t-1; r|=g->adj[v];} return r; }
// max independent set in S
static int misG(const G_t*g, u32 S){
  if(!S) return 0; int bv=-1,bd=-1; u32 t=S;
  while(t){int v=ctz(t); t&=t-1; int d=popc(g->adj[v]&S); if(d>bd){bd=d;bv=v;}}
  if(bd==0) return popc(S);
  if(bd<=1){ int c=0; u32 r=S; while(r){int v=ctz(r); r&=r-1; r&=~g->adj[v]; c++;} return c; }
  int a=1+misG(g, S&~(1u<<bv)&~g->adj[bv]); int b=misG(g, S&~(1u<<bv)); return a>b?a:b;
}
// longest induced path
static int bp_;
static void extp(const G_t*g,int end,u32 inpath,u32 forb,int len,u32 S){
  if(len>bp_) bp_=len; u32 cand=g->adj[end]&~inpath&~forb&S;
  if(len+popc(S&~inpath&~forb)<=bp_) return;
  while(cand){int v=ctz(cand); cand&=cand-1; extp(g,v,inpath|(1u<<v),forb|(g->adj[end]&~(1u<<v)),len+1,S);}
}
static int pathnumS(const G_t*g, u32 S){ if(!S) return 0; bp_=1; u32 t=S; while(t){int s=ctz(t); t&=t-1; extp(g,s,1u<<s,0,1,S);} return bp_; }
// subset-based invariants
typedef struct {
  int done;
  int gamma, gammat, gamma2, gammai, gammac, alpha, alphacore, a2, b, f, tree, wtd, maxMinTDS; u32 coreMask;
} SubInv;
static u32 dN_[NS]; static u32 one_[NS], two_[NS]; static unsigned char indep_[NS];
static void subsetInv(const G_t*g, SubInv*r){
  int n=g->n; u32 all=g->all; u32 NSn=1u<<n;
  r->gamma=r->gammat=r->gamma2=r->gammai=r->gammac=INF; r->alpha=0; r->a2=0; r->b=0; r->f=0; r->tree=0;
  dN_[0]=0; one_[0]=0; two_[0]=0; indep_[0]=1;
  u32 core=all;
  for(u32 S=1;S<NSn;S++){
    int v=ctz(S); u32 Sp=S&(S-1);
    dN_[S]=dN_[Sp]|g->adj[v];
    two_[S]=two_[Sp]|(one_[Sp]&g->adj[v]); one_[S]=one_[Sp]|g->adj[v];
    indep_[S]=indep_[Sp] && !(g->adj[v]&Sp);
    int k=popc(S);
    u32 closed=dN_[S]|S;
    if(closed==all){ if(k<r->gamma) r->gamma=k; if(indep_[S]&&k<r->gammai) r->gammai=k; if(k<r->gammac && connectedMask(g,S)) r->gammac=k; }
    if(dN_[S]==all && k<r->gammat) r->gammat=k;
    if((two_[S]|S)==all && k<r->gamma2) r->gamma2=k;
    if(indep_[S]){ if(k>r->alpha){ r->alpha=k; core=S; } else if(k==r->alpha) core&=S; }
  }
  r->alphacore=popc(core); r->coreMask=core;
  // WTD: all minimal TDS same size
  int mn=INF,mx=0;
  for(u32 S=1;S<NSn;S++) if(dN_[S]==all){
    int minimal=1; u32 t=S; while(t){int v=ctz(t); t&=t-1; if(dN_[S&~(1u<<v)]==all){minimal=0;break;}}
    if(minimal){ int k=popc(S); if(k<mn) mn=k; if(k>mx) mx=k; }
  }
  r->wtd=(mn==mx); r->maxMinTDS=mx;
  r->done=1;
}
static void subsetInv2(const G_t*g, SubInv*r){ // a2, b, f, tree
  int n=g->n; u32 NSn=1u<<n; r->a2=0; r->b=0; r->f=0; r->tree=0;
  for(u32 S=1;S<NSn;S++){
    int k=popc(S);
    // a2
    if(k>r->a2){ int ok=1; u32 t=S; while(t){int v=ctz(t); t&=t-1; if(popc(g->adj[v]&S)>1){ok=0;break;}} if(ok) r->a2=k; }
    if(k>r->f || k>r->tree || k>r->b){
      int e=edgesIn(g,S); int c=ncomp(g,S);
      if(e==k-c){ if(k>r->f) r->f=k; if(c==1 && k>r->tree) r->tree=k; if(k>r->b) r->b=k; }
      else if(k>r->b){
        // bipartite check: BFS layering per component
        int ok=1; u32 rem=S;
        while(rem && ok){ u32 X=rem&-rem, Y=0, fr=X, seen=X; int side=0;
          while(fr){ u32 nx=Nset(g,fr)&S&~seen; seen|=nx; side^=1; if(side) Y|=nx; else X|=nx; fr=nx; }
          if(edgesIn(g,X)||edgesIn(g,Y)) ok=0; rem&=~seen; }
        if(ok) r->b=k;
      }
    }
  }
}
// Hamiltonian path / traceability: reach[S] = endpoints
static u32 reach_[NS];
static void reachAll(const G_t*g){ int n=g->n; u32 NSn=1u<<n; reach_[0]=0; for(u32 S=1;S<NSn;S++){ if(!(S&(S-1))){ reach_[S]=S; continue; } u32 r=0; u32 t=S; while(t){int v=ctz(t); t&=t-1; if(g->adj[v]&reach_[S&~(1u<<v)]) r|=1u<<v;} reach_[S]=r; } }
static int traceable(const G_t*g){ reachAll(g); return reach_[g->all]!=0; }
static unsigned char pc_[NS];
static int pathCover(const G_t*g){ // requires reachAll
  int n=g->n; u32 NSn=1u<<n; pc_[0]=0;
  for(u32 S=1;S<NSn;S++){ int lo=ctz(S); u32 rest=S&~(1u<<lo); int best=99;
    // enumerate subsets T of rest; T|lo traceable
    u32 T=rest; while(1){ u32 U=T|(1u<<lo); if(reach_[U]){ int c=1+pc_[S&~U]; if(c<best) best=c; } if(!T) break; T=(T-1)&rest; }
    pc_[S]=best; }
  return pc_[g->all];
}
// matching number via memo
static signed char mm_[NS];
static int matchRec(const G_t*g, u32 S){ if(!S) return 0; if(mm_[S]>=0) return mm_[S]; int v=ctz(S); u32 S2=S&~(1u<<v); int best=matchRec(g,S2); u32 a=g->adj[v]&S2; while(a){int u=ctz(a); a&=a-1; int c=1+matchRec(g,S2&~(1u<<u)); if(c>best) best=c;} mm_[S]=best; return best; }
static int matching(const G_t*g, u32 S){ memset(mm_,-1,(size_t)1<<g->n); return matchRec(g,S); }
// maxine: max over tie-breaks
static signed char mx_[NS];
static int maxineRec(const G_t*g,u32 S){ if(mx_[S]>=0) return mx_[S]; int md=0; u32 t=S; while(t){int v=ctz(t); t&=t-1; int d=popc(g->adj[v]&S); if(d>md) md=d;} if(md==0){ mx_[S]=popc(S); return mx_[S]; } int best=0; t=S; while(t){int v=ctz(t); t&=t-1; if(popc(g->adj[v]&S)==md){ int c=maxineRec(g,S&~(1u<<v)); if(c>best) best=c; }} mx_[S]=best; return best; }
static int maxine(const G_t*g){ memset(mx_,-1,(size_t)1<<g->n); return maxineRec(g,g->all); }
// degree-sequence invariants
static int cmpint(const void*a,const void*b){ return *(int*)a-*(int*)b; }
static int cmpintd(const void*a,const void*b){ return *(int*)b-*(int*)a; }
static int residue(const int*deg,int n){ int d[64]; memcpy(d,deg,sizeof(int)*n); int len=n;
  while(1){ qsort(d,len,sizeof(int),cmpintd); if(d[0]==0) break; int k=d[0]; for(int i=1;i<=k;i++) d[i]--; for(int i=0;i<len-1;i++) d[i]=d[i+1]; len--; }
  return len; }
static int hhFirstZero(const int*deg,int n){ // number of iterations until a zero occurs
  int d[64]; memcpy(d,deg,sizeof(int)*n); int len=n; int k=0;
  while(1){ qsort(d,len,sizeof(int),cmpintd); if(d[len-1]==0) return k; int t=d[0]; for(int i=1;i<=t;i++) d[i]--; for(int i=0;i<len-1;i++) d[i]=d[i+1]; len--; k++; if(len==0) return k; }
}
static int annihilation(const int*deg,int n,int m){ int d[64]; memcpy(d,deg,sizeof(int)*n); qsort(d,n,sizeof(int),cmpint); int s=0,k=0; for(int i=0;i<n;i++){ s+=d[i]; if(s<=m) k=i+1; else break; } return k; }
static int degeneracy(const u32*adj,int n){ u32 alive=(1u<<n)-1; int best=0; while(alive){ int md=99,mv=-1; u32 t=alive; while(t){int v=ctz(t); t&=t-1; int d=popc(adj[v]&alive); if(d<md){md=d;mv=v;}} if(md>best) best=md; alive&=~(1u<<mv);} return best; }
static void writeg6(FILE*f,int n,const u32*adj){ char s[64]; int k=0; s[k++]=63+n; int cur=0,bit=0; for(int j=1;j<n;j++) for(int i=0;i<j;i++){ cur=(cur<<1)|((adj[i]>>j)&1); bit++; if(bit==6){ s[k++]=63+cur; cur=0; bit=0; } } if(bit){ cur<<=(6-bit); s[k++]=63+cur; } s[k]=0; fputs(s,f); }
