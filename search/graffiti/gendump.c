// Exhaustive generation of connected C4-free graphs up to isomorphism, by vertex extension.
// Canonical form: color refinement + individualization (twin pruning). Evaluates WOWII 133.
#include "inv.h"
#define MAXN 16
typedef struct { u64 lo, hi; } Code;
static int N;
static u64 A[MAXN]; // adjacency of current graph to canonize
static Code bestc; static int have;
static inline int codecmp(Code a, Code b){ if(a.hi!=b.hi) return a.hi<b.hi?-1:1; if(a.lo!=b.lo) return a.lo<b.lo?-1:1; return 0; }
static Code mkcode(int*ord){ Code c={0,0}; int bit=0; for(int i=0;i<N;i++) for(int j=i+1;j<N;j++){ if(A[ord[i]]>>ord[j]&1){ if(bit<64) c.lo|=1ULL<<bit; else c.hi|=1ULL<<(bit-64);} bit++; } return c; }
// partition: cell id per vertex, cells ordered by id 0..k-1
static int refine(int*cell, int k){
  // returns new number of cells; refines in place until equitable
  while(1){
    // signature: (cell, counts of neighbours in each cell)
    int sig[MAXN][MAXN+1];
    for(int v=0;v<N;v++){ sig[v][0]=cell[v]; for(int c=0;c<k;c++) sig[v][c+1]=0; u64 t=A[v]; while(t){int w=ctz(t); t&=t-1; sig[v][cell[w]+1]++;} }
    // sort vertices by signature lexicographically, assign new ids
    int ord[MAXN]; for(int i=0;i<N;i++) ord[i]=i;
    for(int i=1;i<N;i++){ int x=ord[i], j=i-1; while(j>=0 && memcmp(sig[ord[j]],sig[x],sizeof(int)*(k+1))>0){ ord[j+1]=ord[j]; j--; } ord[j+1]=x; }
    int nc[MAXN]; int id=0; nc[ord[0]]=0; for(int i=1;i<N;i++){ if(memcmp(sig[ord[i]],sig[ord[i-1]],sizeof(int)*(k+1))) id++; nc[ord[i]]=id; }
    int k2=id+1; memcpy(cell,nc,sizeof(int)*N);
    if(k2==k) return k; k=k2;
  }
}
static void search(int*cell,int k){
  k=refine(cell,k);
  if(k==N){ int ord[MAXN]; for(int v=0;v<N;v++) ord[cell[v]]=v; Code c=mkcode(ord); if(!have||codecmp(c,bestc)>0){bestc=c;have=1;} return; }
  // target: first non-singleton cell (smallest id)
  int cnt[MAXN]={0}; for(int v=0;v<N;v++) cnt[cell[v]]++;
  int tc=-1; for(int c=0;c<k;c++) if(cnt[c]>1){tc=c;break;}
  u64 tried=0;
  for(int v=0;v<N;v++) if(cell[v]==tc){
    // twin pruning: skip if v is a twin of an already tried vertex
    int skip=0; u64 t=tried; while(t){int w=ctz(t); t&=t-1; u64 m=~((1ULL<<v)|(1ULL<<w)); if((A[v]&m)==(A[w]&m)){skip=1;break;}}
    if(skip) continue; tried|=1ULL<<v;
    int c2[MAXN]; for(int u=0;u<N;u++) c2[u]= (cell[u]>tc || (cell[u]==tc && u!=v)) ? cell[u]+1 : cell[u];
    search(c2,k+1);
  }
}
static Code canon(const u64*adj,int n){ N=n; memcpy(A,adj,sizeof(u64)*n); have=0; int cell[MAXN]; for(int v=0;v<n;v++) cell[v]=0; search(cell,1); return bestc; }
// hash set of codes
typedef struct { Code*t; size_t cap, cnt; } HSet;
static size_t hh(Code c){ u64 x=c.lo*0x9E3779B97F4A7C15ULL ^ (c.hi+0x632BE59BD9B4E019ULL)*0xC2B2AE3D27D4EB4FULL; x^=x>>29; return (size_t)x; }
static int hins(HSet*s, Code c){ // returns 1 if new
  if(s->cnt*2 >= s->cap){ size_t nc=s->cap?s->cap*2:1024; Code*nt=calloc(nc,sizeof(Code)); for(size_t i=0;i<s->cap;i++){ Code d=s->t[i]; if(d.lo|d.hi){ size_t j=hh(d)&(nc-1); while(nt[j].lo|nt[j].hi) j=(j+1)&(nc-1); nt[j]=d; } } free(s->t); s->t=nt; s->cap=nc; }
  size_t j=hh(c)&(s->cap-1); while(s->t[j].lo|s->t[j].hi){ if(s->t[j].lo==c.lo&&s->t[j].hi==c.hi) return 0; j=(j+1)&(s->cap-1);} s->t[j]=c; s->cnt++; return 1; }
static void decode(Code c,int n,Graph*g){ memset(g,0,sizeof *g); g->n=n; int bit=0; for(int i=0;i<n;i++) for(int j=i+1;j<n;j++){ int b = bit<64 ? (c.lo>>bit&1) : (c.hi>>(bit-64)&1); if(b) addE(g,i,j); bit++; } }
int main(int argc,char**argv){
  int nmax=atoi(argv[1]);
  // level 2: K2 (code nonzero). Note n=1 graph code is 0 -> skip, start at n=2.
  Code*cur=malloc(sizeof(Code)); size_t ncur=1; { u64 a[2]={2,1}; cur[0]=canon(a,2); }
  for(int n=3;n<=nmax;n++){
    HSet s={0};
    double best=-1e9; long eq=0, over=0;
    for(size_t i=0;i<ncur;i++){
      Graph p; decode(cur[i],n-1,&p);
      u64 share[MAXN]; for(int v=0;v<n-1;v++){ share[v]=0; u64 t=p.adj[v]; while(t){int x=ctz(t); t&=t-1; share[v]|=p.adj[x];} share[v]&=~(1ULL<<v); }
      // enumerate nonempty S with pairwise no common neighbour
      int stackv[MAXN]; u64 stackAllowed[MAXN+1]; int depth=0;
      // iterative DFS over subsets in increasing order
      u64 S=0;
      void rec(int start,u64 allowed,u64 S){
        for(int v=start; v<n-1; v++) if(allowed>>v&1){
          u64 S2=S|(1ULL<<v);
          u64 adj[MAXN]; memcpy(adj,p.adj,sizeof(u64)*(n-1)); adj[n-1]=S2; u64 t=S2; while(t){int w=ctz(t); t&=t-1; adj[w]|=1ULL<<(n-1);} 
          Code c=canon(adj,n);
          hins(&s,c);
          rec(v+1, allowed & ~share[v], S2);
        }
      }
      rec(0,(1ULL<<(n-1))-1,0);
      (void)stackv;(void)stackAllowed;(void)depth;(void)S;
    }
    // evaluate
    Code*nxt=malloc(sizeof(Code)*s.cnt); size_t k=0;
    FILE*fe=0; char fn[64]; sprintf(fn,"eq_n%d.txt",n); fe=fopen(fn,"w");
    char gfn[64]; sprintf(gfn,"db/c4free_conn_n%02d.g6",n); FILE*fg=fopen(gfn,"w");
    for(size_t i=0;i<s.cap;i++) if(s.t[i].lo|s.t[i].hi){ nxt[k++]=s.t[i];
      Graph g; decode(s.t[i],n,&g); if(hasC4(&g)){ printf("BUG C4\n"); }
      { char buf[64]; int o=0; buf[o++]=63+n; int bits=0,acc=0; for(int j=1;j<n;j++) for(int a=0;a<j;a++){ acc=(acc<<1)|((g.adj[a]>>j)&1); bits++; if(bits==6){ buf[o++]=63+acc; bits=0; acc=0; } } if(bits){ acc<<= (6-bits); buf[o++]=63+acc; } buf[o]=0; fprintf(fg,"%s\n",buf); }
      int r=radius(&g); double l=lavg(&g); int pth=pathnum(&g); double sc=r+l-pth;
      if(sc>best) best=sc; if(sc>-1e-9){ if(sc>1e-9) over++; else eq++; fprintf(fe,"%s rad=%d lavg=%.4f path=%d :", sc>1e-9?"COUNTEREXAMPLE":"EQUAL",r,l,pth); for(int a=0;a<n;a++) for(int b=a+1;b<n;b++) if(g.adj[a]>>b&1) fprintf(fe," %d-%d",a,b); fprintf(fe,"\n"); }
    }
    fclose(fe); fclose(fg);
    printf("n=%d connected C4-free graphs=%zu  max(rad+lavg-path)=%.4f  equality=%ld  counterexamples=%ld\n",n,k,best,eq,over); fflush(stdout);
    free(cur); cur=nxt; ncur=k; free(s.t);
  }
  return 0;
}
