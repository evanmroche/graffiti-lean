// Exhaustive generation of connected C4-free graphs with no induced path on K vertices (path(G) <= K-1),
// by vertex extension (the class is hereditary, so this is complete). Reports, for each n, the number of graphs,
// max lavg, and max of rad + lavg - path (WOWII 133 score).  Usage: genPk K nmax [dumpdir]
#include <stdint.h>
#include <string.h>
#include <stdio.h>
#include <stdlib.h>
typedef uint64_t u64; typedef uint32_t u32;
#define MAXN 32
#define CW 8
static inline int popc(u32 x){ return __builtin_popcount(x); }
static inline int ctz(u32 x){ return __builtin_ctz(x); }
typedef struct { u64 w[CW]; } Code;
static int N; static u32 A[MAXN]; static Code bestc; static int have;
static int codecmp(const Code*a,const Code*b){ for(int i=CW-1;i>=0;i--){ if(a->w[i]!=b->w[i]) return a->w[i]<b->w[i]?-1:1; } return 0; }
static void mkcode(int*ord, Code*c){ memset(c,0,sizeof *c); int bit=0; for(int i=0;i<N;i++) for(int j=i+1;j<N;j++){ if(A[ord[i]]>>ord[j]&1) c->w[bit>>6]|=1ULL<<(bit&63); bit++; } }
static int refine(int*cell,int k){
  while(1){ int sig[MAXN][MAXN+1];
    for(int v=0;v<N;v++){ sig[v][0]=cell[v]; for(int c=0;c<k;c++) sig[v][c+1]=0; u32 t=A[v]; while(t){int w=ctz(t); t&=t-1; sig[v][cell[w]+1]++;} }
    int ord[MAXN]; for(int i=0;i<N;i++) ord[i]=i;
    for(int i=1;i<N;i++){ int x=ord[i], j=i-1; while(j>=0 && memcmp(sig[ord[j]],sig[x],sizeof(int)*(k+1))>0){ ord[j+1]=ord[j]; j--; } ord[j+1]=x; }
    int nc[MAXN]; int id=0; nc[ord[0]]=0; for(int i=1;i<N;i++){ if(memcmp(sig[ord[i]],sig[ord[i-1]],sizeof(int)*(k+1))) id++; nc[ord[i]]=id; }
    int k2=id+1; memcpy(cell,nc,sizeof(int)*N); if(k2==k) return k; k=k2; } }
static void search(int*cell,int k){
  k=refine(cell,k);
  if(k==N){ int ord[MAXN]; for(int v=0;v<N;v++) ord[cell[v]]=v; Code c; mkcode(ord,&c); if(!have||codecmp(&c,&bestc)>0){bestc=c;have=1;} return; }
  int cnt[MAXN]={0}; for(int v=0;v<N;v++) cnt[cell[v]]++; int tc=-1; for(int c=0;c<k;c++) if(cnt[c]>1){tc=c;break;}
  u32 tried=0;
  for(int v=0;v<N;v++) if(cell[v]==tc){
    int skip=0; u32 t=tried; while(t){int w=ctz(t); t&=t-1; u32 m=~((1u<<v)|(1u<<w)); if((A[v]&m)==(A[w]&m)){skip=1;break;}}
    if(skip) continue; tried|=1u<<v;
    int c2[MAXN]; for(int u=0;u<N;u++) c2[u]=(cell[u]>tc||(cell[u]==tc&&u!=v))?cell[u]+1:cell[u];
    search(c2,k+1); } }
static Code canon(const u32*adj,int n){ N=n; memcpy(A,adj,sizeof(u32)*n); have=0; int cell[MAXN]={0}; search(cell,1); return bestc; }
static void decode(const Code*c,int n,u32*adj){ for(int i=0;i<n;i++) adj[i]=0; int bit=0; for(int i=0;i<n;i++) for(int j=i+1;j<n;j++){ if(c->w[bit>>6]>>(bit&63)&1){ adj[i]|=1u<<j; adj[j]|=1u<<i; } bit++; } }
typedef struct { Code*t; size_t cap,cnt; } HSet;
static int isz(const Code*c){ for(int i=0;i<CW;i++) if(c->w[i]) return 0; return 1; }
static size_t hh(const Code*c){ u64 x=0x9E3779B97F4A7C15ULL; for(int i=0;i<CW;i++){ x^=c->w[i]; x*=0xBF58476D1CE4E5B9ULL; x^=x>>31; } return (size_t)x; }
static int hins(HSet*s,const Code*c){
  if(s->cnt*2>=s->cap){ size_t nc=s->cap?s->cap*2:1024; Code*nt=calloc(nc,sizeof(Code)); for(size_t i=0;i<s->cap;i++) if(!isz(&s->t[i])){ size_t j=hh(&s->t[i])&(nc-1); while(!isz(&nt[j])) j=(j+1)&(nc-1); nt[j]=s->t[i]; } free(s->t); s->t=nt; s->cap=nc; }
  size_t j=hh(c)&(s->cap-1); while(!isz(&s->t[j])){ if(!codecmp(&s->t[j],c)) return 0; j=(j+1)&(s->cap-1); } s->t[j]=*c; s->cnt++; return 1; }
// induced path search
static int K; static int found;
static void ext(const u32*adj,int n,int end,u32 inpath,u32 forb,int len,int k){
  if(found) return; if(len>=k){found=1;return;}
  u32 all=(n==32)?~0u:((1u<<n)-1); if(len+popc(all&~inpath&~forb)<k) return;
  u32 cand=adj[end]&~inpath&~forb; while(cand&&!found){ int v=ctz(cand); cand&=cand-1; ext(adj,n,v,inpath|(1u<<v),forb|(adj[end]&~(1u<<v)),len+1,k); } }
static int pathAtLeastFrom(const u32*adj,int n,int k,int s){ found=0; ext(adj,n,s,1u<<s,0,1,k); return found; }
static int pathAtLeast(const u32*adj,int n,int k){ found=0; for(int s=0;s<n&&!found;s++) ext(adj,n,s,1u<<s,0,1,k); return found; }
static int radiusOf(const u32*adj,int n){ int best=99; for(int s=0;s<n;s++){ u32 seen=1u<<s, fr=seen; int d=0; while(1){ u32 nx=0,f=fr; while(f){int v=ctz(f); f&=f-1; nx|=adj[v];} nx&=~seen; if(!nx) break; seen|=nx; fr=nx; d++; } if(d<best) best=d; } return best; }
static void writeg6(FILE*f,int n,const u32*adj){ char s[128]; int k=0; s[k++]=63+n; int cur=0,bit=0; for(int j=1;j<n;j++) for(int i=0;i<j;i++){ cur=(cur<<1)|((adj[i]>>j)&1); bit++; if(bit==6){ s[k++]=63+cur; cur=0; bit=0; } } if(bit){ cur<<=(6-bit); s[k++]=63+cur; } s[k]=0; fputs(s,f); }
int main(int argc,char**argv){
  K=atoi(argv[1]); int nmax=atoi(argv[2]);
  Code*cur=malloc(sizeof(Code)); size_t ncur=1; { u32 a[2]={2,1}; cur[0]=canon(a,2); }
  for(int n=3;n<=nmax;n++){
    HSet s={0};
    for(size_t i=0;i<ncur;i++){
      u32 p[MAXN]; decode(&cur[i],n-1,p);
      u32 share[MAXN]; for(int v=0;v<n-1;v++){ share[v]=0; u32 t=p[v]; while(t){int x=ctz(t); t&=t-1; share[v]|=p[x];} share[v]&=~(1u<<v); }
      // DFS over S with pairwise no common neighbour
      int stackv[MAXN]; u32 stA[MAXN+1]; u32 stS[MAXN+1]; int sp=0;
      // recursive lambda replacement
      void rec(int start,u32 allowed,u32 S){
        for(int v=start;v<n-1;v++) if(allowed>>v&1){
          u32 S2=S|(1u<<v); u32 adj[MAXN]; memcpy(adj,p,sizeof(u32)*(n-1)); adj[n-1]=S2; u32 t=S2; while(t){int w=ctz(t); t&=t-1; adj[w]|=1u<<(n-1);}
          if(!pathAtLeastFrom(adj,n,K,n-1)){ // only paths through new vertex can be new; need: no induced K-path containing it
            // a K-path containing the new vertex x may have x in the middle; pathAtLeastFrom only checks paths starting at x.
            // so do the full check (cheap enough)
            if(!pathAtLeast(adj,n,K)){ Code c=canon(adj,n); hins(&s,&c); }
          }
          rec(v+1,allowed&~share[v],S2);
        } }
      rec(0,(1u<<(n-1))-1,0);
      (void)stackv;(void)stA;(void)stS;(void)sp;
    }
    Code*nxt=malloc(sizeof(Code)*(s.cnt?s.cnt:1)); size_t k=0; double maxl=0, maxsc=-99; char exl[128]="", exs[128]=""; long cntRad[8]={0};
    FILE*fe=0; if(argc>3){ char fn[256]; sprintf(fn,"%s/c4free_P%dfree_n%02d.g6",argv[3],K,n); fe=fopen(fn,"w"); }
    for(size_t i=0;i<s.cap;i++) if(!isz(&s.t[i])){ nxt[k++]=s.t[i]; u32 adj[MAXN]; decode(&s.t[i],n,adj);
      long L=0; for(int v=0;v<n;v++){ int d=popc(adj[v]); int t=0; u32 a=adj[v]; while(a){int x=ctz(a); a&=a-1; t+=popc(adj[x]&adj[v]);} L+=d-t/2; }
      double lavg=(double)L/n; int r=radiusOf(adj,n); int pth=1; while(pth<K-1 && pathAtLeast(adj,n,pth+1)) pth++;
      double sc=r+lavg-pth; if(r<8) cntRad[r]++;
      if(lavg>maxl+1e-12){ maxl=lavg; char b[128]; FILE*m=fmemopen(b,128,"w"); writeg6(m,n,adj); fclose(m); strcpy(exl,b); }
      if(sc>maxsc+1e-12){ maxsc=sc; char b[128]; FILE*m=fmemopen(b,128,"w"); writeg6(m,n,adj); fclose(m); strcpy(exs,b); }
      if(sc>1e-9){ printf("COUNTEREXAMPLE n=%d rad=%d lavg=%.4f path=%d ",n,r,lavg,pth); writeg6(stdout,n,adj); printf("\n"); }
      if(fe){ writeg6(fe,n,adj); fputc('\n',fe); } }
    if(fe) fclose(fe);
    printf("K=%d n=%d graphs=%zu maxlavg=%.4f (%s) max(rad+lavg-path)=%.4f (%s) rad1=%ld rad2=%ld rad3=%ld\n",K,n,k,maxl,exl,maxsc,exs,cntRad[1],cntRad[2],cntRad[3]); fflush(stdout);
    free(cur); cur=nxt; ncur=k; free(s.t);
    if(k==0) break;
  }
}
