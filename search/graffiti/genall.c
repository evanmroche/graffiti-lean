// Exhaustive generation of all connected graphs up to isomorphism (n<=11), by vertex extension.
// Canonical form: colour refinement + individualisation (from search/gen.c), u64 codes.
#include <stdint.h>
#include <string.h>
#include <stdio.h>
#include <stdlib.h>
typedef uint64_t u64;
#define MAXN 12
static inline int ctz(u64 x){ return __builtin_ctzll(x); }
static int N; static u64 A[MAXN]; static u64 bestc; static int have;
static u64 mkcode(int*ord){ u64 c=0; int bit=0; for(int i=0;i<N;i++) for(int j=i+1;j<N;j++){ if(A[ord[i]]>>ord[j]&1) c|=1ULL<<bit; bit++; } return c; }
static int refine(int*cell, int k){
  while(1){
    int sig[MAXN][MAXN+1];
    for(int v=0;v<N;v++){ sig[v][0]=cell[v]; for(int c=0;c<k;c++) sig[v][c+1]=0; u64 t=A[v]; while(t){int w=ctz(t); t&=t-1; sig[v][cell[w]+1]++;} }
    int ord[MAXN]; for(int i=0;i<N;i++) ord[i]=i;
    for(int i=1;i<N;i++){ int x=ord[i], j=i-1; while(j>=0 && memcmp(sig[ord[j]],sig[x],sizeof(int)*(k+1))>0){ ord[j+1]=ord[j]; j--; } ord[j+1]=x; }
    int nc[MAXN]; int id=0; nc[ord[0]]=0; for(int i=1;i<N;i++){ if(memcmp(sig[ord[i]],sig[ord[i-1]],sizeof(int)*(k+1))) id++; nc[ord[i]]=id; }
    int k2=id+1; memcpy(cell,nc,sizeof(int)*N);
    if(k2==k) return k; k=k2;
  }
}
static void search(int*cell,int k){
  k=refine(cell,k);
  if(k==N){ int ord[MAXN]; for(int v=0;v<N;v++) ord[cell[v]]=v; u64 c=mkcode(ord); if(!have||c>bestc){bestc=c;have=1;} return; }
  int cnt[MAXN]={0}; for(int v=0;v<N;v++) cnt[cell[v]]++;
  int tc=-1; for(int c=0;c<k;c++) if(cnt[c]>1){tc=c;break;}
  u64 tried=0;
  for(int v=0;v<N;v++) if(cell[v]==tc){
    int skip=0; u64 t=tried; while(t){int w=ctz(t); t&=t-1; u64 m=~((1ULL<<v)|(1ULL<<w)); if((A[v]&m)==(A[w]&m)){skip=1;break;}}
    if(skip) continue; tried|=1ULL<<v;
    int c2[MAXN]; for(int u=0;u<N;u++) c2[u]= (cell[u]>tc || (cell[u]==tc && u!=v)) ? cell[u]+1 : cell[u];
    search(c2,k+1);
  }
}
static u64 canon(const u64*adj,int n){ N=n; memcpy(A,adj,sizeof(u64)*n); have=0; int cell[MAXN]; for(int v=0;v<n;v++) cell[v]=0; search(cell,1); return bestc; }
typedef struct { u64*t; size_t cap, cnt; } HSet;
static size_t hh(u64 x){ x*=0x9E3779B97F4A7C15ULL; x^=x>>29; x*=0xBF58476D1CE4E5B9ULL; x^=x>>32; return (size_t)x; }
static void hins(HSet*s, u64 c){
  if(s->cnt*2 >= s->cap){ size_t nc=s->cap?s->cap*2:1024; u64*nt=calloc(nc,sizeof(u64)); for(size_t i=0;i<s->cap;i++){ u64 d=s->t[i]; if(d){ size_t j=hh(d)&(nc-1); while(nt[j]) j=(j+1)&(nc-1); nt[j]=d; } } free(s->t); s->t=nt; s->cap=nc; }
  size_t j=hh(c)&(s->cap-1); while(s->t[j]){ if(s->t[j]==c) return; j=(j+1)&(s->cap-1);} s->t[j]=c; s->cnt++; }
static void decode(u64 c,int n,u64*adj){ for(int i=0;i<n;i++) adj[i]=0; int bit=0; for(int i=0;i<n;i++) for(int j=i+1;j<n;j++){ if(c>>bit&1){ adj[i]|=1ULL<<j; adj[j]|=1ULL<<i; } bit++; } }
static void writeg6(FILE*f,int n,u64*adj){ char s[64]; int k=0; s[k++]=63+n; int cur=0,bit=0; for(int j=1;j<n;j++) for(int i=0;i<j;i++){ cur=(cur<<1)|((adj[i]>>j)&1); bit++; if(bit==6){ s[k++]=63+cur; cur=0; bit=0; } } if(bit){ cur<<=(6-bit); s[k++]=63+cur; } s[k++]='\n'; s[k]=0; fputs(s,f); }
int main(int argc,char**argv){
  int nmax=atoi(argv[1]);
  u64*cur=malloc(sizeof(u64)); size_t ncur=1; { u64 a[2]={2,1}; cur[0]=canon(a,2); }
  { FILE*f=fopen("db/conn_n02.g6","w"); u64 a[2]={2,1}; writeg6(f,2,a); fclose(f); }
  for(int n=3;n<=nmax;n++){
    HSet s={0};
    for(size_t i=0;i<ncur;i++){
      u64 p[MAXN]; decode(cur[i],n-1,p);
      u64 adj[MAXN]; memcpy(adj,p,sizeof(u64)*(n-1));
      for(u64 S=1; S < (1ULL<<(n-1)); S++){
        for(int v=0;v<n-1;v++) adj[v]=p[v] | (((S>>v)&1)<<(n-1));
        adj[n-1]=S;
        hins(&s,canon(adj,n));
      }
    }
    u64*nxt=malloc(sizeof(u64)*s.cnt); size_t k=0;
    char fn[64]; sprintf(fn,"db/conn_n%02d.g6",n); FILE*f=fopen(fn,"w");
    for(size_t i=0;i<s.cap;i++) if(s.t[i]){ nxt[k++]=s.t[i]; u64 adj[MAXN]; decode(s.t[i],n,adj); writeg6(f,n,adj); }
    fclose(f);
    printf("n=%d connected graphs=%zu\n",n,k); fflush(stdout);
    free(cur); cur=nxt; ncur=k; free(s.t);
  }
  return 0;
}
