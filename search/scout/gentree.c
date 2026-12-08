// Free trees up to isomorphism by leaf addition, canonical form = center-rooted AHU string.
#include <stdint.h>
#include <string.h>
#include <stdio.h>
#include <stdlib.h>
typedef uint64_t u64;
#define MAXN 26
static int n; static int deg[MAXN], nb[MAXN][MAXN];
static char buf[MAXN][2*MAXN+2];
static int cmpstr(const void*a,const void*b){ return strcmp(*(char*const*)b,*(char*const*)a); } // descending
static void enc(int v,int par,char*out){ // writes "(" children-sorted ")"
  char*ch[MAXN]; char tmp[MAXN][2*MAXN+2]; int k=0;
  for(int i=0;i<deg[v];i++){ int w=nb[v][i]; if(w==par) continue; enc(w,v,tmp[k]); ch[k]=tmp[k]; k++; }
  qsort(ch,k,sizeof(char*),cmpstr);
  int p=0; out[p++]='('; for(int i=0;i<k;i++){ int L=strlen(ch[i]); memcpy(out+p,ch[i],L); p+=L; } out[p++]=')'; out[p]=0;
}
static u64 pack(const char*s){ u64 c=0; for(int i=0;s[i];i++) c=(c<<1)|(s[i]=='('); return c; }
static u64 canon(){
  // find centers by peeling leaves
  int d[MAXN], rem=n, q[MAXN], alive[MAXN]; for(int v=0;v<n;v++){ d[v]=deg[v]; alive[v]=1; }
  if(n<=2){ char s[64]; enc(0,-1,s); return pack(s)<<1; }
  while(rem>2){ int k=0; for(int v=0;v<n;v++) if(alive[v]&&d[v]==1) q[k++]=v; for(int i=0;i<k;i++){ int v=q[i]; alive[v]=0; rem--; for(int j=0;j<deg[v];j++){ int w=nb[v][j]; if(alive[w]) d[w]--; } } }
  int c[2],k=0; for(int v=0;v<n;v++) if(alive[v]) c[k++]=v;
  char s[2*MAXN+2];
  if(k==1){ enc(c[0],-1,s); return pack(s)<<1; }
  char a[2*MAXN+2], b[2*MAXN+2]; enc(c[0],c[1],a); enc(c[1],c[0],b);
  if(strcmp(a,b)<0){ char t[2*MAXN+2]; strcpy(t,a); strcpy(a,b); strcpy(b,t); }
  strcpy(s,a); strcat(s,b); return (pack(s)<<1)|1;
}
typedef struct { u64*t; size_t cap, cnt; } HSet;
static size_t hh(u64 x){ x*=0x9E3779B97F4A7C15ULL; x^=x>>29; x*=0xBF58476D1CE4E5B9ULL; x^=x>>32; return (size_t)x; }
static void hins(HSet*s, u64 c){
  if(s->cnt*2 >= s->cap){ size_t nc=s->cap?s->cap*2:1024; u64*nt=calloc(nc,sizeof(u64)); for(size_t i=0;i<s->cap;i++){ u64 d=s->t[i]; if(d){ size_t j=hh(d)&(nc-1); while(nt[j]) j=(j+1)&(nc-1); nt[j]=d; } } free(s->t); s->t=nt; s->cap=nc; }
  size_t j=hh(c)&(s->cap-1); while(s->t[j]){ if(s->t[j]==c) return; j=(j+1)&(s->cap-1);} s->t[j]=c; s->cnt++; }
// decode: code -> tree. Strip flag bit; parse parenthesis string of length 2n (n known).
static void decode(u64 c,int nn){
  int flag=c&1; c>>=1; int L=2*nn; n=0; for(int v=0;v<nn;v++) deg[v]=0;
  int st[MAXN], sp=0;
  if(!flag){ for(int i=L-1;i>=0;i--){ int open=(c>>i)&1; if(open){ int v=n++; if(sp){ int p=st[sp-1]; nb[p][deg[p]++]=v; nb[v][deg[v]++]=p; } st[sp++]=v; } else sp--; } }
  else { // two halves, each length nn (n/2 vertices each... no: lengths 2*a and 2*b with a+b=nn). Parse sequentially, roots joined.
    int roots[2], rk=0;
    for(int i=L-1;i>=0;i--){ int open=(c>>i)&1; if(open){ int v=n++; if(sp){ int p=st[sp-1]; nb[p][deg[p]++]=v; nb[v][deg[v]++]=p; } else roots[rk++]=v; st[sp++]=v; } else sp--; }
    nb[roots[0]][deg[roots[0]]++]=roots[1]; nb[roots[1]][deg[roots[1]]++]=roots[0];
  }
}
static void writeg6(FILE*f){ u64 adj[MAXN]={0}; for(int v=0;v<n;v++) for(int i=0;i<deg[v];i++) adj[v]|=1ULL<<nb[v][i];
  char s[128]; int k=0; s[k++]=63+n; int cur=0,bit=0; for(int j=1;j<n;j++) for(int i=0;i<j;i++){ cur=(cur<<1)|((adj[i]>>j)&1); bit++; if(bit==6){ s[k++]=63+cur; cur=0; bit=0; } } if(bit){ cur<<=(6-bit); s[k++]=63+cur; } s[k++]='\n'; s[k]=0; fputs(s,f); }
int main(int argc,char**argv){
  int nmax=atoi(argv[1]);
  n=2; deg[0]=deg[1]=1; nb[0][0]=1; nb[1][0]=0;
  u64*cur=malloc(8); cur[0]=canon(); size_t ncur=1;
  for(int N=3;N<=nmax;N++){
    HSet s={0};
    for(size_t i=0;i<ncur;i++){
      decode(cur[i],N-1);
      for(int v=0;v<N-1;v++){ // add leaf to v
        n=N; deg[N-1]=1; nb[N-1][0]=v; nb[v][deg[v]++]=N-1;
        hins(&s,canon());
        deg[v]--; n=N-1;
      }
    }
    u64*nxt=malloc(8*s.cnt); size_t k=0; char fn[64]; sprintf(fn,"db/tree_n%02d.g6",N); FILE*f=fopen(fn,"w");
    for(size_t i=0;i<s.cap;i++) if(s.t[i]){ nxt[k++]=s.t[i]; decode(s.t[i],N); writeg6(f); }
    fclose(f); printf("n=%d trees=%zu\n",N,k); fflush(stdout); free(cur); cur=nxt; ncur=k; free(s.t);
  }
}
