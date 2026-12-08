// Screen tree conjectures 241, 242, 342, 343 (+ some general ones restricted to trees) on graph6 trees.
#include <stdint.h>
#include <string.h>
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
typedef uint32_t u32;
#define MAXN 32
#define INF 1000000
static inline int popc(u32 x){ return __builtin_popcount(x); }
static inline int ctz(u32 x){ return __builtin_ctz(x); }
static int n; static u32 adj[MAXN]; static int deg[MAXN]; static int dist[MAXN][MAXN];
static char line[256];
static void readg6(const char*s){ memset(adj,0,sizeof adj); n=s[0]-63; int k=1,bit=6,cur=0; for(int j=1;j<n;j++) for(int a=0;a<j;a++){ if(bit==6){ cur=s[k++]-63; bit=0; } if((cur>>(5-bit))&1){ adj[a]|=1u<<j; adj[j]|=1u<<a; } bit++; } }
static int A_[MAXN],B_[MAXN],C_[MAXN],D_[MAXN];
static void dp(int v,int p){
  int sumIn=0, sumNotIn=0, pen=INF; // v in D
  int sumOut=0, penOut=INF, sumC=0; // v not in D
  u32 a=adj[v]; while(a){ int u=ctz(a); a&=a-1; if(u==p) continue; dp(u,v);
    int inD = A_[u]<B_[u]?A_[u]:B_[u]; int notD = C_[u]<D_[u]?C_[u]:D_[u]; int mn = inD<notD?inD:notD;
    sumIn+=mn; if(inD-mn<pen) pen=inD-mn; sumNotIn+=notD;
    int m2 = A_[u]<C_[u]?A_[u]:C_[u]; sumOut+=m2; if(A_[u]-m2<penOut) penOut=A_[u]-m2; sumC+=C_[u];
    if(sumC>INF) sumC=INF; }
  A_[v] = (pen>=INF)? INF : 1+sumIn+pen;
  B_[v] = 1+sumNotIn; if(B_[v]>INF) B_[v]=INF;
  C_[v] = (penOut>=INF)? INF : sumOut+penOut; if(C_[v]>INF) C_[v]=INF;
  D_[v] = sumC; if(D_[v]>INF) D_[v]=INF;
}
static int gammat(){ dp(0,-1); return A_[0]<C_[0]?A_[0]:C_[0]; }
static int cmpint(const void*a,const void*b){ return *(int*)a-*(int*)b; }
static u32 Nset(u32 S){ u32 r=0; while(S){int v=ctz(S); S&=S-1; r|=adj[v];} return r; }
static int ncomp(u32 S){ int c=0; while(S){ u32 seen=S&-S, fr=seen; while(fr){ u32 nx=Nset(fr)&S&~seen; seen|=nx; fr=nx; } S&=~seen; c++; } return c; }
static int nisol(u32 S){ int c=0; u32 t=S; while(t){int v=ctz(t); t&=t-1; if(!(adj[v]&S)) c++;} return c; }
typedef struct { const char*name; long app, viol; double minslack; char ex[128]; FILE*f; } Stat;
static Stat st[64]; static int nst=0; static const char*TAG="t";
static int sid(const char*name){ for(int i=0;i<nst;i++) if(!strcmp(st[i].name,name)) return i; st[nst].name=name; st[nst].minslack=1e18; return nst++; }
static void rec(const char*name,double slack){ int i=sid(name); st[i].app++; if(slack<st[i].minslack){ st[i].minslack=slack; strncpy(st[i].ex,line,127);} if(slack<-1e-9){ st[i].viol++; if(st[i].viol<=30){ if(!st[i].f){ char fn[128]; sprintf(fn,"viol2/%s_%s.txt",TAG,name); st[i].f=fopen(fn,"w"); } fprintf(st[i].f,"%s slack=%.6f\n",line,slack); fflush(st[i].f);} } }
#define CK(name,lhs,rhs) rec(name,(double)(lhs)-(double)(rhs))
int main(int argc,char**argv){
  if(argc>1) TAG=argv[1]; system("mkdir -p viol2"); long cnt=0;
  while(fgets(line,sizeof line,stdin)){
    line[strcspn(line,"\n")]=0; if(!line[0]) continue; readg6(line); if(n<3) continue; cnt++;
    u32 all=(1u<<n)-1;
    for(int v=0;v<n;v++) deg[v]=popc(adj[v]);
    // BFS distances
    int ecc[MAXN]; for(int s=0;s<n;s++){ for(int t=0;t<n;t++) dist[s][t]=INF; dist[s][s]=0; u32 seen=1u<<s, fr=seen; int d=0; while(1){ u32 nx=Nset(fr)&~seen; if(!nx) break; d++; seen|=nx; fr=nx; u32 t=nx; while(t){int v=ctz(t); t&=t-1; dist[s][v]=d;} } ecc[s]=d; }
    int rad=INF; double eccavg=0; for(int v=0;v<n;v++){ if(ecc[v]<rad) rad=ecc[v]; eccavg+=ecc[v]; } eccavg/=n;
    u32 C=0; for(int v=0;v<n;v++) if(ecc[v]==rad) C|=1u<<v;
    double distavgC = (popc(C)==2)? 1.0 : 0.0;
    u32 L=0,D2=0; for(int v=0;v<n;v++){ if(deg[v]==1) L|=1u<<v; if(deg[v]==2) D2|=1u<<v; }
    u32 S=Nset(L);
    int gt=gammat();
    // annihilation of complement
    int dc[MAXN]; for(int v=0;v<n;v++) dc[v]=n-1-deg[v]; qsort(dc,n,sizeof(int),cmpint);
    int mc=n*(n-1)/2-(n-1); int s=0,Ac=0; for(int i=0;i<n;i++){ s+=dc[i]; if(s<=mc) Ac=i+1; else break; }
    int dg[MAXN]; for(int v=0;v<n;v++) dg[v]=deg[v]; qsort(dg,n,sizeof(int),cmpint); int s2=0,A=0; for(int i=0;i<n;i++){ s2+=dg[i]; if(s2<=n-1) A=i+1; else break; }
    u32 ND2=D2|Nset(D2);
    CK("t241", gt, floor(ncomp(ND2)+distavgC+1e-9));
    CK("t242", gt, 0.5*(ncomp(ND2)+eccavg));
    CK("t342", Ac+(nisol(S)+1)/2, gt);
    if(D2) CK("t343", Ac+(ncomp(D2)+1)/2, gt);
    CK("t298_trees_A+1", A+1, gt);
    CK("t299", A+popc(D2), gt);
  }
  printf("trees=%ld\n",cnt);
  for(int i=0;i<nst;i++) printf("%-18s app=%9ld viol=%8ld minslack=%9.4f ex=%s\n",st[i].name,st[i].app,st[i].viol,st[i].minslack,st[i].ex);
}
