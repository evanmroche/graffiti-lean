#include "common.h"
// test: for all S, W(S) <= k|S| where W = sum over edges inside S of w(e), w=2-[e in triangle]
static int W[1<<14];
int main(int argc,char**argv){
  long cnt=0,bad=0;
  FORG(argv[1])
    int n=G.n; int ecc[64]; int r=eccs(&G,ecc); int P=pathnum(&G); int k=P-r;
    int w[64][64];
    for(int a=0;a<n;a++) for(int b=0;b<n;b++) w[a][b]= (G.adj[a]>>b&1) ? (popc(G.adj[a]&G.adj[b])?1:2) : 0;
    W[0]=0; int worst=-1000; int ws=0;
    for(int S=1;S<(1<<n);S++){ int v=ctz(S); int R=S&(S-1); int add=0; u64 t=G.adj[v]&R; while(t){int u=ctz(t);t&=t-1; add+=w[v][u];} W[S]=W[R]+add;
      int ex=W[S]-k*popc(S); if(ex>worst){worst=ex;ws=S;} }
    cnt++;
    if(worst>=0){ bad++; if(bad<=8){ printf("BAD %s k=%d P=%d r=%d excess=%d S=%x : ",line,k,P,r,worst,ws); printg(&G);} }
  ENDG
  printf("graphs=%ld bad=%ld\n",cnt,bad);
}
