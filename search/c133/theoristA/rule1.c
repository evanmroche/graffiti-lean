#include "common.h"
// Rule R1: each u with s(u)>0 sends s(u)/h(u) to each heavy neighbour (h(u)= # heavy nbrs). Check heavy end >=0.
int main(int argc,char**argv){
  long cnt=0,bad=0,withheavy=0;
  FORG(argv[1])
    int n=G.n; int ecc[64]; int r=eccs(&G,ecc); int P=pathnum(&G); int k=P-r;
    double s[64]; int heavy[64]; int h[64];
    for(int v=0;v<n;v++){ s[v]=k-lloc(&G,v); heavy[v]=s[v]<0; }
    for(int u=0;u<n;u++){ h[u]=0; u64 t=G.adj[u]; while(t){int x=ctz(t);t&=t-1; h[u]+=heavy[x];} }
    double fin[64]; for(int v=0;v<n;v++) fin[v]=s[v];
    int any=0;
    for(int u=0;u<n;u++) if(s[u]>0 && h[u]>0){ u64 t=G.adj[u]; while(t){int x=ctz(t);t&=t-1; if(heavy[x]){ fin[x]+=s[u]/h[u]; } } fin[u]=0; }
    for(int v=0;v<n;v++) if(heavy[v]) any=1;
    cnt++; withheavy+=any;
    int fail=0; for(int v=0;v<n;v++) if(heavy[v] && fin[v]<-1e-9) fail=1;
    if(fail){ bad++; if(bad<=4){ printf("FAIL k=%d P=%d r=%d :",k,P,r); for(int v=0;v<n;v++) printf(" %d:l%d", v, (int)(k-s[v])); printf("\n  "); printg(&G);} }
  ENDG
  printf("graphs=%ld withheavy=%ld fail=%ld\n",cnt,withheavy,bad);
}
