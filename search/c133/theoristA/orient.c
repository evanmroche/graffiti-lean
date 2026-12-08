#include "common.h"
// Test edge-splitting rules: key(v); edge uv: lower key receives all of w(uv), equal -> split.
// mode 0: key=deg ; mode 1: key=l ; mode 2: key = (deg, then sum of nbr degs) lexicographic
int main(int argc,char**argv){
  int mode=atoi(argv[2]); long cnt=0,bad=0;
  FORG(argv[1])
    int n=G.n; int ecc[64]; int r=eccs(&G,ecc); int P=pathnum(&G); int k=P-r;
    double key[64];
    for(int v=0;v<n;v++){ int d=popc(G.adj[v]); int l=lloc(&G,v); long sd=0; u64 t=G.adj[v]; while(t){int u=ctz(t);t&=t-1; sd+=popc(G.adj[u]);}
      key[v]= mode==0? d : mode==1? l : d*1000.0+sd; }
    double rec[64]={0};
    for(int a=0;a<n;a++) for(int b=a+1;b<n;b++) if(G.adj[a]>>b&1){ double w= popc(G.adj[a]&G.adj[b])?1:2;
      if(key[a]<key[b]) rec[a]+=w; else if(key[b]<key[a]) rec[b]+=w; else {rec[a]+=w/2; rec[b]+=w/2;} }
    int fail=0; for(int v=0;v<n;v++) if(rec[v]>k+1e-9) fail=1;
    cnt++; if(fail){ bad++; if(bad<=3){ printf("FAIL k=%d P=%d r=%d rec:",k,P,r); for(int v=0;v<n;v++) printf(" %d:%.1f(d%d)",v,rec[v],popc(G.adj[v])); printf("\n  "); printg(&G);} }
  ENDG
  printf("graphs=%ld fail=%ld\n",cnt,bad);
}
